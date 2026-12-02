"""Regression cases from reactive-systems/syfco#64 and its termination follow-up."""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/golden"))
from reference import parse, prefix, sample_equivalent

converter, fixture = sys.argv[1:]


def convert(semantics, formula, flags, outputs="x; y; t;", limit_child=None):
    source = (f"INFO {{ SEMANTICS: {semantics} TARGET: Mealy }} "
              f"MAIN {{ OUTPUTS {{ {outputs} }} GUARANTEES {{ {formula}; }} }}")
    try:
        return subprocess.run([converter, "--format", "ltl", "--parenthesize", *flags],
                              input=source.encode(), capture_output=True, timeout=4,
                              preexec_fn=limit_child)
    except subprocess.TimeoutExpired as error:
        raise AssertionError(f"timed out on {semantics} {formula} {flags}") from error


with open(fixture) as rows:
    for row in csv.DictReader(rows, delimiter="\t"):
        formula = row["input"]
        finite = row["semantics"] == "Finite,Mealy"
        flags = row["options"].split()
        result = convert(row["semantics"], formula, flags)
        assert result.returncode == 0 and not result.stderr, (row, result)
        assert result.stdout == (row["stdout"] + "\n").encode(), (row, result.stdout)

        output = result.stdout.decode()
        sample_equivalent(row["identity"] or formula, output, finite=finite)
        tokens = prefix(parse(output)).split()
        if "<->" in formula:
            assert "$y" in tokens, row
        if "--nnf" in flags or "--strong-simplify" in flags:
            assert "e" not in tokens and "i" not in tokens, row
            assert all(tokens[i + 1].startswith("$")
                       for i, op in enumerate(tokens) if op == "!"), row
        if "--strong-simplify" in flags:
            assert "W" not in tokens and "R" not in tokens, row
        if finite:
            # All next operators in these finite inputs are weak, including X false.
            assert "X[!]" not in tokens and "W" not in tokens and "M" not in tokens, row
        for flag, op in [("--no-release", "R"), ("--no-weak-until", "W"),
                         ("--no-globally", "G"), ("--no-finally", "F"),
                         ("--no-strong-release", "M")]:
            assert flag not in flags or op not in tokens, row

# Strong simplification implies NNF and excludes R and W.
restrictions = "--nnf --no-release --no-weak-until --no-globally"
errors = [(formula, op, flags)
          for flags in [restrictions, "--strong-simplify --no-globally"]
          for formula, op in [("G x", "G"), ("!(x U y)", "R"), ("x W y", "W"),
                              ("false R x", "R"), ("x W false", "W"), ("(x W y) R t", "W"),
                              ("x W (y || (x && t))", "W"), ("x R (y && (x || t))", "R")]]
# Conflicting X directions keep the sibling changing until the pass cap.
errors.append(("(G x) && (X (x && y))", "G", restrictions + " --push-next-in --pull-next-out"))
errors.append(("(G x) || true", "G", restrictions))
for formula, op, flags in errors:
    result = convert("Mealy", formula, flags.split())
    diagnostic = f"tlsf2ltl: cannot eliminate {op} on infinite traces with {restrictions}\n"
    assert (result.returncode, result.stdout, result.stderr) == (1, b"", diagnostic.encode()), (
        formula, flags, result)

for flags in [restrictions, "--strong-simplify --no-globally"]:
    for formula, expected in [
        ("x W (y || (x || t))", "(y || (x || t))"),
        ("x R ((t && x) && y)", "((t && x) && y)"),
        ("x W !x", "true"), ("!x W x", "true"),
        ("(X x) W (X !x)", "true"),
        ("false W x", "x"), ("true W x", "true"), ("x W true", "true"),
        ("true R x", "x"), ("x R true", "true"), ("x R false", "false"),
        ("G false", "false"), ("G true", "true"),
    ]:
        result = convert("Mealy", formula, flags.split())
        assert (result.returncode, result.stdout, result.stderr) == (
            0, (expected + "\n").encode(), b""), (formula, flags, result)
        sample_equivalent(formula, result.stdout.decode())

# Bound the regression cases even if a future lowering expands the dead branch.
if sys.platform.startswith("linux"):
    import resource

    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    limit = 512 << 20
    if soft == resource.RLIM_INFINITY or soft > limit:
        resource.setrlimit(resource.RLIMIT_AS, (limit, hard))

finite_global = "(x U ((X false) && x))"
strong = ["--strong-simplify"]
finite_flags = [*strong, "--no-globally"]
delayed = "(!(false W false)) || "
next_guard = "(((X (X x)) && (X (X y))) <-> (X (X (x && y)))) || "
for sem, template, depth, flags, guard, expected in [
    ("Mealy", "({} W y)", 22, strong, "false && ", "false"),
    ("Mealy", "(false R {})", 13, strong, "", "(G x)"),
    ("Finite,Mealy", "(G {})", 22, finite_flags, "false && ", "false"),
    ("Finite,Mealy", "(G {})", 22, finite_flags, "", finite_global),
    ("Mealy", "(y R {})", 14, [*strong, "--no-finally"], "(F false) && ", "false"),
    ("Mealy", "(x R {})", 14, strong, "(false W false) && ", "false"),
    ("Finite,Mealy", "(false R {})", 22, finite_flags, "", finite_global),
    ("Finite,Mealy", "(G (true && {}))", 22, finite_flags, "", finite_global),
    ("Finite,Mealy", "(G (y R {}))", 11, [*finite_flags, "--no-finally"], delayed, "true"),
    ("Finite,Mealy", "(G ({} || y))", 20, [*finite_flags, "--no-finally"], delayed, "true"),
    ("Finite,Mealy", "(y R (G (t || {})))", 11,
     ["--weak-simplify", "--no-release", "--no-globally", "--pull-next-out"], next_guard, "true"),
]:
    formula = "x"
    for _ in range(depth):
        formula = template.format(formula)
    formula = guard + formula
    result = convert(sem, formula, flags)
    assert (result.returncode, result.stdout, result.stderr) == (
        0, (expected + "\n").encode(), b""), (formula, result)

# The final restriction scan crosses the shared U expansion before it reaches G.
shared = "x"
for _ in range(32):
    shared = f"(!((!y) W (!{shared})))"
scan_flags = restrictions + " --no-strong-release"
result = convert("Mealy", f"{shared} && (G x)", scan_flags.split())
diagnostic = f"tlsf2ltl: cannot eliminate G on infinite traces with {scan_flags}\n"
assert (result.returncode, result.stdout, result.stderr) == (1, b"", diagnostic.encode()), result

# Distributing X across the shared NNF of nested equivalences must reach G.
shared = "x"
for _ in range(24):
    shared = f"({shared} <-> y)"
push_flags = restrictions + " --push-next-in"
result = convert("Mealy", f"(X {shared}) && (G x)", push_flags.split())
diagnostic = f"tlsf2ltl: cannot eliminate G on infinite traces with {restrictions}\n"
assert (result.returncode, result.stdout, result.stderr) == (1, b"", diagnostic.encode()), result

# Opposing passes reach the cap. Base prints the same 61,387 bytes on both traces.
for sem in ["Mealy", "Finite,Mealy"]:
    formula = "&&[0 <= i < 4300] (X (x && y))"
    result = convert(sem, formula, ["--push-next-in", "--pull-next-out"])
    assert result.returncode == 0 and not result.stderr, (sem, result.stderr)
    digest = hashlib.sha256(result.stdout).hexdigest()
    assert digest == "506aa8d070f2b16b0a4984416b4210db69c6f9084b00eab4886919540c1a748f", (sem, digest)

# Neither weak simplification nor the NNF classification prepass should exhaust
# the budget on a dead branch with a distinct disjunction for each pair of bits.
for sem in ["Mealy", "Finite,Mealy"]:
    for size, flags in [(550, ["--weak-simplify"]), (500, ["--weak-simplify", "--safety"])]:
        formula = f"false && (&&[0 <= i < {size}] (&&[0 <= j < {size}] (x[i] || y[j])))"
        result = convert(sem, formula, flags, f"x[{size}]; y[{size}];")
        assert (result.returncode, result.stdout, result.stderr) == (0, b"false\n", b""), (sem, flags, result)

# The shared positive and negative polarities contain no liveness modality.
shared = "x"
for _ in range(32):
    shared = f"({shared} <-> y)"
for sem in ["Mealy", "Finite,Mealy"]:
    for formula, flags, expected in [
        (shared, ["--liveness"], b"true\n"),
        (f"false && (X {shared})", ["--nnf", "--weak-simplify", "--push-next-in", "--safety"], b"false\n"),
        (f"false && (X {shared})", ["--nnf", "--weak-simplify", "--push-next-in", "--liveness"], b"true\n"),
    ]:
        result = convert(sem, formula, flags)
        assert (result.returncode, result.stdout, result.stderr) == (0, expected, b""), (sem, flags, result)

# Classification sees every modality, even inside a Boolean branch that a
# later rewrite can discard. NNF folds the absorber under its current polarity.
for sem in ["Mealy", "Finite,Mealy"]:
    for formula, flags, expected in [
        ("false && (F x)", ["--liveness"], "(false && (F x))"),
        ("false && (F x)", ["--liveness", "--weak-simplify"], "false"),
        ("!(x && false)", ["--nnf", "--weak-simplify"], "true"),
        ("!(true || x)", ["--nnf", "--weak-simplify"], "false"),
        ("!(x && (!false -> (G false)))", ["--nnf", "--weak-simplify"], "true"),
        ("x && (X false)", ["--weak-simplify"], "(x && (X false))" if sem == "Finite,Mealy" else "false"),
    ]:
        result = convert(sem, formula, flags)
        assert (result.returncode, result.stdout, result.stderr) == (
            0, (expected + "\n").encode(), b""), (sem, formula, flags, result)

# At 144 MiB base fits each case. The old rewrite or filter exhausted this
# budget before returning its constant (or comparing the two G roots).
def limit_wide_child():
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if soft == resource.RLIM_INFINITY or soft > 144 << 20:
        resource.setrlimit(resource.RLIMIT_AS, (144 << 20, hard))

weak = ["--weak-simplify"]
nnf_weak = ["--nnf", *weak]
for sem in ["Mealy", "Finite,Mealy"]:
    for size, template, flags, expected in [
        (375, "{} && !true", weak, "false"),
        (375, "{} || !(!(!false))", weak, "true"),
        (365, "{} && false", weak, "false"),
        (365, "{} || true", weak, "true"),
        (300, "false && {}", strong, "false"),
        (300, "false && {}", nnf_weak, "false"),
        *((300, "true || {}", [*nnf_weak, flag], "true")
          for flag in ["--push-next-in", "--push-finally-in", "--push-globally-in"]),
        (300, "false && (X {})", [*nnf_weak, "--push-next-in"], "false"),
        *((335, guard, ["--liveness", *simplify], "true")
          for guard in ["false && {}", "true || {}"] for simplify in [[], weak]),
        (380, "G (q || (false && {}))", weak, "(G q)"),
    ]:
        branch = f"(&&[0 <= i < {size}] (&&[0 <= j < {size}] (x[i] || y[j])))"
        outputs = f"x[{size}]; y[{size}];" + (" q;" if "q" in template else "")
        result = convert(sem, template.format(branch), flags, outputs,
                         limit_wide_child if sys.platform.startswith("linux") else None)
        assert (result.returncode, result.stdout, result.stderr) == (
            0, (expected + "\n").encode(), b""), (sem, template, flags, result)


# Both widths fit base at 144 MiB. Finite output also runs the W/M rewrite.
for sem, plain_size, plain_digest in [
    ("Mealy", 438, "f2dec2a107020193844823e98dc727aa4b0690fe53d559e0c36e8aaa800ca648"),
    ("Finite,Mealy", 375, "df5276a92433bc3bc108af34e54af834a56e55af8ff31b6c8e1bf25ed3e718b7"),
]:
    for size, flags, digest in [
        (360, weak, "68ffd562fd3108a07b41aefc95a5bdfe445ae0031a6a01d6e1fe6bd013e2ae35"),
        (plain_size, [], plain_digest),
    ]:
        branch = f"(&&[0 <= i < {size}] (&&[0 <= j < {size}] (x[i] || y[j])))"
        result = convert(sem, branch, flags, f"x[{size}]; y[{size}];",
                         limit_wide_child if sys.platform.startswith("linux") else None)
        assert result.returncode == 0 and not result.stderr, (sem, flags, result.stderr)
        assert hashlib.sha256(result.stdout).hexdigest() == digest, (sem, flags)
