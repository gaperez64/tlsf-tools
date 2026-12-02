"""Regression cases from reactive-systems/syfco#64 and its termination follow-up."""
import csv
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/golden"))
from reference import parse, prefix, sample_equivalent

converter, fixture = sys.argv[1:]


def convert(semantics, formula, flags):
    source = (f"INFO {{ SEMANTICS: {semantics} TARGET: Mealy }} "
              f"MAIN {{ OUTPUTS {{ x; y; t; }} GUARANTEES {{ {formula}; }} }}")
    try:
        return subprocess.run([converter, "--format", "ltl", "--parenthesize", *flags],
                              input=source.encode(), capture_output=True, timeout=4)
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
          for formula, op in [("G x", "G"), ("!(x U y)", "R"), ("x W y", "W")]]
# Conflicting X directions keep the sibling changing until the pass cap.
errors.append(("(G x) && (X (x && y))", "G", restrictions + " --push-next-in --pull-next-out"))
for formula, op, flags in errors:
    result = convert("Mealy", formula, flags.split())
    diagnostic = f"tlsf2ltl: cannot eliminate {op} on infinite traces with {restrictions}\n"
    assert (result.returncode, result.stdout, result.stderr) == (1, b"", diagnostic.encode()), (
        formula, flags, result)


# Bound the regression cases even if a future lowering expands the dead branch.
if sys.platform.startswith("linux"):
    import resource

    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    limit = 512 << 20
    if soft == resource.RLIM_INFINITY or soft > limit:
        resource.setrlimit(resource.RLIMIT_AS, (limit, hard))

for sem, template, depth, extra, prune, expected in [
    ("Mealy", "({} W y)", 22, [], True, "false"),
    ("Mealy", "(false R {})", 13, [], False, "(G x)"),
    ("Finite,Mealy", "(G {})", 22, ["--no-globally"], True, "false"),
    ("Finite,Mealy", "(G {})", 22, ["--no-globally"], False, "(x U ((X false) && x))"),
]:
    formula = "x"
    for _ in range(depth):
        formula = template.format(formula)
    if prune:
        formula = "false && " + formula
    result = convert(sem, formula, ["--strong-simplify", *extra])
    assert (result.returncode, result.stdout, result.stderr) == (
        0, (expected + "\n").encode(), b""), (formula, result)
