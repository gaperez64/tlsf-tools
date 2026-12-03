"""Check the exact grammar tree, including reparsing both printer modes."""
import subprocess
import sys

convert, reemit = sys.argv[1:]


def spec(formula):
    return ("INFO { SEMANTICS: Finite,Mealy TARGET: Mealy } "
            "MAIN { INPUTS { a; b; } GUARANTEES { " + formula + "; } }")


def run(tool, source, *flags):
    return subprocess.check_output([tool, *flags], input=source, text=True).strip()


for op, count in ((" && ", 100_000), (" -> ", 20_001)):
    minimal = ("a" + op) * (count - 1) + "b"
    if op == " && ":
        full = "(" * (count - 1) + "a" + (op + "a)") * (count - 2) + op + "b)"
    else:
        full = ("(a" + op) * (count - 1) + "b" + ")" * (count - 1)
    source = spec(minimal)
    assert run(convert, source) == minimal
    assert run(convert, source, "--parenthesize") == full
    assert run(convert, spec(full)) == minimal
    assert run(reemit, spec(full)) == run(reemit, source)
    assert run(convert, source, "--nnf") == run(convert, source, "--safety")

# Parameterized bodies also traverse the chain during substitution and type copying.
body = " && ".join(["x"] * 5000)
definition = "GLOBAL { DEFINITIONS { repeated(x) = " + body + "; } } "
source = spec("repeated(a)").replace("MAIN", definition + "MAIN")
assert run(convert, source) == body.replace("x", "a")

numbers = " + ".join(["1"] * 5000)
guard = " && ".join(["true"] * 5000)
domain = " (+) ".join(["{1}"] * 5000)
definition = f"GLOBAL {{ DEFINITIONS {{ choose = {guard} : a otherwise : b; }} }} "
assert run(convert, spec(f"({numbers} == 5000) && (SIZE ({domain}) == 1) && choose")
           .replace("MAIN", definition + "MAIN")) == "true && true && a"

# The token after the second element selects a list or a stepped range.
second = " + ".join(["1"] * 20_000)
assert run(convert, spec(f"SIZE ({{0, {second}}}) == 2")) == "true"
assert run(convert, spec(f"SIZE ({{0, {second} .. 40000}}) == 3")) == "true"

# A short binder can split deep in a deterministic parse. A long deferred
# history must hit the GLR limit even if an earlier chain grew the stack.
assert run(convert, spec("(" * 20_000 + "&&[0 < i < 2] a" + ")" * 20_000)) == "a"
grown = "(" * 20_000 + "a" + ")" * 20_000
rejected = subprocess.run([convert], input=spec(f"{grown} && &&[0 < i < {second}] a"),
                          text=True, capture_output=True)
assert rejected.returncode == 1 and "memory exhausted" in rejected.stderr, rejected.stderr

# Each bounded operator expands its body before applying its own bounds.
assert run(convert, spec("X[0] G[0:0] F[0:0] " * 5000 + "a")) == "a"
