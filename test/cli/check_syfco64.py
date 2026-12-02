"""Regression cases from reactive-systems/syfco#64 and its termination follow-up."""
import csv
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/golden"))
from reference import parse, prefix, sample_equivalent

converter, fixture = sys.argv[1:]
with open(fixture) as rows:
    for row in csv.DictReader(rows, delimiter="\t"):
        formula = row["input"]
        finite = row["semantics"] == "Finite,Mealy"
        flags = row["options"].split()
        source = (f"INFO {{ SEMANTICS: {row['semantics']} TARGET: Mealy }} "
                  f"MAIN {{ OUTPUTS {{ x; y; t; }} GUARANTEES {{ {formula}; }} }}")
        try:
            result = subprocess.run([converter, "--format", "ltl", "--parenthesize", *flags],
                                    input=source.encode(), capture_output=True, timeout=4)
        except subprocess.TimeoutExpired as error:
            raise AssertionError(f"timed out on {row}") from error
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
                         ("--no-globally", "G"), ("--no-strong-release", "M")]:
            assert flag not in flags or op not in tokens, row
