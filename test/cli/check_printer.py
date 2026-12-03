"""Reparse printer output with the TLSF grammar, before expansion or rewrites."""
from collections import Counter
from pathlib import Path
import json
import re
import subprocess
import sys

convert, parser, *args = sys.argv[1:]
fixtures = Path(__file__).resolve().parents[1] / "fixtures"


def run(command, source=None):
    return subprocess.run(command, input=source, text=True, capture_output=True,
                          timeout=120)


def parse(formula):
    source = ("INFO { SEMANTICS: Finite,Mealy TARGET: Mealy } "
              f"MAIN {{ GUARANTEES {{ {formula}; }} }}")
    return run([parser], source)


def pairs(text):
    stack = []
    for i, char in enumerate(text):
        if char == "(":
            stack.append(i)
        elif char == ")":
            yield stack.pop(), i
    assert not stack


def mixed_right_operand(text, start, end):
    # Only an unlike arrow on the right can have redundant parentheses.
    left = re.search(r" (<->|->) $", text[:start])
    if not left:
        return False
    body = text[start + 1:end]
    visible = list(body)
    for i, j in pairs(body):
        visible[i:j + 1] = " " * (j + 1 - i)
    operators = re.findall(r"<->|->|\b[WUR]\b", "".join(visible))
    return (bool(operators) and operators[0] != left[1] and
            all(op in ("->", "<->") for op in operators))


def check(minimal, full, deletions):
    expected = parse(full)
    assert expected.returncode == 0, expected.stderr.strip()
    actual = parse(minimal)
    assert actual.returncode == 0, actual.stderr.strip()
    assert actual.stdout == expected.stdout, "reparsed trees differ"
    if deletions:
        for i, j in pairs(minimal):
            variant = minimal[:i] + minimal[i + 1:j] + minimal[j + 1:]
            removed = parse(variant)
            assert removed.returncode in (0, 1), removed.stderr
            if removed.returncode == 0 and removed.stdout == expected.stdout:
                assert mixed_right_operand(minimal, i, j), (
                    f"redundant parentheses at {i}, {j} in {minimal}")


def ascii_latex(text):
    for spelling, plain in [(r"\lnot ", "!"), (r"\land", "&&"),
                            (r"\lor", "||"), (r"\rightarrow", "->"),
                            (r"\leftrightarrow", "<->"), (r"\top", "true"),
                            (r"\bot", "false"), (r"\mathsf{X}_{!}", "X[!]")]:
        text = text.replace(spelling, plain)
    return re.sub(r"\\mathbin\{\\mathsf\{(.)\}\}|\\mathsf\{(.)\}|\\mathit\{([^}]+)\}",
                  lambda m: next(g for g in m.groups() if g).replace(r"\_", "_"), text)


def operator_pairs(probe):
    assert parse("M").returncode == 0 and parse("a M b").returncode == 1
    lines = subprocess.check_output([probe], text=True).splitlines()
    assert len(lines) == 4 * (5 + 2 * 8) * 13
    for i in range(0, len(lines), 4):
        full, xba, minimal, latex = lines[i:i + 4]
        assert xba == minimal == ascii_latex(latex), (full, xba, minimal, latex)
        # Each probe has precisely two operators. M has no TLSF syntax.
        # Its compound child, or an M child, always keeps the inner pair.
        # The same explicit grouping is required when the two arrows differ.
        if " M " in full or (" -> " in full and " <-> " in full):
            assert minimal == full[1:-1], (minimal, full)
            if " M " in full:
                continue
        check(minimal, full, True)


def files(directory, flags, deletions, expected=None, required=()):
    counts = Counter()
    sources = sorted(directory.rglob("*.tlsf"))
    assert sources, f"no TLSF files in {directory}"
    assert set(required).issubset(sources), f"missing required fixture in {directory}"
    for source in sources:
        try:
            minimal = run([convert, *flags, source])
            full = run([convert, "--parenthesize", *flags, source])
            if minimal.returncode == full.returncode == 1:
                assert source not in required, minimal.stderr
                assert minimal.stderr == full.stderr and not (minimal.stdout or full.stdout)
                if not deletions:
                    print(f"{source.name} {flags}: {minimal.stderr.strip()}")
                counts["input rejected"] += 1
                continue
            assert minimal.returncode == full.returncode == 0, (minimal.stderr, full.stderr)
            check(minimal.stdout.strip(), full.stdout.strip(), deletions)
            counts["round trips"] += 1
        except (AssertionError, subprocess.TimeoutExpired) as exc:
            print(f"{source} {flags}: {exc}", flush=True)
            counts["failures"] += 1
    print(directory.name, flags or ["default"], dict(counts), flush=True)
    accepted = counts["round trips"]
    if expected is not None and accepted != expected:
        print(f"{directory.name} {flags or ['default']}: accepted {accepted} inputs, expected {expected}")
        if accepted > expected:
            print("Coverage increased. Update the accepted-count pin for this selection.")
        return True
    return counts["failures"] or not accepted


def fixture_outputs(build):
    # Use the same dialect, parameter overrides and rewrite flags as each golden.
    tests = json.loads((build / "meson-info/intro-tests.json").read_text())
    checked = 0
    for test in tests:
        cmd = test["cmd"]
        if not (Path(cmd[0]).name == "check.sh" and cmd[1].endswith(".ltl")
                and Path(cmd[2]).name == "tlsf2ltl"):
            continue
        flags = [arg for arg in cmd[3:] if arg != "--parenthesize"]
        minimal = subprocess.check_output([convert, *flags], text=True).strip()
        full = subprocess.check_output([convert, "--parenthesize", *flags], text=True).strip()
        if "latex" in flags:
            minimal, full = ascii_latex(minimal), ascii_latex(full)
        if test["name"] == "ltl_nnf_m_v12":
            assert (minimal, full) == ("(!a) M (!b)", "((!a) M (!b))")
        else:
            check(minimal, full, True)
        checked += 1
    assert checked
    print(f"{checked} printer fixture commands", flush=True)


if args[0] == "--corpus":
    failures = 0
    for name, expected in (("tlsf-selection-2026", 1586), ("tlsf-fin-selection-2026", 748)):
        for flags in ([], ["--weak-simplify"], ["--no-weak-until"],
                      ["--no-finally", "--no-globally"]):
            failures += files(Path(args[1]) / name, flags, False, expected)
    sys.exit(bool(failures))

operator_pairs(args[0])
fixture_outputs(Path(args[1]))
failures = files(fixtures.parent, ["--format", "ltl"], True,
                 required=[fixtures / "printer/nim_pb_01_01_pe_.tlsf"])
failures += files(fixtures.parents[1] / "bench/specs", ["--format", "ltl"], False)
sys.exit(bool(failures))
