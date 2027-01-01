#!/usr/bin/env python3
"""Check the Lean sources and their import closure before invoking Lake."""
from pathlib import Path
import re
import sys
import time

START = time.monotonic()
ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("NearTransversals", "PerfectCovers", "SteinerMatchings", "ArrayPermanents", "LatinPlexes", "PlexMaximum",)
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|skipKernelTC|implemented_by|extern)\b"
)
IMPORTS = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)\s*$", re.M)


def code(text):
    """Discard strings, line comments and nested block comments, keeping line numbers."""
    result = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            result.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                result.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                if text[i] == "\n":
                    result.append("\n")
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                sys.exit("Unclosed string literal")
            result.append('""')
            i += 1
        else:
            result.append(text[i])
            i += 1
    if depth:
        sys.exit("Unclosed block comment")
    return "".join(result)


def read(path):
    if time.monotonic() - START > 50:
        sys.exit("Source scan timed out")
    text = path.read_text(encoding="utf-8-sig")
    s = code(text)
    if not re.match(r"\s*module\b", s) or len(text.splitlines()) > 10000:
        sys.exit(f"Module format or length error: {path.name}")
    return s


def inspect(s, name):
    bad = FORBIDDEN.search(s)
    if bad:
        line = 1 + s.count("\n", 0, bad.start())
        sys.exit(f"{name}, line {line}: forbidden token {bad.group()}")


def main():
    source = {
        ".".join(p.relative_to(ROOT).with_suffix("").parts): p
        for lib in LIBRARIES
        for p in (ROOT / lib).rglob("*.lean")
    }
    source["Solution"] = ROOT / "Solution.lean"
    seen = set()
    pending = ["Solution"]
    while pending:
        m = pending.pop()
        if m in seen or m.split(".")[0] == "Mathlib":
            continue
        if m not in source:
            sys.exit(f"Unknown proof import: {m}")
        s = read(source[m])
        inspect(s, m)
        pending.extend(IMPORTS.findall(s))
        seen.add(m)
    if seen != set(source) or len(seen) != 723:
        sys.exit(f"Expected Solution and 722 modules, reached {len(seen)}")
    s = read(ROOT / "Challenge.lean")
    if IMPORTS.findall(s) != ["Mathlib"]:
        sys.exit("Challenge must import Mathlib alone")
    statements = re.findall(r"^theorem (\w+)\b", s, re.M)
    expected = [
        "group_estimate",
        "group_obstruction",
        "sharp",
        "edit_bound",
        "edit_cost",
        "strict_loss",
        "half_stability",
        "forward_stability",
        "reverse_stability",
        "stability_iff",
        "binary_approximation",
        "admissible_maximizers",
        "maximum_all_orders",
        "maximum_limit",
        "rare_duplexes",
        "group_existence",
        "even_admissible",
        "odd_admissible",
        "available",
        "unavailable",
        "weighted_bound",
        "power_formula",
    ]
    if statements != expected:
        sys.exit(f"Unexpected theorem list in Challenge: {statements}")
    s, count = re.subn(r"(?m) :=[ \t\n]+by sorry[ \t]*$", " := by", s)
    if count != len(statements):
        sys.exit(f"Expected {len(statements)} theorem statements, found {count} placeholders")
    inspect(s, "Challenge")
    print("Source scan passed: 722 modules, Solution and 22 independent statements.")


if __name__ == "__main__":
    main()
