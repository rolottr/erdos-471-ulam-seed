#!/usr/bin/env python3
"""Check definition and statement identity between Challenge.lean, Solution.lean, and Erdos471/*.lean.

Verifies:
  1. `step`, `stage` and `oddPrimeTriples` in Challenge.lean match their project sources verbatim (stripped of docstrings).
  2. All fourteen headline theorems in Challenge.lean, Solution.lean, and their `*_thm` backing
     declarations in Erdos471/*.lean have identical statements and `open`/`omit` prefixes.
  3. Eight negative controls for statements, definitions and interfaces are rejected.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

DEFINITIONS = {
    "oddPrimeTriples": "Erdos471/HelfgottBridge.lean",
    "step": "Erdos471/Defs.lean",
    "stage": "Erdos471/Defs.lean",
}

BACKING = {
    "distinct_outside_2_13_17_of_odd_triple_count": "Erdos471/HelfgottBridge.lean",
    "crt_high_step_mod_221": "Erdos471/HelfgottBridge.lean",
    "erdos_471_ulam_seed_from_published_interfaces": "Erdos471/HelfgottBridge.lean",
    "proth_rung_step_mod_39": "Erdos471/ProthCover.lean",
    "proth_rung_step_mod_51": "Erdos471/ProthCover.lean",
    "erdos_471_ulam_seed_from_proth_ladder_28": "Erdos471/ProthCover.lean",
    "stage_one_exact": "Erdos471/Defs.lean",
    "excluded_primes": "Erdos471/Defs.lean",
    "stage_monotone": "Erdos471/Defs.lean",
    "mem_stage_of_distinct_prime_sum": "Erdos471/Defs.lean",
    "base_40000_complete": "Erdos471/Base40000.lean",
    "unit_classes_663": "Erdos471/UnitClasses663.lean",
    "crt_goldbach_reduction": "Erdos471/CRTReduction.lean",
    "erdos_471_ulam_seed_conditional": "Erdos471/UlamSeed.lean",
}


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text: str) -> str:
    text = re.sub(r"(?m)^--[^\n]*\n", "", text)
    return re.sub(r"/--.*?-/\n", "", text, flags=re.S)


def decl(text: str, name: str) -> str:
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure)\s+" + re.escape(name) + r"(?![\w.])", text)
    if not m:
        raise AssertionError(f"definition {name} not found")
    lines = text[m.start():].split("\n")[1:]
    out = []
    for i, line in enumerate(lines):
        if line.startswith((" ", "\t")):
            out.append(line)
        elif not line.strip() and i + 1 < len(lines) and lines[i + 1].startswith((" ", "\t")):
            out.append(line)
        else:
            break
    return norm("\n".join([text[m.start():].split("\n")[0]] + out))


def prefix_before(text: str, decl_pattern: str):
    m = re.search(r"(?m)" + decl_pattern, text)
    if not m:
        raise AssertionError(f"declaration not found: {decl_pattern}")
    before = text[:m.start()].rstrip("\n").split("\n")
    if before and before[-1].lstrip().startswith("/--"):
        before = before[:-1]
    elif before and before[-1].rstrip().endswith("-/"):
        while before and not before[-1].lstrip().startswith("/--"):
            before = before[:-1]
        if before:
            before = before[:-1]
    out = []
    while before and re.match(r"^(open|omit)\b.*\bin$", before[-1].strip()):
        out.insert(0, before[-1].strip())
        before = before[:-1]
    return out


def check(challenge_text: str, solution_text: str, root: Path = ROOT):
    challenge = strip_docs(challenge_text)

    for name, source in DEFINITIONS.items():
        src = strip_docs((root / source).read_text(encoding="utf-8"))
        if decl(src, name) != decl(challenge, name):
            raise AssertionError(f"Challenge.lean: definition {name} differs from {source}")
    print(f"PASS: the {len(DEFINITIONS)} definitions are identical in Challenge.lean and the project files")

    c = {
        m.group(1): norm(m.group(2))
        for m in re.finditer(r"(?m)^theorem (\w+)\b(.*?):= by\n  sorry$", challenge_text, re.S)
    }
    s = {
        m.group(1): norm(m.group(2))
        for m in re.finditer(r"(?m)^theorem (\w+)\b(.*?):=\n  \w+_thm", solution_text, re.S)
    }
    expected = sorted(BACKING)
    if sorted(c) != expected:
        raise AssertionError(f"Challenge.lean states {sorted(c)}, expected {expected}")
    if sorted(s) != expected:
        raise AssertionError(f"Solution.lean proves {sorted(s)}, expected {expected}")

    for name in expected:
        src = (root / BACKING[name]).read_text(encoding="utf-8")
        m = re.search(r"(?m)^theorem " + name + r"_thm\b(.*?):= by$", src, re.S)
        if not m:
            raise AssertionError(f"{BACKING[name]}: missing {name}_thm")
        if not (c[name] == s[name] == norm(m.group(1))):
            raise AssertionError(f"statement mismatch for {name}:\nC={c[name]}\nS={s[name]}\nB={norm(m.group(1))}")
        pc = prefix_before(challenge_text, r"^theorem " + name + r"\b")
        ps = prefix_before(solution_text, r"^theorem " + name + r"\b")
        pb = prefix_before(src, r"^theorem " + name + r"_thm\b")
        if not (pc == ps == pb):
            raise AssertionError(f"prefix mismatch for {name}: {pc} vs {ps} vs {pb}")
    print(f"PASS: the {len(expected)} statements are identical in Challenge.lean, Solution.lean and the project files")


def main():
    challenge_text = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution_text = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    check(challenge_text, solution_text)
    if "--no-controls" in sys.argv:
        return
    controls = [
        (
            "a changed ladder class (modulo 39)",
            "challenge",
            lambda t: t.replace("a % 3 = 2 ∧ a % 13 = r", "a % 3 = 1 ∧ a % 13 = r", 1),
        ),
        (
            "a relaxed Goldbach bound",
            "solution",
            lambda t: t.replace("r ≤ 9781", "r ≤ 9782", 1),
        ),
        (
            "a changed triple definition (first coordinate may be 2)",
            "challenge",
            lambda t: t.replace("t.1 ≠ 2 ∧", "t.1 ≠ 3 ∧", 1),
        ),
        (
            "a changed middle window (upper endpoint included)",
            "solution",
            lambda t: t.replace("N < 10 ^ 27 →", "N ≤ 10 ^ 27 →", 1),
        ),
        (
            "a changed statement (base_40000_complete cutoff 40000 -> 39999)",
            "challenge",
            lambda t: t.replace("∀ p : ℕ, p ≤ 40000 →", "∀ p : ℕ, p ≤ 39999 →", 1),
        ),
        (
            "a missing statement (stage_one_exact dropped)",
            "challenge",
            lambda t: re.sub(
                r"(?m)^/--[^\n]*`stage_one_exact_thm`[^\n]*\ntheorem stage_one_exact .*?:= by\n  sorry\n\n",
                "",
                t,
                flags=re.S,
            ),
        ),
        (
            "a changed definition (step union -> empty)",
            "challenge",
            lambda t: t.replace("Q ∪ ((((Q.product Q).product Q)", "∅ ∪ ((((Q.product Q).product Q)", 1),
        ),
        (
            "Solution differing from Challenge (excluded_primes 17 -> 19)",
            "solution",
            lambda t: t.replace("17 ∉ stage {3, 5, 7, 11} i", "19 ∉ stage {3, 5, 7, 11} i", 1),
        ),
    ]
    for label, which, mutate in controls:
        c2 = mutate(challenge_text) if which == "challenge" else challenge_text
        s2 = mutate(solution_text) if which == "solution" else solution_text
        if (c2 != challenge_text) != (which == "challenge") or (s2 != solution_text) != (which == "solution"):
            raise AssertionError(f"control did not change anything: {label}")
        try:
            check(c2, s2)
        except AssertionError:
            print(f"PASS: negative control rejected ({label})")
        else:
            raise AssertionError(f"negative control NOT rejected: {label}")


if __name__ == "__main__":
    main()
