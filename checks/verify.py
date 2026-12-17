"""Reproduce the two searches and audit OSCOV 0.6. Standard library only."""
import argparse
import ast
import csv
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "lean"


def check(ok, *message):
    if not ok:
        raise ValueError(" ".join(map(str, message)))


def execute(name, folder):
    binary = Path(folder) / name
    command = [os.getenv("CXX", "g++"), "-std=c++17", "-O3", "-march=native",
               str(ROOT / (name + ".cpp")), "-o", str(binary)]
    subprocess.run(command, check=True)
    return subprocess.check_output([str(binary)], text=True)


def decode(text):
    rows = {}
    hist = Counter()
    for line in text.splitlines():
        tag, *nums = line.split()
        if tag == "H":
            d, s, count = map(int, nums)
            check(10 <= d <= 55 and 0 <= s <= 55 and count > 0 and
                  (d, s) not in hist, "Invalid histogram cell", line)
            hist[d, s] = count
        else:
            score, *values = map(int, nums)
            x = tuple(values)
            check(tag == "X" and len(x) == 10 and tuple(sorted(set(x))) == x and
                  x[0] == 1 and x[-1] <= 55 and x not in rows, "Invalid set", line)
            check(len({u + v for u in x for v in x}) == score, "Wrong score", x)
            rows[x] = score
    return rows, hist


def score_sum(n):
    """Sum of scores over all ten-subsets via disjoint pairs, without enumerating."""
    total = 0
    for target in range(2, 2*n + 1):
        p = sum(1 for u in range(1, n+1) if u < target-u <= n)
        free = n - 2*p - int(target % 2 == 0)
        # Omitting target forbids its midpoint. Select at most one element
        # of each complementary pair. Other elements are unrestricted.
        miss = sum(comb(p, k) * 2**k * comb(free, 10-k)
                   for k in range(min(p, 10) + 1))
        total += comb(n, 10) - miss
    return total


def read_lean(score):
    src = (LEAN / f"Search{score}.lean").read_text(encoding="utf-8")
    literal = src.split("def catalog : List (List Nat) :=", 1)[1].split("def check", 1)[0]
    rows = [tuple(x) for x in ast.literal_eval(literal.strip())]
    check(len(set(rows)) == len(rows), "Duplicate Lean row", score)
    return set(rows)


def repetitions(x):
    pairs = list(combinations_with_replacement(x, 2))
    counts = Counter(u + v for u, v in pairs)
    return {s: [(u, v) for u, v in pairs if u + v == s]
            for s in sorted(counts) if counts[s] > 1}


def validate_sources(score, winners):
    known = set()
    with (ROOT / f"OSCOV_{score}.csv").open(encoding="utf-8", newline="") as src:
        for record in list(csv.reader(src, delimiter=";"))[1:]:
            n, raw, repeated, *details = record
            x = tuple(map(int, raw.split()))
            check(x in winners and x not in known and int(n) == max(x), "Unexpected CSV row", x)
            known.add(x)
            pairs = repetitions(x)
            check(list(pairs) == list(map(int, repeated.split())), "Wrong sums", x)
            if score == 53:
                expected = ["triple" if len(pairs) == 1 else "double-double"]
            else:
                s, = pairs
                expected = [f"{u} + {v}" for u, v in pairs[s]]
                expected.append("si" if any(2*y == s for y in x) else "no")
            check(details == expected, "Wrong profile", x)
    check(winners == known, "CSV coverage error", score)


def reflect(x):
    return tuple(x[-1] + 1 - u for u in reversed(x))


def audit(data, second):
    rows, hist = decode(data)
    other, nohist = decode(second)
    check(rows == other and not nohist, "Searches disagree")
    check(sum(hist.values()) == comb(54, 9), "Wrong normalized search total")
    expected = Counter((x[-1], s) for x, s in rows.items())
    summary = [["n", "max_score", "maximizers", "normalized_exact_width",
                "symmetric_exact_width", "classes_exact_width", "classes_cumulative",
                "score_covered_by_lean", "count_covered_by_lean"]]
    cells = [["n", "score", "normalized_exact_width", "subsets"]]
    profiles = [["n", "score", "repeated_multiplicities", "maximizers"]]
    shape_rows = [["width", "score", "representative", "orientations"]]
    maxima = {}
    counts = {}
    for n in range(10, 56):
        check(sum(hist[n, s] for s in range(56)) == comb(n-2, 8), "Wrong endpoint count", n)
        # Each normalized row with maximum d has n-d+1 translates in [1,n].
        distribution = {s: sum((n-d+1)*hist[d, s] for d in range(10, n+1))
                        for s in range(56)}
        check(sum(distribution.values()) == comb(n, 10), "Wrong number of subsets", n)
        check(sum(s*k for s,k in distribution.items()) == score_sum(n), "Wrong first moment", n)
        for s, k in distribution.items():
            if k:
                cells.append([n, s, hist[n, s], k])
        cutoff = 51 + int(n >= 40) + int(n >= 47) + int(n >= 51)
        for s in range(cutoff, 56):
            check(expected[n, s] == hist[n, s], "Incomplete high-score rows", n, s)
        if n < 31:
            check(not any(distribution[s] for s in range(51, 56)), "Earlier threshold", n)
            continue
        best = max(s for s, k in distribution.items() if k)
        check(best == cutoff, "Unexpected optimum", n, best)
        normalized = {x for x,s in rows.items() if s == best and x[-1] <= n}
        full = {x for x in normalized if x[-1] == n}
        fixed = {x for x in full if reflect(x) == x}
        check({reflect(x) for x in full} == full, "Reflection closure", n)
        classes = {min(x, reflect(x)) for x in full}
        check(2*len(classes) == len(full) + len(fixed), "Reflection count", n)
        for x in sorted(classes):
            shape_rows.append([n-1, best, " ".join(map(str, x)), 1 if x in fixed else 2])
        all_classes = {min(x, reflect(x)) for x in normalized}
        winners = {tuple(u+t for u in x) for x in normalized for t in range(n-x[-1]+1)}
        check(len(winners) == distribution[best], "Wrong number of maximizers", n)
        maxima[n] = winners
        counts[n] = len(winners)
        # Second difference at constant score, with zeros before its threshold.
        threshold = {51:31, 52:40, 53:47, 54:51}[best]
        delta2 = counts[n] - (2*counts[n-1] if n>threshold else 0)
        if n >= threshold + 2:
            delta2 += counts[n-2]
        check(delta2 == len(full), "Wrong second difference", n)
        summary.append([n, best, len(winners), len(full), len(fixed), len(classes),
                        len(all_classes), "yes" if n <= 55 else "no",
                        "yes" if 47 <= n <= 54 else "no"])
        patterns = Counter()
        for x in winners:
            p = repetitions(x)
            key = tuple(sorted(map(len, p.values()), reverse=True))
            check(sum(k-1 for k in key) == 55-best, "Multiplicity mismatch", x)
            patterns[key] += 1
        for key in sorted(patterns):
            profiles.append([n, best, " ".join(map(str, key)), patterns[key]])
        if best == 53:
            check((patterns[(3,)], patterns[(2,2)]) ==
                  {47:(2,0), 48:(14,6), 49:(42,30), 50:(134,124)}[n], "Pattern error", n)
        if best == 54:
            progressions = sum(any(2*y in repetitions(x) for y in x) for x in winners)
            check(progressions == (2 if n == 55 else 0), "Diagonal repetition error", n)

    for score, first, last in [(53,47,50), (54,51,54)]:
        lean = read_lean(score)
        for n in range(first, last+1):
            check(maxima[n] == {x for x in lean if x[-1] <= n}, "Lean coverage error", n)
        check(maxima[last] == lean, "Extra Lean rows", score)
    validate_sources(53, maxima[50])
    validate_sources(54, maxima[55])
    return {"summary.csv":summary, "distribution.csv":cells, "profiles.csv":profiles,
            "classes.csv":shape_rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate derived tables")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tables = audit(execute("all", folder), execute("multiplicities", folder))
    for name, grid in tables.items():
        path = ROOT / name
        if args.write:
            with path.open("w", newline="", encoding="utf-8") as f:
                csv.writer(f, lineterminator="\n").writerows(grid)
        with path.open(newline="", encoding="utf-8") as f:
            check(list(csv.reader(f)) == [list(map(str, r)) for r in grid], "Table mismatch", name)
        print(name, len(grid)-1, "rows checked")
    print("PASS. 5,317,936,260 normalized subsets. Two searches agree.")
    print("All histogram totals and first moments agree. Both Lean catalogs and source CSVs match.")


if __name__ == "__main__":
    main()
