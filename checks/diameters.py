"""Cross-check exact and admissible loss thresholds. Standard library only."""
import argparse
import csv
import sys
import tempfile
from collections import Counter
from math import comb

sys.dont_write_bytecode = True
from verify import ROOT, execute, check


def audit(primary, secondary):
    hist = Counter()
    for line in secondary.splitlines():
        k, width, d, count = map(int, line.split())
        check((k, width, d) not in hist and count > 0, "Invalid cell", line)
        hist[k, width, d] = count
    with (ROOT / "distribution.csv").open(newline="", encoding="utf-8") as f:
        for record in csv.DictReader(f):
            width = int(record["n"]) - 1
            d = 55 - int(record["score"])
            check((10, width, d) not in hist, "Duplicate width", width, d)
            hist[10, width, d] = int(record["normalized_exact_width"])

    for k in range(4, 11):
        for width in range(k-1, 56 if k == 10 else 45):
            total = sum(hist[k, width, j] for j in range(56))
            check(total == comb(width-1, k-2), "Wrong endpoint count", k, width)

    grid = [["k", "loss_d", "target_score", "diameter_exact_d", "diameter_at_most_d",
             "minimizers_exact_d", "minimizers_at_most_d", "witness_exact_d"]]
    records = set()
    for line in primary.splitlines():
        k, d, width, count, *x = map(int, line.split())
        check((k,d) not in records, "Repeated search result", k, d)
        records.add((k,d))
        target = k*(k+1)//2 - d
        check(len(x) == k and sorted(set(x)) == x and x[0] == 0 and x[-1] == width and
              len({u+v for u in x for v in x}) == target, "Invalid witness", x)
        exact = min(w for (m,w,j),c in hist.items() if m == k and j == d and c)
        admissible = min(w for (m,w,j),c in hist.items() if m == k and j <= d and c)
        check((width, count) == (exact, hist[k,exact,d]), "Searches disagree", k, d)
        all_count = sum(hist[k,admissible,j] for j in range(d+1))
        grid.append([k, d, target, exact, admissible, count, all_count, " ".join(map(str,x))])
    check(records == {(k,d) for k in range(4,11) for d in range(4)}, "Missing case")
    return grid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate diameters.csv")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        grid = audit(execute("diameters", folder), execute("widths", folder))
    path = ROOT / "diameters.csv"
    if args.write:
        with path.open("w", newline="", encoding="utf-8") as f:
            csv.writer(f, lineterminator="\n").writerows(grid)
    with path.open(newline="", encoding="utf-8") as f:
        check(list(csv.reader(f)) == [list(map(str, r)) for r in grid], "Table mismatch")
    print("PASS. 28 diameter minima, minimizer counts and witnesses checked.")
    for d in range(4):
        print("d =", d, "exact", [r[3] for r in grid[1:] if r[1] == d],
              "at most", [r[4] for r in grid[1:] if r[1] == d])


if __name__ == "__main__":
    main()
