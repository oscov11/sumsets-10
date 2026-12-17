"""Reproduce the k=10 column and distinguish exact from threshold counts."""
import argparse
import csv
from collections import Counter
from math import comb
import sys
import tempfile

sys.dont_write_bytecode = True
from verify import ROOT, execute, check, reflect


def read_sets(text):
    rows = {}
    for line in text.splitlines():
        reported, *marks = map(int, line.split())
        x = tuple(marks)
        check(x not in rows and len(x) == 10 and sorted(set(x)) == marks and
              x[0] == 1 and x[-1] <= 56, "Unexpected row", line)
        s = len({a+b for a in x for b in x})
        check(54 <= reported == s <= 55, "Incorrect score", line)
        rows[x] = s
    return rows


def audit(rows):
    by_n = {n:Counter() for n in range(10,56)}
    with (ROOT / 'distribution.csv').open(newline='', encoding='utf-8') as f:
        for record in csv.DictReader(f):
            n, s, count = [int(record[k]) for k in ('n','score','subsets')]
            check(s not in by_n[n] and 19 <= s <= 55 and count > 0,
                  "Distribution cell", record)
            by_n[n][s] = count
    check(all(rows.get(reflect(x)) == s for x,s in rows.items()),
          "Missing reflection")
    grid = [['n','s_10_n','maximizers','exactly_54','exactly_55','at_least_54',
             'classes_exactly_54','classes_exactly_55','classes_at_least_54']]
    for n in range(10,57):
        translated = {tuple(t+v for v in x):s for x,s in rows.items()
                      for t in range(n-x[-1]+1)}
        check(all(len({u+v for u in x for v in x}) == s for x,s in translated.items()),
              "Translation mismatch", n)
        counts = Counter(translated.values())
        classes = Counter(s for x,s in rows.items() if x[-1] <= n and x <= reflect(x))
        check(sum(counts.values()) == sum(max(0,n+1-x[-1]) for x in rows),
              "Duplicate translates", n)
        if n < 56:
            hist = by_n[n]
            check(sum(hist.values()) == comb(n,10), "Wrong histogram total", n)
            check(all(counts[j] == hist[j] for j in (54,55)), "Histograms disagree", n)
        else:
            # There are only 55 unordered pairs. The two score-55 sets
            # certify the maximum without a complete histogram at 56.
            check(counts == Counter({54:322, 55:2}), "Endpoint regression", counts)
            hist = counts
        optimum = max(hist)
        grid.append([n, optimum, hist[optimum], counts[54], counts[55], len(translated),
                     classes[54], classes[55], sum(classes.values())])
    return grid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate column.csv")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        frequency = read_sets(execute("ten54", folder))
        bitmask = read_sets(execute("alt54", folder))
    check(frequency == bitmask, "The two searches disagree")
    table = audit(frequency)
    path = ROOT / "column.csv"
    if args.write:
        with path.open('w', newline='', encoding='utf-8') as stream:
            csv.writer(stream, lineterminator='\n').writerows(table)
    with path.open(newline='', encoding='utf-8') as stream:
        check(list(csv.reader(stream)) == [list(map(str, r)) for r in table], "Column mismatch")
    print("PASS.", len(table)-1, "intervals and", len(frequency), "normalized high-scoring sets.")
    print("All exact 54 and exact 55 counts agree with the histogram through n = 55.")
    print("n = 56. Exactly 54 =", table[-1][3], "Exactly 55 =", table[-1][4],
          "At least 54 =", table[-1][5])
    print("n = 56. Class counts under translations and reflection =", table[-1][6:])


if __name__ == '__main__':
    main()
