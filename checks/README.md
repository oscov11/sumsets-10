# Computational audit

These supplementary checks use Python and C++ independently of Lean evaluation. They read the two proposed catalogs in the sibling lean directory. They neither invoke Lean nor certify the compiler. To check the formal proofs, also follow the instructions in the lean directory.

## Reproduce

From the repository root, run

    python3 checks/verify.py
    python3 checks/diameters.py
    python3 checks/column.py

Use Python 3.9 or later and a GCC-compatible C++17 compiler with unsigned 128-bit integers, on Linux or WSL. The scripts use the Python standard library. The default compiler is g++. Set CXX to a compiler executable to override it. The programs compile in a temporary directory, target the local CPU and print a PASS line only after all checks succeed. Allow a few minutes on slower machines. The checks do not require a network connection.

The default mode compares recomputed values with all bundled tables. To regenerate the four derived tables from the first script, the diameter table from the second and the full column from the third, pass --write to each in the order shown. Run the default commands afterwards. OSCOV_53.csv and OSCOV_54.csv are original inputs and are never overwritten.

## Ten integers

Normalize each ten-element subset to minimum 1. Its largest element is denoted by j. For every integer n at least j the normalized set has n-j+1 translates inside [1,n]. Translation adds a constant to every sum, so the score and all multiplicities are unchanged. Orientation is retained unless explicitly taking the quotient by reflection.

1. all.cpp exhausts all C(54,9) = 5,317,936,260 normalized subsets in [1,55]. There is no score-based pruning. A 64-bit mask stores marks and a 128-bit mask stores sums. Inserting a mark v shifts the enlarged set mask by v, adding the new pairs including 2v. Every leaf contributes to a histogram. The score filter only limits the individual rows emitted for further checks.
2. multiplicities.cpp uses fixed endpoints and alternates between choosing the smallest and largest remaining member. A frequency table tracks the pair sums. After m choices at most 55-m(m+1)/2 further sums can be gained. With that bound it independently emits all rows scoring at least 51 for j up to 39, 52 for j from 40 to 46, 53 for j from 47 to 50 and 54 for j from 51 to 55.
3. verify.py checks the two lists for equality, scores each selected row from all ordered pairs, recovers unordered pair multiplicities including the diagonal, expands translations and compares the sets with both Lean catalogs and the two source CSVs. It checks reflection closure, exact-width class counts, second differences within each fixed score and the reported collision types.

### Histogram identities

There are C(j-2,8) rows with both endpoints fixed. Translation gives C(n,10) subsets for each n. The script also checks the sum of all scores over the subsets by an independent argument. For a target sum t, let p count the disjoint pairs of distinct integers adding to t in [1,n]. Let e be 1 for an available midpoint, 0 otherwise. A ten-subset missing t cannot use its midpoint and can use at most one element of each pair. The number missing t is

    sum over i = 0,...,min(10,p) of C(p,i) 2^i C(n-2p-e,10-i).

Subtract this quantity from C(n,10) and sum over t from 2 through 2n. This must equal the first moment of the histogram. These identities check the implementation and do not alone prove any extremum.

### Tables

- distribution.csv contains every nonzero score frequency for ten-subsets of [1,n] with 10 ≤ n ≤ 55. The column normalized_exact_width counts sets meeting both endpoints. The column subsets includes all translates.
- summary.csv contains the maxima and counts for 31 ≤ n ≤ 55. Exact width means diameter n-1. Symmetric rows are fixed under reflection x ↦ n+1-x. The number of exact-width classes is half the sum of the normalized and symmetric counts. Cumulative classes include smaller widths at the same score. Counts restart when the optimum increases.
- classes.csv stores one lexicographically minimal representative per class under translation and reflection. The column orientations is 1 for a reflection-fixed row and 2 otherwise. The width is the largest mark minus the smallest. Each row optimizes the score for its own shortest containing interval.
- profiles.csv counts maximizers by the multiplicities greater than one, listed in descending order. For example, “3 2” means one triple and one double.
- OSCOV_53.csv and OSCOV_54.csv are semicolon-separated catalogs from the previous computations. Their first fields give the largest mark, so filter by that field ≤ n to recover the rows for an interval. The latter file preserves the original Spanish headings and the arithmetic progression flag. The other tables use commas.

## Widths for four to ten integers

Here the minimum is 0 and the diameter is the maximum mark. An interval containing both endpoints has diameter plus one integer positions. The loss is k(k+1)/2 minus the score.

- diameters.cpp uses increasing marks, tracks frequencies and discards a branch only when its loss exceeds 3 or the available width cannot improve or tie any relevant record. All searches start with the uniform upper limit 55. The program fails if any target has no witness in that range. Every reported minimum has an explicit witness, so no search at higher widths is needed to prove minimality by enumeration.
- widths.cpp counts all subsets without loss pruning up to diameter 44 for k = 4 through 9. For k = 10 it counts diameter 55, complementing the smaller diameters in distribution.csv. The program includes both endpoints for every reported width. For each k and width w, the sum of the counts must equal C(w-1,k-2).
- diameters.py checks each witness, compares minima and exact counts across both searches, and separately computes the least width for loss at most d from the histogram. In diameters.csv, both diameter columns agree in all 28 cases. Counts can differ if two loss values first occur at the same diameter. All counts retain reflected sets when distinct.

## Full column and the 56-position endpoint

Run `python3 checks/column.py` from the repository root. This command uses distribution.csv and recompiles the two OSCOV 0.5 sources ten54.cpp and alt54.cpp. The frequency and bit-mask searches select every normalized row scoring **at least** 54 in [1,56]. The script compares each of their 220 normalized rows, recomputes scores from all ordered pairs, tests closure under reflection, expands all translates, and requires exact agreement with the histogram for each n through 55. The PASS record is in column.log. The first two commands are recorded in run.log.

The first three columns in column.csv give n, the maximum s(10,n), and the number attaining that maximum. The next three count subsets scoring exactly 54, exactly 55 and at least 54. The last three count the corresponding classes under translation and reflection. A class representative is the smaller of the two reflected normalized tuples in lexicographic order. The table covers n = 10 through 56, including all 47 interval sizes. Only the two highest scores are enumerated by this extra check at n = 56. This suffices for the maximum because 55 is the number of unordered pairs with repetition.

At n = 56, **322** subsets attain exactly 54 and **2** attain 55. Hence **324** attain at least 54, of which only 2 are maximizers. Quotienting by translation and reflection gives 109, 1 and 110 classes respectively. These endpoint counts are supplementary computations. For n ≥ 56 the maximum stays 55 because a witness at 56 stays available.

## Scope of verification

The Lean project proves the maxima for every n ≥ 10. The formal catalogs count all maximizers for 47 through 54. Other counts, the distributions, reflection classes and the full comparison for other values of k are supplementary computations. For n=55 the maximum and the minimum interval condition with a diagonal collision are formal, but the count of 104 is computational. For n=56 the maximum is formal. The split between 322 and 2 sets is computational.

From the lean directory run `lake env lean --run Export.lean > formal.csv` after building the project. From the repository root run `python3 checks/compare.py` to compare the exported values with column.csv. The comparison also checks the eleven k=10 entries explicitly displayed in the [published working report](https://www.erdosproblemaday.com/report/840) from 27 through 37, transcribed in compare.py. Later updates of that page are not automatically retrieved.
