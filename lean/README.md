# Lean proofs for the complete column

Use Lean 4.19.0 with Lake. There are no Mathlib or other package dependencies. In this directory, in a fresh copy of the archive, run

```sh
lean --version
lake build
lake env lean Audit.lean > audit.log
python3 verify_audit.py
lake env lean Statements.lean > statements.txt
lake env lean --run Export.lean > formal.csv
python3 ../checks/compare.py
```

Use a UTF-8 shell such as Bash in WSL. Only the audit and comparison scripts need Python. The checked-in files record a clean Linux build, the audit and the export used for comparison. Regenerating logs can change the order of parallel build messages. Verify the archive checksums before rebuilding.

## How to read the main result

Read `Main.lean`, in namespace `Oscov`. For every natural n ≥ 10, `complete_column` provides a list of ten distinct integers in [1,n] whose score equals `s10 n`. It also bounds the score of every such list, in arbitrary order, by that same value. The column is specified by `smallBound` in Search30.lean up to n = 30 and by `bound` for n = 31 through 54. At 55 the maximum is 54, and it is 55 for all n ≥ 56. Values of the function outside the theorem's domain have no meaning here.

- `Proof.lean` and `AnyOrder.lean` handle legal increasing lists and permutations. `Meaning.lean` proves that the duplicate-free list of sums captures exactly x+y, including x=y. Its theorem `sync` relates the natural-number masks in `Search.lean` to this score.
- `Common.lean` provides the translation argument and the predicate `Exact`. `Sound.lean` shows why a prefix with too many repeated sums can be discarded. The bound counts excess pairs, so a triple costs two.
- `Search30`, `Exhaust30` and `Lower` check all small maxima and witnesses. `Small` and `Low` check the cutoff at 39. The 53 and 54 families of modules handle both branches of enumeration, the proposed catalogs, their completeness and the allowed translations. `Search55`, `Exhaust55` and `Upper` exclude score 55 at n = 55 and prove saturation thereafter.
- `thresholds` gives the first intervals for scores 52, 53 and 54. `two_threshold_pairs` gives both reflected pairs at n = 47 and 51. `S53.firstDoubleDouble` and `S54.firstAP` give two additional thresholds for specified repetitions. The interval length n counts positions. The diameter of the full interval is n−1.
- `S53.complete`, `S54.complete` and the corresponding `sizes` results cover the maximizing lists from 47 through 54. See also `Patterns.lean`. The supplementary counts at 55 and 56 and the smaller-k data are external computations.

## Verification boundary

The Lean sources contain 92 explicit theorems. `Audit.lean` asks for the axioms of each one. The Python script checks coverage, proof placeholders and unexpected declarations for the conventions of this project. The statements are collected in `statements.txt`.

Four theorems depend on no axioms. In all, 50 avoid `Lean.ofReduceBool`. The other 42, including `complete_column`, depend directly or transitively on native evaluation through `native_decide`. This trusts the Lean compiler and runtime in addition to the kernel. Other dependencies are `propext`, `Classical.choice` and `Quot.sound`. No external enumerator or CSV is assumed in the formal proofs. The independent algorithms in checks/ test the computation but do not validate the compiler.
