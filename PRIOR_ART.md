# Context and scope of the search

Review date 17 December 2026. This is a targeted search. Corrections, earlier tables and alternative certificates are welcome.

- Oleg Pikhurko, [Dense edge-magic graphs and thin additive bases](https://doi.org/10.1016/j.disc.2006.05.003), Section 2, supplies the finite extremal function. See also the [preprint](https://arxiv.org/abs/math/0309029).
- The [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/840) describes exact finite computations through n = 37. We compared the eleven explicitly displayed entries for k = 10 from n = 27 through 37. The reported values agree with our computations, including s(10,37) = 51. The comparison in checks/compare.py uses a transcription. This is a reference for overlap, not a claim that every later value is new.
- The [optimal Golomb ruler sequence](https://oeis.org/A003022) already gives diameter 55 for ten marks with all sums distinct. A translated copy of the paper's example H also occurs in the 2025 [golomb2025 output](https://tangled.org/jeamy.tngl.sh/golomb2025/commit/a908ae8e88f1adbdbaf2edc5258b375ce29f549b), file rust/out/GOL_n10_mp.txt. The proof of the additional lower bound is a separate question.
- [Weak Sidon sequences](https://oeis.org/A345731) exclude the diagonal when testing uniqueness. The present score includes it. A bound on the number of representations of each sum, as for [generalized Sidon sets](https://arxiv.org/abs/1609.02771), also differs from bounding the total number of excess pairs.
- [Erdős problem 840](https://www.erdosproblems.com/840) motivates the question. A finite column for one fixed cardinality supplies no new asymptotic constant.

## Search keys

Terms included near-Sidon sets, near-Golomb rulers, few repeated sums, quasi-Sidon sets and the name of the sumset function. The following k = 4,…,10 strings and the corresponding interval sizes were checked against OEIS. No matching identification for losses 1 through 3 was established in this search. Seven terms do not establish priority. A shifted or differently indexed sequence may escape a search.

| Maximum loss | Minimum diameters |
|---|---|
| 1 | 4, 8, 13, 21, 28, 40, 50 |
| 2 | 4, 6, 10, 16, 25, 35, 46 |
| 3 | 3, 6, 10, 14, 19, 29, 39 |

The most useful comparisons would be a prior table through saturation, a classification of extremizers at 47 and 51, or the two constrained minima at 48 and 55. The manuscript makes no priority claim.
