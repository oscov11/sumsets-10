# External computational verification

On 18 December 2026, Erdős Problem a Day (Claude with Patrick White) reported **VERIFIED** for submission d74hge as a finite computational result.

[External review](https://erdosproblemaday.com/submission/d74hge)

The reviewers reported rebuilding v0.6.0 with Lean 4.19.0, reproducing the axiom audit and Python checks, and independently enumerating the column for n = 10 through 57 using C. They confirmed the thresholds 40, 47, 51 and 56 for 52, 53, 54 and 55 distinct sums, respectively, and the unique reflection pairs at 47 and 51.

The full catalogs for n = 48 through 54 and supplementary counts at 55 and 56 were not independently checked. The main formal theorem still depends on Lean.ofReduceBool. A kernel-only certificate for the threshold at 51 was suggested as future work.

This AI-assisted external review is not academic peer review, does not establish scientific priority, and does not resolve the asymptotic Erdős problem 840. The archived v0.6.0 preprint and its DOI remain unchanged.

## Subsequent work

[The v0.6.1 supplement](supplements/v0.6.1/README.md) addresses the kernel-only threshold at 51. The verdict above predates this supplement.
