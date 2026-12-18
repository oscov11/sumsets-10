# v0.6.1 · Kernel-checked threshold for 54 sums

Óscar Carlos de la Cuesta López

This supplement to v0.6.0 proves that 51 is the least n for which ten distinct integers in [1,n] can yield at least 54 distinct pairwise sums, allowing equal summands. The witness has exactly 54 sums. For every n below 51 the upper bound is 53.

The proofs Oscov.Pilot.first54 and Oscov.Pilot.first54AnyOrder use Lean 4.19.0. The exhaustive exclusion at 50 is split into 2,332 kernel-checked subproofs connected by 2,511 joins. Both theorems depend only on propext, Classical.choice and Quot.sound. Neither depends on Lean.ofReduceBool. The original complete_column proof in v0.6.0 still uses native_decide.

The archive is self-contained apart from the toolchain and standard build utilities. Extract the archive and run `JOBS=2 bash reproduce.sh` from its root on Linux or WSL with Lean 4.19.0 and Python 3.10+. See the enclosed README.md for details. The report in the archive records the state at packaging time. A subsequent AI-assisted clean rebuild on another machine was reported to the author. The published v0.6.0 verification does not cover this supplement. No human peer review or priority claim is implied. Development and checking involved AI assistance.

[Download the reproducible archive](OSCOV_Kernel51_v061.zip)  
SHA-256: 0b751e8d69353bc8a7ece32277a506dc3d9f2264e905d9ae7b29e929fad6ce8a

[Preprint v0.6.0](https://doi.org/10.5281/zenodo.25332818) · [Verification of v0.6.0](../../EXTERNAL_REVIEW.md) · [Licenses](../../LICENSES.txt)

Text, documentation and data are licensed under CC BY 4.0. Code and formal proofs are licensed under MIT.
