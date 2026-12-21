# The complete column s(10,n) of Pikhurko’s sumset function

**Óscar Carlos de la Cuesta López** · OSCOV

## v0.7.0 · Kernel-checked proof of the full column

[PDF](https://github.com/oscov11/sumsets-10/releases/download/v0.7.0/OSCOV_sumsets_v070.pdf) · [Proof package and LaTeX source](https://github.com/oscov11/sumsets-10/releases/download/v0.7.0/OSCOV_sumsets_v070.zip) · [Zenodo · DOI 10.5281/zenodo.25504718](https://doi.org/10.5281/zenodo.25504718)

Version 0.6.0 established s(10,n) for every n ≥ 10 using native evaluation. This version proves the same column with the Lean 4.19.0 kernel alone. The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The numerical values are unchanged.

The proofs and manuscript were developed with OpenAI Codex and reviewed with Claude. Independent human review is pending. No claim of priority is made, and the asymptotic Erdős problem 840 remains open.

The main theorem is `Oscov.Verified.sumset_all` in `controls/VerifiedTen.lean` inside the ZIP. The proof uses nine-mark Sidon certificates for 47–50 and a reflection argument in the final search. The package includes logs of a clean build and a separate restatement.

### Reproduce v0.7.0

Extract the ZIP on Linux. Use Lean 4.19.0 and the dependencies listed in the enclosed README. Choose a new build path outside the extracted tree.

```bash
cd OSCOV_sumsets_v070
sha256sum --quiet -c SHA256SUMS
unset CACHE50
FROM_ZERO=1 bash reproduce.sh /path/to/new-build
```

For the data checks without rebuilding Lean, run `REGENERATE=1 bash check-data.sh` from the extracted directory. The earlier Lean sources at the repository root document the original evaluation method.

## v0.6.1 · Kernel-checked threshold at 51

[Download the Lean supplement](supplements/v0.6.1/OSCOV_Kernel51_v061.zip) · [Scope and reproduction](supplements/v0.6.1/README.md) · 18 December 2026

The supplementary proof establishes the first interval with at least 54 distinct sums without `native_decide`. On 19 December 2026, Erdős Problem a Day reported reproducing this [supplement on Zenodo](https://doi.org/10.5281/zenodo.25385029) and retained its **VERIFIED** verdict for the finite computation. [Scope of the AI-assisted review](EXTERNAL_REVIEW.md).

## v0.6.0 · Original preprint and classifications

[Zenodo · DOI 10.5281/zenodo.25332818](https://doi.org/10.5281/zenodo.25332818) · [PDF](paper/Sumsets_10_v06.pdf) · [Lean statement](lean/Main.lean) · [Values and counts](checks/column.csv) · [Prior work](PRIOR_ART.md) · [Study overview in Spanish · OSCOV](https://oscardelacuesta.es/investigaciones/erdos-840/)

## Finite column

For a set of ten distinct integers in {1,…,n}, count all distinct sums x+y, allowing x=y. Write s(10,n) for the largest possible count. There are 55 unordered pairs with repetition.

| n | s(10,n) |
|---|---:|
| 10–21 | 2n−1 |
| 22 | 41 |
| 23–24 | 43 |
| 25–26 | 45 |
| 27–29 | 47 |
| 30 | 49 |
| 31–39 | 51 |
| 40–46 | 52 |
| 47–50 | 53 |
| 51–55 | 54 |
| ≥56 | 55 |

At n = 47 and n = 51 each optimum is unique up to reflection. The first ten-element set with 53 sums including two doubly represented sums requires 48 positions. The first with 54 sums and a three-term arithmetic progression requires 55 positions. Subtract one from the interval size to obtain the minimum diameter.

This is a finite result. The asymptotic question in [Erdős problem 840](https://www.erdosproblems.com/840) remains separate. Scientific priority has not been established. The preprint awaits independent human review.

## Reproduce v0.6.0 from the repository

Run the following from the directory containing this file, in Linux or WSL with Lean 4.19.0, Python 3.9+ and g++ supporting C++17 and unsigned 128-bit integers.

```sh
set -e
sha256sum -c SHA256SUMS
cd lean
lake build
lake env lean Audit.lean > audit.log
python3 verify_audit.py
lake env lean Statements.lean > statements.txt
lake env lean --run Export.lean > formal.csv
cd ..
python3 checks/verify.py
python3 checks/diameters.py
python3 checks/column.py
python3 checks/compare.py
```

[Lean verification](lean/README.md) covers the maximum for every n ≥ 10 and the catalogs at n = 47 through 54. The v0.6.0 proof used native evaluation and depended on `Lean.ofReduceBool`. See [the axiom report](lean/audit.log). [Computational checks](checks/README.md) also give full histograms through n = 55, additional counts and data for k = 4 through 10. At n = 56, 322 sets have exactly 54 sums and two have 55. The total of 324 counts sets with **at least** 54 sums.

## Original paper and attribution

The PDF and editable LaTeX source are in paper/. Run `pdflatex Sumsets_10_v06.tex` there with standard LaTeX packages and the included figure. To regenerate the figure, use Python with ReportLab 4 and run `python3 diagram.py`.

Óscar Carlos de la Cuesta López initiated the project and selected the research direction. OpenAI Codex (GPT-6) developed the implementations and Lean proofs, executed the checks, searched for references and drafted the manuscript.

## Citation

de la Cuesta López, Ó. C. (2026). *A kernel-checked proof of the ten-element sumset column* (Version 0.7.0). Zenodo. [https://doi.org/10.5281/zenodo.25504718](https://doi.org/10.5281/zenodo.25504718)

For the original table and classifications cite the earlier preprint.

de la Cuesta López, Ó. C. (2026). *The complete column s(10,n) of Pikhurko’s sumset function* (Version 0.6.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25332818](https://doi.org/10.5281/zenodo.25332818)

The [GitHub release](https://github.com/oscov11/sumsets-10/releases/tag/v0.6.0) and [Zenodo deposit](https://zenodo.org/records/25332818) contain the same preprint, verification archive and CSV. The archived release predates DOI registration. This branch adds citation and licensing information and refreshes the checksums accordingly.

## Licenses

The article, figures, documentation and data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code and formal proofs use the MIT License. See `LICENSES.txt` inside the v0.7.0 archive for this version and [LICENSES.txt](LICENSES.txt) for the original material.

## Questions and corrections

Please open a GitHub issue in this repository for references to earlier work, mathematical corrections or reproducibility questions. For a numerical discrepancy, include the interval size, the claimed score and a witness or a short command that reproduces the issue.
