# Two papers on prime graphs of semi-rational groups with Lean 4 proofs

**Jae-Hwa Hong** · Independent Researcher, Republic of Korea · [ORCID 0009-0000-2426-2695](https://orcid.org/0009-0000-2426-2695) · Preprints, version 1, 31 December 2026

A finite group is semi-rational if the generators of every cyclic subgroup lie in at most two conjugacy classes. These two preprints treat the prime graphs left open by Crispi, Debón, Pacifici, del Río and Vergani ([arXiv:2606.29037](https://arxiv.org/abs/2606.29037)) and by Jindal and Maheshwary ([arXiv:2607.18880](https://arxiv.org/abs/2607.18880)). The second paper uses the result of the first for the final classification.

## Papers

### [The Gruenberg–Kegel graph 2 − 3 − 13 and the N-prime graph [x*] are not realized by finite solvable semi-rational groups](papers/GK-2-3-13.pdf)

Neither graph occurs for a finite solvable semi-rational group.

[Paper (PDF)](papers/GK-2-3-13.pdf) · [Results, Lean names, and scope](GK-2-3-13/README.md) · Lean: [`not_exists_solvable_semiRational_gk_2_3_13`](GK-2-3-13/GK2313Solvable/Main.lean#L2672) · Zenodo: [10.5281/zenodo.25819814](https://doi.org/10.5281/zenodo.25819814)

### [Non-coexistence of the primes 7 and 13 in finite metanilpotent semi-rational groups, and the prime graphs of metanilpotent USR groups](papers/Metanilpotent-7-13.pdf)

The order of a finite metanilpotent semi-rational group is not divisible by both 7 and 13.

[Paper (PDF)](papers/Metanilpotent-7-13.pdf) · [Results, Lean names, and scope](Metanilpotent-7-13/README.md) · Lean: [`not_dvd_seven_and_thirteen_of_metanilpotent_semiRational`](Metanilpotent-7-13/Meta713Main.lean#L49) · Zenodo: [10.5281/zenodo.25819828](https://doi.org/10.5281/zenodo.25819828)

## Checking the proofs

Each paper folder is a separate package with the LaTeX source, the Lean project, scripts that test finite computations, a verification record, and checksums. It contains the same files as the source archive on Zenodo. The Lean projects use Lean 4.35.0 and a pinned Mathlib commit; the folder’s README gives the commands. Build the packages separately.

```sh
cd GK-2-3-13
sha256sum -c SHA256SUMS.txt
```

All modules were compiled with warnings treated as errors and rechecked with `leanchecker`. After export, they were also checked with `nanoda_bin`, `con-ron`, and `con-leche`. The listed theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. These checks cover the Lean statements and their dependencies. They do not check the English text. Each paper describes the scope of its formalization.

## Author contribution and use of AI tools

The author selected the research problem, designed the research methodology, reviewed and revised the proof strategy, and took part in the cross-checking.

Anthropic Claude and Google Gemini were used for proof exploration, Lean 4 formalization, verification scripts, and manuscript drafting. Each paper contains its own statement. The author takes full responsibility for the content.

## Citation and licenses

Cite the Zenodo DOI of the paper you use. Citation metadata is in [CITATION.cff](CITATION.cff).

The manuscripts are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Lean sources, scripts, and verification records are licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE).
