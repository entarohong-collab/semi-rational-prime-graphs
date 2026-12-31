# The Gruenberg–Kegel graph `2 - 3 - 13` and the N-prime graph `[x*]` are not realized by finite solvable semi-rational groups

- **Author:** Jae-Hwa Hong (`entarohong@gmail.com`), Independent Researcher, Republic of Korea
- **Preprint:** version 1, 31 December 2026, [doi:10.5281/zenodo.25819814](https://doi.org/10.5281/zenodo.25819814)
- **Repository:** <https://github.com/entarohong-collab/semi-rational-prime-graphs>
- **Toolchain:** Lean 4.35.0 (`leanprover/lean4:v4.35.0`), Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`

This package contains the manuscript, the Lean formalization of its main results, and a script with exact finite computations.

## Results and Lean declarations (namespace `GK2313Solvable`)

1. **Theorem 1.1.** No finite solvable semi-rational group has the Gruenberg–Kegel graph `2 - 3 - 13`. The case was left open by Crispi, Debón, Pacifici, del Río, and Vergani (arXiv:2606.29037v3, Theorem B, graph `(s)` of Table 2) and, for metanilpotent uniformly semi-rational groups, by Jindal and Maheshwary (arXiv:2607.18880v1, Theorem 4.1, graph `(x*)`).
   `not_exists_solvable_semiRational_gk_2_3_13`, `not_exists_solvable_usr_gk_2_3_13`
2. **Corollary 1.2.** The N-prime graph `[x*]` of Jindal and Maheshwary (Theorem 6.2) is not realized by such a group.
   `not_exists_solvable_semiRational_nprime_xStar`, `not_exists_solvable_usr_nprime_xStar`
3. **Theorem 1.3.** Conjugation on semi-rational elements of order 39 in a finite group without elements of order 26.
   `order39_rigidity_of_no_edge_2_13`
4. **Theorem 1.4.** Examples of order 126 (graph `2 - 3 - 7`, uniformly semi-rational) and 234 (graph `2 - 3 - 13`, not semi-rational).
   `exists_solvable_usr_gk_2_3_7`, `exists_solvable_not_semiRational_gk_2_3_13`

**Not covered.** Solvable character-quadratic groups that are not semi-rational. The second sentence of Theorem 1.1(1) uses the classification of Crispi et al., which is not formalized.

The printed proofs are paper proofs. They follow the formal ones in outline and differ in several places; in particular, the last part of the proof of Theorem 5.1 (Lemma 5.5 and the text after it) replaces a longer case distinction in `Elimination.lean`.

## Contents

- `manuscript_gk_2_3_13_solvable.tex`: the manuscript (LaTeX, one file).
- `GK2313Solvable/`: seven Lean modules, without `sorry`, `native_decide`, or additional axioms. The main theorems depend on `propext`, `Classical.choice`, and `Quot.sound` only.
  - `Defs.lean`: definitions, quotients, elements of order 39.
  - `Boundaries.lean`: the groups of order 126 and 234.
  - `ElementaryGroups.lean`: `O_p`, `O_{p'}`, coprime action, fixed-point-free involutions.
  - `PGroupStructure.lean`: 2-groups with a unique involution, 3-groups, the five types of `H/O_3(H)`.
  - `LinearBounds.lean`: 3-subgroups of `GL_d(F_13)`.
  - `Elimination.lean`: the proof of Theorem 5.1.
  - `Main.lean`: the reduction and the main theorems.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: build files with the pinned Mathlib commit.
- `verify_gk_2_3_13_solvable.py`: exact computations for Theorem 1.4 and Remarks 5.4 and 7.1, and the numerical inequalities of Sections 4 and 5 for small values of the parameters (Python standard library).
- `verification_receipt.json`: record of the verification run.
- `LICENSE`, `LICENSE-CC-BY-4.0.txt`, `NOTICE`: licenses.
- `SHA256SUMS.txt`: checksums.

## Reproduction

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -X utf8 verify_gk_2_3_13_solvable.py
pdflatex -interaction=nonstopmode -halt-on-error manuscript_gk_2_3_13_solvable.tex   # three passes
lake exe cache get && lake build
```

`lake build` prints notes that imported Mathlib files are "designed for use with the module system". They come from Lake and concern the import style; the Lean compiler itself reports no warnings.

`Elimination.lean` is large; compiling it needs more than 8 GB of memory. After the build, `lake env leanchecker --tstack=400000 GK2313Solvable` rechecks all seven compiled modules. The receipt also records runs of the external checkers `nanoda_bin`, `con-ron`, and `con-leche` on the output of `lean4export`.

## Author contribution

The author selected the research problem, designed the research methodology, reviewed and revised the proof strategy, and took part in the cross-checking.

## AI assistance

Large language model systems (Anthropic Claude and Google Gemini) were used for literature comparison, proof discovery and simplification, drafting of the manuscript, and writing of the Lean formalization and the Python script. The author takes full responsibility for the content.

## License

The manuscript is licensed under CC BY 4.0. The Lean sources, scripts, and verification records are licensed under Apache 2.0. See `NOTICE`.
