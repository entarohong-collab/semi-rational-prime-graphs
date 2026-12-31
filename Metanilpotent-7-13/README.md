# Non-coexistence of the primes 7 and 13 in finite metanilpotent semi-rational groups, and the prime graphs of metanilpotent USR groups

- **Author:** Jae-Hwa Hong (`entarohong@gmail.com`), Independent Researcher, Republic of Korea
- **Preprint:** version 1, 31 December 2026, [doi:10.5281/zenodo.25819828](https://doi.org/10.5281/zenodo.25819828)
- **Repository:** <https://github.com/entarohong-collab/semi-rational-prime-graphs>
- **Toolchain:** Lean 4.35.0 (`leanprover/lean4:v4.35.0`), Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`

This package contains the manuscript, the Lean formalization of its main results, and a script with exact finite computations.

## Results and Lean declarations (namespace `Meta713SR`)

1. **Theorem 1.1.** The order of a finite metanilpotent semi-rational group is not divisible by both 7 and 13.
   `not_dvd_seven_and_thirteen_of_metanilpotent_semiRational`, `not_dvd_seven_and_thirteen_of_metanilpotent_usr`
2. **Corollary 1.2(1).** No such group has one of the prime graphs `(y*)`, `(z*)` or N-prime graphs `[y*]`, `[z*]` that were left undecided by Jindal and Maheshwary (arXiv:2607.18880v1, Theorems 4.1 and 6.2).
   `not_exists_metanilpotent_semiRational_gk_yStar`, `..._gk_zStar`, `..._nprime_yStar_figure`, `..._nprime_yStar_complete`, `..._nprime_zStar`, and the same names with `usr`
3. **Corollary 1.2(3).** At most four of the primes 2, 3, 5, 7, 13 divide the order of a finite metanilpotent semi-rational group.
   `card_filter_usr_primes_le_four`
4. **Theorem 1.4.** Finite 2-groups in which every element is conjugate to its inverse, acting on elementary abelian 13-groups.
   `exists_monomialFrame`, `not_forall_exists_pow5_of_monomialFrame`
5. **Theorem 1.5.** Examples showing that the hypotheses of Theorem 1.1 are needed.
   `exists_usr_zStar_not_metanilpotent`, `exists_metanilpotent_usr_five_and_thirteen`, `exists_metanilpotent_yStar_not_semiRational`, `exists_metanilpotent_nprime_yStar_figure_not_semiRational`

**Not formalized.** Corollary 1.2(2), the complete lists of prime graphs and N-prime graphs of metanilpotent USR groups. It combines Corollary 1.2(1) with the classification of Jindal and Maheshwary and with the companion paper on the graph `2 - 3 - 13` (doi:10.5281/zenodo.25819814). That the prime divisors of the order of a solvable USR group lie in {2, 3, 5, 7, 13} is quoted from the literature.

## Contents

- `Paper_Noncoexistence_7_13_Metanilpotent_SemiRational.tex`: the manuscript (LaTeX, one file).
- Five Lean modules, without `sorry`, `native_decide`, or additional axioms. The main theorems depend on `propext`, `Classical.choice`, and `Quot.sound` only.
  - `Meta713Defs.lean`: definitions, quotients, direct products, graphs.
  - `Meta713Boundaries.lean`: rationality of symmetric groups and the examples.
  - `Meta713Reduction.lean`: the reduction to an action of a 2-group (Proposition 2.5 and the lemmas before it).
  - `Meta713Monomial.lean`: monomial actions of 2-groups over `ZMod 13`.
  - `Meta713Main.lean`: the main theorems.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: build files with the pinned Mathlib commit.
- `verify_metanilpotent_7_13_sr.py`: exact computations for the examples (Python standard library).
- `verification_receipt.json`: record of the verification run.
- `LICENSE`, `LICENSE-CC-BY-4.0.txt`, `NOTICE`: licenses.
- `SHA256SUMS.txt`: checksums.

## Reproduction

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -X utf8 verify_metanilpotent_7_13_sr.py --json
pdflatex -interaction=nonstopmode -halt-on-error Paper_Noncoexistence_7_13_Metanilpotent_SemiRational.tex   # three passes
lake exe cache get && lake build
```

`lake build` prints notes that imported Mathlib files are "designed for use with the module system". They come from Lake and concern the import style; the Lean compiler itself reports no warnings.

After the build, `lake env leanchecker --tstack=400000 Meta713Defs Meta713Boundaries Meta713Reduction Meta713Monomial Meta713Main` rechecks the compiled modules. The receipt also records runs of the external checkers `nanoda_bin`, `con-ron`, and `con-leche` on the output of `lean4export`.

## Author contribution

The author selected the research problem, designed the research methodology, reviewed and revised the proof strategy, and took part in the cross-checking.

## AI assistance

Large language model systems (Anthropic Claude and Google Gemini) were used for literature comparison, testing of examples, drafting of the manuscript, and writing of the Lean formalization and the Python script. The author takes full responsibility for the content.

## License

The manuscript is licensed under CC BY 4.0. The Lean sources, scripts, and verification records are licensed under Apache 2.0. See `NOTICE`.
