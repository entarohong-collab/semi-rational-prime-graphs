import Meta713Reduction
import Meta713Monomial
import Meta713Boundaries

set_option maxHeartbeats 400000

/-!
# Main Theorems: `7` and `13` in Finite Metanilpotent Semi-Rational Groups

This module combines the reduction and the monomial argument and treats the prime graphs and N-prime
graphs `(y*)`, `(z*)`, `[y*]`, `[z*]` of:
- A. Jindal and S. Maheshwary, *Prime and N-Prime graphs of solvable uniformly semi-rational
  groups*, arXiv:2607.18880v1 (2026), Theorem 4.1 `(y*)`, `(z*)`, Remark 4.2, Figure 1,
  Theorem 6.2 `[y*]`, `[z*]`, and Figure 2.

Contents:
1. **Main theorem (`not_dvd_seven_and_thirteen_of_metanilpotent_semiRational`,
   `not_dvd_seven_and_thirteen_of_metanilpotent_usr`)**:
   No finite metanilpotent semi-rational (or USR) group has order divisible by both `7` and `13`.
2. **The graphs `(y*)`, `(z*)`, `[y*]`, and `[z*]` are not realized**:
   - `not_exists_metanilpotent_semiRational_gk_yStar` & `not_exists_metanilpotent_usr_gk_yStar`,
   - `not_exists_metanilpotent_semiRational_gk_zStar` & `not_exists_metanilpotent_usr_gk_zStar`,
   - `not_exists_metanilpotent_semiRational_nprime_yStar_figure` &
     `not_exists_metanilpotent_usr_nprime_yStar_figure`,
   - `not_exists_metanilpotent_semiRational_nprime_yStar_complete` &
     `not_exists_metanilpotent_usr_nprime_yStar_complete`,
   - `not_exists_metanilpotent_semiRational_nprime_zStar` &
     `not_exists_metanilpotent_usr_nprime_zStar`.
3. **Number of prime divisors (`card_filter_usr_primes_le_four`)**:
   For every finite metanilpotent semi-rational group `G`, at most `4` primes from
   `{2, 3, 5, 7, 13}` can divide `|G|`, and the value `4` is attained by the metanilpotent
   `11`-USR group `G5_13` of order `15,600`.
4. **Examples showing that the hypotheses are needed**:
   - `exists_usr_zStar_not_metanilpotent` (dropping `IsMetanilpotent`),
   - `exists_metanilpotent_usr_five_and_thirteen` (replacing prime `7` by `5`),
   - `exists_metanilpotent_yStar_not_semiRational` and
     `exists_metanilpotent_nprime_yStar_figure_not_semiRational` (dropping `IsSemiRational`).
-/

namespace Meta713SR

open scoped Classical

/-! ## Section 1: Main Theorem -/

/-- **Main theorem**:
For every finite group `G`, if `G` is metanilpotent and semi-rational, then `7` and `13` cannot
simultaneously divide `Fintype.card G`. -/
theorem not_dvd_seven_and_thirteen_of_metanilpotent_semiRational.{u}
    {G : Type u} [Group G] [Fintype G]
    (hmeta : IsMetanilpotent G) (hsr : IsSemiRational G) :
    ¬ (7 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G) := by
  rintro ⟨h7, h13⟩
  obtain ⟨H, instGH, instFH, E, instCE, instFE, Φ,
    hH_pg, hH_inv, hE_gt1, hexp13, hpow5⟩ :=
    reduction_to_q2_pow5_action hmeta hsr h7 h13
  obtain ⟨F⟩ := @exists_monomialFrame H E instGH instFH instCE instFE Φ hH_pg hE_gt1 hexp13
  exact @not_forall_exists_pow5_of_monomialFrame H E instGH instCE Φ F hH_inv hpow5

/-- The main theorem for finite metanilpotent uniformly semi-rational
(USR) groups. -/
theorem not_dvd_seven_and_thirteen_of_metanilpotent_usr.{u}
    {G : Type u} [Group G] [Fintype G]
    (hmeta : IsMetanilpotent G) (husr : IsUniformlySemiRational G) :
    ¬ (7 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G) :=
  not_dvd_seven_and_thirteen_of_metanilpotent_semiRational hmeta husr.isSemiRational

/-- Helper extracting `7 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G` from any spectrum containing
both `7` and `13`. -/
lemma dvd_seven_and_thirteen_of_mem_primeSpectrum {G : Type*} [Group G] [Fintype G]
    (h7 : 7 ∈ PrimeSpectrum G) (h13 : 13 ∈ PrimeSpectrum G) :
    7 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G :=
  ⟨h7.2, h13.2⟩

/-! ## Section 2: The Graphs `(y*)`, `(z*)`, `[y*]`, and `[z*]` -/

/-- No finite metanilpotent semi-rational group realizes the Gruenberg-Kegel graph `(y*)`
($K_4$ on `{2, 3, 7, 13}`). -/
theorem not_exists_metanilpotent_semiRational_gk_yStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsSemiRational G ∧ HasGKGraph_yStar G := by
  rintro ⟨G, instG, instF, hmeta, hsr, hy⟩
  have h7 : 7 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  have h13 : 13 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  exact @not_dvd_seven_and_thirteen_of_metanilpotent_semiRational G instG instF hmeta hsr
    (@dvd_seven_and_thirteen_of_mem_primeSpectrum G instG instF h7 h13)

/-- The undecided prime graph `(y*)` (Jindal and Maheshwary, `arXiv:2607.18880v1`, Theorem 4.1, Figure 1):
no finite metanilpotent USR group realizes `(y*)`. -/
theorem not_exists_metanilpotent_usr_gk_yStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsUniformlySemiRational G ∧ HasGKGraph_yStar G := by
  rintro ⟨G, instG, instF, hmeta, husr, hy⟩
  exact not_exists_metanilpotent_semiRational_gk_yStar
    ⟨G, instG, instF, hmeta, @IsUniformlySemiRational.isSemiRational G instG instF husr, hy⟩

/-- No finite metanilpotent semi-rational group realizes the Gruenberg-Kegel graph `(z*)`
($K_5$ on `{2, 3, 5, 7, 13}`). -/
theorem not_exists_metanilpotent_semiRational_gk_zStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsSemiRational G ∧ HasGKGraph_zStar G := by
  rintro ⟨G, instG, instF, hmeta, hsr, hz⟩
  have h7 : 7 ∈ @PrimeSpectrum G instG instF := by rw [hz.1]; simp
  have h13 : 13 ∈ @PrimeSpectrum G instG instF := by rw [hz.1]; simp
  exact @not_dvd_seven_and_thirteen_of_metanilpotent_semiRational G instG instF hmeta hsr
    (@dvd_seven_and_thirteen_of_mem_primeSpectrum G instG instF h7 h13)

/-- The undecided prime graph `(z*)` (Jindal and Maheshwary, `arXiv:2607.18880v1`, Theorem 4.1, Remark 4.2,
Figure 1): no finite metanilpotent USR group realizes `(z*)`. -/
theorem not_exists_metanilpotent_usr_gk_zStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsUniformlySemiRational G ∧ HasGKGraph_zStar G := by
  rintro ⟨G, instG, instF, hmeta, husr, hz⟩
  exact not_exists_metanilpotent_semiRational_gk_zStar
    ⟨G, instG, instF, hmeta, @IsUniformlySemiRational.isSemiRational G instG instF husr, hz⟩

/-- No finite metanilpotent semi-rational group realizes the 11-arc N-prime
graph `[y*]`. -/
theorem not_exists_metanilpotent_semiRational_nprime_yStar_figure.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsSemiRational G ∧ HasNPrimeGraph_yStar_figure G := by
  rintro ⟨G, instG, instF, hmeta, hsr, hy⟩
  have h7 : 7 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  have h13 : 13 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  exact @not_dvd_seven_and_thirteen_of_metanilpotent_semiRational G instG instF hmeta hsr
    (@dvd_seven_and_thirteen_of_mem_primeSpectrum G instG instF h7 h13)

/-- The undecided N-prime graph `[y*]` (Jindal and Maheshwary, `arXiv:2607.18880v1`, Theorem 6.2, Figure 2),
with the 11 arcs of the drawing: no finite metanilpotent USR group realizes it. -/
theorem not_exists_metanilpotent_usr_nprime_yStar_figure.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsUniformlySemiRational G ∧ HasNPrimeGraph_yStar_figure G := by
  rintro ⟨G, instG, instF, hmeta, husr, hy⟩
  exact not_exists_metanilpotent_semiRational_nprime_yStar_figure
    ⟨G, instG, instF, hmeta, @IsUniformlySemiRational.isSemiRational G instG instF husr, hy⟩

/-- No finite metanilpotent semi-rational group realizes the 12-arc complete bidirectional N-prime
graph `[y*]` on `{2, 3, 7, 13}`. -/
theorem not_exists_metanilpotent_semiRational_nprime_yStar_complete.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsSemiRational G ∧ HasNPrimeGraph_yStar_complete G := by
  rintro ⟨G, instG, instF, hmeta, hsr, hy⟩
  have h7 : 7 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  have h13 : 13 ∈ @PrimeSpectrum G instG instF := by rw [hy.1]; simp
  exact @not_dvd_seven_and_thirteen_of_metanilpotent_semiRational G instG instF hmeta hsr
    (@dvd_seven_and_thirteen_of_mem_primeSpectrum G instG instF h7 h13)

/-- The undecided N-prime graph `[y*]` (Jindal and Maheshwary, `arXiv:2607.18880v1`, Theorem 6.2), with all
12 arcs corresponding to `(y*)`: no finite metanilpotent USR group realizes it. -/
theorem not_exists_metanilpotent_usr_nprime_yStar_complete.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsUniformlySemiRational G ∧ HasNPrimeGraph_yStar_complete G := by
  rintro ⟨G, instG, instF, hmeta, husr, hy⟩
  exact not_exists_metanilpotent_semiRational_nprime_yStar_complete
    ⟨G, instG, instF, hmeta, @IsUniformlySemiRational.isSemiRational G instG instF husr, hy⟩

/-- No finite metanilpotent semi-rational group realizes the N-prime graph `[z*]`
($K_5^{\leftrightarrow}$ on `{2, 3, 5, 7, 13}`). -/
theorem not_exists_metanilpotent_semiRational_nprime_zStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsSemiRational G ∧ HasNPrimeGraph_zStar G := by
  rintro ⟨G, instG, instF, hmeta, hsr, hz⟩
  have h7 : 7 ∈ @PrimeSpectrum G instG instF := by rw [hz.1]; simp
  have h13 : 13 ∈ @PrimeSpectrum G instG instF := by rw [hz.1]; simp
  exact @not_dvd_seven_and_thirteen_of_metanilpotent_semiRational G instG instF hmeta hsr
    (@dvd_seven_and_thirteen_of_mem_primeSpectrum G instG instF h7 h13)

/-- The undecided N-prime graph `[z*]` (Jindal and Maheshwary, `arXiv:2607.18880v1`, Theorem 6.2, Figure 2):
no finite metanilpotent USR group realizes `[z*]`. -/
theorem not_exists_metanilpotent_usr_nprime_zStar.{u} :
    ¬ ∃ (G : Type u) (_ : Group G) (_ : Fintype G),
        IsMetanilpotent G ∧ IsUniformlySemiRational G ∧ HasNPrimeGraph_zStar G := by
  rintro ⟨G, instG, instF, hmeta, husr, hz⟩
  exact not_exists_metanilpotent_semiRational_nprime_zStar
    ⟨G, instG, instF, hmeta, @IsUniformlySemiRational.isSemiRational G instG instF husr, hz⟩

/-! ## Section 3: Number of Prime Divisors in `{2, 3, 5, 7, 13}` -/

/-- For every finite metanilpotent semi-rational group `G`, at most `4` primes from
`{2, 3, 5, 7, 13}` can divide `Fintype.card G`. -/
theorem card_filter_usr_primes_le_four {G : Type*} [Group G] [Fintype G]
    (hmeta : IsMetanilpotent G) (hsr : IsSemiRational G) :
    (({2, 3, 5, 7, 13} : Finset ℕ).filter (fun p => p ∣ Fintype.card G)).card ≤ 4 := by
  have hnot := not_dvd_seven_and_thirteen_of_metanilpotent_semiRational hmeta hsr
  by_cases h7 : 7 ∣ Fintype.card G
  · have hn13 : ¬ (13 ∣ Fintype.card G) := fun h13 => hnot ⟨h7, h13⟩
    have hsub : (({2, 3, 5, 7, 13} : Finset ℕ).filter (fun p => p ∣ Fintype.card G)) ⊆
        ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hdvd⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (hn13 hdvd).elim
    exact le_trans (Finset.card_le_card hsub) (by decide)
  · have hsub : (({2, 3, 5, 7, 13} : Finset ℕ).filter (fun p => p ∣ Fintype.card G)) ⊆
        ({2, 3, 5, 13} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hdvd⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (h7 hdvd).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact le_trans (Finset.card_le_card hsub) (by decide)

/-! ## Section 4: Examples -/

/-- **Example 1 (Dropping `IsMetanilpotent`)**:
There exists a finite `11`-uniformly semi-rational group (`GNonMeta = S_7 × H_200 × F_78`) whose
order is divisible by both `7` and `13`, which realizes both `(z*)` and `[z*]`, and which is not
metanilpotent. -/
theorem exists_usr_zStar_not_metanilpotent :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsUniformlySemiRational G ∧
      (7 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G) ∧
      HasGKGraph_zStar G ∧
      HasNPrimeGraph_zStar G ∧
      ¬ IsMetanilpotent G := by
  have hz := hasGKGraph_and_NPrimeGraph_zStar_GNonMeta
  have h7 : 7 ∈ PrimeSpectrum GNonMeta := by rw [primeSpectrum_GNonMeta]; simp
  have h13 : 13 ∈ PrimeSpectrum GNonMeta := by rw [primeSpectrum_GNonMeta]; simp
  have h713 := dvd_seven_and_thirteen_of_mem_primeSpectrum h7 h13
  refine ⟨GNonMeta, inferInstance, inferInstance,
    isUniformlySemiRational_GNonMeta, h713, hz.1, hz.2, ?_⟩
  intro hmeta
  exact not_dvd_seven_and_thirteen_of_metanilpotent_usr hmeta
    isUniformlySemiRational_GNonMeta h713

/-- **Example 2 (Replacing the prime `7` by `5`)**:
There exists a finite metanilpotent `11`-uniformly semi-rational group (`G5_13 = H_200 × F_78`)
whose order is divisible by both `5` and `13` (and attains `4` primes `{2, 3, 5, 13}`). -/
theorem exists_metanilpotent_usr_five_and_thirteen :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsMetanilpotent G ∧
      IsUniformlySemiRational G ∧
      (5 ∣ Fintype.card G ∧ 13 ∣ Fintype.card G) ∧
      (({2, 3, 5, 7, 13} : Finset ℕ).filter (fun p => p ∣ Fintype.card G)).card = 4 := by
  refine ⟨G5_13, inferInstance, inferInstance,
    isMetanilpotent_G5_13, isUniformlySemiRational_G5_13, dvd_five_and_thirteen_G5_13, ?_⟩
  have hfeq : (({2, 3, 5, 7, 13} : Finset ℕ).filter (fun p => p ∣ Fintype.card G5_13)) =
      ({2, 3, 5, 13} : Finset ℕ) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [Fintype.card_prod, card_H200Group, card_F78Group]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hd⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso
        rcases (by decide : Nat.Prime 7).dvd_mul.mp hd with h200 | h78
        · exact absurd h200 (by decide)
        · exact absurd h78 (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, dvd_mul_of_dvd_left ⟨100, rfl⟩ 78⟩
      · exact ⟨Or.inr (Or.inl rfl), dvd_mul_of_dvd_right ⟨26, rfl⟩ 200⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), dvd_mul_of_dvd_left ⟨40, rfl⟩ 78⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), dvd_mul_of_dvd_right ⟨6, rfl⟩ 200⟩
  rw [hfeq]
  decide

/-- **Example 3a (Dropping `IsSemiRational` for `(y*)` and 12-arc `[y*]`)**:
There exists a finite metanilpotent group (`C546Group`) realizing both `(y*)` and the 12-arc
complete bidirectional N-prime graph `[y*]`, which is necessarily not semi-rational. -/
theorem exists_metanilpotent_yStar_not_semiRational :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsMetanilpotent G ∧
      HasGKGraph_yStar G ∧
      HasNPrimeGraph_yStar_complete G ∧
      ¬ IsSemiRational G := by
  refine ⟨C546Group, inferInstance, inferInstance,
    isMetanilpotent_C546Group, hasGKGraph_yStar_C546Group,
    hasNPrimeGraph_yStar_complete_C546Group, ?_⟩
  intro hsr
  exact not_exists_metanilpotent_semiRational_gk_yStar
    ⟨C546Group, inferInstance, inferInstance, isMetanilpotent_C546Group, hsr,
      hasGKGraph_yStar_C546Group⟩

/-- **Example 3b (Dropping `IsSemiRational` for `[y*]` with the 11 arcs of Figure 2)**:
There exists a finite metanilpotent group (`G1092 = C_14 × F_78`) realizing the 11-arc
Figure 2 N-prime graph `[y*]`, which is necessarily not semi-rational. -/
theorem exists_metanilpotent_nprime_yStar_figure_not_semiRational :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      IsMetanilpotent G ∧
      HasNPrimeGraph_yStar_figure G ∧
      ¬ IsSemiRational G := by
  refine ⟨G1092, inferInstance, inferInstance,
    isMetanilpotent_G1092, hasNPrimeGraph_yStar_figure_G1092, ?_⟩
  intro hsr
  exact not_exists_metanilpotent_semiRational_nprime_yStar_figure
    ⟨G1092, inferInstance, inferInstance, isMetanilpotent_G1092, hsr,
      hasNPrimeGraph_yStar_figure_G1092⟩

end Meta713SR
