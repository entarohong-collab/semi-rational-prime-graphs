import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ZMod.Basic
import GK2313Solvable.Defs
import GK2313Solvable.ElementaryGroups
import GK2313Solvable.PGroupStructure
import GK2313Solvable.LinearBounds

/-!
# Elimination of the five quotient types `H ⧸ O_3(H) ∈ {C_4, Q_8, Q_16, SL_2(3), 2.S_4}`

Let `H` be a finite solvable semi-rational `{2, 3}`-group with a unique involution `z`. This module proves
that there is no faithful action of `H` on a finite `𝔽_13`-vector space `V` with `z = -I_V` and the
properties `(R1), (R2), (R3)` of elements of order 39.

Sections:
- Section 1: Auxiliary results on groups and linear maps (`odd_order_not_conj_pow_mod3`,
  `lift_two_element_exact`, `exists_conj_mod12_of_SR`, `subspace_union_contradiction_of_lt`,
  `even_finrank_of_sq_eq_5_ZMod13`, `card_abelian_p3_le_3pow_finrank`, `no_order24_of_conj_pm1`).
- Section 2: Case 1 (`H ⧸ O_3(H) ≅ C_4`).
- Section 3: Case 5 (`H ⧸ O_3(H) ≅ 2.S_4`): the action of a `V_4` on `K ⧸ Φ(K)`, `no_order24_of_conj_pm1`,
  `scalar3_in_P_of_3eig_cover` (for `y ∉ K`), and `even_finrank_of_sq_eq_5_ZMod13` with the bound for abelian
  `3`-groups (for `y ∈ K`).
- Section 4: The groups `M_y` for `H ⧸ O_3(H) ∈ {Q_8, Q_16, SL_2(3)}`. By
  `universal_involution_index_le_3pow_sub1` and `scalar3_in_P_of_3eig_cover`, `dim C_V(y) = 2` and
  `M_y ⧸ ker_y ≅ M_72`.
- Section 5: Elimination of `Q_8`, `Q_16`, `SL_2(3)`, with a case distinction on `Ω_1(Z(K))`
  (Case I: `∃ y ∈ Ω_1(Z(K)) \ {1}` with `C_V(y) ≠ ⊥`; Case II: `|Ω_1(Z(K))| = 3` and
  `C_V(z_3) = ⊥`, using `noncyclic_abelian_normal_of_odd_pgroup`, `dim V = 6`, and `w = u * y_0^s`).
- Section 6: Combination of the cases, `no_faithful_solvable_23_action_with_order39_rigidity`.
-/

namespace GK2313Solvable

open scoped BigOperators
open Classical

set_option maxHeartbeats 6000000

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ## Section 1: Shared Group-Theoretic and Linear Helpers -/

private lemma conj_inv {G : Type*} [Group G] (g x : G) :
    g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := map_inv (MulAut.conj g) x

private lemma conj_mul {G : Type*} [Group G] (g x y : G) :
    g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := map_mul (MulAut.conj g) x y

private lemma conj_pow {G : Type*} [Group G] (g x : G) (n : ℕ) :
    g * x ^ n * g⁻¹ = (g * x * g⁻¹) ^ n := map_pow (MulAut.conj g) x n

private lemma conj_zpow {G : Type*} [Group G] (g x : G) (n : ℤ) :
    g * x ^ n * g⁻¹ = (g * x * g⁻¹) ^ n := map_zpow (MulAut.conj g) x n

private lemma linearEquiv_one_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (v : V) : (1 : V ≃ₗ[R] V) v = v := rfl

private lemma exists_ne_one_of_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 1 := by
  by_contra hall; push Not at hall; exact h ((Subgroup.eq_bot_iff_forall H).mpr hall)

private lemma orderOf_zpow_eq_of_coprime {G : Type*} [Group G] (g : G) (k : ℤ)
    (h : Nat.Coprime k.natAbs (orderOf g)) : orderOf (g ^ k) = orderOf g := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, zpow_natCast]; exact orderOf_pow_eq_of_coprime g h
  · rw [hk, zpow_neg, zpow_natCast, orderOf_inv]; exact orderOf_pow_eq_of_coprime g h

private lemma mem_invSet_iff {K : Type*} [Group K] [Fintype K] (σ : MulAut K) (k : K) :
    k ∈ invSet σ ↔ σ k = k⁻¹ := by
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The Order-39 Rigidity hypothesis on a representation `ρ : H →* GL(V)` over `𝔽_13`:
for every order-`3` element `y ∈ H` and every nonzero fixed vector `v ∈ C_V(y)`,
there exist `(R1)` an order-`4` element `t ∈ N_H(⟨y⟩)` scaling `v` by `5`,
`(R2)` a `3`-element `u ∈ C_H(y)` scaling `v` by `3`, and
`(R3)` an element `g ∈ N_H(⟨y⟩)` of order divisible by `12` scaling `v` by `2`. -/
def Order39RigidityHyp {H V : Type*} [Group H] [AddCommGroup V] [Module (ZMod 13) V]
    (ρ : H →* (V ≃ₗ[ZMod 13] V)) : Prop :=
  ∀ (y : H) (v : V), orderOf y = 3 → v ≠ 0 → ρ y v = v →
    (∃ t : H, orderOf t = 4 ∧ t ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧
      ρ t v = (5 : ZMod 13) • v) ∧
    (∃ u : H, (∃ a : ℕ, u ^ (3 ^ a) = 1) ∧ Commute u y ∧
      ρ u v = (3 : ZMod 13) • v) ∧
    (∃ g : H, 12 ∣ orderOf g ∧ g ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧
      ρ g v = (2 : ZMod 13) • v)

/-- An odd-order element cannot conjugate a nontrivial `3`-element `w` to `w ^ k` with `k ≡ 2 (mod 3)`. -/
lemma odd_order_not_conj_pow_mod3 {G : Type*} [Group G] [Fintype G]
    {x w : G} (hx_odd : Odd (orderOf x)) (hw_ne1 : w ≠ 1) (hw_3 : ∃ a : ℕ, w ^ (3 ^ a) = 1)
    {k : ℕ} (hk2 : k % 3 = 2) : x * w * x⁻¹ ≠ w ^ k := by
  intro hconj
  have hiter : x ^ (orderOf x) * w * (x ^ (orderOf x))⁻¹ = w ^ (k ^ (orderOf x)) :=
    conj_pow_iterate hconj (orderOf x)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hiter
  have hmod : 1 % orderOf w = (k ^ orderOf x) % orderOf w := by
    have h1 := pow_inj_mod.mp ((pow_one w).trans hiter); exact h1
  rcases hw_3 with ⟨a, ha⟩
  have h3_dvd : 3 ∣ orderOf w := by
    have hd : orderOf w ∣ 3 ^ a := orderOf_dvd_of_pow_eq_one ha
    have hne1 : orderOf w ≠ 1 := fun h1 => hw_ne1 (orderOf_eq_one_iff.mp h1)
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd with ⟨e, _, he⟩
    have he0 : e ≠ 0 := fun h0 => hne1 (by rw [he, h0, pow_zero])
    rw [he]; exact dvd_pow_self 3 he0
  have hmod3 : 1 % 3 = (k ^ orderOf x) % 3 := by
    have hge1 : 1 ≤ k ^ orderOf x := Nat.one_le_pow _ _ (by omega)
    have hsub : orderOf w ∣ k ^ orderOf x - 1 := (Nat.modEq_iff_dvd' hge1).mp hmod
    have hd3 : 3 ∣ k ^ orderOf x - 1 := dvd_trans h3_dvd hsub
    omega
  have hk_odd : ∀ r : ℕ, k ^ (2 * r + 1) % 3 = 2 := by
    intro r; induction r with
    | zero => simpa using hk2
    | succ r ih =>
      rw [show 2 * (r + 1) + 1 = 2 + (2 * r + 1) by omega, pow_add, Nat.mul_mod, ih]
      have hk2_sq : k ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod, hk2]
      rw [hk2_sq]
  rcases hx_odd with ⟨r, hr⟩
  rw [hr, hk_odd r] at hmod3
  omega

/-- Every `2`-element in `H ⧸ K` (where `K` is a normal `3`-subgroup) lifts to an element of `H`
of the exact same `2`-power order. -/
lemma lift_two_element_exact {H : Type*} [Group H] [Fintype H]
    (K : Subgroup H) [K.Normal] (hK : IsPGroup 3 K)
    {qbar : H ⧸ K} {e : ℕ} (hqbar : orderOf qbar = 2 ^ e) :
    ∃ q : H, QuotientGroup.mk' K q = qbar ∧ orderOf q = 2 ^ e := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K qbar
  have h2e_mem : g ^ (2 ^ e) ∈ K := by
    rw [← mk'_eq_one_iff K, map_pow, hg, ← hqbar, pow_orderOf_eq_one]
  obtain ⟨r, hr⟩ := hK ⟨g ^ (2 ^ e), h2e_mem⟩
  have hg_pow : (g ^ (2 ^ e)) ^ (3 ^ r) = 1 := congrArg Subtype.val hr
  have hcop : Nat.Coprime (3 ^ r) (2 ^ e) :=
    (Nat.coprime_comm.mp (by decide : Nat.Coprime 2 3)).pow r e
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (3 ^ r * m) % (2 ^ e) = 1 % (2 ^ e) := by
    refine ⟨((3 ^ r : ZMod (2 ^ e))⁻¹).val, ?_⟩
    have : NeZero (2 ^ e) := ⟨by positivity⟩
    have hu : IsUnit ((3 ^ r : ℕ) : ZMod (2 ^ e)) :=
      (ZMod.isUnit_iff_coprime (3 ^ r) (2 ^ e)).mpr hcop
    have hmul : ((3 ^ r : ℕ) : ZMod (2 ^ e)) * (((3 ^ r : ℕ) : ZMod (2 ^ e))⁻¹) = 1 := by
      rcases hu with ⟨u, hu_eq⟩; rw [← hu_eq]; simp
    have hval := congrArg ZMod.val hmul
    have h1v : (1 : ZMod (2 ^ e)).val = 1 % 2 ^ e := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_mul, ZMod.val_natCast, h1v] at hval
    simpa [Nat.mul_mod] using hval
  let q : H := g ^ (3 ^ r * m)
  have hq_map : QuotientGroup.mk' K q = qbar := by
    change QuotientGroup.mk' K (g ^ (3 ^ r * m)) = qbar
    rw [map_pow, hg, ← pow_mod_orderOf qbar (3 ^ r * m), hqbar, hm, ← hqbar,
      pow_mod_orderOf qbar 1, pow_one]
  have hq_pow : q ^ (2 ^ e) = 1 := by
    dsimp [q]
    calc (g ^ (3 ^ r * m)) ^ (2 ^ e)
        = ((g ^ (2 ^ e)) ^ (3 ^ r)) ^ m := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ = 1 ^ m := by rw [hg_pow]
    _ = 1 := one_pow m
  have hd1 : orderOf q ∣ 2 ^ e := orderOf_dvd_of_pow_eq_one hq_pow
  have hd2 : 2 ^ e ∣ orderOf q := by
    rw [← hqbar, ← hq_map]; exact orderOf_map_dvd (QuotientGroup.mk' K) q
  exact ⟨q, hq_map, Nat.dvd_antisymm hd1 hd2⟩

/-- **Semi-Rationality Extraction at Order `4 · 3^r`**:
If `H` is semi-rational and `q, w ∈ H` commute with `orderOf q = 4`, `w ≠ 1`, and `w` a `3`-element,
then `∃ x ∈ H, k ∈ ℕ` with `k % 12 ∈ {5, 7, 11}`, `x * q * x⁻¹ = q ^ k`, and `x * w * x⁻¹ = w ^ k`. -/
lemma exists_conj_mod12_of_SR {H : Type*} [Group H] [Fintype H]
    (hSR : IsSemiRational H) {q w : H}
    (hcomm : Commute q w) (hq4 : orderOf q = 4)
    (hw_ne1 : w ≠ 1) (hw_3 : ∃ a : ℕ, w ^ (3 ^ a) = 1) :
    ∃ (x : H) (k : ℕ), (k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11) ∧
      x * q * x⁻¹ = q ^ k ∧ x * w * x⁻¹ = w ^ k := by
  rcases hw_3 with ⟨a, ha⟩
  have hd_w : orderOf w ∣ 3 ^ a := orderOf_dvd_of_pow_eq_one ha
  rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd_w with ⟨r, _, hr⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    exact hw_ne1 (orderOf_eq_one_iff.mp hr)
  have hcop_qw : Nat.Coprime (orderOf q) (orderOf w) := by
    rw [hq4, hr]; exact (by decide : Nat.Coprime 4 3).pow_right r
  let g : H := q * w
  have hg_ord : orderOf g = 4 * 3 ^ r := by
    dsimp [g]; rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_qw, hq4, hr]
  have : NeZero (orderOf g) := ⟨by rw [hg_ord]; positivity⟩
  have h12_dvd : 12 ∣ orderOf g := by
    rw [hg_ord, show 3 ^ r = 3 * 3 ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr_pos]]
    exact ⟨3 ^ (r - 1), by ring⟩
  let proj : (ZMod (orderOf g))ˣ →* (ZMod 12)ˣ :=
    Units.map (ZMod.castHom h12_dvd (ZMod 12)).toMonoidHom
  -- Compute `|BSubgroup H g| > |ker proj|`:
  have hcard_units : Fintype.card (ZMod (orderOf g))ˣ = 4 * 3 ^ (r - 1) := by
    rw [ZMod.card_units_eq_totient, hg_ord]
    have hcop43 : Nat.Coprime 4 (3 ^ r) := (by decide : Nat.Coprime 4 3).pow_right r
    rw [Nat.totient_mul hcop43, show Nat.totient 4 = 2 by decide,
      Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < r)]
    ring
  have hcard_12 : Fintype.card (ZMod 12)ˣ = 4 := by decide
  have hproj_surj : Function.Surjective proj := by
    intro v
    have hv_lt : (v : ZMod 12).val < 12 := ZMod.val_lt _
    have hv_cop : Nat.Coprime (v : ZMod 12).val 12 := (ZMod.isUnit_iff_coprime _ 12).mp ⟨v, by simp⟩
    have hv_cop_g : Nat.Coprime (v : ZMod 12).val (orderOf g) := by
      rw [hg_ord]
      have h4 : Nat.Coprime (v : ZMod 12).val 4 := Nat.Coprime.coprime_dvd_right (by decide : 4 ∣ 12) hv_cop
      have h3 : Nat.Coprime (v : ZMod 12).val 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 12) hv_cop
      exact h4.mul_right (h3.pow_right r)
    refine ⟨ZMod.unitOfCoprime (v : ZMod 12).val hv_cop_g, ?_⟩
    apply Units.ext
    change (ZMod.castHom h12_dvd (ZMod 12)) ((v : ZMod 12).val : ZMod (orderOf g)) = (v : ZMod 12)
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker_card : Fintype.card proj.ker = 3 ^ (r - 1) := by
    have hmul := Subgroup.card_mul_index proj.ker
    have hidx : proj.ker.index = Fintype.card (ZMod 12)ˣ := by
      have hq := QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
      exact Nat.card_congr hq.toEquiv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hmul
    rw [hidx, hcard_12, hcard_units] at hmul
    omega
  have hB_ge : 2 * 3 ^ (r - 1) ≤ Fintype.card (BSubgroup H g) := by
    have hb := card_units_le_two_mul_card_BSubgroup g (hSR g)
    rw [hcard_units] at hb; omega
  have hex_u : ∃ u : (ZMod (orderOf g))ˣ, u ∈ BSubgroup H g ∧ proj u ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : BSubgroup H g ≤ proj.ker := fun u hu => hall u hu
    have hcard_le : Fintype.card (BSubgroup H g) ≤ Fintype.card proj.ker := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_le_of_le hle
    have hpos : 0 < 3 ^ (r - 1) := by positivity
    omega
  obtain ⟨u, huB, hu_ne1⟩ := hex_u
  rcases isConj_iff.mp huB with ⟨x, hx⟩
  let k : ℕ := (u : ZMod (orderOf g)).val
  have hk_val12 : ((proj u : (ZMod 12)ˣ) : ZMod 12).val = k % 12 := by
    have hcast : ((proj u : (ZMod 12)ˣ) : ZMod 12) = (k : ZMod 12) := by
      change (ZMod.castHom h12_dvd (ZMod 12)) (u : ZMod (orderOf g)) = (k : ZMod 12)
      rw [← ZMod.natCast_zmod_val (u : ZMod (orderOf g)), map_natCast]
    rw [hcast, ZMod.val_natCast]
  have hk_mod12 : k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by
    have hne1 : ((proj u : (ZMod 12)ˣ) : ZMod 12) ≠ 1 := fun h => hu_ne1 (Units.ext h)
    have hcases : ∀ v : (ZMod 12)ˣ, (v : ZMod 12) ≠ 1 →
        (v : ZMod 12).val = 5 ∨ (v : ZMod 12).val = 7 ∨ (v : ZMod 12).val = 11 := by decide
    rw [← hk_val12]; exact hcases (proj u) hne1
  have hxq : x * q * x⁻¹ = q ^ k := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (3 ^ r * m) % 4 = 1 := by
      refine ⟨((3 ^ r : ZMod 4)⁻¹).val, ?_⟩
      have hu4 : IsUnit ((3 ^ r : ℕ) : ZMod 4) :=
        (ZMod.isUnit_iff_coprime (3 ^ r) 4).mpr ((by decide : Nat.Coprime 3 4).pow_left r)
      have hmul : ((3 ^ r : ℕ) : ZMod 4) * (((3 ^ r : ℕ) : ZMod 4)⁻¹) = 1 := by
        rcases hu4 with ⟨u4, hu4_eq⟩; rw [← hu4_eq]; simp
      have hval := congrArg ZMod.val hmul
      have h1v : (1 : ZMod 4).val = 1 := rfl
      rw [ZMod.val_mul, ZMod.val_natCast, h1v] at hval
      simpa [Nat.mul_mod] using hval
    have hg_to_q : g ^ (3 ^ r * m) = q := by
      dsimp [g]
      have hw1 : w ^ (3 ^ r * m) = 1 := by rw [pow_mul, ← hr, pow_orderOf_eq_one, one_pow]
      rw [hcomm.mul_pow, hw1, mul_one, ← pow_mod_orderOf q (3 ^ r * m), hq4, hm, pow_one]
    calc x * q * x⁻¹ = x * g ^ (3 ^ r * m) * x⁻¹ := by rw [hg_to_q]
    _ = (x * g * x⁻¹) ^ (3 ^ r * m) := map_pow (MulAut.conj x) g _
    _ = (g ^ k) ^ (3 ^ r * m) := by rw [hx]
    _ = (g ^ (3 ^ r * m)) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = q ^ k := by rw [hg_to_q]
  have hxw : x * w * x⁻¹ = w ^ k := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (4 * n) % (3 ^ r) = 1 % (3 ^ r) := by
      refine ⟨((4 : ZMod (3 ^ r))⁻¹).val, ?_⟩
      have : NeZero (3 ^ r) := ⟨by positivity⟩
      have hu3 : IsUnit ((4 : ℕ) : ZMod (3 ^ r)) :=
        (ZMod.isUnit_iff_coprime 4 (3 ^ r)).mpr ((by decide : Nat.Coprime 4 3).pow_right r)
      have hmul : ((4 : ℕ) : ZMod (3 ^ r)) * (((4 : ℕ) : ZMod (3 ^ r))⁻¹) = 1 := by
        rcases hu3 with ⟨u3, hu3_eq⟩; rw [← hu3_eq]; simp
      have hval := congrArg ZMod.val hmul
      have h1v : (1 : ZMod (3 ^ r)).val = 1 % 3 ^ r := by rw [← Nat.cast_one, ZMod.val_natCast]
      rw [ZMod.val_mul, ZMod.val_natCast, h1v] at hval
      simpa [Nat.mul_mod] using hval
    have hg_to_w : g ^ (4 * n) = w := by
      dsimp [g]
      have hq1 : q ^ (4 * n) = 1 := by rw [pow_mul, ← hq4, pow_orderOf_eq_one, one_pow]
      rw [hcomm.mul_pow, hq1, one_mul, ← pow_mod_orderOf w (4 * n), hr, hn, ← hr, pow_mod_orderOf w 1, pow_one]
    calc x * w * x⁻¹ = x * g ^ (4 * n) * x⁻¹ := by rw [hg_to_w]
    _ = (x * g * x⁻¹) ^ (4 * n) := map_pow (MulAut.conj x) g _
    _ = (g ^ k) ^ (4 * n) := by rw [hx]
    _ = (g ^ (4 * n)) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = w ^ k := by rw [hg_to_w]
  exact ⟨x, k, hk_mod12, hxq, hxw⟩

/-- **General Projective Covering Contradiction**:
In `V ≅ 𝔽_13^(2r)` (`r ≥ 1`), strictly fewer than `13^r + 1` subspaces of dimension `≤ r`
cannot cover `V \ {0}`. -/
lemma subspace_union_contradiction_of_lt {ι V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hd : Module.finrank (ZMod 13) V = 2 * r) (s : Finset ι)
    (U : ι → Submodule (ZMod 13) V)
    (hcard_s : s.card < 13 ^ r + 1)
    (hdim_U : ∀ i ∈ s, Module.finrank (ZMod 13) (U i) ≤ r) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ U i := by
  let cov : Finset V := s.biUnion (fun i => Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i))
  have hcov_le : cov.card ≤ s.card * (13 ^ r - 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    have hterm : ∀ i ∈ s, (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card ≤ 13 ^ r - 1 := by
      intro i hi
      have hUi_card : Fintype.card (U i) = 13 ^ Module.finrank (ZMod 13) (U i) :=
        card_eq_prime_pow_finrank (p := 13)
      have hfilt : (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card = Fintype.card (U i) - 1 := by
        let f : {v : V // v ≠ 0 ∧ v ∈ U i} ≃ {u : U i // u ≠ 0} :=
          { toFun := fun ⟨v, hv0, hvU⟩ => ⟨⟨v, hvU⟩, fun h => hv0 (congrArg Subtype.val h)⟩
            invFun := fun ⟨u, hu0⟩ => ⟨u.1, fun h => hu0 (Subtype.ext h), u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hc := Fintype.card_congr f
        rw [Fintype.card_subtype] at hc
        have hcomp := Fintype.card_subtype_compl (fun u : U i => u = 0)
        have h0 : Fintype.card {u : U i // u = 0} = 1 := Fintype.card_unique
        have h1 : Fintype.card {u : U i // u ≠ 0} = Fintype.card (U i) - 1 := by
          change Fintype.card {u : U i // ¬ u = 0} = Fintype.card (U i) - 1; omega
        omega
      rw [hfilt, hUi_card]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (hdim_U i hi)) 1
    calc ∑ i ∈ s, (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card
        ≤ ∑ _i ∈ s, (13 ^ r - 1) := Finset.sum_le_sum hterm
    _ = s.card * (13 ^ r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h13r_gt1 : 1 < 13 ^ r := by
    calc 1 < 13 := by omega
    _ = 13 ^ 1 := (pow_one 13).symm
    _ ≤ 13 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hV_card : Fintype.card V = 13 ^ (2 * r) := by
    rw [card_eq_prime_pow_finrank (p := 13), hd]
  have hNZ : (Finset.univ.filter (fun v : V => v ≠ 0)).card = (13 ^ r + 1) * (13 ^ r - 1) := by
    have hc : (Finset.univ.filter (fun v : V => v ≠ 0)).card = Fintype.card V - 1 := by
      convert card_filter_ne_zero (V := V)
    rw [hc, hV_card]
    zify [Nat.one_le_pow r 13 (by omega), Nat.one_le_pow (2 * r) 13 (by omega)]
    rw [mul_comm 2 r, pow_mul]; ring
  have hdiff : ((Finset.univ.filter (fun v : V => v ≠ 0)) \ cov).Nonempty := by
    apply Finset.card_pos.mp
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun v : V => v ≠ 0)) cov
    have hi : ((Finset.univ.filter (fun v : V => v ≠ 0)) ∩ cov).card ≤ cov.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hstrict : cov.card < (Finset.univ.filter (fun v : V => v ≠ 0)).card := by
      rw [hNZ]; exact hcov_le.trans_lt (Nat.mul_lt_mul_of_pos_right hcard_s (by omega))
    omega
  obtain ⟨v, hv⟩ := hdiff
  rcases Finset.mem_sdiff.mp hv with ⟨hvNZ, hv_not⟩
  have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvNZ).2
  refine ⟨v, hv0, fun i hi hvU => hv_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0, hvU⟩⟩

/-- **Non-Square Determinant Parity Lemma over `𝔽_13`**:
Since `5` is not a square in `ZMod 13`, any linear automorphism `f` of a finite `𝔽_13`-vector
space `U` satisfying `f² = 5 • I` forces `Even (finrank U)`. -/
lemma even_finrank_of_sq_eq_5_ZMod13 {U : Type*} [AddCommGroup U] [Module (ZMod 13) U] [Fintype U]
    (f : U ≃ₗ[ZMod 13] U) (hf2 : ∀ u : U, f (f u) = (5 : ZMod 13) • u) :
    Even (Module.finrank (ZMod 13) U) := by
  by_contra hnot
  have hodd : Odd (Module.finrank (ZMod 13) U) := Nat.not_even_iff_odd.mp hnot
  rcases hodd with ⟨k, hk⟩
  have hdet_sq : (LinearMap.det (f.toLinearMap)) ^ 2 = (5 : ZMod 13) ^ (2 * k + 1) := by
    have hcomp : f.toLinearMap * f.toLinearMap = (5 : ZMod 13) • (1 : Module.End (ZMod 13) U) := by
      ext u; exact hf2 u
    calc (LinearMap.det (f.toLinearMap)) ^ 2
        = LinearMap.det (f.toLinearMap * f.toLinearMap) := by rw [sq, map_mul]
    _ = LinearMap.det ((5 : ZMod 13) • (1 : Module.End (ZMod 13) U)) := by rw [hcomp]
    _ = (5 : ZMod 13) ^ Module.finrank (ZMod 13) U * LinearMap.det (1 : Module.End (ZMod 13) U) :=
          LinearMap.det_smul (5 : ZMod 13) 1
    _ = (5 : ZMod 13) ^ (2 * k + 1) := by rw [map_one, mul_one, hk]
  let x : ZMod 13 := LinearMap.det (f.toLinearMap) * ((5 : ZMod 13) ^ k)⁻¹
  have h5_ne0 : ((5 : ZMod 13) ^ k) ≠ 0 := pow_ne_zero k (by decide)
  have hx2 : x ^ 2 = (5 : ZMod 13) := by
    dsimp [x]
    rw [mul_pow, hdet_sq, pow_add, pow_one, mul_comm 2 k, pow_mul]
    have hinv : ((5 : ZMod 13) ^ k) ^ 2 * (((5 : ZMod 13) ^ k)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h5_ne0, one_pow]
    calc ((5 : ZMod 13) ^ k) ^ 2 * 5 * (((5 : ZMod 13) ^ k)⁻¹) ^ 2
        = ((5 : ZMod 13) ^ k) ^ 2 * (((5 : ZMod 13) ^ k)⁻¹) ^ 2 * 5 := by ring
    _ = 5 := by rw [hinv, one_mul]
  have hno5 : ∀ y : ZMod 13, y ^ 2 ≠ 5 := by decide
  exact hno5 x hx2

/-- **Abelian `3`-Subgroup Bound on `GL_d(𝔽_13)`**:
Any finite abelian `3`-group acting faithfully on `𝔽_13^d` has cardinality at most `3 ^ d`. -/
lemma card_abelian_p3_le_3pow_finrank.{u, v} :
    ∀ (d : ℕ) (A : Type u) [Group A] [Fintype A] (U : Type v) [AddCommGroup U]
      [Module (ZMod 13) U] [Fintype U],
      Module.finrank (ZMod 13) U = d →
      IsPGroup 3 A → (∀ x y : A, x * y = y * x) →
      ∀ (ρ : A →* (U ≃ₗ[ZMod 13] U)), Function.Injective ρ →
      Fintype.card A ≤ 3 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A _ _ U _ _ _ hd hA hcomm ρ hfaith
    by_cases hd0 : d = 0
    · rw [hd0, pow_zero]
      have hsub : Subsingleton U := by
        have hc : Fintype.card U = 1 := by
          rw [card_eq_prime_pow_finrank (p := 13), hd, hd0, pow_zero]
        exact Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hsubA : Subsingleton A := ⟨fun a b => hfaith (by ext u; exact Subsingleton.elim _ _)⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr hsubA
    · have hd_pos : 1 ≤ d := by omega
      have hA_cop13 : ¬ (13 ∣ Fintype.card A) := by
        obtain ⟨k, hk⟩ := hA.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hk; rw [hk]
        intro h13; have := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13; omega
      by_cases hred : ∃ W : Submodule (ZMod 13) U,
          (∀ a : A, ∀ u ∈ W, ρ a u ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤
      · rcases hred with ⟨W, hW_inv, hW_ne_bot, hW_ne_top⟩
        obtain ⟨W', hW'_inv, hcompl_sup, hcompl_inf⟩ := maschke_complement hA_cop13 ρ W hW_inv
        have hdim_sum : Module.finrank (ZMod 13) W + Module.finrank (ZMod 13) W' = d := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq W W'
          rw [hcompl_sup, hcompl_inf, finrank_top, finrank_bot, add_zero, hd] at hs
          exact hs.symm
        have hW_pos : 1 ≤ Module.finrank (ZMod 13) W :=
          finrank_pos_of_nontrivial (p := 13) (by
            by_contra h0; push Not at h0
            exact hW_ne_bot ((Submodule.eq_bot_iff _).mpr fun x hx =>
              congrArg Subtype.val (h0 ⟨x, hx⟩)))
        have hW'_pos : 1 ≤ Module.finrank (ZMod 13) W' :=
          finrank_pos_of_nontrivial (p := 13) (by
            by_contra h0; push Not at h0
            have hW'_bot : W' = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
              congrArg Subtype.val (h0 ⟨x, hx⟩)
            have htop := hcompl_sup; rw [hW'_bot, sup_bot_eq] at htop
            exact hW_ne_top htop)
        let K1 := subKer ρ W
        let K2 := subKer ρ W'
        have : K1.Normal := subKer_normal ρ W hW_inv
        have : K2.Normal := subKer_normal ρ W' hW'_inv
        have hbd1 : Fintype.card (A ⧸ K1) ≤ 3 ^ Module.finrank (ZMod 13) W :=
          ih (Module.finrank (ZMod 13) W) (by omega) (A ⧸ K1) W rfl (hA.to_quotient K1)
            (fun x y => by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K1 x
              obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K1 y
              rw [← map_mul, ← map_mul, hcomm a b])
            (subRep ρ W hW_inv) (subRep_injective ρ W hW_inv)
        have hbd2 : Fintype.card (A ⧸ K2) ≤ 3 ^ Module.finrank (ZMod 13) W' :=
          ih (Module.finrank (ZMod 13) W') (by omega) (A ⧸ K2) W' rfl (hA.to_quotient K2)
            (fun x y => by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K2 x
              obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K2 y
              rw [← map_mul, ← map_mul, hcomm a b])
            (subRep ρ W' hW'_inv) (subRep_injective ρ W' hW'_inv)
        let embed : A → (A ⧸ K1) × (A ⧸ K2) := fun a => (QuotientGroup.mk' K1 a, QuotientGroup.mk' K2 a)
        have hinj : Function.Injective embed := by
          intro a b hab
          have h1 : a⁻¹ * b ∈ K1 := (QuotientGroup.eq (s := K1)).mp (congrArg Prod.fst hab)
          have h2 : a⁻¹ * b ∈ K2 := (QuotientGroup.eq (s := K2)).mp (congrArg Prod.snd hab)
          have htriv : ρ (a⁻¹ * b) = 1 := by
            ext u
            have hu : u ∈ W ⊔ W' := by rw [hcompl_sup]; trivial
            rcases Submodule.mem_sup.mp hu with ⟨w1, hw1, w2, hw2, rfl⟩
            rw [map_add, h1 w1 hw1, h2 w2 hw2]; rfl
          exact inv_mul_eq_one.mp (hfaith (htriv.trans (map_one ρ).symm))
        calc Fintype.card A
            ≤ Fintype.card ((A ⧸ K1) × (A ⧸ K2)) := Fintype.card_le_of_injective embed hinj
        _ = Fintype.card (A ⧸ K1) * Fintype.card (A ⧸ K2) := Fintype.card_prod _ _
        _ ≤ 3 ^ Module.finrank (ZMod 13) W * 3 ^ Module.finrank (ZMod 13) W' :=
              Nat.mul_le_mul hbd1 hbd2
        _ = 3 ^ (Module.finrank (ZMod 13) W + Module.finrank (ZMod 13) W') := (pow_add 3 _ _).symm
        _ = 3 ^ d := by rw [hdim_sum]
      ·
        have hirred : ∀ W : Submodule (ZMod 13) U, (∀ a : A, ∀ u ∈ W, ρ a u ∈ W) → W = ⊥ ∨ W = ⊤ := by
          intro W hW; by_contra h; push Not at h; exact hred ⟨W, hW, h.1, h.2⟩
        have hfpf : ∀ (a : A) (u : U), u ≠ 0 → ρ a u = u → a = 1 := by
          intro a u hu0 hau
          let Fix : Submodule (ZMod 13) U :=
            { carrier := {w : U | ρ a w = w}
              add_mem' := fun {x y} hx hy => by change ρ a (x + y) = x + y; rw [map_add, hx, hy]
              zero_mem' := map_zero (ρ a)
              smul_mem' := fun r {x} hx => by change ρ a (r • x) = r • x; rw [map_smul, hx] }
          have hFix_inv : ∀ b : A, ∀ w ∈ Fix, ρ b w ∈ Fix := fun b w hw => by
            change ρ a (ρ b w) = ρ b w
            rw [← LinearEquiv.mul_apply, ← map_mul, hcomm a b, map_mul, LinearEquiv.mul_apply, hw]
          rcases hirred Fix hFix_inv with hbot | htop
          · exfalso; have hmem : u ∈ (⊥ : Submodule (ZMod 13) U) := hbot ▸ hau
            exact hu0 ((Submodule.mem_bot (ZMod 13)).mp hmem)
          · exact hfaith (by ext w; have hw : w ∈ Fix := htop ▸ Submodule.mem_top; change ρ a w = w at hw; simpa using hw)
        have hdvd := fpf_card_dvd_card_sub_one ρ hfpf
        rw [card_eq_prime_pow_finrank (V := U) (p := 13), hd] at hdvd
        obtain ⟨k, hk⟩ := hA.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hk
        have hpos13 : 13 ^ d - 1 ≠ 0 := by
          have : 1 < 13 ^ d := calc 1 < 13 := by omega
            _ = 13 ^ 1 := (pow_one 13).symm
            _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
          omega
        have hk_le : k ≤ (13 ^ d - 1).factorization 3 := by
          have h3k : 3 ^ k ∣ 13 ^ d - 1 := hk ▸ hdvd
          exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hpos13).mp h3k
        have hv3 := v3_13pow_sub_one_le hd_pos
        have h1_le_d : 1 + d.factorization 3 ≤ d := by
          have hpow_le : 3 ^ (d.factorization 3) ≤ d :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d 3)
          have hlin : ∀ t : ℕ, 1 + t ≤ 3 ^ t := by
            intro t; induction t with
            | zero => decide
            | succ t iht => rw [pow_succ]; omega
          exact (hlin _).trans hpow_le
        rw [hk]
        exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **No elements of order 24 (`no_order24_of_conj_pm1`)**:
In a finite semi-rational group `H` with normal `3`-subgroup `K`, if `a_bar ∈ H ⧸ K` has order `8`,
`C_{H ⧸ K}(a_bar) = ⟨a_bar⟩`, and every conjugate of `a_bar` inside `⟨a_bar⟩` is `a_bar` or `a_bar⁻¹`,
then no element `a_0 ∈ H` of order `8` projecting to `a_bar` can commute with a nontrivial element of `K`. -/
lemma no_order24_of_conj_pm1 {H : Type*} [Group H] [Fintype H]
    (hSR : IsSemiRational H) (K : Subgroup H) [K.Normal] (hK : IsPGroup 3 K)
    {a0 : H} (ha0_ord : orderOf a0 = 8)
    (hC_a : ∀ q : H ⧸ K, q * QuotientGroup.mk' K a0 * q⁻¹ = QuotientGroup.mk' K a0 →
      q ∈ Subgroup.zpowers (QuotientGroup.mk' K a0))
    (hCl_a : ∀ (q : H ⧸ K) (k : ℕ),
      q * QuotientGroup.mk' K a0 * q⁻¹ = (QuotientGroup.mk' K a0) ^ k →
      k % 8 = 1 ∨ k % 8 = 7) :
    ∀ y ∈ K, y ≠ 1 → ¬ Commute a0 y := by
  intro y hyK hy_ne1 hcomm
  -- Replace `y` by an element `y0 ∈ K` of exact order `3` commuting with `a0`:
  obtain ⟨r, hr⟩ := hK ⟨y, hyK⟩
  have hy_pow : y ^ (3 ^ r) = 1 := congrArg Subtype.val hr
  rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hy_pow) with ⟨e, _, he⟩
  have he_pos : 1 ≤ e := by
    by_contra h0; push Not at h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he; exact hy_ne1 (orderOf_eq_one_iff.mp he)
  let y0 : H := y ^ (3 ^ (e - 1))
  have hy0K : y0 ∈ K := pow_mem hyK _
  have hy0_ord : orderOf y0 = 3 := by
    dsimp [y0]
    rw [orderOf_pow_of_dvd (by positivity) (by rw [he]; exact Nat.pow_dvd_pow 3 (by omega)), he,
      show 3 ^ e = 3 ^ (e - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel he_pos],
      Nat.mul_div_cancel_left 3 (by positivity)]
  have hcomm0 : Commute a0 y0 := hcomm.pow_right _
  let h : H := a0 * y0
  have hh_ord : orderOf h = 24 := by
    dsimp [h]
    rw [hcomm0.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha0_ord, hy0_ord]; decide),
      ha0_ord, hy0_ord]
  have : NeZero (orderOf h) := ⟨by rw [hh_ord]; omega⟩
  let e24 : (ZMod (orderOf h))ˣ ≃* (ZMod 24)ˣ :=
    Units.mapEquiv (ZMod.ringEquivCongr hh_ord).toMulEquiv
  have hcard24 : Fintype.card (ZMod (orderOf h))ˣ = 8 := by
    rw [Fintype.card_congr e24.toEquiv]; decide
  have hB_ge4 : 4 ≤ Fintype.card (BSubgroup H h) := by
    have hb := card_units_le_two_mul_card_BSubgroup h (hSR h)
    rw [hcard24] at hb; omega
  let S : Finset (ZMod (orderOf h))ˣ :=
    Finset.univ.filter (fun u => (u : ZMod (orderOf h)).val % 8 = 1 ∨ (u : ZMod (orderOf h)).val % 8 = 7)
  have hB_sub_S : ∀ u ∈ BSubgroup H h, u ∈ S := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    rcases isConj_iff.mp hu with ⟨x, hx⟩
    let k := (u : ZMod (orderOf h)).val
    have hxa : x * a0 * x⁻¹ = a0 ^ k := by
      have hh3 : h ^ 3 = a0 ^ 3 := by
        dsimp [h]; rw [hcomm0.mul_pow, ← hy0_ord, pow_orderOf_eq_one, mul_one]
      have hh9 : h ^ 9 = a0 := by
        calc h ^ 9 = (h ^ 3) ^ 3 := by rw [← pow_mul]
        _ = (a0 ^ 3) ^ 3 := by rw [hh3]
        _ = a0 ^ 8 * a0 := by rw [← pow_mul, show (3 * 3 : ℕ) = 8 + 1 by rfl, pow_add, pow_one]
        _ = a0 := by rw [← ha0_ord, pow_orderOf_eq_one, one_mul]
      calc x * a0 * x⁻¹ = x * h ^ 9 * x⁻¹ := by rw [hh9]
      _ = (x * h * x⁻¹) ^ 9 := map_pow (MulAut.conj x) h 9
      _ = (h ^ k) ^ 9 := by rw [hx]
      _ = (h ^ 9) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ = a0 ^ k := by rw [hh9]
    have hq := congrArg (QuotientGroup.mk' K) hxa
    rw [map_mul, map_mul, map_inv, map_pow] at hq
    exact hCl_a (QuotientGroup.mk' K x) k hq
  have hS_card : S.card = 4 := by
    have hS24 : (Finset.univ.filter (fun u : (ZMod 24)ˣ =>
        (u : ZMod 24).val % 8 = 1 ∨ (u : ZMod 24).val % 8 = 7)).card = 4 := by decide
    rw [← hS24]
    refine Finset.card_bij (fun u _ => e24 u) ?_ (fun _ _ _ _ h => e24.injective h) ?_
    · intro u hu
      have hval : ((e24 u : (ZMod 24)ˣ) : ZMod 24).val = (u : ZMod (orderOf h)).val :=
        ZMod.ringEquivCongr_val hh_ord (u : ZMod (orderOf h))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; exact (Finset.mem_filter.mp hu).2⟩
    · intro v hv
      refine ⟨e24.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e24.apply_symm_apply v⟩
      have hval : ((e24 (e24.symm v) : (ZMod 24)ˣ) : ZMod 24).val =
          ((e24.symm v) : ZMod (orderOf h)).val :=
        ZMod.ringEquivCongr_val hh_ord ((e24.symm v) : ZMod (orderOf h))
      rw [e24.apply_symm_apply] at hval
      rw [← hval]; exact (Finset.mem_filter.mp hv).2
  have h17_mem_S : ∃ u17 ∈ S, (u17 : ZMod (orderOf h)).val = 17 := by
    let v17 : (ZMod 24)ˣ := ZMod.unitOfCoprime 17 (by decide)
    have hval : ((e24.symm v17) : ZMod (orderOf h)).val = 17 := by
      have h1 := ZMod.ringEquivCongr_val hh_ord ((e24.symm v17) : ZMod (orderOf h))
      change ((e24 (e24.symm v17) : (ZMod 24)ˣ) : ZMod 24).val = _ at h1
      rw [e24.apply_symm_apply] at h1
      exact h1.symm.trans (by decide : ((v17 : ZMod 24)).val = 17)
    refine ⟨e24.symm v17, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; decide⟩, hval⟩
  obtain ⟨u17, hu17S, hu17_val⟩ := h17_mem_S
  have hu17B : u17 ∈ BSubgroup H h := by
    let Bfin : Finset (ZMod (orderOf h))ˣ := Finset.univ.filter (fun u => u ∈ BSubgroup H h)
    have hsub : Bfin ⊆ S := fun u hu => hB_sub_S u (Finset.mem_filter.mp hu).2
    have hcard_Bfin : Bfin.card = Fintype.card (BSubgroup H h) := by
      rw [← Fintype.card_subtype]
    have heq : Bfin = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact (Finset.mem_filter.mp (heq ▸ hu17S)).2
  rcases isConj_iff.mp hu17B with ⟨x, hx⟩
  rw [hu17_val] at hx
  have hxa : x * a0 * x⁻¹ = a0 := by
    have hh9 : h ^ 9 = a0 := by
      dsimp [h]
      have hy9 : y0 ^ 9 = 1 := by
        rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, ← hy0_ord, pow_orderOf_eq_one, one_pow]
      rw [hcomm0.mul_pow, hy9, mul_one, show (9 : ℕ) = 8 + 1 by rfl, pow_add,
        pow_one, ← ha0_ord, pow_orderOf_eq_one, one_mul]
    calc x * a0 * x⁻¹ = x * h ^ 9 * x⁻¹ := by rw [hh9]
    _ = (x * h * x⁻¹) ^ 9 := map_pow (MulAut.conj x) h 9
    _ = (h ^ 17) ^ 9 := by rw [hx]
    _ = (h ^ 9) ^ 17 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = a0 ^ 17 := by rw [hh9]
    _ = (a0 ^ 8) ^ 2 * a0 := by rw [← pow_mul, show (8 * 2 : ℕ) = 16 by rfl, ← pow_succ]
    _ = a0 := by rw [← ha0_ord, pow_orderOf_eq_one, one_pow, one_mul]
  have hxy : x * y0 * x⁻¹ = y0 ^ 2 := by
    have hh16 : h ^ 16 = y0 := by
      dsimp [h]
      have ha16 : a0 ^ 16 = 1 := by
        rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, ← ha0_ord, pow_orderOf_eq_one, one_pow]
      rw [hcomm0.mul_pow, ha16, one_mul, show (16 : ℕ) = 3 * 5 + 1 by rfl, pow_add,
        pow_mul y0 3 5, ← hy0_ord, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
    calc x * y0 * x⁻¹ = x * h ^ 16 * x⁻¹ := by rw [hh16]
    _ = (x * h * x⁻¹) ^ 16 := map_pow (MulAut.conj x) h 16
    _ = (h ^ 17) ^ 16 := by rw [hx]
    _ = (h ^ 16) ^ 17 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = y0 ^ 17 := by rw [hh16]
    _ = (y0 ^ 3) ^ 5 * y0 ^ 2 := by rw [show (17 : ℕ) = 3 * 5 + 2 by rfl, pow_add, pow_mul]
    _ = y0 ^ 2 := by rw [← hy0_ord, pow_orderOf_eq_one, one_pow, one_mul]
  have hxbar : QuotientGroup.mk' K x ∈ Subgroup.zpowers (QuotientGroup.mk' K a0) := by
    apply hC_a
    have hq := congrArg (QuotientGroup.mk' K) hxa
    simpa [map_mul, map_inv] using hq
  rcases Subgroup.mem_zpowers_iff.mp hxbar with ⟨m, hm⟩
  let k0 : H := x * (a0 ^ m)⁻¹
  have hk0K : k0 ∈ K :=
    (mk'_eq_one_iff K k0).mp (by
      change QuotientGroup.mk' K (x * (a0 ^ m)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
  have hk0_y0 : k0 * y0 * k0⁻¹ = y0 ^ 2 := by
    have ha0m_comm : a0 ^ m * y0 * (a0 ^ m)⁻¹ = y0 := by
      have hc : Commute (a0 ^ m) y0 := hcomm0.zpow_left m
      calc a0 ^ m * y0 * (a0 ^ m)⁻¹ = y0 * a0 ^ m * (a0 ^ m)⁻¹ := by rw [hc.eq]
      _ = y0 := by group
    have ha0m_inv : (a0 ^ m)⁻¹ * y0 * a0 ^ m = y0 := by
      calc (a0 ^ m)⁻¹ * y0 * a0 ^ m = (a0 ^ m)⁻¹ * (a0 ^ m * y0 * (a0 ^ m)⁻¹) * a0 ^ m := by rw [ha0m_comm]
      _ = y0 := by group
    dsimp [k0]
    calc x * (a0 ^ m)⁻¹ * y0 * (x * (a0 ^ m)⁻¹)⁻¹
        = x * ((a0 ^ m)⁻¹ * y0 * a0 ^ m) * x⁻¹ := by group
    _ = x * y0 * x⁻¹ := by rw [ha0m_inv]
    _ = y0 ^ 2 := hxy
  have hk0_odd : Odd (orderOf k0) := by
    obtain ⟨s, hs⟩ := hK ⟨k0, hk0K⟩
    have h3s : k0 ^ (3 ^ s) = 1 := congrArg Subtype.val hs
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one h3s) with ⟨t, _, ht⟩
    rw [ht]; exact Odd.pow (by decide : Odd 3)
  exact odd_order_not_conj_pow_mod3 hk0_odd
    (fun h1 => by rw [h1, orderOf_one] at hy0_ord; omega)
    ⟨1, by rw [pow_one, ← hy0_ord, pow_orderOf_eq_one]⟩
    (by decide : 2 % 3 = 2) hk0_y0

/-! ## Section 2: Case 1 (`H ⧸ O_3(H) ≅ C_4`) -/

/-- **Elimination of Case 1 (`H ⧸ O_3(H) ≅ C_4`)**:
Pure group theory via semi-rationality at an order-`12` element from `(R3)`. -/
theorem kill_C4 {H V : Type*} [Group H] [Fintype H]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hSR : IsSemiRational H) (ρ : H →* (V ≃ₗ[ZMod 13] V))
    (hex_y : ∃ (y : H) (v : V), orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v)
    (hR39 : Order39RigidityHyp ρ)
    (hC4 : Fintype.card (H ⧸ Op H 3) = 4 ∧ ∃ q : H ⧸ Op H 3, orderOf q = 4) : False := by
  let K := Op H 3
  have : K.Normal := Op_normal 3
  have hK : IsPGroup 3 K := Op_isPGroup 3
  obtain ⟨y, v, hy3, hv0, hyv⟩ := hex_y
  obtain ⟨_, _, ⟨g, h12_dvd, _, _⟩⟩ := hR39 y v hy3 hv0 hyv
  let g12 : H := g ^ (orderOf g / 12)
  have hg12_ord : orderOf g12 = 12 := by
    dsimp [g12]
    have hpos : 0 < orderOf g := orderOf_pos g
    have hge : 12 ≤ orderOf g := Nat.le_of_dvd hpos h12_dvd
    rw [orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd h12_dvd), Nat.div_div_self h12_dvd (by omega)]
  let q0 : H := g12 ^ 3
  let y0 : H := g12 ^ 4
  have hq0_ord : orderOf q0 = 4 := by
    dsimp [q0]; rw [orderOf_pow_of_dvd (by omega) (by rw [hg12_ord]; decide), hg12_ord]
  have hy0_ord : orderOf y0 = 3 := by
    dsimp [y0]; rw [orderOf_pow_of_dvd (by omega) (by rw [hg12_ord]; decide), hg12_ord]
  have hcomm_qy : Commute q0 y0 := by dsimp [q0, y0]; exact (Commute.refl g12).pow_pow 3 4
  have hy0K : y0 ∈ K := by
    have hq_bar : (QuotientGroup.mk' K y0) ^ 4 = 1 := by
      have hd := orderOf_dvd_card (x := QuotientGroup.mk' K y0)
      rw [hC4.1] at hd; exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hq_bar3 : (QuotientGroup.mk' K y0) ^ 3 = 1 := by
      rw [← map_pow, ← hy0_ord, pow_orderOf_eq_one, map_one]
    rw [← mk'_eq_one_iff K]
    calc QuotientGroup.mk' K y0 = (QuotientGroup.mk' K y0) ^ 4 * ((QuotientGroup.mk' K y0) ^ 3)⁻¹ := by group
    _ = 1 := by rw [hq_bar, hq_bar3]; group
  obtain ⟨x, k, hk_mod, hxq, hxy⟩ := exists_conj_mod12_of_SR hSR hcomm_qy hq0_ord
    (fun h1 => by rw [h1, orderOf_one] at hy0_ord; omega)
    ⟨1, by rw [pow_one, ← hy0_ord, pow_orderOf_eq_one]⟩
  have hq0_bar_ord : orderOf (QuotientGroup.mk' K q0) = 4 := by
    have hd1 : orderOf (QuotientGroup.mk' K q0) ∣ 4 := by
      rw [← hq0_ord]; exact orderOf_map_dvd (QuotientGroup.mk' K) q0
    have hsq_ne1 : (QuotientGroup.mk' K q0) ^ 2 ≠ 1 := by
      intro hsq
      have hmem : q0 ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
      obtain ⟨r, hr⟩ := hK ⟨q0 ^ 2, hmem⟩
      have h3r : (q0 ^ 2) ^ (3 ^ r) = 1 := congrArg Subtype.val hr
      have hq2_ord : orderOf (q0 ^ 2) = 2 := by
        rw [orderOf_pow_of_dvd (by omega) (by rw [hq0_ord]; decide), hq0_ord]
      have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
        (show orderOf (q0 ^ 2) ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one h3r)
      rw [hq2_ord] at h1; omega
    have hle : orderOf (QuotientGroup.mk' K q0) ≤ 4 := Nat.le_of_dvd (by omega) hd1
    have hpos : 0 < orderOf (QuotientGroup.mk' K q0) := orderOf_pos _
    by_contra hne4
    have hd2 : orderOf (QuotientGroup.mk' K q0) ∣ 2 := by
      rcases (show orderOf (QuotientGroup.mk' K q0) = 1 ∨ orderOf (QuotientGroup.mk' K q0) = 2 ∨
          orderOf (QuotientGroup.mk' K q0) = 3 by omega) with h1 | h2 | h3
      · rw [h1]; exact one_dvd 2
      · rw [h2]
      · rw [h3] at hd1; exact absurd hd1 (by decide)
    exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
  have hq0_gen : Subgroup.zpowers (QuotientGroup.mk' K q0) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hq0_bar_ord, Nat.card_eq_fintype_card, hC4.1]
  have hbar_comm : ∀ a b : H ⧸ K, a * b = b * a := by
    intro a b
    have ha : a ∈ Subgroup.zpowers (QuotientGroup.mk' K q0) := hq0_gen ▸ Subgroup.mem_top a
    have hb : b ∈ Subgroup.zpowers (QuotientGroup.mk' K q0) := hq0_gen ▸ Subgroup.mem_top b
    rcases Subgroup.mem_zpowers_iff.mp ha with ⟨m, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hb with ⟨n, rfl⟩
    rw [← zpow_add, add_comm, zpow_add]
  have hxq_bar : (QuotientGroup.mk' K q0) ^ k = QuotientGroup.mk' K q0 := by
    have h1 := congrArg (QuotientGroup.mk' K) hxq
    rw [map_mul, map_mul, map_inv, map_pow, hbar_comm (QuotientGroup.mk' K x), mul_inv_cancel_right] at h1
    exact h1.symm
  have hk_mod4 : k % 4 = 1 := by
    have h1 := pow_inj_mod.mp (hxq_bar.trans (pow_one _).symm)
    rw [hq0_bar_ord] at h1; exact h1
  have hk5 : k % 12 = 5 := by omega
  have hxy2 : x * y0 * x⁻¹ = y0 ^ 2 := by
    rw [hxy, ← pow_mod_orderOf y0 k, hy0_ord, show k % 3 = 2 by omega]
  rcases Subgroup.mem_zpowers_iff.mp (hq0_gen ▸ Subgroup.mem_top (QuotientGroup.mk' K x)) with ⟨m, hm⟩
  let k0 : H := x * (q0 ^ m)⁻¹
  have hk0K : k0 ∈ K :=
    (mk'_eq_one_iff K k0).mp (by
      change QuotientGroup.mk' K (x * (q0 ^ m)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
  have hk0_y0 : k0 * y0 * k0⁻¹ = y0 ^ 2 := by
    have hqm : (q0 ^ m)⁻¹ * y0 * q0 ^ m = y0 := by
      have hc : Commute (q0 ^ m)⁻¹ y0 := (hcomm_qy.zpow_left m).inv_left
      calc (q0 ^ m)⁻¹ * y0 * q0 ^ m = y0 * (q0 ^ m)⁻¹ * q0 ^ m := by rw [hc.eq]
      _ = y0 := by group
    dsimp [k0]
    calc x * (q0 ^ m)⁻¹ * y0 * (x * (q0 ^ m)⁻¹)⁻¹
        = x * ((q0 ^ m)⁻¹ * y0 * q0 ^ m) * x⁻¹ := by group
    _ = x * y0 * x⁻¹ := by rw [hqm]
    _ = y0 ^ 2 := hxy2
  have hk0_odd : Odd (orderOf k0) := by
    obtain ⟨s, hs⟩ := hK ⟨k0, hk0K⟩
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)) with ⟨t, _, ht⟩
    rw [ht]; exact Odd.pow (by decide : Odd 3)
  exact odd_order_not_conj_pow_mod3 hk0_odd
    (fun h1 => by rw [h1, orderOf_one] at hy0_ord; omega)
    ⟨1, by rw [pow_one, ← hy0_ord, pow_orderOf_eq_one]⟩
    (by decide) hk0_y0

/-! ## Section 3: Case 5 (`H ⧸ O_3(H) ≅ 2.S_4`) -/

/-- Exact structural facts inside `2.S_4` needed for `V_4`-purity and `kill_2S4`:
1. `N_{2.S_4}(⟨i⟩) = Q ∪ Q * a`, so `C_{2.S_4}(a) = ⟨a⟩` and `Cl(a) ∩ ⟨a⟩ = {a, a⁻¹}`.
2. `a * j` has order `4`, `(a * j) ^ 2 = z`, `i * (a * j) * i⁻¹ = (a * j)⁻¹`, and
   `N_{2.S_4}(⟨a * j⟩) = ⟨a * j, i⟩` (`|N| = 8`).
3. Every element of `2.S_4 \ L` lies in `Q * a` and inverts `L ⧸ Q ≅ C_3`;
   the number of order-`4` elements in `Q` is `6` and in `2.S_4 \ L` is `12`. -/
lemma twoS4_structure {G : Type*} [Group G] [Fintype G] {z : G}
    (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (hcard48 : Fintype.card G = 48)
    {Q L : Subgroup G} (hQ_norm : Q.Normal) (hL_norm : L.Normal)
    (hQ_card : Fintype.card Q = 8) (hL_card : Fintype.card L = 24) (hQL : Q ≤ L)
    {i j c0 a : G} (hiQ : i ∈ Q) (hjQ : j ∈ Q)
    (hi_ord : orderOf i = 4) (hj_ord : orderOf j = 4)
    (hi2 : i ^ 2 = z) (hj2 : j ^ 2 = z) (hjij : j * i * j⁻¹ = i⁻¹)
    (hj_not : j ∉ Subgroup.zpowers i)
    (hQ_cosets : ∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i)
    (hc0L : c0 ∈ L) (hc0_ord : orderOf c0 = 3)
    (hc0i : c0 * i * c0⁻¹ = j) (hc0j : c0 * j * c0⁻¹ = i * j)
    (ha_notL : a ∉ L) (ha_ord : orderOf a = 8) (ha2 : a ^ 2 = i) (hja : j * a * j⁻¹ = a⁻¹) :
    -- (1) Centralizer & rational conjugates of `a`:
    (∀ q : G, q * a * q⁻¹ = a → q ∈ Subgroup.zpowers a) ∧
    (∀ (q : G) (k : ℕ), q * a * q⁻¹ = a ^ k → k % 8 = 1 ∨ k % 8 = 7) ∧
    (orderOf (a * j) = 4 ∧ (a * j) ^ 2 = z ∧ i * (a * j) * i⁻¹ = (a * j)⁻¹ ∧
      ∀ q : G, q ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) →
        q ∈ Subgroup.zpowers (a * j) ∨ i⁻¹ * q ∈ Subgroup.zpowers (a * j)) ∧
    (∀ x : G, x ∉ L → x * a⁻¹ ∈ L) ∧
    ((Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4)).card = 6) ∧
    ((Finset.univ.filter (fun x : G => x ∉ L ∧ orderOf x = 4)).card ≤ 12) ∧
    (∀ x ∈ L, orderOf x = 4 → x ∈ Q) ∧
    (∀ y ∈ L, orderOf y = 3 →
      (∀ q : G, q * y * q⁻¹ = y → q ∈ L ∧ (q ∈ Subgroup.zpowers y ∨ z⁻¹ * q ∈ Subgroup.zpowers y)) ∧
      ∃ t : G, t ∉ L ∧ orderOf t = 4 ∧ t * y * t⁻¹ = y⁻¹) := by
  have hz_cent : ∀ x : G, x * z = z * x := by
    have hzQ : z ∈ Q := hi2 ▸ pow_mem hiQ 2
    have hz_uniq_Q : ∀ u ∈ Q, u ^ 2 = 1 → u = 1 ∨ u = z := by
      intro u hu hu2
      have hsub : ∀ m : ℤ, (i ^ m) ^ 2 = 1 → i ^ m = 1 ∨ i ^ m = z := by
        intro m hm
        have hm4 : i ^ m = i ^ (m % 4).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
          have hdiv := Int.mul_ediv_add_emod m 4
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (i ^ (4 : ℤ)) = 1 by
            rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hi_ord, pow_orderOf_eq_one],
            one_zpow, one_mul]
        rw [hm4] at hm ⊢
        have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
        interval_cases (m % 4).toNat
        · left; simp
        · exfalso; rw [pow_one] at hm; exact hz_ne1 (hi2 ▸ hm)
        · right; exact hi2
        · exfalso
          have h1 : (i ^ 3) ^ 2 = z := by
            calc (i ^ 3) ^ 2 = (i ^ 2) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
            _ = z ^ 2 * z := by rw [hi2, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
            _ = z := by rw [hz2, one_mul]
          exact hz_ne1 (h1.symm.trans hm)
      rcases hQ_cosets u hu with h1 | h2
      · rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨m, rfl⟩; exact hsub m hu2
      · exfalso
        rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨m, hm⟩
        have hu_eq : u = j * i ^ m := by calc u = j * (j⁻¹ * u) := by group
          _ = j * i ^ m := by rw [← hm]
        have him : j * i ^ m * j⁻¹ = (i ^ m)⁻¹ := by
          calc j * i ^ m * j⁻¹ = (j * i * j⁻¹) ^ m := map_zpow (MulAut.conj j) i m
          _ = (i⁻¹) ^ m := by rw [hjij]
          _ = (i ^ m)⁻¹ := inv_zpow i m
        have hsq : u ^ 2 = z := by
          rw [hu_eq, sq]
          calc j * i ^ m * (j * i ^ m) = (j * i ^ m * j⁻¹) * j ^ 2 * i ^ m := by group
          _ = (i ^ m)⁻¹ * z * i ^ m := by rw [him, hj2]
          _ = (i ^ m)⁻¹ * i ^ 2 * i ^ m := by rw [hi2]
          _ = i ^ 2 := by rw [← zpow_natCast i 2, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; omega
          _ = z := hi2
        exact hz_ne1 (hsq.symm.trans hu2)
    intro x
    have hxzQ : x * z * x⁻¹ ∈ Q := hQ_norm.conj_mem z hzQ x
    have hxz2 : (x * z * x⁻¹) ^ 2 = 1 := by
      rw [sq]; calc x * z * x⁻¹ * (x * z * x⁻¹) = x * z ^ 2 * x⁻¹ := by rw [sq]; group
      _ = 1 := by rw [hz2]; group
    have hxz_ne1 : x * z * x⁻¹ ≠ 1 := fun h => hz_ne1 (by
      calc z = x⁻¹ * (x * z * x⁻¹) * x := by group
      _ = 1 := by rw [h]; group)
    have hxz := (hz_uniq_Q _ hxzQ hxz2).resolve_left hxz_ne1
    calc x * z = (x * z * x⁻¹) * x := by group
    _ = z * x := by rw [hxz]
  have hL_idx : L.index = 2 := by
    have h := Subgroup.card_mul_index L
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hL_card, hcard48] at h; omega
  have ha2_L : a ^ 2 ∈ L := hQL (ha2.symm ▸ hiQ)
  have hcoset_G : ∀ x : G, x ∈ L ∨ x * a⁻¹ ∈ L := by
    intro x
    by_cases hxL : x ∈ L
    · exact Or.inl hxL
    · right
      have hcard_q : Fintype.card (G ⧸ L) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hL_idx
      have hne1_a : QuotientGroup.mk' L a ≠ 1 := fun h => ha_notL ((mk'_eq_one_iff L a).mp h)
      have hne1_x : QuotientGroup.mk' L x ≠ 1 := fun h => hxL ((mk'_eq_one_iff L x).mp h)
      have heq_q : QuotientGroup.mk' L x = QuotientGroup.mk' L a := by
        have h2 := Finset.card_eq_two.mp (show (Finset.univ : Finset (G ⧸ L)).card = 2 by
          rw [Finset.card_univ]; exact hcard_q)
        rcases h2 with ⟨u, v, huv, hset⟩
        have h1 : (1 : G ⧸ L) ∈ ({u, v} : Finset (G ⧸ L)) := hset ▸ Finset.mem_univ _
        have hx1 : QuotientGroup.mk' L x ∈ ({u, v} : Finset (G ⧸ L)) := hset ▸ Finset.mem_univ _
        have ha1 : QuotientGroup.mk' L a ∈ ({u, v} : Finset (G ⧸ L)) := hset ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hx1 ha1
        rcases h1 with rfl | rfl <;> rcases hx1 with hxa | hxa <;> rcases ha1 with haa | haa <;> simp_all
      rw [← mk'_eq_one_iff L, map_mul, map_inv, heq_q, mul_inv_cancel]
  -- Useful relations inside `Q`:
  have hi_inv : i⁻¹ = i * z := by
    calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
    _ = i * z := by rw [sq]; group
  have hj_inv : j⁻¹ = j * z := by
    calc j⁻¹ = j⁻¹ * j ^ 2 * z := by rw [hj2, mul_assoc, ← sq, hz2, mul_one]
    _ = j * z := by rw [sq]; group
  have hij_ji : j * i = i * j * z := by
    calc j * i = (j * i * j⁻¹) * j := by group
    _ = i⁻¹ * j := by rw [hjij]
    _ = i * z * j := by rw [hi_inv]
    _ = i * j * z := by rw [mul_assoc, ← hz_cent j, ← mul_assoc]
  have hi_conj_j : i * j * i⁻¹ = j⁻¹ := by
    calc i * j * i⁻¹ = i * (j * i⁻¹) := by group
    _ = i * (j * (i * z)) := by rw [hi_inv]
    _ = i * (i * j * z * z) := by rw [← mul_assoc j i z, hij_ji]
    _ = i ^ 2 * j * z ^ 2 := by rw [sq, sq]; group
    _ = z * j := by rw [hi2, hz2, mul_one]
    _ = j * z := (hz_cent j).symm
    _ = j⁻¹ := hj_inv.symm
  have hQ_list : ∀ x ∈ Q, x = 1 ∨ x = i ∨ x = z ∨ x = i⁻¹ ∨
      x = j ∨ x = j * i ∨ x = j * z ∨ x = j * i⁻¹ := by
    intro x hxQ
    have hzpow_i : ∀ m : ℤ, i ^ m = 1 ∨ i ^ m = i ∨ i ^ m = z ∨ i ^ m = i⁻¹ := by
      intro m
      have hm4 : i ^ m = i ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (i ^ (4 : ℤ)) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hi_ord, pow_orderOf_eq_one],
          one_zpow, one_mul]
      rw [hm4]
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      interval_cases (m % 4).toNat
      · left; simp
      · right; left; simp
      · right; right; left; exact hi2
      · right; right; right
        calc i ^ 3 = i ^ 2 * i := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
        _ = z * i := by rw [hi2]
        _ = i * z := (hz_cent i).symm
        _ = i⁻¹ := hi_inv.symm
    rcases hQ_cosets x hxQ with h1 | h2
    · rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨m, rfl⟩
      rcases hzpow_i m with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨m, hm⟩
      have hx_eq : x = j * i ^ m := by calc x = j * (j⁻¹ * x) := by group
        _ = j * i ^ m := by rw [← hm]
      rw [hx_eq]
      rcases hzpow_i m with h | h | h | h
      · rw [h, mul_one]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hc0_notQ : c0 ∉ Q := fun h => by
    have hd : orderOf (⟨c0, h⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
    have ho : orderOf (⟨c0, h⟩ : Q) = 3 := by rw [Subgroup.orderOf_mk, hc0_ord]
    rw [ho] at hd; exact absurd hd (by decide)
  have hL_cosets : ∀ x ∈ L, x ∈ Q ∨ c0⁻¹ * x ∈ Q ∨ (c0 ^ 2)⁻¹ * x ∈ Q := by
    intro x hxL
    have hidx : (Q.subgroupOf L).index = 3 := by
      have hm := Subgroup.card_mul_index (Q.subgroupOf L)
      have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
        rw [Nat.card_eq_fintype_card, ← hQ_card]
        exact Fintype.card_congr
          { toFun := fun u => ⟨u.1.1, u.2⟩
            invFun := fun u => ⟨⟨u.1, hQL u.2⟩, u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcQ, Nat.card_eq_fintype_card, hL_card] at hm; omega
    let qL := QuotientGroup.mk' (Q.subgroupOf L)
    let cL : L := ⟨c0, hc0L⟩
    have hcL_ord : orderOf (qL cL) = 3 := by
      have hd1 : orderOf (qL cL) ∣ 3 := by
        have h3 : cL ^ 3 = 1 := Subtype.ext (by change c0 ^ 3 = 1; rw [← hc0_ord, pow_orderOf_eq_one])
        exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h3, map_one])
      have hne1 : qL cL ≠ 1 := fun h => hc0_notQ ((mk'_eq_one_iff (Q.subgroupOf L) cL).mp h)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd1 with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1
      · exact h3
    have hgen : Subgroup.zpowers (qL cL) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hcL_ord]
      exact hidx.symm
    rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (qL ⟨x, hxL⟩)) with ⟨m, hm⟩
    have hm3 : (qL cL) ^ m = (qL cL) ^ (m % 3).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
      have hdiv := Int.mul_ediv_add_emod m 3
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (qL cL) ^ (3 : ℤ) = 1 by
        rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, ← hcL_ord, pow_orderOf_eq_one],
        one_zpow, one_mul]
    rw [hm3] at hm
    have hlt : (m % 3).toNat < 3 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 3); omega
    interval_cases h : (m % 3).toNat
    · left; rw [pow_zero] at hm; exact (mk'_eq_one_iff (Q.subgroupOf L) ⟨x, hxL⟩).mp hm.symm
    · right; left; rw [pow_one] at hm
      have h0 : qL (cL⁻¹ * ⟨x, hxL⟩) = 1 := by rw [map_mul, map_inv, ← hm, inv_mul_cancel]
      exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h0
    · right; right
      have h0 : qL ((cL ^ 2)⁻¹ * ⟨x, hxL⟩) = 1 := by rw [map_mul, map_inv, map_pow, ← hm, inv_mul_cancel]
      exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h0
  -- Prove `c0 * (i * j) * c0⁻¹ = i`:
  have hc0_ij_eq : c0 * (i * j) * c0⁻¹ = i := by
    calc c0 * (i * j) * c0⁻¹ = (c0 * i * c0⁻¹) * (c0 * j * c0⁻¹) := by group
    _ = j * (i * j) := by rw [hc0i, hc0j]
    _ = (j * i) * j := by group
    _ = (i * j * z) * j := by rw [hij_ji]
    _ = i * j * (z * j) := by group
    _ = i * j * (j * z) := by rw [hz_cent j]
    _ = i * j ^ 2 * z := by rw [sq]; group
    _ = i * z ^ 2 := by rw [hj2, sq]; group
    _ = i := by rw [hz2, mul_one]
  have hQ_ord4_6 : (Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4)).card = 6 := by
    have hne : ∀ x ∈ Q, orderOf x = 4 ↔ x ≠ 1 ∧ x ≠ z := by
      intro x hxQ
      rcases hQ_list x hxQ with rfl | rfl | hxz | rfl | rfl | rfl | rfl | rfl
      · simp [orderOf_one]
      · refine ⟨fun _ => ⟨fun h => by rw [h, orderOf_one] at hi_ord; omega,
          fun h => by rw [h] at hi_ord; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [hi_ord] at h2; exact absurd h2 (by decide)⟩, fun _ => hi_ord⟩
      · rw [hxz]
        constructor
        · intro h4; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
          rw [h4] at h2; exact absurd h2 (by decide)
        · intro h; exact absurd rfl h.2
      · rw [orderOf_inv, hi_ord]
        exact ⟨fun _ => ⟨fun h => by rw [inv_eq_one.mp h, orderOf_one] at hi_ord; omega,
          fun h => by have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [← h, orderOf_inv, hi_ord] at h2; exact absurd h2 (by decide)⟩,
          fun _ => rfl⟩
      · refine ⟨fun _ => ⟨fun h => by rw [h, orderOf_one] at hj_ord; omega,
          fun h => by rw [h] at hj_ord; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [hj_ord] at h2; exact absurd h2 (by decide)⟩, fun _ => hj_ord⟩
      · have ho : orderOf (j * i) = 4 := by
          have hsq : (j * i) ^ 2 = z := by
            rw [sq]; calc j * i * (j * i) = j * (i * j * i⁻¹) * i ^ 2 := by group
            _ = j * j⁻¹ * z := by rw [hi_conj_j, hi2]
            _ = z := by group
          have h4 : (j * i) ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hz2]
          have hd4 := orderOf_dvd_of_pow_eq_one h4
          have hne2 : (j * i) ^ 2 ≠ 1 := by rw [hsq]; exact hz_ne1
          have hle4 := Nat.le_of_dvd (by omega) hd4
          have hpos := orderOf_pos (j * i)
          by_contra hne4
          have hd2 : orderOf (j * i) ∣ 2 := by
            rcases (show orderOf (j * i) = 1 ∨ orderOf (j * i) = 2 ∨ orderOf (j * i) = 3 by omega) with
              h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd4; exact absurd hd4 (by decide)
          exact hne2 (orderOf_dvd_iff_pow_eq_one.mp hd2)
        refine ⟨fun _ => ⟨fun h => by rw [h, orderOf_one] at ho; omega,
          fun h => by rw [h] at ho; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [ho] at h2; exact absurd h2 (by decide)⟩, fun _ => ho⟩
      · have ho : orderOf (j * z) = 4 := by rw [← hj_inv, orderOf_inv, hj_ord]
        refine ⟨fun _ => ⟨fun h => by rw [h, orderOf_one] at ho; omega,
          fun h => by rw [h] at ho; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [ho] at h2; exact absurd h2 (by decide)⟩, fun _ => ho⟩
      · have ho : orderOf (j * i⁻¹) = 4 := by
          have hsq : (j * i⁻¹) ^ 2 = z := by
            rw [sq]; calc j * i⁻¹ * (j * i⁻¹) = (j * i * j⁻¹)⁻¹ * j ^ 2 * i⁻¹ := by group
            _ = i * z * i⁻¹ := by rw [hjij, inv_inv, hj2]
            _ = z := by rw [hz_cent i]; group
          have h4 : (j * i⁻¹) ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hz2]
          have hd4 := orderOf_dvd_of_pow_eq_one h4
          have hne2 : (j * i⁻¹) ^ 2 ≠ 1 := by rw [hsq]; exact hz_ne1
          have hle4 := Nat.le_of_dvd (by omega) hd4
          have hpos := orderOf_pos (j * i⁻¹)
          by_contra hne4
          have hd2 : orderOf (j * i⁻¹) ∣ 2 := by
            rcases (show orderOf (j * i⁻¹) = 1 ∨ orderOf (j * i⁻¹) = 2 ∨ orderOf (j * i⁻¹) = 3 by omega) with
              h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd4; exact absurd hd4 (by decide)
          exact hne2 (orderOf_dvd_iff_pow_eq_one.mp hd2)
        refine ⟨fun _ => ⟨fun h => by rw [h, orderOf_one] at ho; omega,
          fun h => by rw [h] at ho; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
                      rw [ho] at h2; exact absurd h2 (by decide)⟩, fun _ => ho⟩
    have heq : Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4) =
        (Finset.univ.filter (fun x : G => x ∈ Q)) \ {1, z} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hxQ, h4⟩; exact ⟨hxQ, (hne x hxQ).mp h4⟩
      · rintro ⟨hxQ, hne1, hnez⟩; exact ⟨hxQ, (hne x hxQ).mpr ⟨hne1, hnez⟩⟩
    rw [heq]
    have hsub : ({1, z} : Finset G) ⊆ Finset.univ.filter (fun x : G => x ∈ Q) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl
      · exact Q.one_mem
      · exact hi2 ▸ pow_mem hiQ 2
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    have hp := Finset.card_pair hz_ne1.symm
    have hQ_fin : (Finset.univ.filter (fun x : G => x ∈ Q)).card = 8 := by
      rw [← Fintype.card_subtype]; exact hQ_card
    omega
  have hNL_i : ∀ x ∈ L, x * i * x⁻¹ ∈ Subgroup.zpowers i → x ∈ Q := by
    intro x hxL hxi
    rcases hL_cosets x hxL with hxQ | h1 | h2
    · exact hxQ
    · exfalso
      let q := c0⁻¹ * x
      have hqQ : q ∈ Q := h1
      have hx_eq : x = c0 * q := by dsimp [q]; group
      have hqi : q * i * q⁻¹ = i ∨ q * i * q⁻¹ = i⁻¹ := by
        rcases hQ_cosets q hqQ with h | h
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩; left; rw [← hm]; group
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
          have hq_eq : q = j * i ^ m := by calc q = j * (j⁻¹ * q) := by group
            _ = j * i ^ m := by rw [← hm]
          right; rw [hq_eq]; calc j * i ^ m * i * (j * i ^ m)⁻¹ = j * (i ^ m * i * (i ^ m)⁻¹) * j⁻¹ := by group
          _ = j * i * j⁻¹ := by congr 2; group
          _ = i⁻¹ := hjij
      have hc_img : x * i * x⁻¹ = j ∨ x * i * x⁻¹ = j⁻¹ := by
        rw [hx_eq]
        rcases hqi with h | h
        · left; calc c0 * q * i * (c0 * q)⁻¹ = c0 * (q * i * q⁻¹) * c0⁻¹ := by group
          _ = c0 * i * c0⁻¹ := by rw [h]
          _ = j := hc0i
        · right; calc c0 * q * i * (c0 * q)⁻¹ = c0 * (q * i * q⁻¹) * c0⁻¹ := by group
          _ = c0 * i⁻¹ * c0⁻¹ := by rw [h]
          _ = (c0 * i * c0⁻¹)⁻¹ := map_inv (MulAut.conj c0) i
          _ = j⁻¹ := by rw [hc0i]
      rcases hc_img with h | h
      · exact hj_not (h ▸ hxi)
      · exact hj_not (inv_inv j ▸ inv_mem (h ▸ hxi))
    · exfalso
      let q := (c0 ^ 2)⁻¹ * x
      have hqQ : q ∈ Q := h2
      have hx_eq : x = c0 ^ 2 * q := by dsimp [q]; group
      have hqi : q * i * q⁻¹ = i ∨ q * i * q⁻¹ = i⁻¹ := by
        rcases hQ_cosets q hqQ with h | h
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩; left; rw [← hm]; group
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
          have hq_eq : q = j * i ^ m := by calc q = j * (j⁻¹ * q) := by group
            _ = j * i ^ m := by rw [← hm]
          right; rw [hq_eq]; calc j * i ^ m * i * (j * i ^ m)⁻¹ = j * (i ^ m * i * (i ^ m)⁻¹) * j⁻¹ := by group
          _ = j * i * j⁻¹ := by congr 2; group
          _ = i⁻¹ := hjij
      have hc2i : c0 ^ 2 * i * (c0 ^ 2)⁻¹ = i * j := by
        calc c0 ^ 2 * i * (c0 ^ 2)⁻¹ = c0 * (c0 * i * c0⁻¹) * c0⁻¹ := by rw [sq]; group
        _ = c0 * j * c0⁻¹ := by rw [hc0i]
        _ = i * j := hc0j
      have hc_img : x * i * x⁻¹ = i * j ∨ x * i * x⁻¹ = (i * j)⁻¹ := by
        rw [hx_eq]
        rcases hqi with h | h
        · left; calc c0 ^ 2 * q * i * (c0 ^ 2 * q)⁻¹ = c0 ^ 2 * (q * i * q⁻¹) * (c0 ^ 2)⁻¹ := by group
          _ = c0 ^ 2 * i * (c0 ^ 2)⁻¹ := by rw [h]
          _ = i * j := hc2i
        · right; calc c0 ^ 2 * q * i * (c0 ^ 2 * q)⁻¹ = c0 ^ 2 * (q * i * q⁻¹) * (c0 ^ 2)⁻¹ := by group
          _ = c0 ^ 2 * i⁻¹ * (c0 ^ 2)⁻¹ := by rw [h]
          _ = (c0 ^ 2 * i * (c0 ^ 2)⁻¹)⁻¹ := map_inv (MulAut.conj (c0 ^ 2)) i
          _ = (i * j)⁻¹ := by rw [hc2i]
      have hij_not : i * j ∉ Subgroup.zpowers i := fun h =>
        hj_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i)) h; simpa using this)
      rcases hc_img with h | h
      · exact hij_not (h ▸ hxi)
      · exact hij_not (inv_inv (i * j) ▸ inv_mem (h ▸ hxi))
  have hNG_a : ∀ q : G, q * a * q⁻¹ ∈ Subgroup.zpowers a → q ∈ Q ∨ q * a⁻¹ ∈ Q := by
    intro q hqa
    have hqi : q * i * q⁻¹ ∈ Subgroup.zpowers i := by
      rcases Subgroup.mem_zpowers_iff.mp hqa with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc i ^ m = (a ^ 2) ^ m := by rw [ha2]
      _ = (a ^ m) ^ 2 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = (q * a * q⁻¹) ^ 2 := by rw [hm]
      _ = q * a ^ 2 * q⁻¹ := by rw [sq, sq]; group
      _ = q * i * q⁻¹ := by rw [ha2]
    rcases hcoset_G q with hqL | hqaL
    · left; exact hNL_i q hqL hqi
    · right
      apply hNL_i (q * a⁻¹) hqaL
      have ha_comm_i : a⁻¹ * i * a = i := by rw [← ha2]; group
      have h1 : (q * a⁻¹) * i * (q * a⁻¹)⁻¹ = q * i * q⁻¹ := by
        calc (q * a⁻¹) * i * (q * a⁻¹)⁻¹ = q * (a⁻¹ * i * a) * q⁻¹ := by group
        _ = q * i * q⁻¹ := by rw [ha_comm_i]
      rwa [h1]
  have hQa_conj : ∀ q : G, (q ∈ Q ∨ q * a⁻¹ ∈ Q) → q * a * q⁻¹ = a ∨ q * a * q⁻¹ = a⁻¹ := by
    intro q hq
    have hQ_only : ∀ u ∈ Q, u * a * u⁻¹ = a ∨ u * a * u⁻¹ = a⁻¹ := by
      intro u huQ
      rcases hQ_cosets u huQ with h | h
      · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
        left; rw [← ha2]
        have : (a ^ 2) ^ m = a ^ (2 * m) := by
          rw [← zpow_natCast, ← zpow_mul]; rfl
        rw [this]; group
      · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
        have hu_eq : u = j * i ^ m := by calc u = j * (j⁻¹ * u) := by group
          _ = j * i ^ m := by rw [← hm]
        right; rw [hu_eq]
        have him_a : i ^ m * a * (i ^ m)⁻¹ = a := by
          rw [← ha2, ← zpow_natCast, ← zpow_mul]; group
        calc j * i ^ m * a * (j * i ^ m)⁻¹ = j * (i ^ m * a * (i ^ m)⁻¹) * j⁻¹ := by group
        _ = j * a * j⁻¹ := by rw [him_a]
        _ = a⁻¹ := hja
    rcases hq with hqQ | hqaQ
    · exact hQ_only q hqQ
    · have h1 := hQ_only (q * a⁻¹) hqaQ
      have heq : (q * a⁻¹) * a * (q * a⁻¹)⁻¹ = q * a * q⁻¹ := by group
      rwa [heq] at h1
  have hC_a : ∀ q : G, q * a * q⁻¹ = a → q ∈ Subgroup.zpowers a := by
    intro q hqa
    have hq_Qa := hNG_a q (hqa.symm ▸ Subgroup.mem_zpowers a)
    have hQ_fix : ∀ u ∈ Q, u * a * u⁻¹ = a → u ∈ Subgroup.zpowers a := by
      intro u huQ hua
      rcases hQ_cosets u huQ with h | h
      · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
        refine ⟨2 * m, ?_⟩; rw [← ha2, ← zpow_natCast, ← zpow_mul]; rfl
      · exfalso
        rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
        have hu_eq : u = j * i ^ m := by calc u = j * (j⁻¹ * u) := by group
          _ = j * i ^ m := by rw [← hm]
        have him_a : i ^ m * a * (i ^ m)⁻¹ = a := by
          rw [← ha2, ← zpow_natCast, ← zpow_mul]; group
        have hinv : u * a * u⁻¹ = a⁻¹ := by
          rw [hu_eq]; calc j * i ^ m * a * (j * i ^ m)⁻¹ = j * (i ^ m * a * (i ^ m)⁻¹) * j⁻¹ := by group
          _ = j * a * j⁻¹ := by rw [him_a]
          _ = a⁻¹ := hja
        have ha2_eq1 : a ^ 2 = 1 := by
          have : a = a⁻¹ := hua.symm.trans hinv
          calc a ^ 2 = a * a := sq a
          _ = a * a⁻¹ := by rw [← this]
          _ = 1 := mul_inv_cancel a
        have hd2 : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one ha2_eq1
        rw [ha_ord] at hd2; exact absurd hd2 (by decide)
    rcases hq_Qa with hqQ | hqaQ
    · exact hQ_fix q hqQ hqa
    · have hmem : q * a⁻¹ ∈ Subgroup.zpowers a := hQ_fix (q * a⁻¹) hqaQ (by
        calc (q * a⁻¹) * a * (q * a⁻¹)⁻¹ = q * a * q⁻¹ := by group
        _ = a := hqa)
      have h2 := mul_mem hmem (Subgroup.mem_zpowers a)
      simpa using h2
  have hCl_a : ∀ (q : G) (k : ℕ), q * a * q⁻¹ = a ^ k → k % 8 = 1 ∨ k % 8 = 7 := by
    intro q k hqk
    have hq_Qa := hNG_a q (hqk.symm ▸ ⟨(k : ℤ), by simp⟩)
    rcases hQa_conj q hq_Qa with h1 | hinv
    · left
      have hmod := pow_inj_mod.mp ((hqk.symm.trans h1).trans (pow_one a).symm)
      rw [ha_ord] at hmod; exact hmod
    · right
      have ha7 : a⁻¹ = a ^ 7 := by
        calc a⁻¹ = a⁻¹ * a ^ 8 := by rw [← ha_ord, pow_orderOf_eq_one, mul_one]
        _ = a ^ 7 := by rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]; group
      have hmod := pow_inj_mod.mp ((hqk.symm.trans hinv).trans ha7)
      rw [ha_ord] at hmod; exact hmod
  have haj_sq : (a * j) ^ 2 = z := by
    rw [sq]; calc a * j * (a * j) = a * (j * a * j⁻¹) * j ^ 2 := by group
    _ = a * a⁻¹ * z := by rw [hja, hj2]
    _ = z := by group
  have haj_ord : orderOf (a * j) = 4 := by
    have h4 : (a * j) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, haj_sq, hz2]
    have hd4 := orderOf_dvd_of_pow_eq_one h4
    have hle4 := Nat.le_of_dvd (by omega) hd4
    have hpos := orderOf_pos (a * j)
    by_contra hne4
    have hd2 : orderOf (a * j) ∣ 2 := by
      rcases (show orderOf (a * j) = 1 ∨ orderOf (a * j) = 2 ∨ orderOf (a * j) = 3 by omega) with
        h1 | h2 | h3
      · rw [h1]; exact one_dvd 2
      · rw [h2]
      · rw [h3] at hd4; exact absurd hd4 (by decide)
    exact hz_ne1 (haj_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
  have hi_aj : i * (a * j) * i⁻¹ = (a * j)⁻¹ := by
    have ha_comm_i : i * a * i⁻¹ = a := by rw [← ha2]; group
    calc i * (a * j) * i⁻¹ = (i * a * i⁻¹) * (i * j * i⁻¹) := by group
    _ = a * j⁻¹ := by rw [ha_comm_i, hi_conj_j]
    _ = a * (j * z) := by rw [hj_inv]
    _ = (a * j) * z := by group
    _ = (a * j)⁻¹ * (a * j) ^ 2 * z := by rw [sq]; group
    _ = (a * j)⁻¹ * z ^ 2 := by rw [haj_sq, sq]; group
    _ = (a * j)⁻¹ := by rw [hz2, mul_one]
  have haj_i : (a * j) * i * (a * j)⁻¹ = i⁻¹ := by
    calc a * j * i * (a * j)⁻¹ = a * (j * i * j⁻¹) * a⁻¹ := by group
    _ = a * i⁻¹ * a⁻¹ := by rw [hjij]
    _ = i⁻¹ := by rw [← ha2]; group
  have haj_j : (a * j) * j * (a * j)⁻¹ = i * j := by
    have hjainv : j * a⁻¹ * j⁻¹ = a := by
      calc j * a⁻¹ * j⁻¹ = (j * a * j⁻¹)⁻¹ := by group
      _ = a := by rw [hja, inv_inv]
    calc a * j * j * (a * j)⁻¹ = a * (j * a⁻¹ * j⁻¹) * j := by group
    _ = a * a * j := by rw [hjainv]
    _ = i * j := by rw [← sq, ha2]
  have haj_ij : (a * j) * (i * j) * (a * j)⁻¹ = j := by
    calc (a * j) * (i * j) * (a * j)⁻¹ = ((a * j) * i * (a * j)⁻¹) * ((a * j) * j * (a * j)⁻¹) := by group
    _ = i⁻¹ * (i * j) := by rw [haj_i, haj_j]
    _ = j := by group
  have hN_aj : ∀ q : G, q ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) →
      q ∈ Subgroup.zpowers (a * j) ∨ i⁻¹ * q ∈ Subgroup.zpowers (a * j) := by
    intro q hqN
    have haj3 : (a * j) ^ 3 = (a * j)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show (3 + 1 : ℕ) = 4 by rfl, ← haj_ord, pow_orderOf_eq_one])
    have hinv_aj : (a * j)⁻¹ = a * j * z := by
      calc (a * j)⁻¹ = (a * j)⁻¹ * (a * j) ^ 2 * z := by rw [haj_sq, mul_assoc, ← sq, hz2, mul_one]
      _ = a * j * z := by rw [sq]; group
    have hq_aj : q * (a * j) * q⁻¹ = a * j ∨ q * (a * j) * q⁻¹ = (a * j)⁻¹ := by
      have hmem : q * (a * j) * q⁻¹ ∈ Subgroup.zpowers (a * j) :=
        (Subgroup.mem_normalizer_iff.mp hqN (a * j)).mp (Subgroup.mem_zpowers _)
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hm4 : (a * j) ^ m = (a * j) ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show ((a * j) ^ (4 : ℤ)) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← haj_ord, pow_orderOf_eq_one],
          one_zpow, one_mul]
      rw [hm4] at hm
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      have hord_eq : orderOf (q * (a * j) * q⁻¹) = 4 := by rw [orderOf_conj_eq, haj_ord]
      interval_cases h : (m % 4).toNat
      · rw [pow_zero] at hm; rw [← hm, orderOf_one] at hord_eq; omega
      · left; rw [pow_one] at hm; exact hm.symm
      · exfalso; rw [haj_sq] at hm
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [← hm] at hord_eq; rw [hord_eq] at h2; exact absurd h2 (by decide)
      · right; rw [← hm, haj3]
    have hq_norm_i : q * i * q⁻¹ ∈ Subgroup.zpowers i := by
      have hqiQ : q * i * q⁻¹ ∈ Q := hQ_norm.conj_mem i hiQ q
      have hqi_ord : orderOf (q * i * q⁻¹) = 4 := by rw [orderOf_conj_eq, hi_ord]
      have hact : (a * j) * (q * i * q⁻¹) * (a * j)⁻¹ = (q * i * q⁻¹)⁻¹ := by
        have h1 : (q * (a * j) * q⁻¹) * (q * i * q⁻¹) * (q * (a * j) * q⁻¹)⁻¹ = (q * i * q⁻¹)⁻¹ := by
          calc (q * (a * j) * q⁻¹) * (q * i * q⁻¹) * (q * (a * j) * q⁻¹)⁻¹
              = q * ((a * j) * i * (a * j)⁻¹) * q⁻¹ := by group
          _ = q * i⁻¹ * q⁻¹ := by rw [haj_i]
          _ = (q * i * q⁻¹)⁻¹ := by group
        rcases hq_aj with h | h
        · rwa [h] at h1
        · rw [h] at h1
          have hinv_eq : (a * j)⁻¹ * (q * i * q⁻¹) * ((a * j)⁻¹)⁻¹ =
              (a * j) * (q * i * q⁻¹) * (a * j)⁻¹ := by
            calc (a * j)⁻¹ * (q * i * q⁻¹) * ((a * j)⁻¹)⁻¹
                = a * j * z * (q * i * q⁻¹) * (a * j) := by rw [inv_inv, hinv_aj]
            _ = a * j * (q * i * q⁻¹) * z * (a * j) := by rw [mul_assoc (a * j) z, ← hz_cent (q * i * q⁻¹)]; group
            _ = a * j * (q * i * q⁻¹) * (a * j * z) := by rw [mul_assoc _ z (a * j), ← hz_cent (a * j)]
            _ = a * j * (q * i * q⁻¹) * (a * j)⁻¹ := by rw [← hinv_aj]
          rwa [← hinv_eq]
      rcases hQ_list (q * i * q⁻¹) hqiQ with h | h | h | h | h | h | h | h
      · rw [h, orderOf_one] at hqi_ord; omega
      · exact h.symm ▸ Subgroup.mem_zpowers i
      · exfalso; have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [h] at hqi_ord; rw [hqi_ord] at h2; exact absurd h2 (by decide)
      · exact h.symm ▸ inv_mem (Subgroup.mem_zpowers i)
      · exfalso; rw [h, haj_j] at hact
        have hi_eq : i = z := by
          have : i * j = j * z := hact.trans hj_inv
          calc i = (i * j) * j⁻¹ := by group
          _ = (j * z) * j⁻¹ := by rw [this]
          _ = z := by rw [hz_cent j]; group
        rw [hi_eq] at hi_ord
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [hi_ord] at h2; exact absurd h2 (by decide)
      · exfalso
        have hj_ji : (a * j) * (j * i) * (a * j)⁻¹ = j * z := by
          calc (a * j) * (j * i) * (a * j)⁻¹ = ((a * j) * j * (a * j)⁻¹) * ((a * j) * i * (a * j)⁻¹) := by group
          _ = (i * j) * i⁻¹ := by rw [haj_j, haj_i]
          _ = j⁻¹ := hi_conj_j
          _ = j * z := hj_inv
        rw [h, hj_ji] at hact
        have hi_eq : i = z := by
          have h1 : j * z = (i * z) * (j * z) := by
            calc j * z = (j * i)⁻¹ := hact
            _ = i⁻¹ * j⁻¹ := mul_inv_rev j i
            _ = (i * z) * (j * z) := by rw [hi_inv, hj_inv]
          have h2 : 1 = i * z := by
            calc 1 = (j * z) * (j * z)⁻¹ := (mul_inv_cancel _).symm
            _ = (i * z) * (j * z) * (j * z)⁻¹ := by rw [← h1]
            _ = i * z := by group
          calc i = i * z * z := by rw [mul_assoc, ← sq, hz2, mul_one]
          _ = z := by rw [← h2, one_mul]
        rw [hi_eq] at hi_ord
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [hi_ord] at h2; exact absurd h2 (by decide)
      · exfalso
        have h_jz : (a * j) * (j * z) * (a * j)⁻¹ = i * j * z := by
          calc (a * j) * (j * z) * (a * j)⁻¹ = ((a * j) * j * (a * j)⁻¹) * ((a * j) * z * (a * j)⁻¹) := by group
          _ = (i * j) * z := by rw [haj_j, hz_cent (a * j)]; group
        rw [h, h_jz, ← hj_inv, inv_inv] at hact
        have : i = z := by
          calc i = (i * j * z) * z * j⁻¹ := by rw [mul_assoc (i * j), ← sq, hz2, mul_one]; group
          _ = j * z * j⁻¹ := by rw [hact]
          _ = z := by rw [hz_cent j]; group
        rw [this] at hi_ord
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [hi_ord] at h2; exact absurd h2 (by decide)
      · exfalso
        have h_jiinv : (a * j) * (j * i⁻¹) * (a * j)⁻¹ = j := by
          calc (a * j) * (j * i⁻¹) * (a * j)⁻¹
              = ((a * j) * j * (a * j)⁻¹) * ((a * j) * i * (a * j)⁻¹)⁻¹ := by group
          _ = i * j * i := by rw [haj_j, haj_i, inv_inv]
          _ = (i * j * i⁻¹) * i ^ 2 := by rw [sq]; group
          _ = j⁻¹ * z := by rw [hi_conj_j, hi2]
          _ = j * z ^ 2 := by rw [hj_inv, sq]; group
          _ = j := by rw [hz2, mul_one]
        rw [h, h_jiinv] at hact
        have : i = z := by
          have h1 : j = i * j⁻¹ := by
            have : (j * i⁻¹)⁻¹ = i * j⁻¹ := by rw [mul_inv_rev, inv_inv]
            rwa [this] at hact
          calc i = (i * j⁻¹) * j := by group
          _ = j * j := by rw [← h1]
          _ = z := by rw [← sq, hj2]
        rw [this] at hi_ord
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [hi_ord] at h2; exact absurd h2 (by decide)
    have hq_Qa : q ∈ Q ∨ q * (a * j)⁻¹ ∈ Q := by
      rcases hcoset_G q with hqL | hqaL
      · left; exact hNL_i q hqL hq_norm_i
      · right
        have h1 : q * a⁻¹ ∈ Q := hNL_i (q * a⁻¹) hqaL (by
          have ha_i : a⁻¹ * i * a = i := by rw [← ha2]; group
          have h2 : (q * a⁻¹) * i * (q * a⁻¹)⁻¹ = q * i * q⁻¹ := by
            calc (q * a⁻¹) * i * (q * a⁻¹)⁻¹ = q * (a⁻¹ * i * a) * q⁻¹ := by group
            _ = q * i * q⁻¹ := by rw [ha_i]
          rwa [h2])
        have h2 : q * (a * j)⁻¹ = (q * a⁻¹) * (a * j⁻¹ * a⁻¹) := by group
        rw [h2]; exact Q.mul_mem h1 (hQ_norm.conj_mem j⁻¹ (inv_mem hjQ) a)
    have hj_not_N : j ∉ Subgroup.normalizer (Subgroup.zpowers (a * j)) := by
      intro hjN
      have hjj : j * (a * j) * j⁻¹ = a⁻¹ * j := by
        calc j * (a * j) * j⁻¹ = (j * a * j⁻¹) * j := by group
        _ = a⁻¹ * j := by rw [hja]
      have hmem : a⁻¹ * j ∈ Subgroup.zpowers (a * j) :=
        hjj ▸ (Subgroup.mem_normalizer_iff.mp hjN (a * j)).mp (Subgroup.mem_zpowers _)
      have h1 : a⁻¹ * j = a * j ∨ a⁻¹ * j = (a * j)⁻¹ := by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
        have hm4 : (a * j) ^ m = (a * j) ^ (m % 4).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
          have hdiv := Int.mul_ediv_add_emod m 4
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show ((a * j) ^ (4 : ℤ)) = 1 by
            rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← haj_ord, pow_orderOf_eq_one],
            one_zpow, one_mul]
        rw [hm4] at hm
        have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
        have ho : orderOf (a⁻¹ * j) = 4 := by rw [← hjj, orderOf_conj_eq, haj_ord]
        interval_cases h : (m % 4).toNat
        · rw [pow_zero] at hm; rw [← hm, orderOf_one] at ho; omega
        · left; rw [pow_one] at hm; exact hm.symm
        · exfalso; rw [haj_sq] at hm
          have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
          rw [← hm] at ho; rw [ho] at h2; exact absurd h2 (by decide)
        · right; rw [← hm, haj3]
      rcases h1 with h | h
      · have ha_sq1 : a ^ 2 = 1 := by
          have h2 : a⁻¹ = a := mul_right_cancel h
          calc a ^ 2 = a * a := sq a
          _ = a * a⁻¹ := by rw [h2]
          _ = 1 := mul_inv_cancel a
        have hd2 : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one ha_sq1
        rw [ha_ord] at hd2; exact absurd hd2 (by decide)
      · rw [hinv_aj] at h
        have hi_z : i = z := by
          have h2 : a⁻¹ * j = (a * z) * j := by rw [h, mul_assoc a j z, hz_cent j, ← mul_assoc]
          have h3 : a⁻¹ = a * z := mul_right_cancel h2
          calc i = a ^ 2 := ha2.symm
          _ = a * a := sq a
          _ = a * (a⁻¹ * z) := by rw [h3, mul_assoc a z z, ← sq z, hz2, mul_one]
          _ = z := by group
        rw [hi_z] at hi_ord
        have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
        rw [hi_ord] at h2; exact absurd h2 (by decide)
    have hiN : i ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers (a * j) : Set G)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨-m, ?_⟩
      calc (a * j) ^ (-m) = ((a * j)⁻¹) ^ m := by rw [zpow_neg, inv_zpow]
      _ = (i * (a * j) * i⁻¹) ^ m := by rw [hi_aj]
      _ = i * (a * j) ^ m * i⁻¹ := (map_zpow (MulAut.conj i) (a * j) m).symm
    have hzN : z ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers (a * j) : Set G)) ?_
      rintro w ⟨m, rfl⟩
      exact ⟨m, by rw [← hz_cent ((a * j) ^ m)]; group⟩
    have hQ_check : ∀ u ∈ Q, u ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) →
        u = 1 ∨ u = i ∨ u = z ∨ u = i⁻¹ := by
      intro u huQ huN
      rcases hQ_list u huQ with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ huN) hj_not_N
      · have h1 := mul_mem (h ▸ huN) (inv_mem hiN); rw [mul_inv_cancel_right] at h1; exact absurd h1 hj_not_N
      · have h1 := mul_mem (h ▸ huN) (inv_mem hzN); rw [mul_inv_cancel_right] at h1; exact absurd h1 hj_not_N
      · have h1 := mul_mem (h ▸ huN) hiN; rw [inv_mul_cancel_right] at h1; exact absurd h1 hj_not_N
    have haj_in_N : a * j ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) :=
      Subgroup.le_normalizer (Subgroup.mem_zpowers (a * j))
    have hz_in_aj : z ∈ Subgroup.zpowers (a * j) :=
      ⟨(2 : ℤ), by change (a * j) ^ (2 : ℤ) = z; rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, haj_sq]⟩
    have hi_inv_sq : i⁻¹ * i⁻¹ = z := by
      rw [← mul_inv_rev, ← sq, hi2]
      calc z⁻¹ = z⁻¹ * z ^ 2 := by rw [hz2, mul_one]
      _ = z := by rw [sq]; group
    rcases hq_Qa with hqQ | hqajQ
    · rcases hQ_check q hqQ hqN with h | h | h | h
      · left; rw [h]; exact one_mem _
      · right; rw [h, inv_mul_cancel]; exact one_mem _
      · left; rw [h]; exact hz_in_aj
      · right; rw [h, hi_inv_sq]
        exact hz_in_aj
    · rcases hQ_check (q * (a * j)⁻¹) hqajQ (mul_mem hqN (inv_mem haj_in_N)) with h | h | h | h
      · left; have : q = a * j := mul_inv_eq_one.mp h; rw [this]; exact Subgroup.mem_zpowers _
      · right
        have hq_eq : q = i * (a * j) := eq_mul_of_mul_inv_eq h
        rw [hq_eq, inv_mul_cancel_left]; exact Subgroup.mem_zpowers _
      · left
        have hq_eq : q = z * (a * j) := eq_mul_of_mul_inv_eq h
        rw [hq_eq]; exact mul_mem hz_in_aj (Subgroup.mem_zpowers _)
      · right
        have hq_eq : q = i⁻¹ * (a * j) := eq_mul_of_mul_inv_eq h
        rw [hq_eq, ← mul_assoc, hi_inv_sq]
        exact mul_mem hz_in_aj (Subgroup.mem_zpowers _)
  -- Prove `∀ x ∈ L, orderOf x = 4 → x ∈ Q`:
  have hL_ord4_Q : ∀ x ∈ L, orderOf x = 4 → x ∈ Q := by
    intro x hxL hx4
    have hq3 : (QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩) ^ 3 = 1 := by
      have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
        have hm := Subgroup.card_mul_index (Q.subgroupOf L)
        have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
          rw [Nat.card_eq_fintype_card, ← hQ_card]
          exact Fintype.card_congr
            { toFun := fun u => ⟨u.1.1, u.2⟩
              invFun := fun u => ⟨⟨u.1, hQL u.2⟩, u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
        rw [← Nat.card_eq_fintype_card]; omega
      have hd := orderOf_dvd_card (x := QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩)
      rw [hidx] at hd; exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hq4 : (QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩) ^ 4 = 1 := by
      rw [← map_pow]
      have h1 : (⟨x, hxL⟩ : L) ^ 4 = 1 := Subtype.ext (by change x ^ 4 = 1; rw [← hx4, pow_orderOf_eq_one])
      rw [h1, map_one]
    have hq1 : QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩ = 1 := by
      calc QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩
          = (QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩) ^ 4 *
              ((QuotientGroup.mk' (Q.subgroupOf L) ⟨x, hxL⟩) ^ 3)⁻¹ := by group
      _ = 1 := by rw [hq4, hq3]; group
    exact (mk'_eq_one_iff (Q.subgroupOf L) ⟨x, hxL⟩).mp hq1
  have hGL_ord4_le12 : (Finset.univ.filter (fun x : G => x ∉ L ∧ orderOf x = 4)).card ≤ 12 := by
    let S8_0 : Finset G := {a, a ^ 3, a ^ 5, a ^ 7}
    have ha_pows_ord : ∀ x ∈ S8_0, orderOf x = 8 ∧ x ∉ L := by
      intro x hx
      simp only [S8_0, Finset.mem_insert, Finset.mem_singleton] at hx
      have hodd_notL : ∀ m : ℕ, Odd m → a ^ m ∉ L := by
        rintro m ⟨r, rfl⟩ hmL
        have h2r : a ^ (2 * r) ∈ L := by rw [pow_mul]; exact pow_mem ha2_L r
        have : a ∈ L := by
          have h1 := L.mul_mem (L.inv_mem h2r) hmL
          rwa [pow_add, pow_one, inv_mul_cancel_left] at h1
        exact ha_notL this
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ha_ord, ha_notL⟩
      · exact ⟨by rw [orderOf_pow_eq_of_coprime a (by rw [ha_ord]; decide), ha_ord], hodd_notL 3 ⟨1, rfl⟩⟩
      · exact ⟨by rw [orderOf_pow_eq_of_coprime a (by rw [ha_ord]; decide), ha_ord], hodd_notL 5 ⟨2, rfl⟩⟩
      · exact ⟨by rw [orderOf_pow_eq_of_coprime a (by rw [ha_ord]; decide), ha_ord], hodd_notL 7 ⟨3, rfl⟩⟩
    have hS8_0_card : S8_0.card = 4 := by
      have hne : ∀ m n : ℕ, m < 8 → n < 8 → m ≠ n → a ^ m ≠ a ^ n := by
        intro m n hm hn hmn heq
        have h1 := pow_inj_mod.mp heq
        rw [ha_ord, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h1; exact hmn h1
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne 5 7 (by omega) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 3 5 (by omega) (by omega) (by omega), hne 3 7 (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · simpa using hne 1 3 (by omega) (by omega) (by omega)
        · simpa using hne 1 5 (by omega) (by omega) (by omega)
        · simpa using hne 1 7 (by omega) (by omega) (by omega)
    let conjS (r : ℕ) : Finset G := S8_0.image (fun x => c0 ^ r * x * (c0 ^ r)⁻¹)
    have hdisj : ∀ r1 r2 : ℕ, r1 < 3 → r2 < 3 → r1 ≠ r2 → Disjoint (conjS r1) (conjS r2) := by
      intro r1 r2 hr1 hr2 hne
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, heq⟩
      have hx_sq : ∀ x ∈ S8_0, x ^ 2 = i ∨ x ^ 2 = i⁻¹ := by
        intro x hx; simp only [S8_0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · left; exact ha2
        · right; calc (a ^ 3) ^ 2 = (a ^ 2) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
          _ = i ^ 3 := by rw [ha2]
          _ = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = i⁻¹ := by rw [← hi_ord, pow_orderOf_eq_one, one_mul]
        · left; calc (a ^ 5) ^ 2 = (a ^ 2) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
          _ = i ^ 4 * i := by rw [ha2, show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one]
          _ = i := by rw [← hi_ord, pow_orderOf_eq_one, one_mul]
        · right; calc (a ^ 7) ^ 2 = (a ^ 2) ^ 7 := by rw [← pow_mul, mul_comm, pow_mul]
          _ = i ^ 4 * i ^ 3 := by rw [ha2, show (7 : ℕ) = 4 + 3 by rfl, pow_add]
          _ = i ^ 3 := by rw [← hi_ord, pow_orderOf_eq_one, one_mul]
          _ = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = i⁻¹ := by rw [← hi_ord, pow_orderOf_eq_one, one_mul]
      have hsq_eq : c0 ^ r1 * x1 ^ 2 * (c0 ^ r1)⁻¹ = c0 ^ r2 * x2 ^ 2 * (c0 ^ r2)⁻¹ := by
        have h := congrArg (fun u => u ^ 2) heq
        rw [conj_pow (c0 ^ r1), conj_pow (c0 ^ r2)]
        exact h.symm
      have hshift : (c0 ^ r2)⁻¹ * c0 ^ r1 ∈ Subgroup.normalizer (Subgroup.zpowers i) := by
        have h1 : ((c0 ^ r2)⁻¹ * c0 ^ r1) * x1 ^ 2 * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹ = x2 ^ 2 := by
          calc ((c0 ^ r2)⁻¹ * c0 ^ r1) * x1 ^ 2 * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹
              = (c0 ^ r2)⁻¹ * (c0 ^ r1 * x1 ^ 2 * (c0 ^ r1)⁻¹) * c0 ^ r2 := by group
          _ = (c0 ^ r2)⁻¹ * (c0 ^ r2 * x2 ^ 2 * (c0 ^ r2)⁻¹) * c0 ^ r2 := by rw [hsq_eq]
          _ = x2 ^ 2 := by group
        have hi_mem : ((c0 ^ r2)⁻¹ * c0 ^ r1) * i * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹ ∈ Subgroup.zpowers i := by
          rcases hx_sq x1 hx1 with h1a | h1b <;> rcases hx_sq x2 hx2 with h2a | h2b
          · rw [h1a, h2a] at h1; exact h1.symm ▸ Subgroup.mem_zpowers i
          · rw [h1a, h2b] at h1; exact h1.symm ▸ inv_mem (Subgroup.mem_zpowers i)
          · rw [h1b, h2a] at h1
            have hinv := congrArg Inv.inv h1
            simp only [mul_inv_rev, inv_inv] at hinv
            have h1' : ((c0 ^ r2)⁻¹ * c0 ^ r1) * i * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹ = i⁻¹ := by
              calc ((c0 ^ r2)⁻¹ * c0 ^ r1) * i * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹
                  = (((c0 ^ r2)⁻¹ * c0 ^ r1) * i⁻¹ * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹)⁻¹ := by group
              _ = i⁻¹ := by rw [h1]
            exact h1'.symm ▸ inv_mem (Subgroup.mem_zpowers i)
          · rw [h1b, h2b] at h1
            have h1' : ((c0 ^ r2)⁻¹ * c0 ^ r1) * i * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹ = i := by
              calc ((c0 ^ r2)⁻¹ * c0 ^ r1) * i * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹
                  = (((c0 ^ r2)⁻¹ * c0 ^ r1) * i⁻¹ * ((c0 ^ r2)⁻¹ * c0 ^ r1)⁻¹)⁻¹ := by group
              _ = i := by rw [h1, inv_inv]
            exact h1'.symm ▸ Subgroup.mem_zpowers i
        exact Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers i : Set G)) fun w hw => by
          rcases Subgroup.mem_zpowers_iff.mp hw with ⟨m, rfl⟩
          rw [conj_zpow]; exact zpow_mem hi_mem m
      have hQ_mem : (c0 ^ r2)⁻¹ * c0 ^ r1 ∈ Q :=
        hNL_i _ (L.mul_mem (L.inv_mem (pow_mem hc0L r2)) (pow_mem hc0L r1))
          ((Subgroup.mem_normalizer_iff.mp hshift i).mp (Subgroup.mem_zpowers i))
      have hdiff : c0 ^ ((r1 + 3 - r2) % 3) ∈ Q := by
        have heq_c : (c0 ^ r2)⁻¹ * c0 ^ r1 = c0 ^ ((r1 + 3 - r2) % 3) := by
          have hc03 : c0 ^ 3 = 1 := hc0_ord ▸ pow_orderOf_eq_one c0
          interval_cases r1 <;> interval_cases r2 <;> try contradiction
          all_goals
            simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, inv_one, one_mul, mul_one]
          · calc c0⁻¹ = c0⁻¹ * c0 ^ 3 := by rw [hc03, mul_one]
            _ = c0 ^ 2 := by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; group
          · calc (c0 ^ 2)⁻¹ = (c0 ^ 2)⁻¹ * c0 ^ 3 := by rw [hc03, mul_one]
            _ = c0 := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]; group
          · calc (c0 ^ 2)⁻¹ * c0 = (c0 ^ 2)⁻¹ * c0 * c0 ^ 3 := by rw [hc03, mul_one]
            _ = c0 ^ 2 := by rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]; group
          · rw [sq]; group
        rwa [← heq_c]
      have hrem : (r1 + 3 - r2) % 3 = 1 ∨ (r1 + 3 - r2) % 3 = 2 := by omega
      rcases hrem with hr | hr
      · rw [hr, pow_one] at hdiff; exact hc0_notQ hdiff
      · rw [hr] at hdiff
        have hc0_in : c0 ∈ Q := by
          have h := pow_mem hdiff 2
          rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one,
            ← hc0_ord, pow_orderOf_eq_one, one_mul] at h; exact h
        exact hc0_notQ hc0_in
    let S8 : Finset G := conjS 0 ∪ conjS 1 ∪ conjS 2
    have hS8_card : S8.card = 12 := by
      have hc : ∀ r, (conjS r).card = 4 := fun r => by
        dsimp [conjS]
        rw [Finset.card_image_of_injective _ (fun x y h => by
          have : (c0 ^ r)⁻¹ * (c0 ^ r * x * (c0 ^ r)⁻¹) * c0 ^ r =
              (c0 ^ r)⁻¹ * (c0 ^ r * y * (c0 ^ r)⁻¹) * c0 ^ r := by rw [h]
          simpa [mul_assoc] using this), hS8_0_card]
      have hd01 : Disjoint (conjS 0) (conjS 1) := hdisj 0 1 (by omega) (by omega) (by omega)
      have hd02 : Disjoint (conjS 0 ∪ conjS 1) (conjS 2) :=
        Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by omega) (by omega) (by omega),
          hdisj 1 2 (by omega) (by omega) (by omega)⟩
      dsimp [S8]
      rw [Finset.card_union_of_disjoint hd02, Finset.card_union_of_disjoint hd01, hc 0, hc 1, hc 2]
    have hS8_sub : S8 ⊆ Finset.univ.filter (fun x : G => x ∉ L ∧ orderOf x = 8) := by
      intro y hy
      have hy' : ∃ r, y ∈ conjS r := by
        simp only [S8, Finset.mem_union] at hy
        rcases hy with (h | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
      rcases hy' with ⟨r, hr⟩
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      rcases ha_pows_ord x hx with ⟨hx8, hxL⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [orderOf_conj_eq, hx8]⟩
      intro hmem
      have : x ∈ L := by
        have h := hL_norm.conj_mem _ hmem (c0 ^ r)⁻¹
        simpa [mul_assoc] using h
      exact hxL this
    have hGL_card : (Finset.univ.filter (fun x : G => x ∉ L)).card = 24 := by
      rw [← Fintype.card_subtype, Fintype.card_subtype_compl, hL_card, hcard48]
    have hdisj48 : Disjoint (Finset.univ.filter (fun x : G => x ∉ L ∧ orderOf x = 4)) S8 := by
      rw [Finset.disjoint_left]
      intro x hx4 hx8
      have h1 := (Finset.mem_filter.mp hx4).2.2
      have h2 := (Finset.mem_filter.mp (hS8_sub hx8)).2.2
      omega
    have hunion_sub : Finset.univ.filter (fun x : G => x ∉ L ∧ orderOf x = 4) ∪ S8 ⊆
        Finset.univ.filter (fun x : G => x ∉ L) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h4 | h8
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp h4).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp (hS8_sub h8)).2.1⟩
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj48, hS8_card, hGL_card] at hle
    omega
  have hy3_props : ∀ y ∈ L, orderOf y = 3 →
      (∀ q : G, q * y * q⁻¹ = y → q ∈ L ∧ (q ∈ Subgroup.zpowers y ∨ z⁻¹ * q ∈ Subgroup.zpowers y)) ∧
      ∃ t : G, t ∉ L ∧ orderOf t = 4 ∧ t * y * t⁻¹ = y⁻¹ := by
    intro y hyL hy3
    have hCQ_y : ∀ u ∈ Q, u * y * u⁻¹ = y → u = 1 ∨ u = z := by
      intro u huQ huy
      by_contra hnot
      push Not at hnot
      have hy_notQ : y ∉ Q := fun hyQ => by
        have hd : orderOf (⟨y, hyQ⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
        rw [Subgroup.orderOf_mk, hy3] at hd; exact absurd hd (by decide)
      have hy_cyc : ∀ w ∈ Q, orderOf w = 4 → y * w * y⁻¹ ∉ Subgroup.zpowers w := by
        intro w hwQ hw4 hyw
        have hex_r : ∃ r : ℕ, c0 ^ r * w * (c0 ^ r)⁻¹ = i ∨ c0 ^ r * w * (c0 ^ r)⁻¹ = i⁻¹ := by
          rcases hQ_list w hwQ with hw | hw | hw | hw | hw | hw | hw | hw
          · rw [hw, orderOf_one] at hw4; omega
          · exact ⟨0, Or.inl (by rw [hw]; simp)⟩
          · have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
            rw [hw] at hw4; rw [hw4] at h2; exact absurd h2 (by decide)
          · exact ⟨0, Or.inr (by rw [hw]; simp)⟩
          · refine ⟨2, Or.inl ?_⟩
            rw [hw]
            calc c0 ^ 2 * j * (c0 ^ 2)⁻¹ = c0 * (c0 * j * c0⁻¹) * c0⁻¹ := by rw [sq]; group
            _ = c0 * (i * j) * c0⁻¹ := by rw [hc0j]
            _ = i := hc0_ij_eq
          · refine ⟨1, Or.inr ?_⟩
            have hsq2 : (i * j) * (i * j) = z := by
              calc i * j * (i * j) = i * (j * i * j⁻¹) * j ^ 2 := by group
              _ = i * i⁻¹ * z := by rw [hjij, hj2]
              _ = z := by group
            have h1 : j * i = (i * j)⁻¹ := by
              calc j * i = i * j * z := hij_ji
              _ = i * j * ((i * j) * (i * j)) := by rw [← hsq2]
              _ = (i * j)⁻¹ * (((i * j) * (i * j)) * ((i * j) * (i * j))) := by group
              _ = (i * j)⁻¹ := by rw [hsq2, ← sq, hz2, mul_one]
            rw [hw, pow_one, h1, conj_inv, hc0_ij_eq]
          · refine ⟨2, Or.inr ?_⟩
            rw [hw, ← hj_inv, conj_inv]
            congr 1
            calc c0 ^ 2 * j * (c0 ^ 2)⁻¹ = c0 * (c0 * j * c0⁻¹) * c0⁻¹ := by rw [sq]; group
            _ = c0 * (i * j) * c0⁻¹ := by rw [hc0j]
            _ = i := hc0_ij_eq
          · refine ⟨1, Or.inl ?_⟩
            have h1 : j * i⁻¹ = i * j := by
              calc j * i⁻¹ = j * (i * z) := by rw [hi_inv]
              _ = (j * i) * z := by group
              _ = (i * j * z) * z := by rw [hij_ji]
              _ = i * j * z ^ 2 := by rw [sq]; group
              _ = i * j := by rw [hz2, mul_one]
            rw [hw, pow_one, h1, hc0_ij_eq]
        obtain ⟨r, hr⟩ := hex_r
        have hy'_mem : c0 ^ r * y * (c0 ^ r)⁻¹ ∈ Q := by
          apply hNL_i (c0 ^ r * y * (c0 ^ r)⁻¹) (hL_norm.conj_mem y hyL (c0 ^ r))
          have h1 : (c0 ^ r * y * (c0 ^ r)⁻¹) * (c0 ^ r * w * (c0 ^ r)⁻¹) *
              (c0 ^ r * y * (c0 ^ r)⁻¹)⁻¹ ∈ Subgroup.zpowers (c0 ^ r * w * (c0 ^ r)⁻¹) := by
            rcases Subgroup.mem_zpowers_iff.mp hyw with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            calc (c0 ^ r * w * (c0 ^ r)⁻¹) ^ m = c0 ^ r * w ^ m * (c0 ^ r)⁻¹ :=
                  (map_zpow (MulAut.conj (c0 ^ r)) w m).symm
            _ = c0 ^ r * (y * w * y⁻¹) * (c0 ^ r)⁻¹ := by rw [hm]
            _ = (c0 ^ r * y * (c0 ^ r)⁻¹) * (c0 ^ r * w * (c0 ^ r)⁻¹) *
                  (c0 ^ r * y * (c0 ^ r)⁻¹)⁻¹ := by group
          rcases hr with h | h
          · rwa [h] at h1
          · rw [h] at h1
            have h2 : (c0 ^ r * y * (c0 ^ r)⁻¹) * i * (c0 ^ r * y * (c0 ^ r)⁻¹)⁻¹ =
                ((c0 ^ r * y * (c0 ^ r)⁻¹) * i⁻¹ * (c0 ^ r * y * (c0 ^ r)⁻¹)⁻¹)⁻¹ := by group
            rw [h2]; rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨m, hm⟩
            exact ⟨m, by rw [← hm, inv_zpow, inv_inv]⟩
        have hyQ : y ∈ Q := by
          have := hQ_norm.conj_mem _ hy'_mem (c0 ^ r)⁻¹
          simpa [mul_assoc] using this
        exact hy_notQ hyQ
      have hu4 : orderOf u = 4 := by
        rcases hQ_list u huQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot.1
        · exact hi_ord
        · exact absurd rfl hnot.2
        · rw [orderOf_inv, hi_ord]
        · exact hj_ord
        · have hsq : (j * i) ^ 2 = z := by
            rw [sq]; calc j * i * (j * i) = j * (i * j * i⁻¹) * i ^ 2 := by group
            _ = j * j⁻¹ * z := by rw [hi_conj_j, hi2]
            _ = z := by group
          have hd4 := orderOf_dvd_of_pow_eq_one (show (j * i) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hz2])
          have hle4 := Nat.le_of_dvd (by omega) hd4
          have hpos := orderOf_pos (j * i)
          by_contra hne4
          have hd2 : orderOf (j * i) ∣ 2 := by
            rcases (show orderOf (j * i) = 1 ∨ orderOf (j * i) = 2 ∨ orderOf (j * i) = 3 by omega) with
              h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd4; exact absurd hd4 (by decide)
          exact hz_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
        · rw [← hj_inv, orderOf_inv, hj_ord]
        · have hsq : (j * i⁻¹) ^ 2 = z := by
            rw [sq]; calc j * i⁻¹ * (j * i⁻¹) = (j * i⁻¹ * j⁻¹) * j ^ 2 * i⁻¹ := by group
            _ = (j * i * j⁻¹)⁻¹ * z * i⁻¹ := by rw [conj_inv, hj2]
            _ = i * z * i⁻¹ := by rw [hjij, inv_inv]
            _ = z := by rw [hz_cent i]; group
          have hd4 := orderOf_dvd_of_pow_eq_one (show (j * i⁻¹) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hz2])
          have hle4 := Nat.le_of_dvd (by omega) hd4
          have hpos := orderOf_pos (j * i⁻¹)
          by_contra hne4
          have hd2 : orderOf (j * i⁻¹) ∣ 2 := by
            rcases (show orderOf (j * i⁻¹) = 1 ∨ orderOf (j * i⁻¹) = 2 ∨ orderOf (j * i⁻¹) = 3 by omega) with
              h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd4; exact absurd hd4 (by decide)
          exact hz_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
      have hyu : y * u * y⁻¹ = u := by
        have hcomm_uy : u * y = y * u := by
          calc u * y = (u * y * u⁻¹) * u := by group
          _ = y * u := by rw [huy]
        calc y * u * y⁻¹ = u * y * y⁻¹ := by rw [← hcomm_uy]
        _ = u := by group
      exact hy_cyc u huQ hu4 (hyu.symm ▸ Subgroup.mem_zpowers u)
    have hCL_y : ∀ q ∈ L, q * y * q⁻¹ = y → q ∈ Subgroup.zpowers y ∨ z⁻¹ * q ∈ Subgroup.zpowers y := by
      intro q hqL hqy
      have hy_notQ : y ∉ Q := fun hyQ => by
        have hd : orderOf (⟨y, hyQ⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
        rw [Subgroup.orderOf_mk, hy3] at hd; exact absurd hd (by decide)
      have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
        have hm := Subgroup.card_mul_index (Q.subgroupOf L)
        have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
          rw [Nat.card_eq_fintype_card, ← hQ_card]
          exact Fintype.card_congr
            { toFun := fun u => ⟨u.1.1, u.2⟩
              invFun := fun u => ⟨⟨u.1, hQL u.2⟩, u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
        rw [← Nat.card_eq_fintype_card]; omega
      let qL := QuotientGroup.mk' (Q.subgroupOf L)
      have hyL_ord : orderOf (qL ⟨y, hyL⟩) = 3 := by
        have hd1 : orderOf (qL ⟨y, hyL⟩) ∣ 3 := by
          have h3 : (⟨y, hyL⟩ : L) ^ 3 = 1 := Subtype.ext (by change y ^ 3 = 1; rw [← hy3, pow_orderOf_eq_one])
          exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h3, map_one])
        have hne1 : qL ⟨y, hyL⟩ ≠ 1 := fun h => hy_notQ ((mk'_eq_one_iff (Q.subgroupOf L) _).mp h)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd1 with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hgen : Subgroup.zpowers (qL ⟨y, hyL⟩) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hyL_ord, Nat.card_eq_fintype_card, hidx]
      rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (qL ⟨q, hqL⟩)) with ⟨m, hm⟩
      let u : G := q * (y ^ m)⁻¹
      have huQ : u ∈ Q := by
        have h0 : qL (⟨q, hqL⟩ * (⟨y, hyL⟩ ^ m)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
        exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h0
      have huy : u * y * u⁻¹ = y := by
        dsimp [u]
        calc q * (y ^ m)⁻¹ * y * (q * (y ^ m)⁻¹)⁻¹
            = q * ((y ^ m)⁻¹ * y * y ^ m) * q⁻¹ := by group
        _ = q * y * q⁻¹ := by congr 2; group
        _ = y := hqy
      rcases hCQ_y u huQ huy with hu1 | huz
      · left; have hq_eq : q = y ^ m := mul_inv_eq_one.mp hu1; exact ⟨m, hq_eq.symm⟩
      · right; have hq_eq : z⁻¹ * q = y ^ m := by
          calc z⁻¹ * q = z⁻¹ * (u * y ^ m) := by dsimp [u]; group
          _ = y ^ m := by rw [huz]; group
        exact ⟨m, hq_eq.symm⟩
    have ha_inv_LQ : ∀ x ∈ L, x ∉ Q → a * x * a⁻¹ * x ∈ Q := by
      have ha_c0 : a * c0 * a⁻¹ * c0 ∈ Q := by
        have hac0L : a * c0 * a⁻¹ ∈ L := hL_norm.conj_mem c0 hc0L a
        rcases hL_cosets (a * c0 * a⁻¹) hac0L with hQ | h1 | h2
        · exfalso
          have : c0 ∈ Q := by
            have := hQ_norm.conj_mem _ hQ a⁻¹; simpa [mul_assoc] using this
          exact hc0_notQ this
        · exfalso
          let q := c0⁻¹ * (a * c0 * a⁻¹)
          have hqQ : q ∈ Q := h1
          have h1eq : a * c0 * a⁻¹ = c0 * q := by dsimp [q]; group
          have hlhs : (a * c0 * a⁻¹) * i * (a * c0 * a⁻¹)⁻¹ = i * j := by
            have hai : a⁻¹ * i * a = i := by rw [← ha2]; group
            have haj_eq : a * j * a⁻¹ = i * j := by
              have hjainv : j * a⁻¹ * j⁻¹ = a := by rw [conj_inv, hja, inv_inv]
              calc a * j * a⁻¹ = a * (j * a⁻¹ * j⁻¹) * j := by group
              _ = a ^ 2 * j := by rw [hjainv, sq]
              _ = i * j := by rw [ha2]
            calc (a * c0 * a⁻¹) * i * (a * c0 * a⁻¹)⁻¹
                = a * (c0 * (a⁻¹ * i * a) * c0⁻¹) * a⁻¹ := by group
            _ = a * (c0 * i * c0⁻¹) * a⁻¹ := by rw [hai]
            _ = a * j * a⁻¹ := by rw [hc0i]
            _ = i * j := haj_eq
          have hrhs : (c0 * q) * i * (c0 * q)⁻¹ = j ∨ (c0 * q) * i * (c0 * q)⁻¹ = j⁻¹ := by
            rcases hQ_cosets q hqQ with h | h
            · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
              left; rw [← hm]
              calc c0 * i ^ m * i * (c0 * i ^ m)⁻¹ = c0 * (i ^ m * i * (i ^ m)⁻¹) * c0⁻¹ := by group
              _ = c0 * i * c0⁻¹ := by congr 2; group
              _ = j := hc0i
            · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
              have hq_eq : q = j * i ^ m := by calc q = j * (j⁻¹ * q) := by group
                _ = j * i ^ m := by rw [← hm]
              right; rw [hq_eq]
              calc c0 * (j * i ^ m) * i * (c0 * (j * i ^ m))⁻¹
                  = c0 * (j * (i ^ m * i * (i ^ m)⁻¹) * j⁻¹) * c0⁻¹ := by group
              _ = c0 * (j * i * j⁻¹) * c0⁻¹ := by congr 3; group
              _ = c0 * i⁻¹ * c0⁻¹ := by rw [hjij]
              _ = (c0 * i * c0⁻¹)⁻¹ := map_inv (MulAut.conj c0) i
              _ = j⁻¹ := by rw [hc0i]
          rw [h1eq] at hlhs
          rcases hrhs with h | h
          · have hi1 : i = 1 := mul_right_cancel (hlhs.symm.trans h |>.trans (one_mul j).symm)
            rw [hi1, orderOf_one] at hi_ord; omega
          · have hi_z : i = z := by
              have h2 : i * j = j * z := hlhs.symm.trans (h.trans hj_inv)
              calc i = (i * j) * j⁻¹ := by group
              _ = (j * z) * j⁻¹ := by rw [h2]
              _ = z := by rw [hz_cent j]; group
            rw [hi_z] at hi_ord
            have h2 : orderOf z ∣ 2 := orderOf_dvd_of_pow_eq_one hz2
            rw [hi_ord] at h2; exact absurd h2 (by decide)
        ·
          have hc02 : c0 ^ 2 = c0⁻¹ := by
            have hc03 : c0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
            calc c0 ^ 2 = c0 ^ (2 + 1) * c0⁻¹ := by rw [pow_succ]; group
            _ = c0⁻¹ := by rw [hc03, one_mul]
          have hqQ : c0 * (a * c0 * a⁻¹) ∈ Q := by rwa [hc02, inv_inv] at h2
          have hconj := hQ_norm.conj_mem _ hqQ c0⁻¹
          simpa [mul_assoc] using hconj
      intro x hxL hxQ
      rcases hL_cosets x hxL with h | h1 | h2
      · exact absurd h hxQ
      · let q := c0⁻¹ * x
        have hqQ : q ∈ Q := h1
        have hx_eq : x = c0 * q := by dsimp [q]; group
        rw [hx_eq]
        have heq : a * (c0 * q) * a⁻¹ * (c0 * q) =
            (a * c0 * a⁻¹ * c0) * (c0⁻¹ * (a * q * a⁻¹) * c0) * q := by group
        rw [heq]
        exact Q.mul_mem (Q.mul_mem ha_c0 (by simpa using hQ_norm.conj_mem _ (hQ_norm.conj_mem q hqQ a) c0⁻¹)) hqQ
      · let q := (c0 ^ 2)⁻¹ * x
        have hqQ : q ∈ Q := h2
        have hx_eq : x = c0 ^ 2 * q := by dsimp [q]; group
        have hc02 : c0 ^ 2 = c0⁻¹ := by
          have hc03 : c0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
          calc c0 ^ 2 = c0 ^ (2 + 1) * c0⁻¹ := by rw [pow_succ]; group
          _ = c0⁻¹ := by rw [hc03, one_mul]
        have ha_c0inv : a * c0⁻¹ * a⁻¹ * c0⁻¹ ∈ Q := by
          have h1 := Q.inv_mem ha_c0
          have h2 : (a * c0 * a⁻¹ * c0)⁻¹ = c0⁻¹ * (a * c0⁻¹ * a⁻¹) := by group
          rw [h2] at h1
          have h3 := hQ_norm.conj_mem _ h1 c0
          simpa [mul_assoc] using h3
        rw [hx_eq, hc02]
        have heq : a * (c0⁻¹ * q) * a⁻¹ * (c0⁻¹ * q) =
            (a * c0⁻¹ * a⁻¹ * c0⁻¹) * (c0 * (a * q * a⁻¹) * c0⁻¹) * q := by group
        rw [heq]
        exact Q.mul_mem (Q.mul_mem ha_c0inv (hQ_norm.conj_mem _ (hQ_norm.conj_mem q hqQ a) c0)) hqQ
    have hCG_y : ∀ q : G, q * y * q⁻¹ = y → q ∈ L ∧ (q ∈ Subgroup.zpowers y ∨ z⁻¹ * q ∈ Subgroup.zpowers y) := by
      intro q hqy
      have hy_notQ : y ∉ Q := fun hyQ => by
        have hd : orderOf (⟨y, hyQ⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
        rw [Subgroup.orderOf_mk, hy3] at hd; exact absurd hd (by decide)
      have hqL : q ∈ L := by
        by_contra hnotL
        have hqaL : q * a⁻¹ ∈ L := (hcoset_G q).resolve_left hnotL
        let l := q * a⁻¹
        have hq_eq : q = l * a := by dsimp [l]; group
        have hl_inv_y : l * (a * y * a⁻¹) * l⁻¹ = y := by
          calc l * (a * y * a⁻¹) * l⁻¹ = (l * a) * y * (l * a)⁻¹ := by group
          _ = q * y * q⁻¹ := by rw [← hq_eq]
          _ = y := hqy
        have hcomm_modQ : (a * y * a⁻¹)⁻¹ * y ∈ Q := by
          have h1 : ∀ u v : L, u * v * u⁻¹ * v⁻¹ ∈ Q.subgroupOf L := by
            intro u v
            have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
              have hm := Subgroup.card_mul_index (Q.subgroupOf L)
              have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
                rw [Nat.card_eq_fintype_card, ← hQ_card]
                exact Fintype.card_congr
                  { toFun := fun w => ⟨w.1.1, w.2⟩
                    invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
              rw [← Nat.card_eq_fintype_card]; omega
            have hcyc := isCyclic_of_prime_card (α := L ⧸ Q.subgroupOf L) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hidx)
            let mkQ := QuotientGroup.mk' (Q.subgroupOf L)
            have hmk : mkQ (u * v * u⁻¹ * v⁻¹) = 1 := by
              rw [map_mul, map_mul, map_mul, map_inv, map_inv]
              have hc := (IsCyclic.commGroup (α := L ⧸ Q.subgroupOf L)).mul_comm (mkQ u) (mkQ v)
              rw [hc]; group
            exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp hmk
          have h2 := h1 ⟨l, hqaL⟩ ⟨a * y * a⁻¹, hL_norm.conj_mem y hyL a⟩
          change l * (a * y * a⁻¹) * l⁻¹ * (a * y * a⁻¹)⁻¹ ∈ Q at h2
          rw [hl_inv_y] at h2
          have h3 := hQ_norm.conj_mem _ h2 (a * y * a⁻¹)⁻¹
          simpa [mul_assoc] using h3
        have hy2Q : y ^ 2 ∈ Q := by
          have h := Q.mul_mem (ha_inv_LQ y hyL hy_notQ) hcomm_modQ
          have heq : (a * y * a⁻¹ * y) * ((a * y * a⁻¹)⁻¹ * y) =
              (a * y * a⁻¹) * (y * (a * y * a⁻¹)⁻¹ * y⁻¹) * y ^ 2 := by rw [sq]; group
          have h1 := hQ_norm.conj_mem _ (ha_inv_LQ y hyL hy_notQ) y
          have h1' : y * (a * y * a⁻¹) ∈ Q := by simpa [mul_assoc] using h1
          have hprod := Q.mul_mem h1' hcomm_modQ
          simpa [sq, mul_assoc] using hprod
        have hyQ : y ∈ Q := by
          have h := pow_mem hy2Q 2
          rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one,
            ← hy3, pow_orderOf_eq_one, one_mul] at h; exact h
        exact hy_notQ hyQ
      exact ⟨hqL, hCL_y q hqL hqy⟩
    have hQ_conj_y : ∃ u ∈ Q, (u * a) * y * (u * a)⁻¹ = y⁻¹ := by
      let P1 : Sylow 3 L :=
        { toSubgroup := Subgroup.zpowers (⟨y, hyL⟩ : L)
          isPGroup' := IsPGroup.of_card (n := 1) (by
            rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy3, pow_one])
          is_maximal' := fun {Q'} hQ' hle => by
            obtain ⟨k, hk⟩ := hQ'.exists_card_eq
            have hd : Nat.card Q' ∣ Nat.card L := Subgroup.card_subgroup_dvd_card Q'
            rw [hk, Nat.card_eq_fintype_card, hL_card] at hd
            have hk1 : k ≤ 1 := by
              by_contra h2; push Not at h2
              have h9 : 9 ∣ 24 := dvd_trans (show 9 ∣ 3 ^ k from by
                calc 9 = 3 ^ 2 := by norm_num
                _ ∣ 3 ^ k := Nat.pow_dvd_pow 3 (by omega)) hd
              exact absurd h9 (by decide)
            have hge : 3 ≤ Nat.card Q' := by
              have h1 := Subgroup.card_le_of_le hle
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy3] at h1; exact h1
            have heq_card : Nat.card (Subgroup.zpowers (⟨y, hyL⟩ : L)) = Nat.card Q' := by
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hy3, hk]
              have hk_eq1 : k = 1 := by
                by_contra hne; have : k = 0 := by omega
                rw [this, pow_zero] at hk; omega
              rw [hk_eq1, pow_one]
            exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq heq_card.symm)).symm }
      have hayL : a * y * a⁻¹ ∈ L := hL_norm.conj_mem y hyL a
      have hay3 : orderOf (a * y * a⁻¹) = 3 := by rw [orderOf_conj_eq, hy3]
      let P2 : Sylow 3 L :=
        { toSubgroup := Subgroup.zpowers (⟨a * y * a⁻¹, hayL⟩ : L)
          isPGroup' := IsPGroup.of_card (n := 1) (by
            rw [Nat.card_zpowers, Subgroup.orderOf_mk, hay3, pow_one])
          is_maximal' := fun {Q'} hQ' hle => by
            obtain ⟨k, hk⟩ := hQ'.exists_card_eq
            have hd : Nat.card Q' ∣ Nat.card L := Subgroup.card_subgroup_dvd_card Q'
            rw [hk, Nat.card_eq_fintype_card, hL_card] at hd
            have hk1 : k ≤ 1 := by
              by_contra h2; push Not at h2
              have h9 : 9 ∣ 24 := dvd_trans (show 9 ∣ 3 ^ k from by
                calc 9 = 3 ^ 2 := by norm_num
                _ ∣ 3 ^ k := Nat.pow_dvd_pow 3 (by omega)) hd
              exact absurd h9 (by decide)
            have hge : 3 ≤ Nat.card Q' := by
              have h1 := Subgroup.card_le_of_le hle
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hay3] at h1; exact h1
            have heq_card : Nat.card (Subgroup.zpowers (⟨a * y * a⁻¹, hayL⟩ : L)) = Nat.card Q' := by
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hay3, hk]
              have hk_eq1 : k = 1 := by
                by_contra hne; have : k = 0 := by omega
                rw [this, pow_zero] at hk; omega
              rw [hk_eq1, pow_one]
            exact (Subgroup.eq_of_le_of_card_ge hle (le_of_eq heq_card.symm)).symm }
      obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L P2 P1
      have hmem1 : l * ⟨a * y * a⁻¹, hayL⟩ * l⁻¹ ∈ P1.toSubgroup := by
        rw [← hl]
        exact ⟨⟨a * y * a⁻¹, hayL⟩, Subgroup.mem_zpowers _, rfl⟩
      have hy_notQ : y ∉ Q := fun hyQ => by
        have hd : orderOf (⟨y, hyQ⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
        rw [Subgroup.orderOf_mk, hy3] at hd; exact absurd hd (by decide)
      have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
        have hm := Subgroup.card_mul_index (Q.subgroupOf L)
        have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
          rw [Nat.card_eq_fintype_card, ← hQ_card]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1.1, w.2⟩
              invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
        rw [← Nat.card_eq_fintype_card]; omega
      let qL := QuotientGroup.mk' (Q.subgroupOf L)
      have hyL_ord : orderOf (qL ⟨y, hyL⟩) = 3 := by
        have hd1 : orderOf (qL ⟨y, hyL⟩) ∣ 3 := by
          have h3 : (⟨y, hyL⟩ : L) ^ 3 = 1 := Subtype.ext (by change y ^ 3 = 1; rw [← hy3, pow_orderOf_eq_one])
          exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h3, map_one])
        have hne1 : qL ⟨y, hyL⟩ ≠ 1 := fun h => hy_notQ ((mk'_eq_one_iff (Q.subgroupOf L) _).mp h)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd1 with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hgen : Subgroup.zpowers (qL ⟨y, hyL⟩) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hyL_ord, Nat.card_eq_fintype_card, hidx]
      rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (qL l)) with ⟨m, hm⟩
      let u : G := (y ^ m)⁻¹ * l.1
      have huQ : u ∈ Q := by
        have h0 : qL ((⟨y, hyL⟩ ^ m)⁻¹ * l) = 1 := by
          rw [map_mul, map_inv, map_zpow, hm, inv_mul_cancel]
        exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h0
      have huay_mem : (u * a) * y * (u * a)⁻¹ ∈ Subgroup.zpowers y := by
        rcases Subgroup.mem_zpowers_iff.mp hmem1 with ⟨n, hn⟩
        have hn' : l.1 * (a * y * a⁻¹) * l.1⁻¹ = y ^ n := congrArg Subtype.val hn |>.symm
        refine ⟨n, ?_⟩
        dsimp [u]
        calc y ^ n = (y ^ m)⁻¹ * y ^ n * y ^ m := by group
        _ = (y ^ m)⁻¹ * (l.1 * (a * y * a⁻¹) * l.1⁻¹) * y ^ m := by rw [← hn']
        _ = ((y ^ m)⁻¹ * l.1 * a) * y * ((y ^ m)⁻¹ * l.1 * a)⁻¹ := by group
      have hua_notL : u * a ∉ L := fun h => ha_notL (by
        have := L.mul_mem (L.inv_mem (hQL huQ)) h; simpa using this)
      have hua_ne1 : (u * a) * y * (u * a)⁻¹ ≠ 1 := fun h => by
        have : y = 1 := by
          calc y = (u * a)⁻¹ * ((u * a) * y * (u * a)⁻¹) * (u * a) := by group
          _ = 1 := by rw [h]; group
        rw [this, orderOf_one] at hy3; omega
      have hua_ne_y : (u * a) * y * (u * a)⁻¹ ≠ y := fun h => hua_notL (hCG_y (u * a) h).1
      rcases mem_zpowers_of_orderOf_three hy3 huay_mem with h1 | hy' | hy2
      · exact absurd h1 hua_ne1
      · exact absurd hy' hua_ne_y
      · refine ⟨u, huQ, hy2.trans ?_⟩
        calc y ^ 2 = y ^ 3 * y⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
        _ = y⁻¹ := by rw [← hy3, pow_orderOf_eq_one, one_mul]
    obtain ⟨u, huQ, hua_inv⟩ := hQ_conj_y
    refine ⟨hCG_y, u * a, fun h => ha_notL (by have := L.mul_mem (L.inv_mem (hQL huQ)) h; simpa using this), ?_, hua_inv⟩
    have hua_sq_comm : (u * a) ^ 2 * y * ((u * a) ^ 2)⁻¹ = y := by
      calc (u * a) ^ 2 * y * ((u * a) ^ 2)⁻¹ = (u * a) * ((u * a) * y * (u * a)⁻¹) * (u * a)⁻¹ := by rw [sq]; group
      _ = (u * a) * y⁻¹ * (u * a)⁻¹ := by rw [hua_inv]
      _ = ((u * a) * y * (u * a)⁻¹)⁻¹ := map_inv (MulAut.conj (u * a)) y
      _ = y := by rw [hua_inv, inv_inv]
    have hua_sq_Q : (u * a) ^ 2 ∈ Q := by
      have heq : (u * a) ^ 2 = u * (a * u * a⁻¹) * i := by rw [sq, ← ha2]; group
      rw [heq]; exact Q.mul_mem (Q.mul_mem huQ (hQ_norm.conj_mem u huQ a)) hiQ
    have hua_sq_ne1 : (u * a) ^ 2 ≠ 1 := by
      rcases hQ_cosets u huQ with h | h
      · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
        have hsq : (i ^ m * a) ^ 2 = i ^ (2 * m + 1) := by
          have him_a : i ^ m * a = a * i ^ m := by rw [← ha2, ← zpow_natCast, ← zpow_mul]; group
          rw [sq]
          calc i ^ m * a * (i ^ m * a) = i ^ m * (a * i ^ m) * a := by group
          _ = i ^ m * (i ^ m * a) * a := by rw [← him_a]
          _ = (i ^ m * i ^ m) * a ^ 2 := by rw [sq]; group
          _ = i ^ (m + m) * i ^ (1 : ℤ) := by rw [ha2, ← zpow_add, zpow_one]
          _ = i ^ (2 * m + 1) := by rw [← zpow_add]; congr 1; omega
        intro h1; rw [hsq] at h1
        have h4 : (2 * m + 1) % 4 = 0 := by
          have hdiv := Int.mul_ediv_add_emod (2 * m + 1) 4
          have hm4 : i ^ (2 * m + 1) = i ^ ((2 * m + 1) % 4).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
            conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (i ^ (4 : ℤ)) = 1 by
              rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hi_ord, pow_orderOf_eq_one],
              one_zpow, one_mul]
          rw [hm4] at h1
          have hlt : ((2 * m + 1) % 4).toNat < 4 := by
            have := Int.emod_lt_of_pos (2 * m + 1) (by omega : (0 : ℤ) < 4); omega
          have hmod0 : ((2 * m + 1) % 4).toNat = 0 := by
            have hd := orderOf_dvd_of_pow_eq_one h1; rw [hi_ord] at hd
            exact Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
        omega
      · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
        have hu_eq : u = j * i ^ m := by calc u = j * (j⁻¹ * u) := by group
          _ = j * i ^ m := by rw [← hm]
        have hsq : (u * a) ^ 2 = z := by
          rw [hu_eq, sq]
          have him_a : a * i ^ m = i ^ m * a := by rw [← ha2, ← zpow_natCast, ← zpow_mul]; group
          have hjm : j * i ^ m * j⁻¹ = (i ^ m)⁻¹ := by
            calc j * i ^ m * j⁻¹ = (j * i * j⁻¹) ^ m := map_zpow (MulAut.conj j) i m
            _ = (i ^ m)⁻¹ := by rw [hjij, inv_zpow]
          calc j * i ^ m * a * (j * i ^ m * a)
              = j * i ^ m * (a * j * a⁻¹) * (a * i ^ m * a) := by group
          _ = j * i ^ m * (a * (j * a⁻¹ * j⁻¹) * j) * (i ^ m * a ^ 2) := by rw [him_a, sq]; group
          _ = j * i ^ m * (a ^ 2 * j) * (i ^ m * i) := by
                have hjainv : j * a⁻¹ * j⁻¹ = a := by rw [conj_inv, hja, inv_inv]
                rw [hjainv, ← sq, ha2]
          _ = j * i ^ m * (i * j) * (i ^ m * i) := by rw [ha2]
          _ = (j * (i ^ m * i) * j⁻¹) * j ^ 2 * (i ^ m * i) := by group
          _ = ((i ^ m * i)⁻¹) * z * (i ^ m * i) := by
                rw [hj2, conj_mul, hjm, hjij, mul_inv_rev]
                have hc : (i ^ m)⁻¹ * i⁻¹ = i⁻¹ * (i ^ m)⁻¹ := by
                  rw [← zpow_neg, ← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
                rw [hc]
          _ = z := by rw [mul_assoc, ← hz_cent (i ^ m * i)]; group
        rw [hsq]; exact hz_ne1
    have hua_sq_z : (u * a) ^ 2 = z := (hCQ_y _ hua_sq_Q hua_sq_comm).resolve_left hua_sq_ne1
    have h4 : (u * a) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hua_sq_z, hz2]
    have hd4 := orderOf_dvd_of_pow_eq_one h4
    have hle4 := Nat.le_of_dvd (by omega) hd4
    have hpos := orderOf_pos (u * a)
    by_contra hne4
    have hd2 : orderOf (u * a) ∣ 2 := by
      rcases (show orderOf (u * a) = 1 ∨ orderOf (u * a) = 2 ∨ orderOf (u * a) = 3 by omega) with
        h1 | h2 | h3
      · rw [h1]; exact one_dvd 2
      · rw [h2]
      · rw [h3] at hd4; exact absurd hd4 (by decide)
    exact hua_sq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
  exact ⟨hC_a, hCl_a, ⟨haj_ord, haj_sq, hi_aj, hN_aj⟩,
    fun x hx => (hcoset_G x).resolve_left hx, hQ_ord4_6, hGL_ord4_le12, hL_ord4_Q, hy3_props⟩

/-- Helper: in any `Q_8`-structure (`|Q| = 8`, `i^2 = j^2 = z`, `j i j⁻¹ = i⁻¹`, `Q = ⟨i⟩ ∪ j⟨i⟩`),
every element of `Q` of order `4` is `i, i⁻¹, j, j⁻¹, j*i, j*i⁻¹`, there are exactly `6` of them,
and `C_Q(q) = ⟨q⟩` for every order-`4` `q ∈ Q`. -/
lemma q8_basic_props {G : Type*} [Group G] [Fintype G] {z : G}
    (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    {Q : Subgroup G} (hQ_card : Fintype.card Q = 8)
    {i j : G} (hiQ : i ∈ Q) (hjQ : j ∈ Q)
    (hi_ord : orderOf i = 4) (hj_ord : orderOf j = 4)
    (hi2 : i ^ 2 = z) (hj2 : j ^ 2 = z) (hjij : j * i * j⁻¹ = i⁻¹)
    (hj_not : j ∉ Subgroup.zpowers i)
    (hQ_cosets : ∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) :
    (∀ x ∈ Q, x = 1 ∨ x = i ∨ x = z ∨ x = i⁻¹ ∨ x = j ∨ x = j * i ∨ x = j * z ∨ x = j * i⁻¹) ∧
    (Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4)).card = 6 ∧
    (∀ q ∈ Q, orderOf q = 4 → ∀ x ∈ Q, x * q * x⁻¹ = q → x ∈ Subgroup.zpowers q) ∧
    (∀ x ∈ Q, x * z = z * x) ∧
    (∀ q ∈ Q, orderOf q = 4 → q ^ 2 = z) := by
  have hz_cent_Q : ∀ x ∈ Q, x * z = z * x := by
    have hz_i : i * z = z * i := by rw [← hi2, sq]; group
    have hz_j : j * z = z * j := by rw [← hj2, sq]; group
    have hz_im : ∀ m : ℤ, i ^ m * z = z * i ^ m := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, mul_assoc, hz_i, ← mul_assoc, ih, mul_assoc]
      | pred n ih =>
        have hiinv : i⁻¹ * z = z * i⁻¹ := by calc i⁻¹ * z = i⁻¹ * (z * i) * i⁻¹ := by group
          _ = i⁻¹ * (i * z) * i⁻¹ := by rw [hz_i]
          _ = z * i⁻¹ := by group
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_assoc, hiinv, ← mul_assoc, ih, mul_assoc]
    intro x hxQ
    rcases hQ_cosets x hxQ with h | h
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩; exact hz_im m
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      have hx_eq : x = j * i ^ m := by calc x = j * (j⁻¹ * x) := by group
        _ = j * i ^ m := by rw [← hm]
      rw [hx_eq, mul_assoc, hz_im m, ← mul_assoc, hz_j, mul_assoc]
  have hi_inv : i⁻¹ = i * z := by
    calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
    _ = i * z := by rw [sq]; group
  have hj_inv : j⁻¹ = j * z := by
    calc j⁻¹ = j⁻¹ * j ^ 2 * z := by rw [hj2, mul_assoc, ← sq, hz2, mul_one]
    _ = j * z := by rw [sq]; group
  have hij_ji : j * i = i * j * z := by
    calc j * i = (j * i * j⁻¹) * j := by group
    _ = i⁻¹ * j := by rw [hjij]
    _ = i * z * j := by rw [hi_inv]
    _ = i * j * z := by rw [mul_assoc, ← hz_cent_Q j hjQ, ← mul_assoc]
  have hi_conj_j : i * j * i⁻¹ = j⁻¹ := by
    calc i * j * i⁻¹ = i * (j * (i * z)) := by rw [hi_inv]; group
    _ = i * (i * j * z * z) := by rw [← mul_assoc j i z, hij_ji]
    _ = i ^ 2 * j * z ^ 2 := by rw [sq, sq]; group
    _ = z * j := by rw [hi2, hz2, mul_one]
    _ = j * z := (hz_cent_Q j hjQ).symm
    _ = j⁻¹ := hj_inv.symm
  have hQ_list : ∀ x ∈ Q, x = 1 ∨ x = i ∨ x = z ∨ x = i⁻¹ ∨
      x = j ∨ x = j * i ∨ x = j * z ∨ x = j * i⁻¹ := by
    intro x hxQ
    have hzpow_i : ∀ m : ℤ, i ^ m = 1 ∨ i ^ m = i ∨ i ^ m = z ∨ i ^ m = i⁻¹ := fun m => by
      have hm4 : i ^ m = i ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (i ^ (4 : ℤ)) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hi_ord, pow_orderOf_eq_one],
          one_zpow, one_mul]
      rw [hm4]
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      interval_cases (m % 4).toNat
      · left; simp
      · right; left; simp
      · right; right; left; exact hi2
      · right; right; right
        calc i ^ 3 = i ^ 2 * i := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
        _ = z * i := by rw [hi2]
        _ = i * z := (hz_cent_Q i hiQ).symm
        _ = i⁻¹ := hi_inv.symm
    rcases hQ_cosets x hxQ with h | h
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
      rcases hzpow_i m with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      have hx_eq : x = j * i ^ m := by calc x = j * (j⁻¹ * x) := by group
        _ = j * i ^ m := by rw [← hm]
      rw [hx_eq]
      rcases hzpow_i m with h | h | h | h
      · rw [h, mul_one]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hji_sq : (j * i) ^ 2 = z := by
    rw [sq]; calc j * i * (j * i) = j * (i * j * i⁻¹) * i ^ 2 := by group
    _ = j * j⁻¹ * z := by rw [hi_conj_j, hi2]
    _ = z := by group
  have hjiinv_sq : (j * i⁻¹) ^ 2 = z := by
    rw [sq]; calc j * i⁻¹ * (j * i⁻¹) = (j * i⁻¹ * j⁻¹) * j ^ 2 * i⁻¹ := by group
    _ = (j * i * j⁻¹)⁻¹ * z * i⁻¹ := by rw [conj_inv j, hj2]
    _ = i * z * i⁻¹ := by rw [hjij, inv_inv]
    _ = z := by rw [hz_cent_Q i hiQ]; group
  have hord4_iff : ∀ x ∈ Q, orderOf x = 4 ↔ x ≠ 1 ∧ x ≠ z := by
    intro x hxQ
    have hfrom_sq : ∀ u : G, u ^ 2 = z → orderOf u = 4 := fun u hu2 => by
      have h4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2, hz2]
      have hd4 := orderOf_dvd_of_pow_eq_one h4
      have hle4 := Nat.le_of_dvd (by omega) hd4
      have hpos := orderOf_pos u
      by_contra hne4
      have hd2 : orderOf u ∣ 2 := by
        rcases (show orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd4; exact absurd hd4 (by decide)
      exact hz_ne1 (hu2 ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hnotz : ∀ u : G, orderOf u = 4 → u ≠ 1 ∧ u ≠ z := fun u hu4 =>
      ⟨fun h => by rw [h, orderOf_one] at hu4; omega,
       fun h => by rw [h] at hu4; have h2 := orderOf_dvd_of_pow_eq_one hz2; rw [hu4] at h2; exact absurd h2 (by decide)⟩
    rcases hQ_list x hxQ with hx | hx | hx | hx | hx | hx | hx | hx
    · rw [hx]; simp [orderOf_one]
    · rw [hx]; exact ⟨fun _ => hnotz i hi_ord, fun _ => hi_ord⟩
    · rw [hx]; constructor
      · intro h4; exact absurd rfl (hnotz z h4).2
      · intro h; exact absurd rfl h.2
    · rw [hx]; have ho : orderOf i⁻¹ = 4 := by rw [orderOf_inv, hi_ord]
      exact ⟨fun _ => hnotz i⁻¹ ho, fun _ => ho⟩
    · rw [hx]; exact ⟨fun _ => hnotz j hj_ord, fun _ => hj_ord⟩
    · rw [hx]; have ho := hfrom_sq (j * i) hji_sq; exact ⟨fun _ => hnotz _ ho, fun _ => ho⟩
    · rw [hx]; have ho : orderOf (j * z) = 4 := by rw [← hj_inv, orderOf_inv, hj_ord]
      exact ⟨fun _ => hnotz _ ho, fun _ => ho⟩
    · rw [hx]; have ho := hfrom_sq (j * i⁻¹) hjiinv_sq; exact ⟨fun _ => hnotz _ ho, fun _ => ho⟩
  have hQ_ord4_6 : (Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4)).card = 6 := by
    have heq : Finset.univ.filter (fun x : G => x ∈ Q ∧ orderOf x = 4) =
        (Finset.univ.filter (fun x : G => x ∈ Q)) \ {1, z} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hxQ, h4⟩; exact ⟨hxQ, (hord4_iff x hxQ).mp h4⟩
      · rintro ⟨hxQ, hne1, hnez⟩; exact ⟨hxQ, (hord4_iff x hxQ).mpr ⟨hne1, hnez⟩⟩
    rw [heq]
    have hsub : ({1, z} : Finset G) ⊆ Finset.univ.filter (fun x : G => x ∈ Q) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | rfl; exact Q.one_mem; exact hi2 ▸ pow_mem hiQ 2
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hz_ne1.symm]
    have hQ_fin : (Finset.univ.filter (fun x : G => x ∈ Q)).card = 8 := by
      rw [← Fintype.card_subtype]; exact hQ_card
    omega
  have hsq_z : ∀ q ∈ Q, orderOf q = 4 → q ^ 2 = z := by
    intro q hqQ hq4
    rcases hQ_list q hqQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [orderOf_one] at hq4; omega
    · exact hi2
    · exfalso; have h2 := orderOf_dvd_of_pow_eq_one hz2; rw [hq4] at h2; exact absurd h2 (by decide)
    · rw [inv_pow, hi2]; calc z⁻¹ = z⁻¹ * z ^ 2 := by rw [hz2, mul_one]
      _ = z := by rw [sq]; group
    · exact hj2
    · exact hji_sq
    · rw [← hj_inv, inv_pow, hj2]; calc z⁻¹ = z⁻¹ * z ^ 2 := by rw [hz2, mul_one]
      _ = z := by rw [sq]; group
    · exact hjiinv_sq
  have hC_Q : ∀ q ∈ Q, orderOf q = 4 → ∀ x ∈ Q, x * q * x⁻¹ = q → x ∈ Subgroup.zpowers q := by
    intro q hqQ hq4 x hxQ hxq
    have hq_not_Z : ∃ w ∈ Q, w * q * w⁻¹ ≠ q := by
      have hi_ne_inv : i ≠ i⁻¹ := fun h => by
        have hsq : i ^ 2 = 1 := by rw [sq]; calc i * i = i * i⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel i
        exact hz_ne1 (hi2.symm.trans hsq)
      have hj_ne_inv : j ≠ j⁻¹ := fun h => by
        have hsq : j ^ 2 = 1 := by rw [sq]; calc j * j = j * j⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel j
        exact hz_ne1 (hj2.symm.trans hsq)
      have hji_ne_inv : j * i ≠ (j * i)⁻¹ := fun h => by
        have hsq : (j * i) ^ 2 = 1 := by rw [sq]; calc j * i * (j * i) = j * i * (j * i)⁻¹ := by rw [← h]
          _ = 1 := mul_inv_cancel _
        exact hz_ne1 (hji_sq.symm.trans hsq)
      rcases hQ_list q hqQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [orderOf_one] at hq4; omega
      · exact ⟨j, hjQ, by rw [hjij]; exact hi_ne_inv.symm⟩
      · exfalso; have h2 := orderOf_dvd_of_pow_eq_one hz2; rw [hq4] at h2; exact absurd h2 (by decide)
      · exact ⟨j, hjQ, by rw [conj_inv j, hjij, inv_inv]; exact hi_ne_inv⟩
      · exact ⟨i, hiQ, by rw [hi_conj_j]; exact hj_ne_inv.symm⟩
      · refine ⟨i, hiQ, ?_⟩
        have h1 : i * (j * i) * i⁻¹ = (j * i)⁻¹ := by
          calc i * (j * i) * i⁻¹ = (i * j * i⁻¹) * i := by group
          _ = j⁻¹ * i := by rw [hi_conj_j]
          _ = (j * z) * i := by rw [hj_inv]
          _ = (j * i) * z := by rw [mul_assoc, ← hz_cent_Q i hiQ, ← mul_assoc]
          _ = (j * i)⁻¹ * (j * i) ^ 2 * z := by rw [sq]; group
          _ = (j * i)⁻¹ := by rw [hji_sq, mul_assoc, ← sq, hz2, mul_one]
        rw [h1]; exact hji_ne_inv.symm
      · exact ⟨i, hiQ, by rw [← hj_inv, conj_inv i, hi_conj_j, inv_inv]; exact hj_ne_inv⟩
      · refine ⟨i, hiQ, ?_⟩
        have h1 : i * (j * i⁻¹) * i⁻¹ = (j * i⁻¹)⁻¹ := by
          calc i * (j * i⁻¹) * i⁻¹ = (i * j * i⁻¹) * i⁻¹ := by group
          _ = j⁻¹ * i⁻¹ := by rw [hi_conj_j]
          _ = (j * z) * i⁻¹ := by rw [hj_inv]
          _ = (j * i⁻¹) * z := by rw [mul_assoc, ← hz_cent_Q i⁻¹ (Q.inv_mem hiQ), ← mul_assoc]
          _ = (j * i⁻¹)⁻¹ * (j * i⁻¹) ^ 2 * z := by rw [sq]; group
          _ = (j * i⁻¹)⁻¹ := by rw [hjiinv_sq, mul_assoc, ← sq, hz2, mul_one]
        rw [h1]
        intro heq
        have hsq : (j * i⁻¹) ^ 2 = 1 := by
          rw [sq]; calc j * i⁻¹ * (j * i⁻¹) = j * i⁻¹ * (j * i⁻¹)⁻¹ := congrArg (j * i⁻¹ * ·) heq.symm
          _ = 1 := mul_inv_cancel _
        exact hz_ne1 (hjiinv_sq.symm.trans hsq)
    let Cq : Subgroup Q := Subgroup.centralizer ({⟨q, hqQ⟩} : Set Q)
    have hle : Subgroup.zpowers (⟨q, hqQ⟩ : Q) ≤ Cq := by
      intro u hu
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨m, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ((Commute.refl _).zpow_right m).eq
    have hCq_ne_top : Cq ≠ ⊤ := by
      intro htop
      obtain ⟨w, hwQ, hwq⟩ := hq_not_Z
      have hmem : (⟨w, hwQ⟩ : Q) ∈ Cq := htop ▸ Subgroup.mem_top _
      have hcomm := hmem ⟨q, hqQ⟩ (Set.mem_singleton _)
      have h1 : q * w = w * q := congrArg Subtype.val hcomm
      exact hwq (by calc w * q * w⁻¹ = q * w * w⁻¹ := by rw [← h1]
        _ = q := by group)
    have hcard_z : Nat.card (Subgroup.zpowers (⟨q, hqQ⟩ : Q)) = 4 := by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hq4]
    have hdvd8 : Nat.card Cq ∣ 8 := by
      have := Subgroup.card_subgroup_dvd_card Cq; rwa [Nat.card_eq_fintype_card (α := Q), hQ_card] at this
    have hge4 : 4 ≤ Nat.card Cq := hcard_z ▸ Subgroup.card_le_of_le hle
    have hlt8 : Nat.card Cq < 8 := by
      by_contra hge8
      have heq8 : Nat.card Cq = 8 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hdvd8) (by omega)
      exact hCq_ne_top (Subgroup.eq_top_of_card_eq Cq (by rw [heq8, Nat.card_eq_fintype_card, hQ_card]))
    have hCq_4 : Nat.card Cq = 4 := by
      have hd := Nat.le_of_dvd (by omega) hdvd8
      rcases (show Nat.card Cq = 4 ∨ Nat.card Cq = 5 ∨ Nat.card Cq = 6 ∨ Nat.card Cq = 7 by omega) with
        h4 | h5 | h6 | h7
      · exact h4
      · rw [h5] at hdvd8; exact absurd hdvd8 (by decide)
      · rw [h6] at hdvd8; exact absurd hdvd8 (by decide)
      · rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
    have heq_sub : Subgroup.zpowers (⟨q, hqQ⟩ : Q) = Cq :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_z, hCq_4])
    have hx_Cq : (⟨x, hxQ⟩ : Q) ∈ Cq := fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]; apply Subtype.ext
      change q * x = x * q
      calc q * x = (x * q * x⁻¹) * x := by rw [hxq]
      _ = x * q := by group
    have hx_zp : (⟨x, hxQ⟩ : Q) ∈ Subgroup.zpowers (⟨q, hqQ⟩ : Q) := heq_sub.symm ▸ hx_Cq
    rcases Subgroup.mem_zpowers_iff.mp hx_zp with ⟨m, hm⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  exact ⟨hQ_list, hQ_ord4_6, hC_Q, hz_cent_Q, hsq_z⟩

/-- In a `Q_8` subgroup `Q` with central involution `zbar`, every `w ∈ Q` satisfies
`w⁻¹ = w` or `w⁻¹ = w * zbar`. -/
private lemma q8_inv_eq_or_mul_z {G : Type*} [Group G] [Fintype G]
    {Q : Subgroup G} {zbar i0 j0 : G}
    (hzbar2 : zbar ^ 2 = 1) (hi02 : i0 ^ 2 = zbar) (hj02 : j0 ^ 2 = zbar)
    (hj0i0 : j0 * i0 * j0⁻¹ = i0⁻¹)
    (hQ_list : ∀ w ∈ Q, w = 1 ∨ w = i0 ∨ w = zbar ∨ w = i0⁻¹ ∨
      w = j0 ∨ w = j0 * i0 ∨ w = j0 * zbar ∨ w = j0 * i0⁻¹)
    (hz_cent : ∀ w ∈ Q, w * zbar = zbar * w)
    (hi0Q : i0 ∈ Q) (hj0Q : j0 ∈ Q) :
    ∀ w ∈ Q, w⁻¹ = w ∨ w⁻¹ = w * zbar := by
  have hi0_inv : i0⁻¹ = i0 * zbar := by
    calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
    _ = i0 * zbar := by rw [sq]; group
  have hj0_inv : j0⁻¹ = j0 * zbar := by
    calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
    _ = j0 * zbar := by rw [sq]; group
  have hij_ji : j0 * i0 = i0 * j0 * zbar := by
    calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
    _ = i0⁻¹ * j0 := by rw [hj0i0]
    _ = i0 * zbar * j0 := by rw [hi0_inv]
    _ = i0 * j0 * zbar := by rw [mul_assoc, ← hz_cent j0 hj0Q, ← mul_assoc]
  have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
    calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
    _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
    _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
    _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
    _ = j0 * zbar := (hz_cent j0 hj0Q).symm
    _ = j0⁻¹ := hj0_inv.symm
  intro w hwQ
  rcases hQ_list w hwQ with hw | hw | hw | hw | hw | hw | hw | hw
  · rw [hw]; left; simp
  · rw [hw]; right; exact hi0_inv
  · rw [hw]; left
    calc zbar⁻¹ = zbar⁻¹ * zbar ^ 2 := by rw [hzbar2, mul_one]
    _ = zbar := by rw [sq]; group
  · rw [hw]; right; rw [inv_inv]
    calc i0 = i0⁻¹ * i0 ^ 2 := by rw [sq]; group
    _ = i0⁻¹ * zbar := by rw [hi02]
  · rw [hw]; right; exact hj0_inv
  · rw [hw]; right
    have hsq : (j0 * i0) ^ 2 = zbar := by
      rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
      _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
      _ = zbar := by group
    calc (j0 * i0)⁻¹ = (j0 * i0)⁻¹ * (j0 * i0) ^ 2 * zbar := by rw [hsq, mul_assoc, ← sq, hzbar2, mul_one]
    _ = j0 * i0 * zbar := by rw [sq]; group
  · rw [hw]; right; rw [← hj0_inv, inv_inv]
    calc j0 = j0⁻¹ * j0 ^ 2 := by rw [sq]; group
    _ = j0⁻¹ * zbar := by rw [hj02]
  · rw [hw]; right
    have hsq : (j0 * i0⁻¹) ^ 2 = zbar := by
      rw [sq]; calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
      _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
      _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
      _ = zbar := by rw [hz_cent i0 hi0Q]; group
    calc (j0 * i0⁻¹)⁻¹ = (j0 * i0⁻¹)⁻¹ * (j0 * i0⁻¹) ^ 2 * zbar := by rw [hsq, mul_assoc, ← sq, hzbar2, mul_one]
    _ = j0 * i0⁻¹ * zbar := by rw [sq]; group

/-- In `G ≅ 2.S_4`, every element `t ∈ G \ L` with `t ^ 2 = zbar` is inverted by some `qbar ∈ Q ≅ Q_8`. -/
private lemma twoS4_exists_Q_inv_of_ord4_notL {G : Type*} [Group G] [Fintype G]
    {Q L : Subgroup G} {zbar i j a t : G}
    (hQ_norm : Q.Normal) (hQ_card : Fintype.card Q = 8) (hL_card : Fintype.card L = 24)
    (hQL : Q ≤ L) (hzbar_ne1 : zbar ≠ 1) (hzbar2 : zbar ^ 2 = 1)
    (hz_c : ∀ x : G, x * zbar = zbar * x)
    (hiQ : i ∈ Q) (hjQ : j ∈ Q) (hi_ord : orderOf i = 4) (hj_ord : orderOf j = 4)
    (hi2 : i ^ 2 = zbar) (hj2 : j ^ 2 = zbar) (hjij : j * i * j⁻¹ = i⁻¹)
    (hj_not : j ∉ Subgroup.zpowers i)
    (hQ_cosets : ∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i)
    (ha2 : a ^ 2 = i) (hja : j * a * j⁻¹ = a⁻¹)
    (ht2 : t ^ 2 = zbar) (hlL : t * a⁻¹ ∈ L)
    (hy3_cent : ∀ y ∈ L, orderOf y = 3 → ∀ x : G, x * y * x⁻¹ = y →
      x ∈ L ∧ (x ∈ Subgroup.zpowers y ∨ zbar⁻¹ * x ∈ Subgroup.zpowers y)) :
    ∃ qbar ∈ Q, qbar * t * qbar⁻¹ = t⁻¹ := by
  have ht_inv : t⁻¹ = t * zbar := by
    calc t⁻¹ = t⁻¹ * t ^ 2 * zbar := by rw [ht2, mul_assoc, ← sq, hzbar2, mul_one]
    _ = t * zbar := by rw [sq]; group
  have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hiQ hjQ hi_ord hj_ord hi2 hj2 hjij hj_not hQ_cosets
  have hfrom_inv : ∀ q ∈ Q, q ^ 2 = zbar → t * q * t⁻¹ = q⁻¹ → q * t * q⁻¹ = t⁻¹ := fun q _ hq2 hinv_q => by
    calc q * t * q⁻¹ = q * (t * q⁻¹ * t⁻¹) * t := by group
    _ = q * (t * q * t⁻¹)⁻¹ * t := by rw [conj_inv t]
    _ = q * q * t := by rw [hinv_q, inv_inv]
    _ = zbar * t := by rw [← sq, hq2]
    _ = t * zbar := (hz_c t).symm
    _ = t⁻¹ := ht_inv.symm
  have hi_inv : i⁻¹ = i * zbar := by
    calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
    _ = i * zbar := by rw [sq]; group
  have hj_inv : j⁻¹ = j * zbar := by
    calc j⁻¹ = j⁻¹ * j ^ 2 * zbar := by rw [hj2, mul_assoc, ← sq, hzbar2, mul_one]
    _ = j * zbar := by rw [sq]; group
  have hij_ji : j * i = i * j * zbar := by
    calc j * i = (j * i * j⁻¹) * j := by group
    _ = i⁻¹ * j := by rw [hjij]
    _ = i * zbar * j := by rw [hi_inv]
    _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
  have hij_sq : (i * j) ^ 2 = zbar := by
    rw [sq]; calc i * j * (i * j) = i * (j * i) * j := by group
    _ = i * (i * j * zbar) * j := by rw [hij_ji]
    _ = i ^ 2 * j ^ 2 * zbar := by rw [mul_assoc i (i * j * zbar) j, mul_assoc (i * j) zbar j, ← hz_c j, sq, sq]; group
    _ = zbar ^ 2 * zbar := by rw [hi2, hj2, sq]
    _ = zbar := by rw [hzbar2, one_mul]
  have hij_inv : (i * j)⁻¹ = j * i := by
    calc (i * j)⁻¹ = (i * j)⁻¹ * (i * j) ^ 2 * zbar := by rw [hij_sq, mul_assoc, ← sq, hzbar2, mul_one]
    _ = i * j * zbar := by rw [sq]; group
    _ = j * i := hij_ji.symm
  have ht2_conj : ∀ w : G, t * (t * w * t⁻¹) * t⁻¹ = w := fun w => by
    calc t * (t * w * t⁻¹) * t⁻¹ = t ^ 2 * w * (t ^ 2)⁻¹ := by rw [sq]; group
    _ = zbar * w * zbar⁻¹ := by rw [ht2]
    _ = w := by rw [← hz_c w]; group
  have htiQ : t * i * t⁻¹ ∈ Q := hQ_norm.conj_mem i hiQ t
  have hti_ord : orderOf (t * i * t⁻¹) = 4 := by rw [orderOf_conj_eq, hi_ord]
  rcases hq8.1 (t * i * t⁻¹) htiQ with h | h | h | h | h | h | h | h
  · rw [h, orderOf_one] at hti_ord; omega
  · have htjQ : t * j * t⁻¹ ∈ Q := hQ_norm.conj_mem j hjQ t
    have htj_ord : orderOf (t * j * t⁻¹) = 4 := by rw [orderOf_conj_eq, hj_ord]
    rcases hq8.1 (t * j * t⁻¹) htjQ with hj' | hj' | hj' | hj' | hj' | hj' | hj' | hj'
    · rw [hj', orderOf_one] at htj_ord; omega
    · exfalso
      have hij_eq : i = j := by
        calc i = t⁻¹ * (t * i * t⁻¹) * t := by group
        _ = t⁻¹ * (t * j * t⁻¹) * t := by rw [h, hj']
        _ = j := by group
      exact hj_not (hij_eq ▸ Subgroup.mem_zpowers i)
    · exfalso; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [hj'] at htj_ord; rw [htj_ord] at hd; exact absurd hd (by decide)
    · exfalso
      have hij_eq : i⁻¹ = j := by
        have hti_inv : t * i⁻¹ * t⁻¹ = i⁻¹ := by rw [conj_inv t, h]
        calc i⁻¹ = t⁻¹ * (t * i⁻¹ * t⁻¹) * t := by group
        _ = t⁻¹ * (t * j * t⁻¹) * t := by rw [hti_inv, hj']
        _ = j := by group
      exact hj_not (hij_eq ▸ inv_mem (Subgroup.mem_zpowers i))
    · exfalso
      have hl_comm_i : (t * a⁻¹) * i * (t * a⁻¹)⁻¹ = i := by
        have ha_i : a⁻¹ * i * a = i := by rw [← ha2]; group
        calc (t * a⁻¹) * i * (t * a⁻¹)⁻¹ = t * (a⁻¹ * i * a) * t⁻¹ := by group
        _ = t * i * t⁻¹ := by rw [ha_i]
        _ = i := h
      have hlQ : t * a⁻¹ ∈ Q := by
        by_contra hl_notQ
        have hl_dvd : orderOf (t * a⁻¹) ∣ 24 := by
          have := orderOf_dvd_card (x := (⟨t * a⁻¹, hlL⟩ : L)); rwa [Subgroup.orderOf_mk, hL_card] at this
        have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
          have hm := Subgroup.card_mul_index (Q.subgroupOf L)
          have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
            rw [Nat.card_eq_fintype_card, ← hQ_card]
            exact Fintype.card_congr
              { toFun := fun w => ⟨w.1.1, w.2⟩, invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩,
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
          rw [← Nat.card_eq_fintype_card]; omega
        have hl3Q : (t * a⁻¹) ^ 3 ∈ Q := by
          have hd := orderOf_dvd_card (x := QuotientGroup.mk' (Q.subgroupOf L) ⟨t * a⁻¹, hlL⟩)
          rw [hidx] at hd
          have h3 := orderOf_dvd_iff_pow_eq_one.mp hd
          rw [← map_pow] at h3; exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h3
        have hu3 : orderOf ((t * a⁻¹) ^ 16) = 3 := by
          have h3_eq1 : ((t * a⁻¹) ^ 16) ^ 3 = 1 := by
            rw [← pow_mul, show (16 * 3 : ℕ) = 24 * 2 by rfl, pow_mul]
            rw [orderOf_dvd_iff_pow_eq_one.mp hl_dvd, one_pow]
          have hne1 : (t * a⁻¹) ^ 16 ≠ 1 := by
            intro h16
            have h15 : (t * a⁻¹) ^ 15 ∈ Q := by rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul]; exact pow_mem hl3Q 5
            have h1Q : t * a⁻¹ ∈ Q := by
              have hh := Q.mul_mem (Q.inv_mem h15) (h16.symm ▸ Q.one_mem)
              rwa [show (t * a⁻¹) ^ 16 = (t * a⁻¹) ^ 15 * (t * a⁻¹) by rw [pow_succ], inv_mul_cancel_left] at hh
            exact hl_notQ h1Q
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one h3_eq1) with h1' | h3'
          · exact absurd (orderOf_eq_one_iff.mp h1') hne1
          · exact h3'
        have hu3_pow : ((t * a⁻¹) ^ 16) ^ 3 = 1 := by
          have hp := pow_orderOf_eq_one ((t * a⁻¹) ^ 16); rwa [hu3] at hp
        have hi_comm_u : i * (t * a⁻¹) ^ 16 * i⁻¹ = (t * a⁻¹) ^ 16 := by
          have hc1 : i * (t * a⁻¹) * i⁻¹ = t * a⁻¹ := by
            have hc0 : (t * a⁻¹)⁻¹ * i * (t * a⁻¹) = i := by
              calc (t * a⁻¹)⁻¹ * i * (t * a⁻¹) = (t * a⁻¹)⁻¹ * ((t * a⁻¹) * i * (t * a⁻¹)⁻¹) * (t * a⁻¹) := by rw [hl_comm_i]
              _ = i := by group
            calc i * (t * a⁻¹) * i⁻¹ = (t * a⁻¹) * ((t * a⁻¹)⁻¹ * i * (t * a⁻¹)) * i⁻¹ := by group
            _ = (t * a⁻¹) * i * i⁻¹ := by rw [hc0]
            _ = t * a⁻¹ := by group
          rw [conj_pow i, hc1]
        rcases hy3_cent ((t * a⁻¹) ^ 16) (pow_mem hlL 16) hu3 i hi_comm_u with ⟨_, hi_z | hi_z⟩
        · have hd : orderOf i ∣ 3 := by
            rcases Subgroup.mem_zpowers_iff.mp hi_z with ⟨n, hn⟩
            rw [← hn]; exact orderOf_dvd_of_pow_eq_one (by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu3_pow, one_zpow])
          rw [hi_ord] at hd; exact absurd hd (by decide)
        · have hd : orderOf (zbar⁻¹ * i) ∣ 3 := by
            rcases Subgroup.mem_zpowers_iff.mp hi_z with ⟨n, hn⟩
            rw [← hn]; exact orderOf_dvd_of_pow_eq_one (by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu3_pow, one_zpow])
          have hzi : zbar⁻¹ * i = i⁻¹ := by calc zbar⁻¹ * i = (i ^ 2)⁻¹ * i := by rw [hi2]
            _ = i⁻¹ := by rw [sq]; group
          rw [hzi, orderOf_inv, hi_ord] at hd; exact absurd hd (by decide)
      have hconj_j : (t * a⁻¹) * j * (t * a⁻¹)⁻¹ = j * i := by
        have haj : a⁻¹ * j * a = j * i := by
          calc a⁻¹ * j * a = (j * a * j⁻¹) * j * a := by rw [hja]
          _ = j * a ^ 2 := by rw [sq]; group
          _ = j * i := by rw [ha2]
        calc (t * a⁻¹) * j * (t * a⁻¹)⁻¹ = t * (a⁻¹ * j * a) * t⁻¹ := by group
        _ = t * (j * i) * t⁻¹ := by rw [haj]
        _ = (t * j * t⁻¹) * (t * i * t⁻¹) := by group
        _ = j * i := by rw [hj', h]
      have hi_j : i * j * i⁻¹ = j⁻¹ := by
        calc i * j * i⁻¹ = i * j * (i * zbar) := by rw [hi_inv]
        _ = i * (i * j * zbar) * zbar := by rw [mul_assoc i j (i * zbar), ← mul_assoc j i zbar, hij_ji]; group
        _ = i ^ 2 * j * zbar ^ 2 := by rw [sq, sq]; group
        _ = zbar * j := by rw [hi2, hzbar2, mul_one]
        _ = j * zbar := (hz_c j).symm
        _ = j⁻¹ := hj_inv.symm
      have hiter : ∀ m : ℤ, i ^ m * j * (i ^ m)⁻¹ = j ∨ i ^ m * j * (i ^ m)⁻¹ = j⁻¹ := fun m => by
        induction m using Int.induction_on with
        | zero => left; simp
        | succ m ih =>
          rw [zpow_add, zpow_one]
          rcases ih with h1' | h2'
          · right; calc i ^ (m : ℤ) * i * j * (i ^ (m : ℤ) * i)⁻¹ = i ^ (m : ℤ) * (i * j * i⁻¹) * (i ^ (m : ℤ))⁻¹ := by group
            _ = (i ^ (m : ℤ) * j * (i ^ (m : ℤ))⁻¹)⁻¹ := by rw [hi_j, ← conj_inv (i ^ (m : ℤ))]
            _ = j⁻¹ := by rw [h1']
          · left; calc i ^ (m : ℤ) * i * j * (i ^ (m : ℤ) * i)⁻¹ = i ^ (m : ℤ) * (i * j * i⁻¹) * (i ^ (m : ℤ))⁻¹ := by group
            _ = (i ^ (m : ℤ) * j * (i ^ (m : ℤ))⁻¹)⁻¹ := by rw [hi_j, ← conj_inv (i ^ (m : ℤ))]
            _ = j := by rw [h2', inv_inv]
        | pred m ih =>
          have hi_inv_j : i⁻¹ * j * i = j⁻¹ := by
            calc i⁻¹ * j * i = i⁻¹ * (i * j * i⁻¹)⁻¹ * i := by rw [hi_j, inv_inv]
            _ = j⁻¹ := by group
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
          rcases ih with h1' | h2'
          · right; calc i ^ (-(m : ℤ)) * i⁻¹ * j * (i ^ (-(m : ℤ)) * i⁻¹)⁻¹ = i ^ (-(m : ℤ)) * (i⁻¹ * j * i) * (i ^ (-(m : ℤ)))⁻¹ := by group
            _ = (i ^ (-(m : ℤ)) * j * (i ^ (-(m : ℤ)))⁻¹)⁻¹ := by rw [hi_inv_j, ← conj_inv (i ^ (-(m : ℤ)))]
            _ = j⁻¹ := by rw [h1']
          · left; calc i ^ (-(m : ℤ)) * i⁻¹ * j * (i ^ (-(m : ℤ)) * i⁻¹)⁻¹ = i ^ (-(m : ℤ)) * (i⁻¹ * j * i) * (i ^ (-(m : ℤ)))⁻¹ := by group
            _ = (i ^ (-(m : ℤ)) * j * (i ^ (-(m : ℤ)))⁻¹)⁻¹ := by rw [hi_inv_j, ← conj_inv (i ^ (-(m : ℤ)))]
            _ = j := by rw [h2', inv_inv]
      have hu_j : (t * a⁻¹) * j * (t * a⁻¹)⁻¹ = j ∨ (t * a⁻¹) * j * (t * a⁻¹)⁻¹ = j⁻¹ := by
        rcases hQ_cosets (t * a⁻¹) hlQ with hm | hm
        · rcases Subgroup.mem_zpowers_iff.mp hm with ⟨n, hn⟩; rw [← hn]; exact hiter n
        · rcases Subgroup.mem_zpowers_iff.mp hm with ⟨n, hn⟩
          have heq : t * a⁻¹ = j * i ^ n := by calc t * a⁻¹ = j * (j⁻¹ * (t * a⁻¹)) := by group
            _ = j * i ^ n := by rw [← hn]
          rw [heq]
          rcases hiter n with h1' | h2'
          · left; calc j * i ^ n * j * (j * i ^ n)⁻¹ = j * (i ^ n * j * (i ^ n)⁻¹) * j⁻¹ := by group
            _ = j * j * j⁻¹ := by rw [h1']
            _ = j := by group
          · right; calc j * i ^ n * j * (j * i ^ n)⁻¹ = j * (i ^ n * j * (i ^ n)⁻¹) * j⁻¹ := by group
            _ = j * j⁻¹ * j⁻¹ := by rw [h2']
            _ = j⁻¹ := by group
      rw [hconj_j] at hu_j
      rcases hu_j with h1' | h2'
      · have : i = 1 := by calc i = j⁻¹ * (j * i) := by group
          _ = j⁻¹ * j := by rw [h1']
          _ = 1 := inv_mul_cancel j
        rw [this, orderOf_one] at hi_ord; omega
      · have : i = zbar := by calc i = j⁻¹ * (j * i) := by group
          _ = j⁻¹ * j⁻¹ := by rw [h2']
          _ = (j ^ 2)⁻¹ := by rw [sq, mul_inv_rev]
          _ = zbar⁻¹ := by rw [hj2]
          _ = zbar := by calc zbar⁻¹ = zbar⁻¹ * zbar ^ 2 := by rw [hzbar2, mul_one]
            _ = zbar := by rw [sq]; group
        have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [← this, hi_ord] at hd; exact absurd hd (by decide)
    · exfalso
      have h2 := ht2_conj j; rw [hj'] at h2
      have h3 : t * (j * i) * t⁻¹ = j * zbar := by
        calc t * (j * i) * t⁻¹ = (t * j * t⁻¹) * (t * i * t⁻¹) := by group
        _ = j * i * i := by rw [hj', h]
        _ = j * zbar := by rw [mul_assoc, ← sq, hi2]
      rw [h3] at h2
      have : zbar = 1 := by calc zbar = j⁻¹ * (j * zbar) := by group
        _ = j⁻¹ * j := by rw [h2]
        _ = 1 := inv_mul_cancel j
      exact hzbar_ne1 this
    · exact ⟨j, hjQ, hfrom_inv j hjQ hj2 (hj'.trans hj_inv.symm)⟩
    · exfalso
      have h2 := ht2_conj j; rw [hj'] at h2
      have h3 : t * (j * i⁻¹) * t⁻¹ = j * zbar := by
        calc t * (j * i⁻¹) * t⁻¹ = (t * j * t⁻¹) * (t * i * t⁻¹)⁻¹ := by rw [← conj_inv t]; group
        _ = j * i⁻¹ * i⁻¹ := by rw [hj', h]
        _ = j * (i ^ 2)⁻¹ := by rw [mul_assoc, ← mul_inv_rev, ← sq]
        _ = j * zbar := by rw [hi2]; congr 1; calc zbar⁻¹ = zbar⁻¹ * zbar ^ 2 := by rw [hzbar2, mul_one]
          _ = zbar := by rw [sq]; group
      rw [h3] at h2
      have : zbar = 1 := by calc zbar = j⁻¹ * (j * zbar) := by group
        _ = j⁻¹ * j := by rw [h2]
        _ = 1 := inv_mul_cancel j
      exact hzbar_ne1 this
  · exfalso; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [h] at hti_ord; rw [hti_ord] at hd; exact absurd hd (by decide)
  · exact ⟨i, hiQ, hfrom_inv i hiQ hi2 h⟩
  · refine ⟨i * j, Q.mul_mem hiQ hjQ, hfrom_inv (i * j) (Q.mul_mem hiQ hjQ) hij_sq ?_⟩
    have htj : t * j * t⁻¹ = i := by rw [← h]; exact ht2_conj i
    calc t * (i * j) * t⁻¹ = (t * i * t⁻¹) * (t * j * t⁻¹) := by group
    _ = j * i := by rw [h, htj]
    _ = (i * j)⁻¹ := hij_inv.symm
  · refine ⟨j, hjQ, hfrom_inv j hjQ hj2 ?_⟩
    have htji : t * (j * i) * t⁻¹ = i := by rw [← h]; exact ht2_conj i
    have htj : t * j * t⁻¹ = i * (j * i)⁻¹ := by
      calc t * j * t⁻¹ = (t * (j * i) * t⁻¹) * (t * i * t⁻¹)⁻¹ := by group
      _ = i * (j * i)⁻¹ := by rw [htji, h]
    rw [htj, mul_inv_rev]
    group
  · refine ⟨i * j, Q.mul_mem hiQ hjQ, hfrom_inv (i * j) (Q.mul_mem hiQ hjQ) hij_sq ?_⟩
    have hti' : t * i * t⁻¹ = j⁻¹ := h.trans hj_inv.symm
    have htj : t * j * t⁻¹ = i⁻¹ := by
      have h2 := ht2_conj i; rw [hti', conj_inv t] at h2
      exact inv_inj.mp (by simpa [inv_inv] using h2)
    calc t * (i * j) * t⁻¹ = (t * i * t⁻¹) * (t * j * t⁻¹) := by group
    _ = j⁻¹ * i⁻¹ := by rw [hti', htj]
    _ = (i * j)⁻¹ := (mul_inv_rev i j).symm
  · refine ⟨j, hjQ, hfrom_inv j hjQ hj2 ?_⟩
    have hji_eq : j * i⁻¹ = i * j := by
      calc j * i⁻¹ = j * (i * zbar) := by rw [hi_inv]
      _ = (i * j * zbar) * zbar := by rw [← mul_assoc, hij_ji]
      _ = i * j := by rw [mul_assoc, ← sq, hzbar2, mul_one]
    have hti' : t * i * t⁻¹ = i * j := h.trans hji_eq
    have htij : t * (i * j) * t⁻¹ = i := by rw [← hti']; exact ht2_conj i
    calc t * j * t⁻¹ = (t * i * t⁻¹)⁻¹ * (t * (i * j) * t⁻¹) := by group
    _ = (i * j)⁻¹ * i := by rw [hti', htij]
    _ = (j * i) * i := by rw [hij_inv]
    _ = j * zbar := by rw [mul_assoc, ← sq, hi2]
    _ = j⁻¹ := hj_inv.symm

/-- **Elimination of Case 5 (`H ⧸ O_3(H) ≅ 2.S_4`)**:
1. `V_4`-purity on `K ⧸ Φ(K)` via `no_order24_of_conj_pm1` and `g = (a * j) * (w_1 + w_2 + w_3)`
   forces `[Q, K] = ⊥` (`coprime_trivial_on_frattini_implies_trivial`) and `C_K(a) = ⊥` (`no_order24`),
   so `K` is abelian and `a` inverts `K`.
2. If `y ∉ K`: `P_y = K ⋊ ⟨y⟩` is the unique Sylow `3`-subgroup of `C_H(y)` and is inverted by
   `t_0 ∈ M_y \ L_pre`, contradicting Lemma (`scalar3_in_P_of_3eig_cover`).
3. If `y ∈ K`: `Q ≤ C_H(y)` and `a ∈ M_y`, so `dim C_V(y) = 2r` with `Even r` (`r ≥ 2`) by
   `even_finrank_of_sq_eq_5_ZMod13`, `|K_y| ≤ 3^r` by `card_abelian_p3_le_3pow_finrank`,
   and `|S_4(Mbar)| ≤ 6 + 12 * 3^r < 13^r + 1`, contradicting `subspace_union_contradiction_of_lt`. -/
theorem kill_2S4 {H V : Type*} [Group H] [Fintype H] [Group.IsSolvable H]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hSR : IsSemiRational H)
    (ρ : H →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (hρz : ∀ v : V, ρ z v = -v)
    (hex_y : ∃ (y : H) (v : V), orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v)
    (hR39 : Order39RigidityHyp ρ)
    (h2S4 : Fintype.card (H ⧸ Op H 3) = 48 ∧
      ∃ (Q L : Subgroup (H ⧸ Op H 3)) (i j c0 a : H ⧸ Op H 3), Q.Normal ∧ L.Normal ∧
        Fintype.card Q = 8 ∧ Fintype.card L = 24 ∧ Q ≤ L ∧ i ∈ Q ∧ j ∈ Q ∧
        orderOf i = 4 ∧ orderOf j = 4 ∧ i ^ 2 = QuotientGroup.mk' (Op H 3) z ∧
        j ^ 2 = QuotientGroup.mk' (Op H 3) z ∧ j * i * j⁻¹ = i⁻¹ ∧ j ∉ Subgroup.zpowers i ∧
        (∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) ∧
        c0 ∈ L ∧ orderOf c0 = 3 ∧ c0 * i * c0⁻¹ = j ∧ c0 * j * c0⁻¹ = i * j ∧
        a ∉ L ∧ orderOf a = 8 ∧ a ^ 2 = i ∧ j * a * j⁻¹ = a⁻¹) : False := by
  let K := Op H 3
  have : K.Normal := Op_normal 3
  have hK : IsPGroup 3 K := Op_isPGroup 3
  let π := QuotientGroup.mk' K
  let zbar := π z
  have hzbar_ne1 : zbar ≠ 1 := by
    intro h1
    have hzK : z ∈ K := (mk'_eq_one_iff K z).mp h1
    obtain ⟨r, hr⟩ := hK ⟨z, hzK⟩
    have h3r : z ^ (3 ^ r) = 1 := congrArg Subtype.val hr
    have hz_ord : orderOf z = 2 := by
      have hd := orderOf_dvd_of_pow_eq_one hz2
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hz_ne1
      · exact h2
    have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
      (hz_ord ▸ dvd_rfl) (orderOf_dvd_of_pow_eq_one h3r)
    rw [hz_ord] at h1; omega
  have hzbar2 : zbar ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  rcases h2S4 with ⟨hcard48, Q, L, i, j, c0, a, hQ_norm, hL_norm, hQ_card, hL_card, hQL,
    hiQ, hjQ, hi_ord, hj_ord, hi2, hj2, hjij, hj_not, hQ_cosets, hc0L, hc0_ord, hc0i, hc0j,
    ha_notL, ha_ord, ha2, hja⟩
  change i ^ 2 = zbar at hi2
  change j ^ 2 = zbar at hj2
  obtain ⟨hC_a, hCl_a, ⟨haj_ord, haj_sq, hi_aj, hN_aj⟩, hcoset_GL, hQ_ord4_6, hGL_ord4_le12,
    hL_ord4_Q, hy3_props⟩ :=
    twoS4_structure hzbar_ne1 hzbar2 hcard48 hQ_norm hL_norm hQ_card hL_card hQL
      hiQ hjQ hi_ord hj_ord hi2 hj2 hjij hj_not hQ_cosets hc0L hc0_ord hc0i hc0j
      ha_notL ha_ord ha2 hja
  -- Note `z ∈ Z(H)` because `ρ z = -I_V`:
  have hz_cent : ∀ x : H, x * z = z * x := fun x => hfaith (by ext v; simp [hρz])
  let Φ : Subgroup H := (frattiniP K 3).map K.subtype
  have hΦ_le_K : Φ ≤ K := by rintro x ⟨k, _, rfl⟩; exact k.2
  have hΦ_norm : Φ.Normal :=
    { conj_mem := fun x hx g => by
        rcases hx with ⟨k, hk, rfl⟩
        let σg : MulAut K :=
          { toFun := fun u => ⟨g * u.1 * g⁻¹, (Op_normal 3).conj_mem u.1 u.2 g⟩
            invFun := fun u => ⟨g⁻¹ * u.1 * g, by have h := (Op_normal 3).conj_mem u.1 u.2 g⁻¹; rwa [inv_inv] at h⟩
            left_inv := fun u => Subtype.ext (by group)
            right_inv := fun u => Subtype.ext (by group)
            map_mul' := fun u v => Subtype.ext (by
              change g * (u.1 * v.1) * g⁻¹ = (g * u.1 * g⁻¹) * (g * v.1 * g⁻¹); group) }
        exact ⟨σg k, frattiniP_invariant 3 σg k hk, rfl⟩ }
  let H1 := H ⧸ Φ
  have hSR1 : IsSemiRational H1 := hSR.quotient Φ
  let π1 := QuotientGroup.mk' Φ
  let K1 : Subgroup H1 := K.map π1
  have hK1_norm : K1.Normal :=
    { conj_mem := fun y hy q => by
        rcases hy with ⟨k, hk, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ q
        exact ⟨g * k * g⁻¹, (Op_normal 3).conj_mem k hk g, by
          change π1 (g * k * g⁻¹) = π1 g * π1 k * (π1 g)⁻¹; rw [map_mul, map_mul, map_inv]⟩ }
  have hK1_pg : IsPGroup 3 K1 := by
    intro ⟨y, hy⟩
    rcases hy with ⟨k, hk, rfl⟩
    obtain ⟨r, hr⟩ := hK ⟨k, hk⟩
    have hk3 : k ^ (3 ^ r) = 1 := congrArg Subtype.val hr
    exact ⟨r, Subtype.ext (by change (π1 k) ^ (3 ^ r) = 1; rw [← map_pow, hk3, map_one])⟩
  have hK1_comm : ∀ x ∈ K1, ∀ y ∈ K1, x * y = y * x := by
    rintro _ ⟨a1, ha1, rfl⟩ _ ⟨a2, ha2, rfl⟩
    have hcomm_frat := (frattiniP_quotient_elemAbelian (K := K) 3).1
      (QuotientGroup.mk' (frattiniP K 3) ⟨a1, ha1⟩) (QuotientGroup.mk' (frattiniP K 3) ⟨a2, ha2⟩)
    have hdiff : (⟨a1, ha1⟩ : K) * ⟨a2, ha2⟩ * (⟨a2, ha2⟩ * ⟨a1, ha1⟩)⁻¹ ∈ frattiniP K 3 := by
      rw [← mk'_eq_one_iff (frattiniP K 3), map_mul, map_inv, map_mul, map_mul, hcomm_frat, mul_inv_cancel]
    have hmemΦ : a1 * a2 * (a2 * a1)⁻¹ ∈ Φ := ⟨_, hdiff, rfl⟩
    have h1 : π1 (a1 * a2 * (a2 * a1)⁻¹) = 1 := (mk'_eq_one_iff Φ _).mpr hmemΦ
    rw [map_mul, map_mul, map_inv, map_mul] at h1
    exact eq_of_mul_inv_eq_one h1
  have hK1_exp3 : ∀ x ∈ K1, x ^ 3 = 1 := by
    rintro _ ⟨a1, ha1, rfl⟩
    have h3 := (frattiniP_quotient_elemAbelian (K := K) 3).2 (QuotientGroup.mk' (frattiniP K 3) ⟨a1, ha1⟩)
    have hmem : (⟨a1, ha1⟩ : K) ^ 3 ∈ frattiniP K 3 := (mk'_eq_one_iff (frattiniP K 3) _).mp (by rwa [map_pow])
    have hmemΦ : a1 ^ 3 ∈ Φ := ⟨_, hmem, rfl⟩
    rw [← map_pow]; exact (mk'_eq_one_iff Φ _).mpr hmemΦ
  -- Projection `p1 : H1 →* H ⧸ K` with kernel `K1`:
  let p1 : H1 →* H ⧸ K := QuotientGroup.lift Φ π (fun x hx => (mk'_eq_one_iff K x).mpr (hΦ_le_K hx))
  have hp1_surj : Function.Surjective p1 := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q; exact ⟨π1 g, rfl⟩
  have hp1_ker : p1.ker = K1 := by
    ext y; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ y
    change π g = 1 ↔ π1 g ∈ K1
    rw [mk'_eq_one_iff K]
    constructor
    · intro hg; exact ⟨g, hg, rfl⟩
    · rintro ⟨k, hk, heq⟩
      have hdiff : k⁻¹ * g ∈ Φ := (QuotientGroup.eq (s := Φ)).mp heq
      have := K.mul_mem hk (hΦ_le_K hdiff); simpa using this
  let act1 (gbar : H ⧸ K) (w : K1) : K1 :=
    let g := (hp1_surj gbar).choose
    ⟨g * w.1 * g⁻¹, hK1_norm.conj_mem w.1 w.2 g⟩
  have hact1_eq : ∀ (g : H1) (w : K1), (act1 (p1 g) w).1 = g * w.1 * g⁻¹ := by
    intro g w
    dsimp [act1]
    let g0 := (hp1_surj (p1 g)).choose
    have hg0 : p1 g0 = p1 g := (hp1_surj (p1 g)).choose_spec
    have hdiff : g0 * g⁻¹ ∈ K1 := by
      rw [← hp1_ker]; change p1 (g0 * g⁻¹) = 1; rw [map_mul, map_inv, hg0, mul_inv_cancel]
    calc g0 * w.1 * g0⁻¹ = (g0 * g⁻¹) * (g * w.1 * g⁻¹) * (g0 * g⁻¹)⁻¹ := by group
    _ = g * w.1 * g⁻¹ := by
          rw [hK1_comm _ hdiff _ (hK1_norm.conj_mem w.1 w.2 g)]; group
  have hact1_mul : ∀ (g1 g2 : H ⧸ K) (w : K1), act1 (g1 * g2) w = act1 g1 (act1 g2 w) := by
    intro g1 g2 w
    obtain ⟨x1, rfl⟩ := hp1_surj g1
    obtain ⟨x2, rfl⟩ := hp1_surj g2
    apply Subtype.ext
    rw [← map_mul, hact1_eq (x1 * x2) w, hact1_eq x1 (act1 (p1 x2) w), hact1_eq x2 w]; group
  have hact1_one : ∀ w : K1, act1 1 w = w := fun w => Subtype.ext (by
    rw [← map_one p1, hact1_eq 1 w]; simp)
  have hact1_z : ∀ w : K1, act1 zbar w = w := fun w => Subtype.ext (by
    change (act1 (p1 (π1 z)) w).1 = w.1
    rw [hact1_eq (π1 z) w]
    rcases w.2 with ⟨k, _, hk⟩; rw [← hk]
    change π1 z * π1 k * (π1 z)⁻¹ = π1 k
    rw [← map_mul, ← map_inv, ← map_mul, ← hz_cent k]; group)
  have hact1_hom : ∀ (g : H ⧸ K) (w1 w2 : K1), act1 g (w1 * w2) = act1 g w1 * act1 g w2 := by
    intro g w1 w2
    obtain ⟨x, rfl⟩ := hp1_surj g
    apply Subtype.ext
    change (act1 (p1 x) (w1 * w2)).1 = (act1 (p1 x) w1).1 * (act1 (p1 x) w2).1
    rw [hact1_eq x (w1 * w2), hact1_eq x w1, hact1_eq x w2]; change x * (w1.1 * w2.1) * x⁻¹ = _; group
  have hact1_inv : ∀ (g : H ⧸ K) (w : K1), act1 g w⁻¹ = (act1 g w)⁻¹ := by
    intro g w
    have h1 := hact1_hom g w w⁻¹
    rw [mul_inv_cancel] at h1
    have h1_one : act1 g 1 = 1 := by
      obtain ⟨x, rfl⟩ := hp1_surj g
      apply Subtype.ext; rw [hact1_eq x 1]; simp
    rw [h1_one] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hno_fix_a : ∀ w : K1, act1 a w = w → w = 1 := by
    intro w hwa
    by_contra hw1
    -- Lift `a` to exact order-8 element `a1 ∈ H1`:
    let iso1 : H1 ⧸ K1 ≃* H ⧸ K :=
      (QuotientGroup.quotientMulEquivOfEq hp1_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective p1 hp1_surj)
    have ha_bar_ord : orderOf (iso1.symm a) = 8 := by rw [MulEquiv.orderOf_eq, ha_ord]
    obtain ⟨a1, ha1_map, ha1_ord⟩ := lift_two_element_exact K1 hK1_pg (e := 3) ha_bar_ord
    have hp1_a1 : p1 a1 = a := by
      have : iso1 (QuotientGroup.mk' K1 a1) = a := by rw [ha1_map, iso1.apply_symm_apply]
      exact this
    have hcomm_a1_w : Commute a1 w.1 := by
      rw [commute_iff_eq]
      have h1 : a1 * w.1 * a1⁻¹ = w.1 := by
        rw [← hact1_eq a1 w, hp1_a1, hwa]
      calc a1 * w.1 = (a1 * w.1 * a1⁻¹) * a1 := by group
      _ = w.1 * a1 := by rw [h1]
    have hC_a1 : ∀ q : H1 ⧸ K1, q * QuotientGroup.mk' K1 a1 * q⁻¹ = QuotientGroup.mk' K1 a1 →
        q ∈ Subgroup.zpowers (QuotientGroup.mk' K1 a1) := by
      intro q hq
      have hq' := congrArg iso1 hq
      rw [map_mul, map_mul, map_inv, ha1_map, iso1.apply_symm_apply] at hq'
      rcases Subgroup.mem_zpowers_iff.mp (hC_a (iso1 q) hq') with ⟨m, hm⟩
      refine ⟨m, iso1.injective ?_⟩
      rw [map_zpow, ha1_map, iso1.apply_symm_apply]; exact hm
    have hCl_a1 : ∀ (q : H1 ⧸ K1) (k : ℕ),
        q * QuotientGroup.mk' K1 a1 * q⁻¹ = (QuotientGroup.mk' K1 a1) ^ k →
        k % 8 = 1 ∨ k % 8 = 7 := by
      intro q k hqk
      have hqk' := congrArg iso1 hqk
      rw [map_mul, map_mul, map_inv, map_pow, ha1_map, iso1.apply_symm_apply] at hqk'
      exact hCl_a (iso1 q) k hqk'
    exact no_order24_of_conj_pm1 hSR1 K1 hK1_pg ha1_ord hC_a1 hCl_a1
      w.1 w.2 (fun h => hw1 (Subtype.ext h)) hcomm_a1_w
  have hW1_bot : ∀ w : K1, act1 i w = w → act1 j w = w⁻¹ → w = 1 := by
    intro w1 hwi hwj
    by_contra hw1_ne
    have ha2_w1 : act1 a (act1 a w1) = w1 := by rw [← hact1_mul, ← sq, ha2, hwi]
    have ha_w1_inv : act1 a w1 = w1⁻¹ := by
      have hfix : act1 a (w1 * act1 a w1) = w1 * act1 a w1 := by
        rw [hact1_hom, ha2_w1]; apply Subtype.ext; exact hK1_comm _ (act1 a w1).2 _ w1.2
      have hprod1 : w1 * act1 a w1 = 1 := hno_fix_a _ hfix
      exact eq_inv_of_mul_eq_one_right hprod1
    let w2 : K1 := act1 c0 w1
    let w3 : K1 := act1 a w2
    have hw2_j : act1 j w2 = w2 := by
      dsimp [w2]; rw [← hact1_mul]
      have h1 : j * c0 = c0 * i := by calc j * c0 = (c0 * i * c0⁻¹) * c0 := by rw [hc0i]
        _ = c0 * i := by group
      rw [h1, hact1_mul, hwi]
    have hw2_i : act1 i w2 = w2⁻¹ := by
      dsimp [w2]; rw [← hact1_mul]
      have h1 : i * c0 = c0 * (j * i) * zbar := by
        have hc0_ij_eq : c0 * (i * j) * c0⁻¹ = i := by
          have hi_inv : i⁻¹ = i * zbar := by
            calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
            _ = i * zbar := by rw [sq]; group
          have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
            change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
          have hij_ji : j * i = i * j * zbar := by
            calc j * i = (j * i * j⁻¹) * j := by group
            _ = i⁻¹ * j := by rw [hjij]
            _ = i * zbar * j := by rw [hi_inv]
            _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
          calc c0 * (i * j) * c0⁻¹ = (c0 * i * c0⁻¹) * (c0 * j * c0⁻¹) := by group
          _ = j * (i * j) := by rw [hc0i, hc0j]
          _ = (i * j * zbar) * j := by rw [← mul_assoc, hij_ji]
          _ = i * j * (j * zbar) := by rw [mul_assoc (i * j) zbar j, hz_c j]
          _ = i * j ^ 2 * zbar := by rw [sq]; group
          _ = i * zbar ^ 2 := by rw [hj2, mul_assoc, ← sq]
          _ = i := by rw [hzbar2, mul_one]
        have hi_c0 : i * c0 = c0 * (i * j) := by
          calc i * c0 = (c0 * (i * j) * c0⁻¹) * c0 := by rw [hc0_ij_eq]
          _ = c0 * (i * j) := by group
        have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
          change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
        have hij_ji : j * i = i * j * zbar := by
          have hi_inv : i⁻¹ = i * zbar := by
            calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
            _ = i * zbar := by rw [sq]; group
          calc j * i = (j * i * j⁻¹) * j := by group
          _ = i⁻¹ * j := by rw [hjij]
          _ = i * zbar * j := by rw [hi_inv]
          _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
        calc i * c0 = c0 * (i * j) := hi_c0
        _ = c0 * (i * j * zbar ^ 2) := by rw [hzbar2, mul_one]
        _ = c0 * (j * i) * zbar := by rw [sq, ← mul_assoc (i * j) zbar zbar, ← hij_ji]; group
      rw [h1, hact1_mul, hact1_z, hact1_mul, hact1_mul, hwi, hwj, hact1_inv]
    have hw3_i : act1 i w3 = w3⁻¹ := by
      dsimp [w3]; rw [← hact1_mul]
      have hia : i * a = a * i := by rw [← ha2]; group
      rw [hia, hact1_mul, hw2_i, hact1_inv]
    have hw3_j : act1 j w3 = w3⁻¹ := by
      dsimp [w3]; rw [← hact1_mul]
      have hja_eq : j * a = i⁻¹ * a * j := by
        calc j * a = (j * a * j⁻¹) * j := by group
        _ = a⁻¹ * j := by rw [hja]
        _ = (a ^ 2)⁻¹ * a * j := by rw [sq]; group
        _ = i⁻¹ * a * j := by rw [ha2]
      rw [hja_eq, hact1_mul, hact1_mul, hw2_j]
      have hiinv_act : act1 i⁻¹ (act1 a w2) = (act1 a w2)⁻¹ := by
        have h1 : act1 i⁻¹ (act1 a w2) = act1 (i * zbar) (act1 a w2) := by
          congr 1; calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
          _ = i * zbar := by rw [sq]; group
        rw [h1, hact1_mul, hact1_z]; exact hw3_i
      exact hiinv_act
    let w : K1 := w1 * w2 * w3
    have hw_aj : act1 (a * j) w = w := by
      dsimp [w]
      rw [hact1_hom, hact1_hom, hact1_mul, hact1_mul, hact1_mul,
        hwj, hact1_inv, ha_w1_inv, inv_inv, hw2_j, hw3_j, hact1_inv]
      have ha_w3 : act1 a w3 = w2⁻¹ := by
        dsimp [w3]; rw [← hact1_mul, ← sq, ha2, hw2_i]
      rw [ha_w3, inv_inv]
      apply Subtype.ext
      change w1.1 * w3.1 * w2.1 = w1.1 * w2.1 * w3.1
      rw [mul_assoc w1.1, hK1_comm _ w3.2 _ w2.2, ← mul_assoc]
    have hw_i : act1 i w = w1 * w2⁻¹ * w3⁻¹ := by
      dsimp [w]; rw [hact1_hom, hact1_hom, hwi, hw2_i, hw3_i]
    have hw2_ne1 : w2 ≠ 1 := fun h => hw1_ne (by
      have := congrArg (act1 c0⁻¹) h
      dsimp [w2] at this
      rw [← hact1_mul, inv_mul_cancel, hact1_one] at this
      have h1 : act1 c0⁻¹ 1 = 1 := by
        obtain ⟨x, hx⟩ := hp1_surj c0⁻¹; rw [← hx]; apply Subtype.ext; rw [hact1_eq x 1]; simp
      exact this.trans h1)
    have hw_ne1 : w ≠ 1 := by
      intro h1
      have hi1 : act1 i w = 1 := by
        rw [h1]; obtain ⟨x, rfl⟩ := hp1_surj i; apply Subtype.ext; rw [hact1_eq x 1]; simp
      rw [hw_i] at hi1
      have hsq : w1 ^ 2 = 1 := by
        have hmul : w * (w1 * w2⁻¹ * w3⁻¹) = 1 := by rw [h1, hi1, mul_one]
        apply Subtype.ext
        have h1' : (w1.1 * w2.1 * w3.1) * (w1.1 * w2.1⁻¹ * w3.1⁻¹) = 1 := congrArg Subtype.val hmul
        have hcomm2 : w2.1 * w1.1 = w1.1 * w2.1 := hK1_comm _ w2.2 _ w1.2
        have hcomm3 : w3.1 * w1.1 = w1.1 * w3.1 := hK1_comm _ w3.2 _ w1.2
        have hcomm32 : w3.1 * w2.1⁻¹ = w2.1⁻¹ * w3.1 := hK1_comm _ w3.2 _ (K1.inv_mem w2.2)
        have hcalc : (w1.1 * w2.1 * w3.1) * (w1.1 * w2.1⁻¹ * w3.1⁻¹) = w1.1 ^ 2 := by
          rw [sq]
          calc w1.1 * w2.1 * w3.1 * (w1.1 * w2.1⁻¹ * w3.1⁻¹)
              = w1.1 * w2.1 * (w3.1 * w1.1) * w2.1⁻¹ * w3.1⁻¹ := by group
          _ = w1.1 * (w2.1 * w1.1) * (w3.1 * w2.1⁻¹) * w3.1⁻¹ := by rw [hcomm3]; group
          _ = w1.1 * (w1.1 * w2.1) * (w2.1⁻¹ * w3.1) * w3.1⁻¹ := by rw [hcomm2, hcomm32]
          _ = w1.1 * w1.1 := by group
        exact hcalc.symm.trans h1'
      have hw1_3 : w1 ^ 3 = 1 := Subtype.ext (hK1_exp3 w1.1 w1.2)
      exact hw1_ne (by calc w1 = w1 ^ 3 * (w1 ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [hw1_3, hsq]; group)
    have hwi_ne_w : act1 i w ≠ w := by
      intro heq
      rw [hw_i] at heq
      have h23 : w2 * w3 = 1 := by
        have h1 : w1⁻¹ * (w1 * w2⁻¹ * w3⁻¹) = w1⁻¹ * (w1 * w2 * w3) := congrArg (w1⁻¹ * ·) heq
        simp only [mul_assoc, inv_mul_cancel_left] at h1
        have hsq : (w2 * w3) ^ 2 = 1 := by
          apply Subtype.ext
          change (w2.1 * w3.1) ^ 2 = 1
          have h1' : w2.1⁻¹ * w3.1⁻¹ = w2.1 * w3.1 := congrArg Subtype.val h1
          have hcomm32 : w3.1 * w2.1⁻¹ = w2.1⁻¹ * w3.1 := hK1_comm _ w3.2 _ (K1.inv_mem w2.2)
          rw [sq]
          calc w2.1 * w3.1 * (w2.1 * w3.1) = w2.1 * w3.1 * (w2.1⁻¹ * w3.1⁻¹) := by rw [← h1']
          _ = w2.1 * (w3.1 * w2.1⁻¹) * w3.1⁻¹ := by group
          _ = w2.1 * (w2.1⁻¹ * w3.1) * w3.1⁻¹ := by rw [hcomm32]
          _ = 1 := by group
        have h3 : (w2 * w3) ^ 3 = 1 := Subtype.ext (hK1_exp3 _ (w2 * w3).2)
        calc w2 * w3 = (w2 * w3) ^ 3 * ((w2 * w3) ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [h3, hsq]; group
      have hj23 : act1 j (w2 * w3) = 1 := by
        rw [h23]; obtain ⟨x, rfl⟩ := hp1_surj j; apply Subtype.ext; rw [hact1_eq x 1]; simp
      rw [hact1_hom, hw2_j, hw3_j] at hj23
      have hw2_sq : w2 ^ 2 = 1 := by
        have h1 : (w2 * w3) * (w2 * w3⁻¹) = 1 := by rw [h23, hj23, mul_one]
        apply Subtype.ext
        have h1' : (w2.1 * w3.1) * (w2.1 * w3.1⁻¹) = 1 := congrArg Subtype.val h1
        have hcomm32 : w3.1 * w2.1 = w2.1 * w3.1 := hK1_comm _ w3.2 _ w2.2
        change w2.1 ^ 2 = 1; rw [sq]
        calc w2.1 * w2.1 = w2.1 * (w2.1 * w3.1) * w3.1⁻¹ := by group
        _ = w2.1 * (w3.1 * w2.1) * w3.1⁻¹ := by rw [hcomm32]
        _ = 1 := by simpa [mul_assoc] using h1'
      have hw2_3 : w2 ^ 3 = 1 := Subtype.ext (hK1_exp3 w2.1 w2.2)
      exact hw2_ne1 (by calc w2 = w2 ^ 3 * (w2 ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [hw2_3, hw2_sq]; group)
    have hwi_ne_winv : act1 i w ≠ w⁻¹ := by
      intro heq
      rw [hw_i] at heq
      have hw1_sq : w1 ^ 2 = 1 := by
        have h1 : (w1 * w2⁻¹ * w3⁻¹) * (w1 * w2 * w3) = 1 := by
          rw [heq]; exact inv_mul_cancel w
        apply Subtype.ext
        have h1' : (w1.1 * w2.1⁻¹ * w3.1⁻¹) * (w1.1 * w2.1 * w3.1) = 1 := congrArg Subtype.val h1
        have hcomm2 : w2.1⁻¹ * w1.1 = w1.1 * w2.1⁻¹ := hK1_comm _ (K1.inv_mem w2.2) _ w1.2
        have hcomm3 : w3.1⁻¹ * w1.1 = w1.1 * w3.1⁻¹ := hK1_comm _ (K1.inv_mem w3.2) _ w1.2
        have hcomm32 : w3.1⁻¹ * w2.1 = w2.1 * w3.1⁻¹ := hK1_comm _ (K1.inv_mem w3.2) _ w2.2
        change w1.1 ^ 2 = 1; rw [sq]
        calc w1.1 * w1.1 = w1.1 * (w1.1 * w2.1⁻¹) * (w2.1 * w3.1⁻¹) * w3.1 := by group
        _ = w1.1 * (w2.1⁻¹ * w1.1) * (w3.1⁻¹ * w2.1) * w3.1 := by rw [hcomm2, hcomm32]
        _ = w1.1 * w2.1⁻¹ * (w1.1 * w3.1⁻¹) * w2.1 * w3.1 := by group
        _ = w1.1 * w2.1⁻¹ * (w3.1⁻¹ * w1.1) * w2.1 * w3.1 := by rw [hcomm3]
        _ = 1 := by simpa [mul_assoc] using h1'
      have hw1_3 : w1 ^ 3 = 1 := Subtype.ext (hK1_exp3 w1.1 w1.2)
      exact hw1_ne (by calc w1 = w1 ^ 3 * (w1 ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [hw1_3, hw1_sq]; group)
    let iso1 : H1 ⧸ K1 ≃* H ⧸ K :=
      (QuotientGroup.quotientMulEquivOfEq hp1_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective p1 hp1_surj)
    have haj_bar_ord : orderOf (iso1.symm (a * j)) = 4 := by rw [MulEquiv.orderOf_eq, haj_ord]
    obtain ⟨q1, hq1_map, hq1_ord⟩ := lift_two_element_exact K1 hK1_pg (e := 2) haj_bar_ord
    have hp1_q1 : p1 q1 = a * j := by
      have : iso1 (QuotientGroup.mk' K1 q1) = a * j := by rw [hq1_map, iso1.apply_symm_apply]
      exact this
    have hcomm_q1_w : Commute q1 w.1 := by
      rw [commute_iff_eq]
      have h1 : q1 * w.1 * q1⁻¹ = w.1 := by rw [← hact1_eq q1 w, hp1_q1, hw_aj]
      calc q1 * w.1 = (q1 * w.1 * q1⁻¹) * q1 := by group
      _ = w.1 * q1 := by rw [h1]
    obtain ⟨x1, k, hk_mod, hx1_q, hx1_w⟩ := exists_conj_mod12_of_SR hSR1 hcomm_q1_w hq1_ord
      (fun h => hw_ne1 (Subtype.ext h)) ⟨1, by rw [pow_one]; exact hK1_exp3 w.1 w.2⟩
    have hx1_norm : p1 x1 ∈ Subgroup.normalizer (Subgroup.zpowers (a * j)) := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers (a * j) : Set (H ⧸ K))) ?_
      rintro u ⟨m, rfl⟩
      refine ⟨m * (k : ℤ), ?_⟩
      have h1 := congrArg p1 hx1_q
      rw [map_mul, map_mul, map_inv, map_pow, hp1_q1] at h1
      calc (a * j) ^ (m * (k : ℤ)) = ((a * j) ^ (k : ℤ)) ^ m := by rw [mul_comm, zpow_mul]
      _ = ((a * j) ^ k) ^ m := by rw [zpow_natCast]
      _ = (p1 x1 * (a * j) * (p1 x1)⁻¹) ^ m := by rw [← h1]
      _ = p1 x1 * (a * j) ^ m * (p1 x1)⁻¹ := (map_zpow (MulAut.conj (p1 x1)) (a * j) m).symm
    have hact_x1_w : act1 (p1 x1) w = w ^ k := Subtype.ext (by
      rw [hact1_eq x1 w]; exact hx1_w)
    have hw_pow_k : w ^ k = w ∨ w ^ k = w⁻¹ := by
      have hw3 : w ^ 3 = 1 := Subtype.ext (hK1_exp3 w.1 w.2)
      have hrem : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hdiv := (Nat.div_add_mod k 3).symm
      rcases hrem with r1 | r2
      · left; conv_lhs => rw [hdiv, pow_add, pow_mul, hw3, one_pow, one_mul, r1, pow_one]
      · right; conv_lhs => rw [hdiv, pow_add, pow_mul, hw3, one_pow, one_mul, r2]
        calc w ^ 2 = w ^ 3 * w⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
        _ = w⁻¹ := by rw [hw3, one_mul]
    rcases hN_aj (p1 x1) hx1_norm with hmem | hmem
    · rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hfix_w : act1 (p1 x1) w = w := by
        rw [← hm]
        have hiter : ∀ n : ℤ, act1 ((a * j) ^ n) w = w := fun n => by
          induction n using Int.induction_on with
          | zero => rw [zpow_zero]; exact hact1_one w
          | succ n ih => rw [zpow_add, zpow_one, hact1_mul, hw_aj, ih]
          | pred n ih =>
            have hinv_aj : act1 (a * j)⁻¹ w = w := by
              have h1 := congrArg (act1 (a * j)⁻¹) hw_aj
              rw [← hact1_mul, inv_mul_cancel, hact1_one] at h1; exact h1.symm
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hact1_mul, hinv_aj, ih]
        exact hiter m
      have hfix_q : (a * j) ^ k = a * j := by
        have h1 := congrArg p1 hx1_q
        rw [map_mul, map_mul, map_inv, map_pow, hp1_q1, ← hm] at h1
        have hc : (a * j) ^ m * (a * j) * ((a * j) ^ m)⁻¹ = a * j := by rw [((Commute.refl (a * j)).zpow_left m).eq]; group
        exact h1.symm.trans hc
      have hk4 : k % 4 = 1 := by
        have hmod := pow_inj_mod.mp (hfix_q.trans (pow_one _).symm)
        rwa [haj_ord] at hmod
      have hk5 : k % 12 = 5 := by omega
      have hwk_inv : w ^ k = w⁻¹ := by
        have hw3 : w ^ 3 = 1 := Subtype.ext (hK1_exp3 w.1 w.2)
        have hdiv := (Nat.div_add_mod k 3).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, hw3, one_pow, one_mul, show k % 3 = 2 by omega]
        calc w ^ 2 = w ^ 3 * w⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
        _ = w⁻¹ := by rw [hw3, one_mul]
      have hw_sq : w ^ 2 = 1 := by
        have h2 : w = w⁻¹ := hfix_w.symm.trans (hact_x1_w.trans hwk_inv)
        calc w ^ 2 = w * w := sq w
        _ = w * w⁻¹ := by rw [← h2]
        _ = 1 := mul_inv_cancel w
      have hw3 : w ^ 3 = 1 := Subtype.ext (hK1_exp3 w.1 w.2)
      exact hw_ne1 (by calc w = w ^ 3 * (w ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [hw3, hw_sq]; group)
    · rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hx1_eq : p1 x1 = i * (a * j) ^ m := by
        calc p1 x1 = i * (i⁻¹ * p1 x1) := by group
        _ = i * (a * j) ^ m := by rw [← hm]
      have hiter : ∀ n : ℤ, act1 ((a * j) ^ n) w = w := fun n => by
        induction n using Int.induction_on with
        | zero => rw [zpow_zero]; exact hact1_one w
        | succ n ih => rw [zpow_add, zpow_one, hact1_mul, hw_aj, ih]
        | pred n ih =>
          have hinv_aj : act1 (a * j)⁻¹ w = w := by
            have h1 := congrArg (act1 (a * j)⁻¹) hw_aj
            rw [← hact1_mul, inv_mul_cancel, hact1_one] at h1; exact h1.symm
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hact1_mul, hinv_aj, ih]
      have hact_i : act1 i w = w ^ k := by
        rw [← hact_x1_w, hx1_eq, hact1_mul, hiter m]
      rcases hw_pow_k with h1 | h2
      · exact hwi_ne_w (hact_i.trans h1)
      · exact hwi_ne_winv (hact_i.trans h2)
  have hQ_triv_K1 : ∀ q ∈ Q, ∀ w : K1, act1 q w = w := by
    have hinv_act : ∀ (u : H ⧸ K) (w : K1), u ^ 2 = zbar → act1 u (act1 u w) = w := fun u w hu2 => by
      rw [← hact1_mul, ← sq, hu2, hact1_z]
    have hK1_comm_sub : ∀ x y : K1, x * y = y * x := fun x y => Subtype.ext (hK1_comm x.1 x.2 y.1 y.2)
    have hfix_W1_aux : ∀ w : K1, act1 i w = w → act1 j w = w := by
      intro w hwi
      let u : K1 := w * (act1 j w)⁻¹
      have hui : act1 i u = u := by
        dsimp [u]; rw [hact1_hom, hwi, hact1_inv]
        congr 2; rw [← hact1_mul]
        have hij : i * j = j * i * zbar := by
          have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
            change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
          have hi_inv : i⁻¹ = i * zbar := by
            calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
            _ = i * zbar := by rw [sq]; group
          calc i * j = (j * i * j⁻¹)⁻¹ * j := by rw [hjij, inv_inv]
          _ = j * i⁻¹ := by group
          _ = j * i * zbar := by rw [hi_inv]; group
        rw [hij, hact1_mul, hact1_z, hact1_mul, hwi]
      have huj : act1 j u = u⁻¹ := by
        dsimp [u]; rw [hact1_hom, hact1_inv, hinv_act j w hj2, mul_inv_rev, inv_inv, hK1_comm_sub]
      have hu1 : u = 1 := hW1_bot u hui huj
      exact (mul_inv_eq_one.mp hu1).symm
    have hfix_i : ∀ w : K1, act1 i w = w := by
      intro w
      let wm : K1 := w * (act1 i w)⁻¹
      have hwm_i : act1 i wm = wm⁻¹ := by
        dsimp [wm]; rw [hact1_hom, hact1_inv, hinv_act i w hi2, mul_inv_rev, inv_inv, hK1_comm_sub]
      have hwm_plus : wm * act1 j wm = 1 := by
        let u := wm * act1 j wm
        have huj : act1 j u = u := by
          dsimp [u]; rw [hact1_hom, hinv_act j wm hj2]; exact hK1_comm_sub _ _
        have hui : act1 i u = u⁻¹ := by
          dsimp [u]; rw [hact1_hom, hwm_i]
          have hij : i * j = j * i * zbar := by
            have hi_inv : i⁻¹ = i * zbar := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i * zbar := by rw [sq]; group
            calc i * j = (j * i * j⁻¹)⁻¹ * j := by rw [hjij, inv_inv]
            _ = j * i⁻¹ := by group
            _ = j * i * zbar := by rw [hi_inv]; group
          rw [← hact1_mul, hij, hact1_mul, hact1_z, hact1_mul, hwm_i, hact1_inv]
          calc wm⁻¹ * (act1 j wm)⁻¹ = (act1 j wm)⁻¹ * wm⁻¹ := hK1_comm_sub _ _
          _ = (wm * act1 j wm)⁻¹ := (mul_inv_rev wm (act1 j wm)).symm
        let v := act1 c0⁻¹ u
        have hvi : act1 i v = v := by
          dsimp [v]; rw [← hact1_mul]
          have h1 : i * c0⁻¹ = c0⁻¹ * j := by
            calc i * c0⁻¹ = c0⁻¹ * (c0 * i * c0⁻¹) := by group
            _ = c0⁻¹ * j := by rw [hc0i]
          rw [h1, hact1_mul, huj]
        have hvj : act1 j v = v⁻¹ := by
          dsimp [v]; rw [← hact1_mul]
          have hc0_ij_eq : c0 * (i * j) * c0⁻¹ = i := by
            have hi_inv : i⁻¹ = i * zbar := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i * zbar := by rw [sq]; group
            have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
              change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
            have hij_ji : j * i = i * j * zbar := by
              calc j * i = (j * i * j⁻¹) * j := by group
              _ = i⁻¹ * j := by rw [hjij]
              _ = i * zbar * j := by rw [hi_inv]
              _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
            calc c0 * (i * j) * c0⁻¹ = (c0 * i * c0⁻¹) * (c0 * j * c0⁻¹) := by group
            _ = j * (i * j) := by rw [hc0i, hc0j]
            _ = (i * j * zbar) * j := by rw [← mul_assoc, hij_ji]
            _ = i * j * (j * zbar) := by rw [mul_assoc (i * j) zbar j, hz_c j]
            _ = i * j ^ 2 * zbar := by rw [sq]; group
            _ = i * zbar ^ 2 := by rw [hj2, mul_assoc, ← sq]
            _ = i := by rw [hzbar2, mul_one]
          have h1 : j * c0⁻¹ = c0⁻¹ * (i * j) := by
            calc j * c0⁻¹ = c0⁻¹ * (c0 * j * c0⁻¹) := by group
            _ = c0⁻¹ * (i * j) := by rw [hc0j]
          rw [h1, hact1_mul, hact1_mul, huj, hui, hact1_inv]
        have hv1 : v = 1 := hW1_bot v hvi hvj
        have hu1 := congrArg (act1 c0) hv1
        dsimp [v] at hu1
        rw [← hact1_mul, mul_inv_cancel, hact1_one] at hu1
        have h1 : act1 c0 1 = 1 := by
          obtain ⟨x, rfl⟩ := hp1_surj c0; apply Subtype.ext; rw [hact1_eq x 1]; simp
        exact hu1.trans h1
      have hwm_minus : wm * (act1 j wm)⁻¹ = 1 := by
        let u := wm * (act1 j wm)⁻¹
        have huj : act1 j u = u⁻¹ := by
          dsimp [u]; rw [hact1_hom, hact1_inv, hinv_act j wm hj2]
          calc act1 j wm * wm⁻¹ = (act1 j wm)⁻¹⁻¹ * wm⁻¹ := by rw [inv_inv]
          _ = (wm * (act1 j wm)⁻¹)⁻¹ := (mul_inv_rev wm (act1 j wm)⁻¹).symm
        have hui : act1 i u = u⁻¹ := by
          dsimp [u]; rw [hact1_hom, hwm_i, hact1_inv]
          have hij : i * j = j * i * zbar := by
            have hi_inv : i⁻¹ = i * zbar := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i * zbar := by rw [sq]; group
            calc i * j = (j * i * j⁻¹)⁻¹ * j := by rw [hjij, inv_inv]
            _ = j * i⁻¹ := by group
            _ = j * i * zbar := by rw [hi_inv]; group
          rw [← hact1_mul, hij, hact1_mul, hact1_z, hact1_mul, hwm_i, hact1_inv, inv_inv]
          calc wm⁻¹ * act1 j wm = (act1 j wm)⁻¹⁻¹ * wm⁻¹ := by rw [inv_inv, hK1_comm_sub]
          _ = (wm * (act1 j wm)⁻¹)⁻¹ := (mul_inv_rev wm (act1 j wm)⁻¹).symm
        let v := act1 c0 u
        have hvi : act1 i v = v := by
          dsimp [v]; rw [← hact1_mul]
          have hc0_ij_eq : c0 * (i * j) * c0⁻¹ = i := by
            have hi_inv : i⁻¹ = i * zbar := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i * zbar := by rw [sq]; group
            have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
              change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
            have hij_ji : j * i = i * j * zbar := by
              calc j * i = (j * i * j⁻¹) * j := by group
              _ = i⁻¹ * j := by rw [hjij]
              _ = i * zbar * j := by rw [hi_inv]
              _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
            calc c0 * (i * j) * c0⁻¹ = (c0 * i * c0⁻¹) * (c0 * j * c0⁻¹) := by group
            _ = j * (i * j) := by rw [hc0i, hc0j]
            _ = (i * j * zbar) * j := by rw [← mul_assoc, hij_ji]
            _ = i * j * (j * zbar) := by rw [mul_assoc (i * j) zbar j, hz_c j]
            _ = i * j ^ 2 * zbar := by rw [sq]; group
            _ = i * zbar ^ 2 := by rw [hj2, mul_assoc, ← sq]
            _ = i := by rw [hzbar2, mul_one]
          have h1 : i * c0 = c0 * (i * j) := by
            calc i * c0 = (c0 * (i * j) * c0⁻¹) * c0 := by rw [hc0_ij_eq]
            _ = c0 * (i * j) := by group
          rw [h1, hact1_mul, hact1_mul, huj, hact1_inv, hui, inv_inv]
        have hvj : act1 j v = v⁻¹ := by
          dsimp [v]; rw [← hact1_mul]
          have h1 : j * c0 = c0 * i := by calc j * c0 = (c0 * i * c0⁻¹) * c0 := by rw [hc0i]
            _ = c0 * i := by group
          rw [h1, hact1_mul, hui, hact1_inv]
        have hv1 : v = 1 := hW1_bot v hvi hvj
        have hu1 := congrArg (act1 c0⁻¹) hv1
        dsimp [v] at hu1
        rw [← hact1_mul, inv_mul_cancel, hact1_one] at hu1
        have h1 : act1 c0⁻¹ 1 = 1 := by
          obtain ⟨x, hx⟩ := hp1_surj c0⁻¹; rw [← hx]; apply Subtype.ext; rw [hact1_eq x 1]; simp
        exact hu1.trans h1
      have hwm2 : wm ^ 2 = 1 := by
        have h1 : (wm * act1 j wm) * (wm * (act1 j wm)⁻¹) = 1 := by rw [hwm_plus, hwm_minus, mul_one]
        apply Subtype.ext
        have h1' : (wm.1 * (act1 j wm).1) * (wm.1 * (act1 j wm).1⁻¹) = 1 := congrArg Subtype.val h1
        have hc := hK1_comm _ (act1 j wm).2 _ wm.2
        change wm.1 ^ 2 = 1; rw [sq]
        calc wm.1 * wm.1 = wm.1 * (wm.1 * (act1 j wm).1) * (act1 j wm).1⁻¹ := by group
        _ = wm.1 * ((act1 j wm).1 * wm.1) * (act1 j wm).1⁻¹ := by rw [hc]
        _ = 1 := by simpa [mul_assoc] using h1'
      have hwm3 : wm ^ 3 = 1 := Subtype.ext (hK1_exp3 wm.1 wm.2)
      have hwm1 : wm = 1 := by
        calc wm = wm ^ 3 * (wm ^ 2)⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ']; group
        _ = 1 := by rw [hwm3, hwm2]; group
      exact (mul_inv_eq_one.mp hwm1).symm
    intro q hqQ w
    have hfix_j : act1 j w = w := hfix_W1_aux w (hfix_i w)
    have hiter_i : ∀ m : ℤ, act1 (i ^ m) w = w := fun m => by
      induction m using Int.induction_on with
      | zero => rw [zpow_zero]; exact hact1_one w
      | succ n ih => rw [zpow_add, zpow_one, hact1_mul, hfix_i, ih]
      | pred n ih =>
        have hi_inv : act1 i⁻¹ w = w := by
          have h1 := congrArg (act1 i⁻¹) (hfix_i w)
          rw [← hact1_mul, inv_mul_cancel, hact1_one] at h1; exact h1.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hact1_mul, hi_inv, ih]
    rcases hQ_cosets q hqQ with h | h
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩; exact hiter_i m
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      have hq_eq : q = j * i ^ m := by calc q = j * (j⁻¹ * q) := by group
        _ = j * i ^ m := by rw [← hm]
      rw [hq_eq, hact1_mul, hiter_i m, hfix_j]
  obtain ⟨i0, hi0_map, hi0_ord⟩ := lift_two_element_exact K hK (e := 2) hi_ord
  obtain ⟨j0, hj0_map, hj0_ord⟩ := lift_two_element_exact K hK (e := 2) hj_ord
  obtain ⟨a0, ha0_map, ha0_ord⟩ := lift_two_element_exact K hK (e := 3) ha_ord
  change π i0 = i at hi0_map
  change π j0 = j at hj0_map
  change π a0 = a at ha0_map
  change orderOf i0 = 4 at hi0_ord
  change orderOf j0 = 4 at hj0_ord
  change orderOf a0 = 8 at ha0_ord
  have hQ_cent_K : ∀ q : H, π q ∈ Q → ∀ k ∈ K, q * k * q⁻¹ = k := by
    have hcent_2 : ∀ q : H, π q ∈ Q → (∃ e : ℕ, q ^ (2 ^ e) = 1) → ∀ k ∈ K, q * k * q⁻¹ = k := by
      intro q hqQ ⟨e, hqe⟩ k hkK
      let Qq := Subgroup.zpowers q
      have hQq_cop : Nat.Coprime (Fintype.card Qq) (Fintype.card K) := by
        have hd1 : Fintype.card Qq ∣ 2 ^ e := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hqe
        obtain ⟨r, hr⟩ := hK.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hr; rw [hr]
        exact Nat.Coprime.coprime_dvd_left hd1 ((by decide : Nat.Coprime 2 3).pow e r)
      let φ : Qq →* MulAut K :=
        { toFun := fun u =>
            { toFun := fun x => ⟨u.1 * x.1 * u.1⁻¹, (Op_normal 3).conj_mem x.1 x.2 u.1⟩
              invFun := fun x => ⟨u.1⁻¹ * x.1 * u.1, by have h := (Op_normal 3).conj_mem x.1 x.2 u.1⁻¹; rwa [inv_inv] at h⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun x => Subtype.ext (by group)
              map_mul' := fun x y => Subtype.ext (by
                change u.1 * (x.1 * y.1) * u.1⁻¹ = (u.1 * x.1 * u.1⁻¹) * (u.1 * y.1 * u.1⁻¹); group) }
          map_one' := by ext x; simp
          map_mul' := fun u v => by
            ext x; change (u.1 * v.1) * x.1 * (u.1 * v.1)⁻¹ = u.1 * (v.1 * x.1 * v.1⁻¹) * u.1⁻¹; group }
      have htriv : ∀ (u : Qq) (x : K), φ u x * x⁻¹ ∈ frattiniP K 3 := by
        intro u x
        have huQ : π u.1 ∈ Q := by
          rcases Subgroup.mem_zpowers_iff.mp u.2 with ⟨m, hm⟩
          rw [← hm, map_zpow]; exact zpow_mem hqQ m
        have h1 : (act1 (π u.1) ⟨π1 x.1, ⟨x.1, x.2, rfl⟩⟩).1 = π1 x.1 :=
          congrArg Subtype.val (hQ_triv_K1 (π u.1) huQ ⟨π1 x.1, ⟨x.1, x.2, rfl⟩⟩)
        rw [show π u.1 = p1 (π1 u.1) from rfl, hact1_eq (π1 u.1)] at h1
        have h2 : π1 (u.1 * x.1 * u.1⁻¹ * x.1⁻¹) = 1 := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1, mul_inv_cancel]
        have hmemΦ : u.1 * x.1 * u.1⁻¹ * x.1⁻¹ ∈ Φ := (mk'_eq_one_iff Φ _).mp h2
        rcases hmemΦ with ⟨y, hy, hy_eq⟩
        have : φ u x * x⁻¹ = y := Subtype.ext hy_eq.symm
        exact this.symm ▸ hy
      have hall := coprime_trivial_on_frattini_implies_trivial hK hQq_cop φ htriv
      exact congrArg Subtype.val (hall ⟨q, Subgroup.mem_zpowers q⟩ ⟨k, hkK⟩)
    have ha0_sq_cent : ∀ k ∈ K, a0 ^ 2 * k * (a0 ^ 2)⁻¹ = k :=
      hcent_2 (a0 ^ 2) (by rw [map_pow, ha0_map, ha2]; exact hiQ)
        ⟨2, by rw [← pow_mul, show (2 * 2 ^ 2 : ℕ) = 8 by rfl, ← ha0_ord, pow_orderOf_eq_one]⟩
    have ha0_fpf : ∀ k ∈ K, a0 * k * a0⁻¹ = k → k = 1 := by
      intro k hkK hkfix
      by_contra hk1
      have hcomm : Commute a0 k := by
        rw [commute_iff_eq]; calc a0 * k = (a0 * k * a0⁻¹) * a0 := by group
        _ = k * a0 := by rw [hkfix]
      exact no_order24_of_conj_pm1 hSR K hK ha0_ord (ha0_map ▸ hC_a) (ha0_map ▸ hCl_a)
        k hkK hk1 hcomm
    let σa : MulAut K :=
      { toFun := fun k => ⟨a0 * k.1 * a0⁻¹, (Op_normal 3).conj_mem k.1 k.2 a0⟩
        invFun := fun k => ⟨a0⁻¹ * k.1 * a0, by have h := (Op_normal 3).conj_mem k.1 k.2 a0⁻¹; rwa [inv_inv] at h⟩
        left_inv := fun k => Subtype.ext (by group)
        right_inv := fun k => Subtype.ext (by group)
        map_mul' := fun x y => Subtype.ext (by
          change a0 * (x.1 * y.1) * a0⁻¹ = (a0 * x.1 * a0⁻¹) * (a0 * y.1 * a0⁻¹); group) }
    have hσa2 : ∀ k : K, σa (σa k) = k := fun k => Subtype.ext (by
      change a0 * (a0 * k.1 * a0⁻¹) * a0⁻¹ = k.1
      have h := ha0_sq_cent k.1 k.2; rw [sq] at h; simpa [mul_assoc] using h)
    have hσa_fpf : ∀ k : K, σa k = k → k = 1 := fun k hk => Subtype.ext (ha0_fpf k.1 k.2 (congrArg Subtype.val hk))
    have hK_abel_inv := fpf_involution_abelian_and_inverts σa hσa2 hσa_fpf
    have hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := fun x hx y hy =>
      congrArg Subtype.val (hK_abel_inv.2 ⟨x, hx⟩ ⟨y, hy⟩)
    intro q hqQ k hkK
    rcases hQ_cosets (π q) hqQ with h | h
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      let k1 : H := q * (i0 ^ m)⁻¹
      have hk1K : k1 ∈ K := by
        rw [← mk'_eq_one_iff K]; change π (q * (i0 ^ m)⁻¹) = 1
        rw [map_mul, map_inv, map_zpow, hi0_map, hm, mul_inv_cancel]
      have hi0_m : i0 ^ m * k * (i0 ^ m)⁻¹ = k := by
        have h1 : ∀ n : ℤ, i0 ^ n * k * (i0 ^ n)⁻¹ = k := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [zpow_add, zpow_one]
            calc i0 ^ (n : ℤ) * i0 * k * (i0 ^ (n : ℤ) * i0)⁻¹
                = i0 ^ (n : ℤ) * (i0 * k * i0⁻¹) * (i0 ^ (n : ℤ))⁻¹ := by group
            _ = i0 ^ (n : ℤ) * k * (i0 ^ (n : ℤ))⁻¹ := by
                  rw [hcent_2 i0 (hi0_map.symm ▸ hiQ) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hi0_ord]; exact pow_orderOf_eq_one i0⟩ k hkK]
            _ = k := ih
          | pred n ih =>
            have hi0_inv : i0⁻¹ * k * i0 = k := by
              have hc := hcent_2 i0 (hi0_map.symm ▸ hiQ) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hi0_ord]; exact pow_orderOf_eq_one i0⟩ k hkK
              calc i0⁻¹ * k * i0 = i0⁻¹ * (i0 * k * i0⁻¹) * i0 := by rw [hc]
              _ = k := by group
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
            calc i0 ^ (-(n : ℤ)) * i0⁻¹ * k * (i0 ^ (-(n : ℤ)) * i0⁻¹)⁻¹
                = i0 ^ (-(n : ℤ)) * (i0⁻¹ * k * i0) * (i0 ^ (-(n : ℤ)))⁻¹ := by group
            _ = i0 ^ (-(n : ℤ)) * k * (i0 ^ (-(n : ℤ)))⁻¹ := by rw [hi0_inv]
            _ = k := ih
        exact h1 m
      have hq_eq : q = k1 * i0 ^ m := by dsimp [k1]; group
      rw [hq_eq]
      calc k1 * i0 ^ m * k * (k1 * i0 ^ m)⁻¹ = k1 * (i0 ^ m * k * (i0 ^ m)⁻¹) * k1⁻¹ := by group
      _ = k1 * k * k1⁻¹ := by rw [hi0_m]
      _ = k := by rw [hK_comm k1 hk1K k hkK]; group
    · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      let k1 : H := q * (j0 * i0 ^ m)⁻¹
      have hk1K : k1 ∈ K := by
        rw [← mk'_eq_one_iff K]; change π (q * (j0 * i0 ^ m)⁻¹) = 1
        rw [map_mul, map_inv, map_mul, map_zpow, hj0_map, hi0_map]
        have hq_bar : π q = j * i ^ m := by calc π q = j * (j⁻¹ * π q) := by group
          _ = j * i ^ m := by rw [← hm]
        rw [hq_bar, mul_inv_cancel]
      have hi0_m : i0 ^ m * k * (i0 ^ m)⁻¹ = k := by
        have h1 : ∀ n : ℤ, i0 ^ n * k * (i0 ^ n)⁻¹ = k := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [zpow_add, zpow_one]
            calc i0 ^ (n : ℤ) * i0 * k * (i0 ^ (n : ℤ) * i0)⁻¹
                = i0 ^ (n : ℤ) * (i0 * k * i0⁻¹) * (i0 ^ (n : ℤ))⁻¹ := by group
            _ = i0 ^ (n : ℤ) * k * (i0 ^ (n : ℤ))⁻¹ := by
                  rw [hcent_2 i0 (hi0_map.symm ▸ hiQ) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hi0_ord]; exact pow_orderOf_eq_one i0⟩ k hkK]
            _ = k := ih
          | pred n ih =>
            have hi0_inv : i0⁻¹ * k * i0 = k := by
              have hc := hcent_2 i0 (hi0_map.symm ▸ hiQ) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hi0_ord]; exact pow_orderOf_eq_one i0⟩ k hkK
              calc i0⁻¹ * k * i0 = i0⁻¹ * (i0 * k * i0⁻¹) * i0 := by rw [hc]
              _ = k := by group
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
            calc i0 ^ (-(n : ℤ)) * i0⁻¹ * k * (i0 ^ (-(n : ℤ)) * i0⁻¹)⁻¹
                = i0 ^ (-(n : ℤ)) * (i0⁻¹ * k * i0) * (i0 ^ (-(n : ℤ)))⁻¹ := by group
            _ = i0 ^ (-(n : ℤ)) * k * (i0 ^ (-(n : ℤ)))⁻¹ := by rw [hi0_inv]
            _ = k := ih
        exact h1 m
      have hq_eq : q = k1 * (j0 * i0 ^ m) := by dsimp [k1]; group
      rw [hq_eq]
      calc k1 * (j0 * i0 ^ m) * k * (k1 * (j0 * i0 ^ m))⁻¹
          = k1 * (j0 * (i0 ^ m * k * (i0 ^ m)⁻¹) * j0⁻¹) * k1⁻¹ := by group
      _ = k1 * (j0 * k * j0⁻¹) * k1⁻¹ := by rw [hi0_m]
      _ = k1 * k * k1⁻¹ := by
            rw [hcent_2 j0 (hj0_map.symm ▸ hjQ) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hj0_ord]; exact pow_orderOf_eq_one j0⟩ k hkK]
      _ = k := by rw [hK_comm k1 hk1K k hkK]; group
  have ha0_fpf : ∀ k ∈ K, a0 * k * a0⁻¹ = k → k = 1 := by
    intro k hkK hkfix
    by_contra hk1
    have hcomm : Commute a0 k := by
      rw [commute_iff_eq]; calc a0 * k = (a0 * k * a0⁻¹) * a0 := by group
      _ = k * a0 := by rw [hkfix]
    exact no_order24_of_conj_pm1 hSR K hK ha0_ord (ha0_map ▸ hC_a) (ha0_map ▸ hCl_a)
      k hkK hk1 hcomm
  let σa : MulAut K :=
    { toFun := fun k => ⟨a0 * k.1 * a0⁻¹, (Op_normal 3).conj_mem k.1 k.2 a0⟩
      invFun := fun k => ⟨a0⁻¹ * k.1 * a0, by have h := (Op_normal 3).conj_mem k.1 k.2 a0⁻¹; rwa [inv_inv] at h⟩
      left_inv := fun k => Subtype.ext (by group)
      right_inv := fun k => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change a0 * (x.1 * y.1) * a0⁻¹ = (a0 * x.1 * a0⁻¹) * (a0 * y.1 * a0⁻¹); group) }
  have hσa2 : ∀ k : K, σa (σa k) = k := fun k => Subtype.ext (by
    change a0 * (a0 * k.1 * a0⁻¹) * a0⁻¹ = k.1
    have h := hQ_cent_K (a0 ^ 2) (by rw [map_pow, ha0_map, ha2]; exact hiQ) k.1 k.2
    rw [sq] at h; simpa [mul_assoc] using h)
  have hσa_fpf : ∀ k : K, σa k = k → k = 1 := fun k hk => Subtype.ext (ha0_fpf k.1 k.2 (congrArg Subtype.val hk))
  have hK_abel_inv := fpf_involution_abelian_and_inverts σa hσa2 hσa_fpf
  have ha0_inv_K : ∀ k ∈ K, a0 * k * a0⁻¹ = k⁻¹ := fun k hk =>
    congrArg Subtype.val (hK_abel_inv.1 ⟨k, hk⟩)
  have hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hK_abel_inv.2 ⟨x, hx⟩ ⟨y, hy⟩)
  obtain ⟨y, v0, hy3, hv0_ne, hyv0⟩ := hex_y
  let Wy : Submodule (ZMod 13) V :=
    { carrier := {v : V | ρ y v = v}
      add_mem' := fun {u w} hu hw => by change ρ y (u + w) = u + w; rw [map_add, hu, hw]
      zero_mem' := map_zero (ρ y)
      smul_mem' := fun r {u} hu => by change ρ y (r • u) = r • u; rw [map_smul, hu] }
  have hWy_nt : ∃ u : Wy, u ≠ 0 := ⟨⟨v0, hyv0⟩, fun h => hv0_ne (congrArg Subtype.val h)⟩
  let My : Subgroup H := Subgroup.normalizer (Subgroup.zpowers y)
  have hMy_stab : ∀ m ∈ My, ∀ v ∈ Wy, ρ m v ∈ Wy := by
    intro m hm v hv
    change ρ y (ρ m v) = ρ m v
    have hmem : m⁻¹ * y * m ∈ Subgroup.zpowers y := by
      have h1 := (Subgroup.mem_normalizer_iff.mp (inv_mem hm) y).mp (Subgroup.mem_zpowers y)
      simpa using h1
    have hfix_pow : ∀ w ∈ Subgroup.zpowers y, ρ w v = v := by
      rintro w ⟨n, rfl⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hv, ih]
      | pred n ih =>
        have hyinv : ρ y⁻¹ v = v := by
          have h := congrArg (ρ y⁻¹) hv
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
        dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
    have h2 := hfix_pow (m⁻¹ * y * m) hmem
    have h3 := congrArg (ρ m) h2
    rw [← LinearEquiv.mul_apply, ← map_mul, show m * (m⁻¹ * y * m) = y * m by group,
      map_mul, LinearEquiv.mul_apply] at h3
    exact h3
  by_cases hyK : y ∈ K
  ·
    have ha0_My : a0 ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨-m, ?_⟩
      calc y ^ (-m) = (y⁻¹) ^ m := by rw [zpow_neg, inv_zpow]
      _ = (a0 * y * a0⁻¹) ^ m := by rw [ha0_inv_K y hyK]
      _ = a0 * y ^ m * a0⁻¹ := (map_zpow (MulAut.conj a0) y m).symm
    have hQ_My : ∀ q : H, π q ∈ Q → q ∈ My := by
      intro q hqQ
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      calc y ^ m = (q * y * q⁻¹) ^ m := by rw [hQ_cent_K q hqQ y hyK]
      _ = q * y ^ m * q⁻¹ := (map_zpow (MulAut.conj q) y m).symm
    have hi0_My : i0 ∈ My := hQ_My i0 (hi0_map.symm ▸ hiQ)
    have hj0_My : j0 ∈ My := hQ_My j0 (hj0_map.symm ▸ hjQ)
    let i1 : H := a0 ^ 2
    have hi1_My : i1 ∈ My := pow_mem ha0_My 2
    have hi1_map : π i1 = i := by dsimp [i1]; rw [map_pow, ha0_map, ha2]
    have hi1_sq : i1 ^ 2 = z := by
      have h4 : i1 ^ 4 = 1 := by dsimp [i1]; rw [← pow_mul, show (2 * 4 : ℕ) = 8 by rfl, ← ha0_ord, pow_orderOf_eq_one]
      have hne1 : i1 ^ 2 ≠ 1 := by
        intro h1; dsimp [i1] at h1; rw [← pow_mul] at h1
        have hd : orderOf a0 ∣ 4 := orderOf_dvd_of_pow_eq_one h1
        rw [ha0_ord] at hd; exact absurd hd (by decide)
      exact (huniq (i1 ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
    have hj0_i1 : j0 * i1 * j0⁻¹ = i1⁻¹ := by
      let k' : H := (j0 * i1 * j0⁻¹) * i1
      have hk'K : k' ∈ K := by
        rw [← mk'_eq_one_iff K]; change π ((j0 * i1 * j0⁻¹) * i1) = 1
        rw [map_mul, map_mul, map_mul, map_inv, hj0_map, hi1_map, hjij, inv_mul_cancel]
      have hk'_comm : Commute k' i1⁻¹ := by
        rw [commute_iff_eq]
        have h1 := hQ_cent_K i1⁻¹ (by rw [map_inv, hi1_map]; exact Q.inv_mem hiQ) k' hk'K
        calc k' * i1⁻¹ = i1⁻¹ * (i1⁻¹⁻¹ * k' * i1⁻¹) := by group
        _ = i1⁻¹ * k' := by
              have h2 := hQ_cent_K i1 (hi1_map.symm ▸ hiQ) k' hk'K
              rw [inv_inv, h2]
      have hsq : (k' * i1⁻¹) ^ 2 = z := by
        have heq : k' * i1⁻¹ = j0 * i1 * j0⁻¹ := by dsimp [k']; group
        rw [heq, ← conj_pow j0, hi1_sq, hz_cent j0]; group
      rw [hk'_comm.mul_pow] at hsq
      have hi1inv_sq : (i1⁻¹) ^ 2 = z := by
        rw [inv_pow, hi1_sq]; calc z⁻¹ = z⁻¹ * z ^ 2 := by rw [hz2, mul_one]
        _ = z := by rw [sq]; group
      rw [hi1inv_sq] at hsq
      have hk'2 : k' ^ 2 = 1 := by
        calc k' ^ 2 = k' ^ 2 * z * z⁻¹ := by group
        _ = z * z⁻¹ := by rw [hsq]
        _ = 1 := mul_inv_cancel z
      have hk'1 : k' = 1 := by
        obtain ⟨r, hr⟩ := hK ⟨k', hk'K⟩
        have h3r : k' ^ (3 ^ r) = 1 := congrArg Subtype.val hr
        have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
          (orderOf_dvd_of_pow_eq_one hk'2) (orderOf_dvd_of_pow_eq_one h3r)
        exact orderOf_eq_one_iff.mp h1
      calc j0 * i1 * j0⁻¹ = k' * i1⁻¹ := by dsimp [k']; group
      _ = i1⁻¹ := by rw [hk'1, one_mul]
    let ρW : My →* (Wy ≃ₗ[ZMod 13] Wy) :=
      { toFun := fun m =>
          { toFun := fun u => ⟨ρ m.1 u.1, hMy_stab m.1 m.2 u.1 u.2⟩
            invFun := fun u => ⟨ρ m.1⁻¹ u.1, hMy_stab m.1⁻¹ (inv_mem m.2) u.1 u.2⟩
            left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
            map_add' := fun u w => Subtype.ext (map_add (ρ m.1) u.1 w.1)
            map_smul' := fun r u => Subtype.ext (map_smul (ρ m.1) r u.1) }
        map_one' := by ext u; change ρ 1 u.1 = u.1; simp
        map_mul' := fun m1 m2 => by ext u; change ρ (m1.1 * m2.1) u.1 = ρ m1.1 (ρ m2.1 u.1); simp }
    have hi1W_sq : ∀ u : Wy, ρW ⟨i1, hi1_My⟩ (ρW ⟨i1, hi1_My⟩ u) = -u := fun u => Subtype.ext (by
      change ρ i1 (ρ i1 u.1) = -u.1
      rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hi1_sq, hρz])
    have hj0W_anti : ∀ u : Wy, ρW ⟨j0, hj0_My⟩ (ρW ⟨i1, hi1_My⟩ u) =
        -(ρW ⟨i1, hi1_My⟩ (ρW ⟨j0, hj0_My⟩ u)) := fun u => Subtype.ext (by
      change ρ j0 (ρ i1 u.1) = -(ρ i1 (ρ j0 u.1))
      have h1 : j0 * i1 = z * i1 * j0 := by
        calc j0 * i1 = (j0 * i1 * j0⁻¹) * j0 := by group
        _ = i1⁻¹ * j0 := by rw [hj0_i1]
        _ = i1⁻¹ * i1 ^ 2 * z * j0 := by rw [hi1_sq, mul_assoc i1⁻¹ z z, ← sq z, hz2, mul_one]
        _ = z * i1 * j0 := by rw [sq, ← mul_assoc i1⁻¹ i1 i1, inv_mul_cancel, one_mul, hz_cent i1]
      rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
        LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz])
    let r : ℕ := Module.finrank (ZMod 13) (LinearMap.ker ((ρW ⟨i1, hi1_My⟩).toLinearMap - (5 : ZMod 13) • 1))
    have hdim_Wy : Module.finrank (ZMod 13) Wy = 2 * r :=
      (half_dim_eigenspace_of_anti_comm (ρW ⟨i1, hi1_My⟩) (ρW ⟨j0, hj0_My⟩) hi1W_sq hj0W_anti).symm
    let E5 : Submodule (ZMod 13) Wy := LinearMap.ker ((ρW ⟨i1, hi1_My⟩).toLinearMap - (5 : ZMod 13) • 1)
    have ha0_stab_E5 : ∀ u ∈ E5, ρW ⟨a0, ha0_My⟩ u ∈ E5 := by
      intro u hu
      have hu5 : ρW ⟨i1, hi1_My⟩ u = (5 : ZMod 13) • u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have hcomm_a0_i1 : i1 * a0 = a0 * i1 := by dsimp [i1]; group
      change ρW ⟨i1, hi1_My⟩ (ρW ⟨a0, ha0_My⟩ u) = (5 : ZMod 13) • ρW ⟨a0, ha0_My⟩ u
      calc ρW ⟨i1, hi1_My⟩ (ρW ⟨a0, ha0_My⟩ u)
          = ρW (⟨i1, hi1_My⟩ * ⟨a0, ha0_My⟩) u := (LinearEquiv.mul_apply _ _ u).symm.trans (by rw [map_mul])
      _ = ρW (⟨a0, ha0_My⟩ * ⟨i1, hi1_My⟩) u := by
            rw [show (⟨i1, hi1_My⟩ * ⟨a0, ha0_My⟩ : My) = ⟨a0, ha0_My⟩ * ⟨i1, hi1_My⟩ from Subtype.ext hcomm_a0_i1]
      _ = ρW ⟨a0, ha0_My⟩ (ρW ⟨i1, hi1_My⟩ u) := by rw [map_mul, LinearEquiv.mul_apply]
      _ = ρW ⟨a0, ha0_My⟩ ((5 : ZMod 13) • u) := by rw [hu5]
      _ = (5 : ZMod 13) • ρW ⟨a0, ha0_My⟩ u := map_smul _ _ _
    let f_a0 : E5 ≃ₗ[ZMod 13] E5 :=
      { toFun := fun u => ⟨ρW ⟨a0, ha0_My⟩ u.1, ha0_stab_E5 u.1 u.2⟩
        invFun := fun u => ⟨ρW ⟨a0, ha0_My⟩⁻¹ u.1, by
          have ha07 : (⟨a0, ha0_My⟩ : My)⁻¹ = ⟨a0, ha0_My⟩ ^ 7 := Subtype.ext (by
            change a0⁻¹ = a0 ^ 7
            calc a0⁻¹ = a0⁻¹ * a0 ^ 8 := by rw [← ha0_ord, pow_orderOf_eq_one, mul_one]
            _ = a0 ^ 7 := by rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]; group)
          rw [ha07, map_pow]
          have hiter : ∀ n : ℕ, ∀ w ∈ E5, ((ρW ⟨a0, ha0_My⟩) ^ n) w ∈ E5 := fun n => by
            induction n with
            | zero => intro w hw; exact hw
            | succ n ih => intro w hw; rw [pow_succ', LinearEquiv.mul_apply]; exact ha0_stab_E5 _ (ih w hw)
          exact hiter 7 u.1 u.2⟩
        left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
        right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
        map_add' := fun u w => Subtype.ext (map_add _ u.1 w.1)
        map_smul' := fun c u => Subtype.ext (map_smul _ c u.1) }
    have hf_a0_sq : ∀ u : E5, f_a0 (f_a0 u) = (5 : ZMod 13) • u := fun u => Subtype.ext (by
      change ρW ⟨a0, ha0_My⟩ (ρW ⟨a0, ha0_My⟩ u.1) = (5 : ZMod 13) • u.1
      have hu5 : ρW ⟨i1, hi1_My⟩ u.1 = (5 : ZMod 13) • u.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
      calc ρW ⟨a0, ha0_My⟩ (ρW ⟨a0, ha0_My⟩ u.1)
          = ρW ⟨i1, hi1_My⟩ u.1 := by
            rw [← LinearEquiv.mul_apply, ← map_mul, show (⟨a0, ha0_My⟩ * ⟨a0, ha0_My⟩ : My) = ⟨i1, hi1_My⟩ from Subtype.ext (sq a0).symm]
      _ = (5 : ZMod 13) • u.1 := hu5)
    have hr_even : Even r := even_finrank_of_sq_eq_5_ZMod13 f_a0 hf_a0_sq
    have hr_pos : 1 ≤ r := by
      have hpos := finrank_pos_of_nontrivial (p := 13) hWy_nt
      omega
    have hr_ge2 : 2 ≤ r := by rcases hr_even with ⟨s, hs⟩; omega
    let kerW := ρW.ker
    let Mbar := My ⧸ kerW
    let ρbar : Mbar →* (Wy ≃ₗ[ZMod 13] Wy) := QuotientGroup.lift kerW ρW (fun _ h => h)
    have hρbar_inj : Function.Injective ρbar := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq; obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      exact (mk'_eq_one_iff kerW m).mpr hq
    have hK_le_My : K ≤ My := fun k hkK => by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      have hck : k * y * k⁻¹ = y := by rw [hK_comm k hkK y hyK]; group
      calc y ^ m = (k * y * k⁻¹) ^ m := by rw [hck]
      _ = k * y ^ m * k⁻¹ := (map_zpow (MulAut.conj k) y m).symm
    let K_My : Subgroup My := K.subgroupOf My
    let Ky : Subgroup Mbar := K_My.map (QuotientGroup.mk' kerW)
    have hKy_pg : IsPGroup 3 Ky := by
      intro ⟨q, hq⟩; rcases hq with ⟨m, hm, rfl⟩
      obtain ⟨s, hs⟩ := hK ⟨m.1, hm⟩
      refine ⟨s, Subtype.ext (by
        change (QuotientGroup.mk' kerW m) ^ (3 ^ s) = 1
        rw [← map_pow]
        have hm1 : m ^ (3 ^ s) = 1 := Subtype.ext (by change m.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs)
        rw [hm1, map_one])⟩
    have hKy_comm : ∀ x y : Ky, x * y = y * x := by
      rintro ⟨_, ⟨m1, hm1, rfl⟩⟩ ⟨_, ⟨m2, hm2, rfl⟩⟩
      apply Subtype.ext
      change QuotientGroup.mk' kerW m1 * QuotientGroup.mk' kerW m2 =
        QuotientGroup.mk' kerW m2 * QuotientGroup.mk' kerW m1
      rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext (hK_comm m1.1 hm1 m2.1 hm2)
    have hKy_stab_E5 : ∀ k : Ky, ∀ u ∈ E5, ρbar k.1 u ∈ E5 := by
      rintro ⟨_, ⟨m, hm, rfl⟩⟩ u hu
      have hu5 : ρW ⟨i1, hi1_My⟩ u = (5 : ZMod 13) • u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      change ρW ⟨i1, hi1_My⟩ (ρW m u) = (5 : ZMod 13) • ρW m u
      have hcomm_i1_m : i1 * m.1 = m.1 * i1 := by
        have hc := hQ_cent_K i1 (hi1_map.symm ▸ hiQ) m.1 hm
        calc i1 * m.1 = (i1 * m.1 * i1⁻¹) * i1 := by group
        _ = m.1 * i1 := by rw [hc]
      calc ρW ⟨i1, hi1_My⟩ (ρW m u) = ρW (⟨i1, hi1_My⟩ * m) u := (LinearEquiv.mul_apply _ _ u).symm.trans (by rw [map_mul])
      _ = ρW (m * ⟨i1, hi1_My⟩) u := by
            rw [show (⟨i1, hi1_My⟩ * m : My) = m * ⟨i1, hi1_My⟩ from Subtype.ext hcomm_i1_m]
      _ = ρW m (ρW ⟨i1, hi1_My⟩ u) := by rw [map_mul, LinearEquiv.mul_apply]
      _ = ρW m ((5 : ZMod 13) • u) := by rw [hu5]
      _ = (5 : ZMod 13) • ρW m u := map_smul _ _ _
    let ρKy_E5 : Ky →* (E5 ≃ₗ[ZMod 13] E5) :=
      { toFun := fun k =>
          { toFun := fun u => ⟨ρbar k.1 u.1, hKy_stab_E5 k u.1 u.2⟩
            invFun := fun u => ⟨ρbar k.1⁻¹ u.1, hKy_stab_E5 k⁻¹ u.1 u.2⟩
            left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
            map_add' := fun u w => Subtype.ext (map_add _ u.1 w.1)
            map_smul' := fun c u => Subtype.ext (map_smul _ c u.1) }
        map_one' := by apply LinearEquiv.ext; intro u; apply Subtype.ext; change ρbar 1 u.1 = u.1; simp
        map_mul' := fun k1 k2 => by apply LinearEquiv.ext; intro u; apply Subtype.ext; change ρbar (k1.1 * k2.1) u.1 = ρbar k1.1 (ρbar k2.1 u.1); simp }
    have hρKy_inj : Function.Injective ρKy_E5 := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      rintro ⟨q, hq⟩ hker
      rcases hq with ⟨m, hm, rfl⟩
      apply Subtype.ext
      apply hρbar_inj
      apply LinearEquiv.ext
      intro u
      change ρbar (QuotientGroup.mk' kerW m) u = ρbar 1 u
      rw [map_one]
      change ρW m u = u
      have hdecomp := (eigenspace_decomp_of_sq_neg_one_ZMod13 (ρW ⟨i1, hi1_My⟩) hi1W_sq).1
      have hu_sup : u ∈ LinearMap.ker ((ρW ⟨i1, hi1_My⟩).toLinearMap - (5 : ZMod 13) • LinearMap.id) ⊔
          LinearMap.ker ((ρW ⟨i1, hi1_My⟩).toLinearMap - (8 : ZMod 13) • LinearMap.id) := by
        rw [hdecomp]; trivial
      rcases Submodule.mem_sup.mp hu_sup with ⟨u5, hu5, u8, hu8, rfl⟩
      change u5 ∈ E5 at hu5
      change u8 ∈ LinearMap.ker ((ρW ⟨i1, hi1_My⟩).toLinearMap - (8 : ZMod 13) • 1) at hu8
      rw [map_add]
      have hm_u5 : ρW m u5 = u5 := congrArg Subtype.val (LinearEquiv.congr_fun hker ⟨u5, hu5⟩)
      have hj0_u8 : ρW ⟨j0, hj0_My⟩ u8 ∈ E5 := by
        have hu8_eq : ρW ⟨i1, hi1_My⟩ u8 = (8 : ZMod 13) • u8 := sub_eq_zero.mp (LinearMap.mem_ker.mp hu8)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
        have hanti := hj0W_anti u8
        rw [hu8_eq, map_smul] at hanti
        have h1 : ρW ⟨i1, hi1_My⟩ (ρW ⟨j0, hj0_My⟩ u8) = -((8 : ZMod 13) • ρW ⟨j0, hj0_My⟩ u8) := by
          rw [← neg_eq_iff_eq_neg]; exact hanti.symm
        change ρW ⟨i1, hi1_My⟩ (ρW ⟨j0, hj0_My⟩ u8) = (5 : ZMod 13) • ρW ⟨j0, hj0_My⟩ u8
        rw [h1, ← neg_smul]; congr 1
      have hm_j0u8 : ρW m (ρW ⟨j0, hj0_My⟩ u8) = ρW ⟨j0, hj0_My⟩ u8 :=
        congrArg Subtype.val (LinearEquiv.congr_fun hker ⟨ρW ⟨j0, hj0_My⟩ u8, hj0_u8⟩)
      have hcomm_j0_m : j0 * m.1 = m.1 * j0 := by
        have hc := hQ_cent_K j0 (hj0_map.symm ▸ hjQ) m.1 hm
        calc j0 * m.1 = (j0 * m.1 * j0⁻¹) * j0 := by group
        _ = m.1 * j0 := by rw [hc]
      have hm_u8 : ρW m u8 = u8 := by
        apply (ρW ⟨j0, hj0_My⟩).injective
        calc ρW ⟨j0, hj0_My⟩ (ρW m u8)
            = ρW (⟨j0, hj0_My⟩ * m) u8 := (LinearEquiv.mul_apply _ _ u8).symm.trans (by rw [map_mul])
        _ = ρW (m * ⟨j0, hj0_My⟩) u8 := by rw [show (⟨j0, hj0_My⟩ * m : My) = m * ⟨j0, hj0_My⟩ from Subtype.ext hcomm_j0_m]
        _ = ρW m (ρW ⟨j0, hj0_My⟩ u8) := by rw [map_mul, LinearEquiv.mul_apply]
        _ = ρW ⟨j0, hj0_My⟩ u8 := hm_j0u8
      rw [hm_u5, hm_u8]
    have hKy_le : Fintype.card Ky ≤ 3 ^ r :=
      card_abelian_p3_le_3pow_finrank r Ky E5 rfl hKy_pg hKy_comm ρKy_E5 hρKy_inj
    have hkerW_le_K : kerW ≤ K_My := by
      intro m hm
      change m.1 ∈ K
      by_contra hnotK
      have hm_odd : Odd (orderOf m.1) := by
        by_contra heven
        rw [Nat.not_odd_iff_even] at heven
        rcases heven with ⟨s, hs⟩
        have hs_pos : 0 < s := by have := orderOf_pos m.1; omega
        let t := m.1 ^ s
        have ht2 : t ^ 2 = 1 := by
          dsimp [t]; rw [← pow_mul, show s * 2 = s + s by omega, ← hs, pow_orderOf_eq_one]
        have ht_ne1 : t ≠ 1 := fun h1 => by
          have hd := orderOf_dvd_of_pow_eq_one h1
          have hle := Nat.le_of_dvd hs_pos hd; omega
        have ht_z : t = z := (huniq t ht2).resolve_left ht_ne1
        have hz_My : z ∈ My := hQ_My z (show zbar ∈ Q from hi2 ▸ pow_mem hiQ 2)
        have hz_ker : (⟨z, hz_My⟩ : My) ∈ kerW := by
          have hpow : m ^ s ∈ kerW := pow_mem hm s
          have heq : m ^ s = ⟨z, hz_My⟩ := Subtype.ext ht_z
          rwa [← heq]
        obtain ⟨u0, hu0⟩ := hWy_nt
        have h1 : ρW ⟨z, hz_My⟩ u0 = u0 := LinearEquiv.congr_fun hz_ker u0
        have h2 : ρ z u0.1 = u0.1 := congrArg Subtype.val h1
        rw [hρz] at h2
        have h2u : (2 : ZMod 13) • u0.1 = 0 := by
          have : u0.1 + u0.1 = 0 := by calc u0.1 + u0.1 = (-u0.1) + u0.1 := by rw [h2]
            _ = 0 := neg_add_cancel _
          simpa [two_smul] using this
        have hu0_0 : u0.1 = 0 := by
          calc u0.1 = ((7 : ZMod 13) * 2) • u0.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
          _ = (7 : ZMod 13) • ((2 : ZMod 13) • u0.1) := mul_smul 7 2 _
          _ = 0 := by rw [h2u, smul_zero]
        exact hu0 (Subtype.ext hu0_0)
      have hbar_odd : Odd (orderOf (π m.1)) := hm_odd.of_dvd_nat (orderOf_map_dvd π m.1)
      have hbar_dvd : orderOf (π m.1) ∣ 48 := by rw [← hcard48]; exact orderOf_dvd_card
      have hbar_3 : orderOf (π m.1) = 3 := by
        have hne1 : π m.1 ≠ 1 := fun h => hnotK ((mk'_eq_one_iff K m.1).mp h)
        have hd3 : orderOf (π m.1) ∣ 3 := by
          have hcop : Nat.Coprime (orderOf (π m.1)) 16 :=
            (Nat.coprime_two_right.mpr hbar_odd).pow_right 4
          exact hcop.dvd_of_dvd_mul_left (show orderOf (π m.1) ∣ 16 * 3 from hbar_dvd)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hbar_3_pow : (π m.1) ^ 3 = 1 := hbar_3 ▸ pow_orderOf_eq_one (π m.1)
      have hmL : π m.1 ∈ L := by
        by_contra hnotL
        have h2 : (QuotientGroup.mk' L (π m.1)) ^ 2 = 1 := by
          have hidx : Fintype.card ((H ⧸ K) ⧸ L) = 2 := by
            have h := Subgroup.card_mul_index L
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hL_card, hcard48, Subgroup.index_eq_card] at h
            rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
          have hd := orderOf_dvd_card (x := QuotientGroup.mk' L (π m.1))
          rw [hidx] at hd; exact orderOf_dvd_iff_pow_eq_one.mp hd
        have h3 : (QuotientGroup.mk' L (π m.1)) ^ 3 = 1 := by
          rw [← map_pow, hbar_3_pow, map_one]
        have h1 : QuotientGroup.mk' L (π m.1) = 1 := by
          calc QuotientGroup.mk' L (π m.1) =
              (QuotientGroup.mk' L (π m.1)) ^ 3 * ((QuotientGroup.mk' L (π m.1)) ^ 2)⁻¹ := by group
          _ = 1 := by rw [h3, h2]; group
        exact hnotL ((mk'_eq_one_iff L (π m.1)).mp h1)
      let comm_im : My := ⟨i1, hi1_My⟩ * m * ⟨i1, hi1_My⟩⁻¹ * m⁻¹
      have hcomm_ker : comm_im ∈ kerW :=
        kerW.mul_mem ((inferInstance : kerW.Normal).conj_mem m hm ⟨i1, hi1_My⟩) (kerW.inv_mem hm)
      have hcomm_bar_Q : π comm_im.1 ∈ Q := by
        change π (i1 * m.1 * i1⁻¹ * m.1⁻¹) ∈ Q
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hi1_map]
        have h1 : i * π m.1 * i⁻¹ * (π m.1)⁻¹ = i * (π m.1 * i⁻¹ * (π m.1)⁻¹) := by group
        rw [h1]; exact Q.mul_mem hiQ (hQ_norm.conj_mem i⁻¹ (Q.inv_mem hiQ) (π m.1))
      have hcomm_bar_ne1 : π comm_im.1 ≠ 1 := by
        intro h1
        have hci : i * π m.1 * i⁻¹ = π m.1 := by
          have h2 : i * π m.1 * i⁻¹ * (π m.1)⁻¹ = 1 := by
            simpa [comm_im, map_mul, map_inv, hi1_map] using h1
          exact eq_of_mul_inv_eq_one h2
        rcases (hy3_props (π m.1) hmL hbar_3).1 i hci with ⟨_, hi_z | hi_z⟩
        · have hd : orderOf i ∣ 3 := by
            rcases Subgroup.mem_zpowers_iff.mp hi_z with ⟨n, hn⟩
            rw [← hn]; exact orderOf_dvd_of_pow_eq_one (by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hbar_3_pow, one_zpow])
          rw [hi_ord] at hd; exact absurd hd (by decide)
        · have hd : orderOf (zbar⁻¹ * i) ∣ 3 := by
            rcases Subgroup.mem_zpowers_iff.mp hi_z with ⟨n, hn⟩
            rw [← hn]; exact orderOf_dvd_of_pow_eq_one (by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hbar_3_pow, one_zpow])
          have hzi : zbar⁻¹ * i = i⁻¹ := by
            calc zbar⁻¹ * i = (i ^ 2)⁻¹ * i := by rw [hi2]
            _ = i⁻¹ := by rw [sq]; group
          rw [hzi, orderOf_inv, hi_ord] at hd; exact absurd hd (by decide)
      have h2_dvd : 2 ∣ orderOf comm_im.1 := by
        have hd8 : orderOf (π comm_im.1) ∣ 8 := by
          have := orderOf_dvd_card (x := (⟨π comm_im.1, hcomm_bar_Q⟩ : Q))
          rwa [Subgroup.orderOf_mk, hQ_card] at this
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf (π comm_im.1) ∣ 2 ^ 3 from hd8) with ⟨e, _, he⟩
        have he0 : e ≠ 0 := fun h0 => hcomm_bar_ne1 (orderOf_eq_one_iff.mp (by rw [he, h0, pow_zero]))
        exact dvd_trans (he ▸ dvd_pow_self 2 he0) (orderOf_map_dvd π comm_im.1)
      rcases h2_dvd with ⟨s, hs⟩
      have hs_pos : 0 < s := by have := orderOf_pos comm_im.1; omega
      let t := comm_im.1 ^ s
      have ht2 : t ^ 2 = 1 := by
        dsimp [t]; rw [← pow_mul, mul_comm s 2, ← hs, pow_orderOf_eq_one]
      have ht_ne1 : t ≠ 1 := fun h1 => by
        have hd := orderOf_dvd_of_pow_eq_one h1
        have hle := Nat.le_of_dvd hs_pos hd; omega
      have ht_z : t = z := (huniq t ht2).resolve_left ht_ne1
      have hz_ker : (⟨z, hQ_My z (show zbar ∈ Q from hi2 ▸ pow_mem hiQ 2)⟩ : My) ∈ kerW := by
        have hpow : comm_im ^ s ∈ kerW := pow_mem hcomm_ker s
        have heq : comm_im ^ s = ⟨z, hQ_My z (show zbar ∈ Q from hi2 ▸ pow_mem hiQ 2)⟩ := Subtype.ext ht_z
        rwa [← heq]
      obtain ⟨u0, hu0⟩ := hWy_nt
      have h1 : ρW ⟨z, hQ_My z (show zbar ∈ Q from hi2 ▸ pow_mem hiQ 2)⟩ u0 = u0 := LinearEquiv.congr_fun hz_ker u0
      have h2 : ρ z u0.1 = u0.1 := congrArg Subtype.val h1
      rw [hρz] at h2
      have h2u : (2 : ZMod 13) • u0.1 = 0 := by
        have : u0.1 + u0.1 = 0 := by calc u0.1 + u0.1 = (-u0.1) + u0.1 := by rw [h2]
          _ = 0 := neg_add_cancel _
        simpa [two_smul] using this
      have hu0_0 : u0.1 = 0 := by
        calc u0.1 = ((7 : ZMod 13) * 2) • u0.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
        _ = (7 : ZMod 13) • ((2 : ZMod 13) • u0.1) := mul_smul 7 2 _
        _ = 0 := by rw [h2u, smul_zero]
      exact hu0 (Subtype.ext hu0_0)
    let ψ : Mbar →* H ⧸ K :=
      QuotientGroup.lift kerW (π.comp My.subtype) (fun m hm => (mk'_eq_one_iff K m.1).mpr (hkerW_le_K hm))
    have hψ_ker : ψ.ker = Ky := by
      ext q; obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      change π m.1 = 1 ↔ QuotientGroup.mk' kerW m ∈ Ky
      rw [mk'_eq_one_iff K]
      constructor
      · intro hmK; exact ⟨m, hmK, rfl⟩
      · rintro ⟨m0, hm0K, heq⟩
        have hdiff : m0⁻¹ * m ∈ kerW := (QuotientGroup.eq (s := kerW)).mp heq
        have h1 := K.mul_mem hm0K (hkerW_le_K hdiff)
        simpa using h1
    let S4 : Finset Mbar := Finset.univ.filter (fun q : Mbar => orderOf q = 4)
    have hψ_ord4 : ∀ q ∈ S4, orderOf (ψ q) = 4 := by
      intro q hq
      have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hq).2
      have hd1 : orderOf (ψ q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd ψ q
      have hsq_ne1 : (ψ q) ^ 2 ≠ 1 := by
        intro hsq
        have hmem : q ^ 2 ∈ Ky := by rw [← hψ_ker]; change ψ (q ^ 2) = 1; rwa [map_pow]
        obtain ⟨s, hs⟩ := hKy_pg ⟨q ^ 2, hmem⟩
        have h3s : (q ^ 2) ^ (3 ^ s) = 1 := congrArg Subtype.val hs
        have hq2_ord : orderOf (q ^ 2) = 2 := by
          rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
        have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
          (show orderOf (q ^ 2) ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one h3s)
        rw [hq2_ord] at h1; omega
      have hle4 := Nat.le_of_dvd (by omega) hd1
      have hpos := orderOf_pos (ψ q)
      by_contra hne4
      have hd2 : orderOf (ψ q) ∣ 2 := by
        rcases (show orderOf (ψ q) = 1 ∨ orderOf (ψ q) = 2 ∨ orderOf (ψ q) = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd1; exact absurd hd1 (by decide)
      exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hS4_card_le : S4.card ≤ 6 + 12 * 3 ^ r := by
      let S4_Q : Finset Mbar := S4.filter (fun q => ψ q ∈ Q)
      let S4_GL : Finset Mbar := S4.filter (fun q => ψ q ∉ L)
      have hS4_sub : S4 ⊆ S4_Q ∪ S4_GL := by
        intro q hq
        rw [Finset.mem_union]
        by_cases hL : ψ q ∈ L
        · left; exact Finset.mem_filter.mpr ⟨hq, hL_ord4_Q (ψ q) hL (hψ_ord4 q hq)⟩
        · right; exact Finset.mem_filter.mpr ⟨hq, hL⟩
      have hψ_inj_Q : Set.InjOn ψ (S4_Q : Set Mbar) := by
        intro q1 hq1 q2 hq2 heq
        have h1Q : ψ q1 ∈ Q := (Finset.mem_filter.mp hq1).2
        have h1_4 : orderOf q1 = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
        have h2_4 : orderOf q2 = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        let d := q2 * q1⁻¹
        have hdKy : d ∈ Ky := by
          rw [← hψ_ker]; change ψ (q2 * q1⁻¹) = 1; rw [map_mul, map_inv, heq, mul_inv_cancel]
        have hcomm_dq1 : Commute d q1 := by
          obtain ⟨m1, rfl⟩ := QuotientGroup.mk'_surjective kerW q1
          rcases hdKy with ⟨m0, hm0K, hm0_eq⟩
          rw [commute_iff_eq, ← hm0_eq, ← map_mul, ← map_mul]
          congr 1; apply Subtype.ext
          have hc := hQ_cent_K m1.1 h1Q m0.1 hm0K
          calc m0.1 * m1.1 = m1.1 * (m1.1⁻¹ * m0.1 * m1.1) := by group
          _ = m1.1 * m0.1 := by
                have hc2 : m1.1⁻¹ * m0.1 * m1.1 = m0.1 := by
                  calc m1.1⁻¹ * m0.1 * m1.1 = m1.1⁻¹ * (m1.1 * m0.1 * m1.1⁻¹) * m1.1 := by rw [hc]
                  _ = m0.1 := by group
                rw [hc2]
        have hd4 : d ^ 4 = 1 := by
          have hq2_eq : q2 = d * q1 := by dsimp [d]; group
          have h4 : (d * q1) ^ 4 = 1 := by rw [← hq2_eq, ← h2_4, pow_orderOf_eq_one]
          have hq1_4 : q1 ^ 4 = 1 := h1_4 ▸ pow_orderOf_eq_one q1; rw [hcomm_dq1.mul_pow, hq1_4, mul_one] at h4; exact h4
        obtain ⟨s, hs⟩ := hKy_pg ⟨d, hdKy⟩
        have h3s : d ^ (3 ^ s) = 1 := congrArg Subtype.val hs
        have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((by decide : Nat.Coprime 4 3).pow_right s) (orderOf_dvd_of_pow_eq_one hd4)
          (orderOf_dvd_of_pow_eq_one h3s))
        exact (mul_inv_eq_one.mp hd1).symm
      have hS4Q_le6 : S4_Q.card ≤ 6 := by
        rw [← hQ_ord4_6]
        calc S4_Q.card = (S4_Q.image ψ).card := (Finset.card_image_of_injOn hψ_inj_Q).symm
        _ ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ Q ∧ orderOf x = 4)).card := by
              apply Finset.card_le_card
              intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2,
                hψ_ord4 q (Finset.mem_filter.mp hq).1⟩
      have hS4GL_le : S4_GL.card ≤ 12 * 3 ^ r := by
        let T : Finset (H ⧸ K) := Finset.univ.filter (fun x : H ⧸ K => x ∉ L ∧ orderOf x = 4)
        have hmaps : ∀ q ∈ S4_GL, ψ q ∈ T := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2,
            hψ_ord4 q (Finset.mem_filter.mp hq).1⟩
        have hfiber : ∀ x ∈ T, (S4_GL.filter (fun q => ψ q = x)).card ≤ Fintype.card Ky := by
          intro x _
          by_cases hne : (S4_GL.filter (fun q => ψ q = x)).Nonempty
          · obtain ⟨q0, hq0⟩ := hne
            have hq0_x : ψ q0 = x := (Finset.mem_filter.mp hq0).2
            let f : {q : Mbar // q ∈ S4_GL.filter (fun q => ψ q = x)} → Ky := fun q =>
              ⟨q.1 * q0⁻¹, by rw [← hψ_ker]; change ψ (q.1 * q0⁻¹) = 1
                              rw [map_mul, map_inv, (Finset.mem_filter.mp q.2).2, hq0_x, mul_inv_cancel]⟩
            have hf_inj : Function.Injective f := fun a b hab => Subtype.ext (mul_right_cancel (congrArg Subtype.val hab))
            calc (S4_GL.filter (fun q => ψ q = x)).card
                = Fintype.card {q : Mbar // q ∈ S4_GL.filter (fun q => ψ q = x)} := (Fintype.card_coe _).symm
            _ ≤ Fintype.card Ky := Fintype.card_le_of_injective f hf_inj
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        have hsum := Finset.card_eq_sum_card_fiberwise hmaps
        calc S4_GL.card = ∑ x ∈ T, (S4_GL.filter (fun q => ψ q = x)).card := hsum
        _ ≤ ∑ _x ∈ T, Fintype.card Ky := Finset.sum_le_sum hfiber
        _ = T.card * Fintype.card Ky := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 12 * 3 ^ r := Nat.mul_le_mul hGL_ord4_le12 hKy_le
      calc S4.card ≤ (S4_Q ∪ S4_GL).card := Finset.card_le_card hS4_sub
      _ ≤ S4_Q.card + S4_GL.card := Finset.card_union_le _ _
      _ ≤ 6 + 12 * 3 ^ r := Nat.add_le_add hS4Q_le6 hS4GL_le
    have hdim_S4 : ∀ q ∈ S4, Module.finrank (ZMod 13)
        (LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1)) ≤ r := by
      intro q hq
      have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hq).2
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      have hkerW_pg : IsPGroup 3 kerW := fun ⟨x, hx⟩ => by
        obtain ⟨s, hs⟩ := hK ⟨x.1, hkerW_le_K hx⟩
        exact ⟨s, Subtype.ext (Subtype.ext (by change x.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs))⟩
      obtain ⟨m0, hm0_map, hm0_ord⟩ := lift_two_element_exact kerW hkerW_pg (e := 2) hq4
      have hm0_sq : m0.1 ^ 2 = z := by
        have h4 : m0.1 ^ 4 = 1 := by
          have := pow_orderOf_eq_one m0; rw [hm0_ord] at this; exact congrArg Subtype.val this
        have hne1 : m0.1 ^ 2 ≠ 1 := fun h1 => by
          have h2 : m0 ^ 2 = 1 := Subtype.ext h1
          have hd := orderOf_dvd_of_pow_eq_one h2; rw [hm0_ord] at hd; exact absurd hd (by decide)
        exact (huniq (m0.1 ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
      have hρbar_eq : ρbar (QuotientGroup.mk' kerW m) = ρW m0 := by
        rw [← hm0_map]; rfl
      rw [hρbar_eq]
      have hm0W_sq : ∀ u : Wy, ρW m0 (ρW m0 u) = -u := fun u => Subtype.ext (by
        change ρ m0.1 (ρ m0.1 u.1) = -u.1
        rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hm0_sq, hρz])
      have hmem_y : m0.1 * y * m0.1⁻¹ ∈ Subgroup.zpowers y :=
        (Subgroup.mem_normalizer_iff.mp m0.2 y).mp (Subgroup.mem_zpowers y)
      have hne1_y : m0.1 * y * m0.1⁻¹ ≠ 1 := fun h1 => by
        have hy1 : y = 1 := by calc y = m0.1⁻¹ * (m0.1 * y * m0.1⁻¹) * m0.1 := by group
          _ = 1 := by rw [h1]; group
        rw [hy1, orderOf_one] at hy3; omega
      have hL_cent_K : ∀ l : H, π l ∈ L → ∀ k ∈ K, l * k * l⁻¹ = k := by
        intro l hlL k hkK
        have ha0_comm_aut : ∀ g : H, ∀ k' ∈ K,
            (a0 * g * a0⁻¹) * k' * (a0 * g * a0⁻¹)⁻¹ = g * k' * g⁻¹ := fun g k' hk' => by
          have h1 := ha0_inv_K (g * k'⁻¹ * g⁻¹) ((Op_normal 3).conj_mem k'⁻¹ (K.inv_mem hk') g)
          calc (a0 * g * a0⁻¹) * k' * (a0 * g * a0⁻¹)⁻¹
              = a0 * (g * (a0⁻¹ * k' * a0) * g⁻¹) * a0⁻¹ := by group
          _ = a0 * (g * k'⁻¹ * g⁻¹) * a0⁻¹ := by
                have hinv : a0⁻¹ * k' * a0 = k'⁻¹ := by
                  calc a0⁻¹ * k' * a0 = a0⁻¹ * (a0 * k' * a0⁻¹)⁻¹ * a0 := by rw [ha0_inv_K k' hk', inv_inv]
                  _ = k'⁻¹ := by group
                rw [hinv]
          _ = (g * k'⁻¹ * g⁻¹)⁻¹ := h1
          _ = g * k' * g⁻¹ := by group
        by_cases hlQ : π l ∈ Q
        · exact hQ_cent_K l hlQ k hkK
        · have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
            have hm := Subgroup.card_mul_index (Q.subgroupOf L)
            have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
              rw [Nat.card_eq_fintype_card, ← hQ_card]
              exact Fintype.card_congr
                { toFun := fun w => ⟨w.1.1, w.2⟩
                  invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
            rw [← Nat.card_eq_fintype_card]; omega
          have hl3Q : π (l ^ 3) ∈ Q := by
            rw [map_pow]
            have hd := orderOf_dvd_card (x := QuotientGroup.mk' (Q.subgroupOf L) ⟨π l, hlL⟩)
            rw [hidx] at hd
            have h3 := orderOf_dvd_iff_pow_eq_one.mp hd
            rw [← map_pow] at h3
            exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp h3
          have hl3_cent : ∀ k' ∈ K, l ^ 3 * k' * (l ^ 3)⁻¹ = k' := hQ_cent_K (l ^ 3) hl3Q
          have hql_ord3 : ∃ u ∈ L, orderOf u = 3 ∧ u * (π l)⁻¹ ∈ Q := by
            have hl_dvd : orderOf (π l) ∣ 24 := by
              have := orderOf_dvd_card (x := (⟨π l, hlL⟩ : L)); rwa [Subgroup.orderOf_mk, hL_card] at this
            refine ⟨(π l) ^ 16, pow_mem hlL 16, ?_, ?_⟩
            · have h3_eq1 : ((π l) ^ 16) ^ 3 = 1 := by
                rw [← pow_mul, show (16 * 3 : ℕ) = 24 * 2 by rfl, pow_mul]
                have h24 : (π l) ^ 24 = 1 := orderOf_dvd_iff_pow_eq_one.mp hl_dvd
                rw [h24, one_pow]
              have hne1 : (π l) ^ 16 ≠ 1 := by
                intro h16
                have h3 : (π l) ^ 3 ∈ Q := by rwa [map_pow] at hl3Q
                have h15 : (π l) ^ 15 ∈ Q := by
                  rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul]; exact pow_mem h3 5
                have h1Q : π l ∈ Q := by
                  have h := Q.mul_mem (Q.inv_mem h15) (h16.symm ▸ Q.one_mem)
                  rw [show (π l) ^ 16 = (π l) ^ 15 * π l by rw [pow_succ], inv_mul_cancel_left] at h
                  exact h
                exact hlQ h1Q
              rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one h3_eq1) with h1 | h3
              · exact absurd (orderOf_eq_one_iff.mp h1) hne1
              · exact h3
            · have h3 : (π l) ^ 3 ∈ Q := by rwa [map_pow] at hl3Q
              have h15 : (π l) ^ 15 ∈ Q := by
                rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul]; exact pow_mem h3 5
              have heq : (π l) ^ 16 * (π l)⁻¹ = (π l) ^ 15 := by rw [pow_succ]; group
              rwa [heq]
          obtain ⟨u, huL, hu3, hulQ⟩ := hql_ord3
          obtain ⟨t, ht_notL, _, htu⟩ := (hy3_props u huL hu3).2
          have htaL : t * a⁻¹ ∈ L := hcoset_GL t ht_notL
          have ha_u_inv : a * u * a⁻¹ * u ∈ Q := by
            have hcomm_LQ : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Q.subgroupOf L := by
              intro x y
              have hcyc := isCyclic_of_prime_card (α := L ⧸ Q.subgroupOf L) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hidx)
              let mkQ := QuotientGroup.mk' (Q.subgroupOf L)
              have hmk : mkQ (x * y * x⁻¹ * y⁻¹) = 1 := by
                rw [map_mul, map_mul, map_mul, map_inv, map_inv]
                have hc := (IsCyclic.commGroup (α := L ⧸ Q.subgroupOf L)).mul_comm (mkQ x) (mkQ y)
                rw [hc]; group
              exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp hmk
            have hc := hcomm_LQ ⟨t * a⁻¹, htaL⟩ ⟨a * u * a⁻¹, hL_norm.conj_mem u huL a⟩
            change (t * a⁻¹) * (a * u * a⁻¹) * (t * a⁻¹)⁻¹ * (a * u * a⁻¹)⁻¹ ∈ Q at hc
            have heq : (t * a⁻¹) * (a * u * a⁻¹) * (t * a⁻¹)⁻¹ = t * u * t⁻¹ := by group
            rw [heq, htu] at hc
            have hinv := Q.inv_mem hc
            simpa [mul_assoc] using hinv
          have ha_l_inv : π (a0 * l * a0⁻¹ * l) ∈ Q := by
            rw [map_mul, map_mul, map_mul, map_inv, ha0_map]
            let q0 := u * (π l)⁻¹
            have hq0Q : q0 ∈ Q := hulQ
            have hl_eq : π l = q0⁻¹ * u := by dsimp [q0]; group
            rw [hl_eq]
            have heq : a * (q0⁻¹ * u) * a⁻¹ * (q0⁻¹ * u) =
                (a * q0⁻¹ * a⁻¹) * ((a * u * a⁻¹) * q0⁻¹ * (a * u * a⁻¹)⁻¹) * (a * u * a⁻¹ * u) := by group
            rw [heq]
            exact Q.mul_mem (Q.mul_mem (hQ_norm.conj_mem _ (Q.inv_mem hq0Q) a)
              (hQ_norm.conj_mem _ (Q.inv_mem hq0Q) (a * u * a⁻¹))) ha_u_inv
          have hl2_cent : l ^ 2 * k * (l ^ 2)⁻¹ = k := by
            have h1 := hQ_cent_K (a0 * l * a0⁻¹ * l) ha_l_inv k hkK
            have h2 := ha0_comm_aut l (l * k * l⁻¹) ((Op_normal 3).conj_mem k hkK l)
            rw [sq]
            calc l * l * k * (l * l)⁻¹ = l * (l * k * l⁻¹) * l⁻¹ := by group
            _ = (a0 * l * a0⁻¹) * (l * k * l⁻¹) * (a0 * l * a0⁻¹)⁻¹ := h2.symm
            _ = (a0 * l * a0⁻¹ * l) * k * (a0 * l * a0⁻¹ * l)⁻¹ := by group
            _ = k := h1
          have h3 := hl3_cent k hkK
          rw [show l ^ 3 = l ^ 2 * l by rw [pow_succ]] at h3
          calc l * k * l⁻¹ = (l ^ 2)⁻¹ * (l ^ 2 * l * k * (l ^ 2 * l)⁻¹) * l ^ 2 := by group
          _ = (l ^ 2)⁻¹ * k * l ^ 2 := by rw [h3]
          _ = (l ^ 2)⁻¹ * (l ^ 2 * k * (l ^ 2)⁻¹) * l ^ 2 := by rw [hl2_cent]
          _ = k := by group
      rcases mem_zpowers_of_orderOf_three hy3 hmem_y with h1 | hcent | hinv
      · exact absurd h1 hne1_y
      · have hm0_L : π m0.1 ∈ L := by
          by_contra hnotL
          have hqaL : π m0.1 * a⁻¹ ∈ L := hcoset_GL (π m0.1) hnotL
          obtain ⟨l0, hl0_eq⟩ : ∃ l0 : H, m0.1 = l0 * a0 ∧ π l0 ∈ L :=
            ⟨m0.1 * a0⁻¹, by group, by rw [map_mul, map_inv, ha0_map]; exact hqaL⟩
          have hm0_inv_y : m0.1 * y * m0.1⁻¹ = y⁻¹ := by
            rw [hl0_eq.1]
            calc l0 * a0 * y * (l0 * a0)⁻¹ = l0 * (a0 * y * a0⁻¹) * l0⁻¹ := by group
            _ = l0 * y⁻¹ * l0⁻¹ := by rw [ha0_inv_K y hyK]
            _ = y⁻¹ := hL_cent_K l0 hl0_eq.2 y⁻¹ (K.inv_mem hyK)
          have hy2_eq1 : y ^ 2 = 1 := by
            have h1 : y = y⁻¹ := hcent.symm.trans hm0_inv_y
            calc y ^ 2 = y * y := sq y
            _ = y * y⁻¹ := by rw [← h1]
            _ = 1 := mul_inv_cancel y
          have hd2 := orderOf_dvd_of_pow_eq_one hy2_eq1
          rw [hy3] at hd2; exact absurd hd2 (by decide)
        have hm0_Q : π m0.1 ∈ Q := hL_ord4_Q (π m0.1) hm0_L (hψ_ord4 (QuotientGroup.mk' kerW m) hq |> fun h => by
          have : ψ (QuotientGroup.mk' kerW m) = π m0.1 := by
            rw [← hm0_map]; rfl
          rwa [this] at h)
        have hex_anti : ∃ w : My, w.1 * m0.1 * w.1⁻¹ = m0.1⁻¹ := by
          have hex_bar : ∃ w : My, π w.1 ∈ Q ∧ π w.1 * π m0.1 * (π w.1)⁻¹ = (π m0.1)⁻¹ := by
            have hm0_bar4 : orderOf (π m0.1) = 4 := by
              have h := hψ_ord4 (QuotientGroup.mk' kerW m) hq
              have : ψ (QuotientGroup.mk' kerW m) = π m0.1 := by rw [← hm0_map]; rfl
              rwa [this] at h
            rcases hQ_cosets (π m0.1) hm0_Q with h | h
            ·
              refine ⟨⟨j0, hj0_My⟩, hj0_map.symm ▸ hjQ, ?_⟩
              rcases Subgroup.mem_zpowers_iff.mp h with ⟨n, hn⟩
              rw [← hn, hj0_map, conj_zpow j, hjij, inv_zpow]
            ·
              refine ⟨⟨i1, hi1_My⟩, hi1_map.symm ▸ hiQ, ?_⟩
              rcases Subgroup.mem_zpowers_iff.mp h with ⟨n, hn⟩
              have heq : π m0.1 = j * i ^ n := by calc π m0.1 = j * (j⁻¹ * π m0.1) := by group
                _ = j * i ^ n := by rw [← hn]
              rw [heq, hi1_map]
              have hij_inv : i * j * i⁻¹ = j⁻¹ := by
                have hi_inv : i⁻¹ = i * zbar := by
                  calc i⁻¹ = i⁻¹ * i ^ 2 * zbar := by rw [hi2, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = i * zbar := by rw [sq]; group
                have hj_inv : j⁻¹ = j * zbar := by
                  calc j⁻¹ = j⁻¹ * j ^ 2 * zbar := by rw [hj2, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = j * zbar := by rw [sq]; group
                have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
                  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
                  change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
                have hij_ji : j * i = i * j * zbar := by
                  calc j * i = (j * i * j⁻¹) * j := by group
                  _ = i⁻¹ * j := by rw [hjij]
                  _ = i * zbar * j := by rw [hi_inv]
                  _ = i * j * zbar := by rw [mul_assoc, ← hz_c j, ← mul_assoc]
                calc i * j * i⁻¹ = i * j * (i * zbar) := by rw [hi_inv]
                _ = i * (i * j * zbar) * zbar := by rw [mul_assoc i j (i * zbar), ← mul_assoc j i zbar, hij_ji]; group
                _ = i ^ 2 * j * zbar ^ 2 := by rw [sq, sq]; group
                _ = zbar * j := by rw [hi2, hzbar2, mul_one]
                _ = j * zbar := (hz_c j).symm
                _ = j⁻¹ := hj_inv.symm
              have hsq_j : (j * i ^ n) ^ 2 = zbar := by
                have hjn : j * i ^ n * j⁻¹ = (i ^ n)⁻¹ := by
                  rw [conj_zpow j, hjij, inv_zpow]
                rw [sq]
                calc j * i ^ n * (j * i ^ n) = (j * i ^ n * j⁻¹) * j ^ 2 * i ^ n := by group
                _ = (i ^ n)⁻¹ * zbar * i ^ n := by rw [hjn, hj2]
                _ = (i ^ n)⁻¹ * i ^ 2 * i ^ n := by rw [hi2]
                _ = i ^ 2 := by rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; omega
                _ = zbar := hi2
              have hinv_ji : (j * i ^ n)⁻¹ = (j * i ^ n) * zbar := by
                calc (j * i ^ n)⁻¹ = (j * i ^ n)⁻¹ * (j * i ^ n) ^ 2 * zbar := by rw [hsq_j, mul_assoc, ← sq, hzbar2, mul_one]
                _ = j * i ^ n * zbar := by rw [sq]; group
              have hj_inv : j⁻¹ = j * zbar := by
                calc j⁻¹ = j⁻¹ * j ^ 2 * zbar := by rw [hj2, mul_assoc, ← sq, hzbar2, mul_one]
                _ = j * zbar := by rw [sq]; group
              have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
                obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
                change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g]
              calc i * (j * i ^ n) * i⁻¹ = (i * j * i⁻¹) * (i * i ^ n * i⁻¹) := by group
              _ = j⁻¹ * i ^ n := by rw [hij_inv]; congr 1; group
              _ = j * zbar * i ^ n := by rw [hj_inv]
              _ = j * i ^ n * zbar := by rw [mul_assoc, ← hz_c (i ^ n), ← mul_assoc]
              _ = (j * i ^ n)⁻¹ := hinv_ji.symm
          obtain ⟨w, hwQ, hwm⟩ := hex_bar
          refine ⟨w, ?_⟩
          let k' : H := (w.1 * m0.1 * w.1⁻¹) * m0.1
          have hk'K : k' ∈ K := by
            rw [← mk'_eq_one_iff K]; change π ((w.1 * m0.1 * w.1⁻¹) * m0.1) = 1
            rw [map_mul, map_mul, map_mul, map_inv, hwm, inv_mul_cancel]
          have hcomm_k' : Commute k' m0.1⁻¹ := by
            rw [commute_iff_eq]
            have hc := hQ_cent_K m0.1 hm0_Q k' hk'K
            calc k' * m0.1⁻¹ = m0.1⁻¹ * (m0.1 * k' * m0.1⁻¹) := by group
            _ = m0.1⁻¹ * k' := by rw [hc]
          have hsq : (k' * m0.1⁻¹) ^ 2 = z := by
            have heq : k' * m0.1⁻¹ = w.1 * m0.1 * w.1⁻¹ := by dsimp [k']; group
            rw [heq, ← conj_pow w.1, hm0_sq, hz_cent w.1]; group
          rw [hcomm_k'.mul_pow] at hsq
          have hm0inv_sq : (m0.1⁻¹) ^ 2 = z := by
            rw [inv_pow, hm0_sq]; calc z⁻¹ = z⁻¹ * z ^ 2 := by rw [hz2, mul_one]
            _ = z := by rw [sq]; group
          rw [hm0inv_sq] at hsq
          have hk'2 : k' ^ 2 = 1 := by
            calc k' ^ 2 = k' ^ 2 * z * z⁻¹ := by group
            _ = z * z⁻¹ := by rw [hsq]
            _ = 1 := mul_inv_cancel z
          have hk'1 : k' = 1 := by
            obtain ⟨s, hs⟩ := hK ⟨k', hk'K⟩
            have h3s : k' ^ (3 ^ s) = 1 := congrArg Subtype.val hs
            exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
              ((by decide : Nat.Coprime 2 3).pow_right s) (orderOf_dvd_of_pow_eq_one hk'2)
              (orderOf_dvd_of_pow_eq_one h3s))
          calc w.1 * m0.1 * w.1⁻¹ = k' * m0.1⁻¹ := by dsimp [k']; group
          _ = m0.1⁻¹ := by rw [hk'1, one_mul]
        obtain ⟨w, hwm⟩ := hex_anti
        have hw_anti : ∀ u : Wy, ρW w (ρW m0 u) = -(ρW m0 (ρW w u)) := fun u => Subtype.ext (by
          change ρ w.1 (ρ m0.1 u.1) = -(ρ m0.1 (ρ w.1 u.1))
          have h1 : w.1 * m0.1 = z * m0.1 * w.1 := by
            calc w.1 * m0.1 = (w.1 * m0.1 * w.1⁻¹) * w.1 := by group
            _ = m0.1⁻¹ * w.1 := by rw [hwm]
            _ = m0.1⁻¹ * m0.1 ^ 2 * z * w.1 := by rw [hm0_sq, mul_assoc m0.1⁻¹ z z, ← sq z, hz2, mul_one]
            _ = z * m0.1 * w.1 := by rw [sq, ← mul_assoc m0.1⁻¹ m0.1 m0.1, inv_mul_cancel, one_mul, hz_cent m0.1]
          rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
            LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz])
        have h2 := half_dim_eigenspace_of_anti_comm (ρW m0) (ρW w) hm0W_sq hw_anti
        rw [hdim_Wy] at h2
        change 2 * Module.finrank (ZMod 13) (LinearMap.ker ((ρW m0).toLinearMap - (5 : ZMod 13) • 1)) = 2 * r at h2
        omega
      ·
        have hm0_V_sq : ∀ v : V, ρ m0.1 (ρ m0.1 v) = -v := fun v => by
          rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hm0_sq, hρz]
        have hy_V_3 : ∀ v : V, ρ y (ρ y (ρ y v)) = v := fun v => by
          have : y ^ 3 = 1 := hy3 ▸ pow_orderOf_eq_one y
          calc ρ y (ρ y (ρ y v)) = ρ (y * y * y) v := by simp
          _ = ρ (y ^ 3) v := by rw [pow_succ, pow_succ, pow_one]
          _ = v := by rw [this, map_one]; rfl
        have hconj_y : ∀ v : V, ρ m0.1 (ρ y v) = ρ y (ρ y (ρ m0.1 v)) := fun v => by
          have h1 : m0.1 * y = y ^ 2 * m0.1 := by
            calc m0.1 * y = (m0.1 * y * m0.1⁻¹) * m0.1 := by group
            _ = y ^ 2 * m0.1 := by rw [hinv]
          calc ρ m0.1 (ρ y v) = ρ (m0.1 * y) v := by simp
          _ = ρ (y ^ 2 * m0.1) v := by rw [h1]
          _ = ρ y (ρ y (ρ m0.1 v)) := by rw [sq]; simp
        have hm0_notL : π m0.1 ∉ L := fun hmL => by
          have hc := hL_cent_K m0.1 hmL y hyK
          have hy2 : y ^ 2 = y := hinv.symm.trans hc
          have hy1 : y = 1 := by
            calc y = y ^ 2 * y⁻¹ := by rw [sq]; group
            _ = y * y⁻¹ := by rw [hy2]
            _ = 1 := mul_inv_cancel y
          rw [hy1, orderOf_one] at hy3; omega
        have hm0_inv_K : ∀ k ∈ K, m0.1 * k * m0.1⁻¹ = k⁻¹ := by
          have hqaL : π m0.1 * a⁻¹ ∈ L := hcoset_GL (π m0.1) hm0_notL
          let l0 : H := m0.1 * a0⁻¹
          have hl0L : π l0 ∈ L := by change π (m0.1 * a0⁻¹) ∈ L; rw [map_mul, map_inv, ha0_map]; exact hqaL
          have hm0_eq : m0.1 = l0 * a0 := by dsimp [l0]; group
          intro k hkK; rw [hm0_eq]
          calc l0 * a0 * k * (l0 * a0)⁻¹ = l0 * (a0 * k * a0⁻¹) * l0⁻¹ := by group
          _ = l0 * k⁻¹ * l0⁻¹ := by rw [ha0_inv_K k hkK]
          _ = k⁻¹ := hL_cent_K l0 hl0L k⁻¹ (K.inv_mem hkK)
        have hbalV : 2 * Module.finrank (ZMod 13)
            (LinearMap.ker ((ρ m0.1).toLinearMap - (5 : ZMod 13) • LinearMap.id)) =
            Module.finrank (ZMod 13) V := by
          have hex_qbar : ∃ qbar ∈ Q, qbar * π m0.1 * qbar⁻¹ = (π m0.1)⁻¹ :=
            twoS4_exists_Q_inv_of_ord4_notL hQ_norm hQ_card hL_card hQL hzbar_ne1 hzbar2
              (fun x => by
                obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
                change π g * π z = π z * π g; rw [← map_mul, ← map_mul, hz_cent g])
              hiQ hjQ hi_ord hj_ord hi2 hj2 hjij hj_not hQ_cosets ha2 hja
              (by rw [← map_pow, hm0_sq]) (hcoset_GL (π m0.1) hm0_notL)
              (fun u huL hu3 => (hy3_props u huL hu3).1)
          obtain ⟨qbar, _, hqbar_inv⟩ := hex_qbar
          obtain ⟨qH, hqH_map⟩ := QuotientGroup.mk'_surjective K qbar
          let k0 : H := (qH * m0.1 * qH⁻¹) * m0.1
          have hk0K : k0 ∈ K := by
            rw [← mk'_eq_one_iff K]; change π ((qH * m0.1 * qH⁻¹) * m0.1) = 1
            rw [map_mul, map_mul, map_mul, map_inv, hqH_map, hqbar_inv, inv_mul_cancel]
          obtain ⟨s, hs⟩ := hK ⟨k0, hk0K⟩
          have hk0_3s : k0 ^ (3 ^ s) = 1 := congrArg Subtype.val hs
          let k1 : H := k0 ^ ((3 ^ s - 1) / 2)
          have hk1K : k1 ∈ K := pow_mem hk0K _
          have hk1_eq : k1 ^ 2 * k0 = 1 := by
            dsimp [k1]; rw [← pow_mul, ← pow_succ]
            have hodd : Odd (3 ^ s) := Odd.pow (by decide : Odd 3)
            rcases hodd with ⟨d, hd⟩
            have heq_exp : (3 ^ s - 1) / 2 * 2 + 1 = 3 ^ s := by omega
            rw [heq_exp]; exact hk0_3s
          have hg_inv : (k1 * qH) * m0.1 * (k1 * qH)⁻¹ = m0.1⁻¹ := by
            have hqH_m0 : qH * m0.1 * qH⁻¹ = k0 * m0.1⁻¹ := by dsimp [k0]; group
            have hm0_inv_k1 : m0.1⁻¹ * k1⁻¹ * m0.1 = k1 := by
              calc m0.1⁻¹ * k1⁻¹ * m0.1 = m0.1⁻¹ * (m0.1 * k1 * m0.1⁻¹) * m0.1 := by rw [hm0_inv_K k1 hk1K]
              _ = k1 := by group
            calc (k1 * qH) * m0.1 * (k1 * qH)⁻¹ = k1 * (qH * m0.1 * qH⁻¹) * k1⁻¹ := by group
            _ = k1 * (k0 * m0.1⁻¹) * k1⁻¹ := by rw [hqH_m0]
            _ = (k1 * k0) * (m0.1⁻¹ * k1⁻¹ * m0.1) * m0.1⁻¹ := by group
            _ = (k1 * k0 * k1) * m0.1⁻¹ := by rw [hm0_inv_k1]
            _ = (k1 ^ 2 * k0) * m0.1⁻¹ := by
                  rw [sq, mul_assoc k1 k0 k1, hK_comm k0 hk0K k1 hk1K]; group
            _ = m0.1⁻¹ := by rw [hk1_eq, one_mul]
          have hg_anti : ∀ v : V, ρ (k1 * qH) (ρ m0.1 v) = -(ρ m0.1 (ρ (k1 * qH) v)) := fun v => by
            have h1 : (k1 * qH) * m0.1 = z * m0.1 * (k1 * qH) := by
              calc (k1 * qH) * m0.1 = ((k1 * qH) * m0.1 * (k1 * qH)⁻¹) * (k1 * qH) := by group
              _ = m0.1⁻¹ * (k1 * qH) := by rw [hg_inv]
              _ = m0.1⁻¹ * m0.1 ^ 2 * z * (k1 * qH) := by rw [hm0_sq, mul_assoc m0.1⁻¹ z z, ← sq z, hz2, mul_one]
              _ = z * m0.1 * (k1 * qH) := by rw [sq, ← mul_assoc m0.1⁻¹ m0.1 m0.1, inv_mul_cancel, one_mul, hz_cent m0.1]
            rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
              LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz]
          exact half_dim_eigenspace_of_anti_comm (ρ m0.1) (ρ (k1 * qH)) hm0_V_sq hg_anti
        have hhalf := half_dim_eigenspace_on_E1_of_q_inverts_y (ρ m0.1) (ρ y) hm0_V_sq hy_V_3 hconj_y hbalV
        let e_eq : LinearMap.ker ((ρW m0).toLinearMap - (5 : ZMod 13) • 1) ≃ₗ[ZMod 13]
            (LinearMap.ker ((ρ y).toLinearMap - LinearMap.id) ⊓
              LinearMap.ker ((ρ m0.1).toLinearMap - (5 : ZMod 13) • LinearMap.id) :
              Submodule (ZMod 13) V) :=
          { toFun := fun u => ⟨u.1.1, ⟨by
              change u.1.1 ∈ LinearMap.ker ((ρ y).toLinearMap - LinearMap.id)
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact u.1.2,
              by change u.1.1 ∈ LinearMap.ker ((ρ m0.1).toLinearMap - (5 : ZMod 13) • LinearMap.id)
                 rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
                 exact congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp u.2))⟩⟩
            invFun := fun u => ⟨⟨u.1, sub_eq_zero.mp (LinearMap.mem_ker.mp u.2.1)⟩, by
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
              exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp u.2.2))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hWy_eq : Module.finrank (ZMod 13) (LinearMap.ker ((ρ y).toLinearMap - LinearMap.id)) = 2 * r := by
          have eW : Wy ≃ₗ[ZMod 13] LinearMap.ker ((ρ y).toLinearMap - LinearMap.id) :=
            { toFun := fun u => ⟨u.1, by rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact u.2⟩
              invFun := fun u => ⟨u.1, sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [← eW.finrank_eq, hdim_Wy]
        dsimp only at hhalf; rw [e_eq.finrank_eq]; rw [hWy_eq] at hhalf; omega
    have hlt13 : S4.card < 13 ^ r + 1 := by
      have hgen : ∀ n : ℕ, 2 ≤ n → 6 + 12 * 3 ^ n < 13 ^ n + 1 := by
        intro n; induction n with
        | zero => omega
        | succ n ihn =>
          intro hn; by_cases h2 : n = 1
          · rw [h2]; decide
          · have ih' := ihn (by omega)
            have h3p : 0 < 3 ^ n := by positivity
            rw [pow_succ 3 n, pow_succ 13 n]
            nlinarith
      exact hS4_card_le.trans_lt (hgen r hr_ge2)
    obtain ⟨u, hu0, hu_not⟩ := subspace_union_contradiction_of_lt (by omega) hdim_Wy S4
      (fun q => LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1)) hlt13 hdim_S4
    obtain ⟨⟨t, ht4, htMy, htv⟩, _, _⟩ := hR39 y u.1 hy3 (fun h => hu0 (Subtype.ext h)) u.2
    let qt : Mbar := QuotientGroup.mk' kerW ⟨t, htMy⟩
    have hqt_ord : orderOf qt = 4 := by
      have hd1 : orderOf qt ∣ 4 := by
        have h4 : (⟨t, htMy⟩ : My) ^ 4 = 1 := Subtype.ext (by change t ^ 4 = 1; rw [← ht4, pow_orderOf_eq_one])
        exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h4, map_one])
      have hsq_ne1 : qt ^ 2 ≠ 1 := by
        intro hsq
        have hmem : (⟨t, htMy⟩ : My) ^ 2 ∈ kerW := (mk'_eq_one_iff kerW _).mp (by rwa [map_pow])
        have ht2_z : t ^ 2 = z := by
          have h4 : t ^ 4 = 1 := ht4 ▸ pow_orderOf_eq_one t
          have hne1 : t ^ 2 ≠ 1 := fun h1 => by
            have hd := orderOf_dvd_of_pow_eq_one h1; rw [ht4] at hd; exact absurd hd (by decide)
          exact (huniq (t ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
        have hz_act : ρW ((⟨t, htMy⟩ : My) ^ 2) u = u := LinearEquiv.congr_fun hmem u
        have hz_eq : ρ z u.1 = u.1 := by
          have := congrArg Subtype.val hz_act; change ρ (t ^ 2) u.1 = u.1 at this; rwa [ht2_z] at this
        rw [hρz] at hz_eq
        have h2u : (2 : ZMod 13) • u.1 = 0 := by
          have : u.1 + u.1 = 0 := by calc u.1 + u.1 = (-u.1) + u.1 := by rw [hz_eq]
            _ = 0 := neg_add_cancel _
          simpa [two_smul] using this
        have hu1_0 : u.1 = 0 := by
          calc u.1 = ((7 : ZMod 13) * 2) • u.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
          _ = (7 : ZMod 13) • ((2 : ZMod 13) • u.1) := mul_smul 7 2 _
          _ = 0 := by rw [h2u, smul_zero]
        exact hu0 (Subtype.ext hu1_0)
      have hle4 := Nat.le_of_dvd (by omega) hd1
      have hpos := orderOf_pos qt
      by_contra hne4
      have hd2 : orderOf qt ∣ 2 := by
        rcases (show orderOf qt = 1 ∨ orderOf qt = 2 ∨ orderOf qt = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd1; exact absurd hd1 (by decide)
      exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hqt_S4 : qt ∈ S4 := Finset.mem_filter.mpr ⟨Finset.mem_univ qt, hqt_ord⟩
    have hu_in : u ∈ LinearMap.ker ((ρbar qt).toLinearMap - (5 : ZMod 13) • 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      exact Subtype.ext htv
    exact hu_not qt hqt_S4 hu_in
  · -- Subcase `y ∉ K`: `π y ∈ L` has order `3`, `P_y = K ⋊ ⟨y⟩` is the unique Sylow `3`-subgroup of `C_H(y)`,
    have hy_bar3 : orderOf (π y) = 3 := by
      have hd : orderOf (π y) ∣ 3 := by rw [← hy3]; exact orderOf_map_dvd π y
      have hne1 : π y ≠ 1 := fun h => hyK ((mk'_eq_one_iff K y).mp h)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1
      · exact h3
    have hy_barL : π y ∈ L := by
      by_contra hnotL
      have hidx : Fintype.card ((H ⧸ K) ⧸ L) = 2 := by
        have h := Subgroup.card_mul_index L
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hL_card, hcard48, Subgroup.index_eq_card] at h
        rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
      have h2 : (QuotientGroup.mk' L (π y)) ^ 2 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' L (π y)); rwa [hidx] at hd)
      have h3 : (QuotientGroup.mk' L (π y)) ^ 3 = 1 := by
        have hy3p : (π y) ^ 3 = 1 := by have h := pow_orderOf_eq_one (π y); rwa [hy_bar3] at h
        rw [← map_pow, hy3p, map_one]
      have h1 : QuotientGroup.mk' L (π y) = 1 := by
        calc QuotientGroup.mk' L (π y) =
            (QuotientGroup.mk' L (π y)) ^ 3 * ((QuotientGroup.mk' L (π y)) ^ 2)⁻¹ := by group
        _ = 1 := by rw [h3, h2]; group
      exact hnotL ((mk'_eq_one_iff L (π y)).mp h1)
    obtain ⟨hC_ybar, ⟨tbar, htbar_notL, htbar4, htbar_inv⟩⟩ := hy3_props (π y) hy_barL hy_bar3
    let Py : Subgroup H := (Subgroup.zpowers (π y)).comap π
    have hPy_pg : IsPGroup 3 Py := by
      intro ⟨x, hx⟩
      have hx3K : x ^ 3 ∈ K := by
        rw [← mk'_eq_one_iff K, map_pow]
        rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, hm⟩
        rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hy_bar3,
          pow_orderOf_eq_one, one_zpow]
      obtain ⟨r, hr⟩ := hK ⟨x ^ 3, hx3K⟩
      refine ⟨r + 1, Subtype.ext ?_⟩
      change x ^ (3 ^ (r + 1)) = 1
      rw [pow_succ', pow_mul]
      exact congrArg Subtype.val hr
    have hy_cent_K : ∀ k ∈ K, y * k * y⁻¹ = k := by
      have ha0_comm_aut : ∀ k' ∈ K, (a0 * y * a0⁻¹) * k' * (a0 * y * a0⁻¹)⁻¹ = y * k' * y⁻¹ := fun k' hk' => by
        have h1 := ha0_inv_K (y * k'⁻¹ * y⁻¹) ((Op_normal 3).conj_mem k'⁻¹ (K.inv_mem hk') y)
        have hinv : a0⁻¹ * k' * a0 = k'⁻¹ := by
          calc a0⁻¹ * k' * a0 = a0⁻¹ * (a0 * k' * a0⁻¹)⁻¹ * a0 := by rw [ha0_inv_K k' hk', inv_inv]
          _ = k'⁻¹ := by group
        calc (a0 * y * a0⁻¹) * k' * (a0 * y * a0⁻¹)⁻¹
            = a0 * (y * (a0⁻¹ * k' * a0) * y⁻¹) * a0⁻¹ := by group
        _ = a0 * (y * k'⁻¹ * y⁻¹) * a0⁻¹ := by rw [hinv]
        _ = (y * k'⁻¹ * y⁻¹)⁻¹ := h1
        _ = y * k' * y⁻¹ := by group
      have ha_y_Q : π (a0 * y * a0⁻¹ * y) ∈ Q := by
        rw [map_mul, map_mul, map_mul, map_inv, ha0_map]
        have htaL : tbar * a⁻¹ ∈ L := hcoset_GL tbar htbar_notL
        have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
          have hm := Subgroup.card_mul_index (Q.subgroupOf L)
          have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
            rw [Nat.card_eq_fintype_card, ← hQ_card]
            exact Fintype.card_congr
              { toFun := fun w => ⟨w.1.1, w.2⟩
                invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
          rw [← Nat.card_eq_fintype_card]; omega
        have hcomm_LQ : ∀ x y' : L, x * y' * x⁻¹ * y'⁻¹ ∈ Q.subgroupOf L := by
          intro x y'
          have hcyc := isCyclic_of_prime_card (α := L ⧸ Q.subgroupOf L) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hidx)
          let mkQ := QuotientGroup.mk' (Q.subgroupOf L)
          have hmk : mkQ (x * y' * x⁻¹ * y'⁻¹) = 1 := by
            rw [map_mul, map_mul, map_mul, map_inv, map_inv]
            have hc := (IsCyclic.commGroup (α := L ⧸ Q.subgroupOf L)).mul_comm (mkQ x) (mkQ y')
            rw [hc]; group
          exact (mk'_eq_one_iff (Q.subgroupOf L) _).mp hmk
        have hc := hcomm_LQ ⟨tbar * a⁻¹, htaL⟩ ⟨a * π y * a⁻¹, hL_norm.conj_mem (π y) hy_barL a⟩
        change (tbar * a⁻¹) * (a * π y * a⁻¹) * (tbar * a⁻¹)⁻¹ * (a * π y * a⁻¹)⁻¹ ∈ Q at hc
        have heq : (tbar * a⁻¹) * (a * π y * a⁻¹) * (tbar * a⁻¹)⁻¹ = tbar * π y * tbar⁻¹ := by group
        rw [heq, htbar_inv] at hc
        have hinv := Q.inv_mem hc
        simpa [mul_assoc] using hinv
      intro k hkK
      have hy2_cent : y ^ 2 * k * (y ^ 2)⁻¹ = k := by
        have h1 := hQ_cent_K (a0 * y * a0⁻¹ * y) ha_y_Q k hkK
        have h2 := ha0_comm_aut (y * k * y⁻¹) ((Op_normal 3).conj_mem k hkK y)
        rw [sq]
        calc y * y * k * (y * y)⁻¹ = y * (y * k * y⁻¹) * y⁻¹ := by group
        _ = (a0 * y * a0⁻¹) * (y * k * y⁻¹) * (a0 * y * a0⁻¹)⁻¹ := h2.symm
        _ = (a0 * y * a0⁻¹ * y) * k * (a0 * y * a0⁻¹ * y)⁻¹ := by group
        _ = k := h1
      have hy3_eq : y ^ 3 = 1 := hy3 ▸ pow_orderOf_eq_one y
      have h3 : y ^ 2 * y * k * (y ^ 2 * y)⁻¹ = k := by rw [← pow_succ, hy3_eq]; simp
      calc y * k * y⁻¹ = (y ^ 2)⁻¹ * (y ^ 2 * y * k * (y ^ 2 * y)⁻¹) * y ^ 2 := by group
      _ = (y ^ 2)⁻¹ * k * y ^ 2 := by rw [h3]
      _ = (y ^ 2)⁻¹ * (y ^ 2 * k * (y ^ 2)⁻¹) * y ^ 2 := by rw [hy2_cent]
      _ = k := by group
    have hPy_comm_y : ∀ x ∈ Py, Commute x y := by
      intro x hx
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨m, hm⟩
      let k0 : H := x * (y ^ m)⁻¹
      have hk0K : k0 ∈ K := by
        rw [← mk'_eq_one_iff K]; change π (x * (y ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
      have hx_eq : x = k0 * y ^ m := by dsimp [k0]; group
      rw [commute_iff_eq, hx_eq]
      have hk0_y : k0 * y = y * k0 := by
        have hc := hy_cent_K k0 hk0K
        calc k0 * y = y * (y⁻¹ * k0 * y) := by group
        _ = y * k0 := by
              have hc2 : y⁻¹ * k0 * y = k0 := by
                calc y⁻¹ * k0 * y = y⁻¹ * (y * k0 * y⁻¹) * y := by rw [hc]
                _ = k0 := by group
              rw [hc2]
      calc k0 * y ^ m * y = k0 * (y * y ^ m) := by group
      _ = (k0 * y) * y ^ m := by group
      _ = y * (k0 * y ^ m) := by rw [hk0_y]; group
    have hPy_stab : ∀ x : Py, ∀ v ∈ Wy, ρ x.1 v ∈ Wy := by
      intro x v hv
      change ρ y (ρ x.1 v) = ρ x.1 v
      rw [← LinearEquiv.mul_apply, ← map_mul, ← (hPy_comm_y x.1 x.2).eq, map_mul, LinearEquiv.mul_apply, hv]
    let ρPy : Py →* (Wy ≃ₗ[ZMod 13] Wy) :=
      { toFun := fun x =>
          { toFun := fun u => ⟨ρ x.1 u.1, hPy_stab x u.1 u.2⟩
            invFun := fun u => ⟨ρ x.1⁻¹ u.1, hPy_stab x⁻¹ u.1 u.2⟩
            left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
            map_add' := fun u w => Subtype.ext (map_add _ u.1 w.1)
            map_smul' := fun r u => Subtype.ext (map_smul _ r u.1) }
        map_one' := by ext u; change ρ 1 u.1 = u.1; simp
        map_mul' := fun x1 x2 => by ext u; change ρ (x1.1 * x2.1) u.1 = ρ x1.1 (ρ x2.1 u.1); simp }
    have hPy_cover : ∀ u : Wy, u ≠ 0 → ∃ x : Py, ρPy x u = (3 : ZMod 13) • u := by
      intro u hu0
      obtain ⟨_, ⟨g, ⟨b, hgb⟩, hcomm_gy, hgu⟩, _⟩ := hR39 y u.1 hy3 (fun h => hu0 (Subtype.ext h)) u.2
      have hg_Py : g ∈ Py := by
        have hbar_comm : π g * π y * (π g)⁻¹ = π y := by
          rw [← map_inv, ← map_mul, ← map_mul, hcomm_gy.eq]; simp
        rcases (hC_ybar (π g) hbar_comm).2 with h1 | h2
        · exact h1
        · exfalso
          rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨m, hm⟩
          have hg_eq : π g = zbar * (π y) ^ m := by
            calc π g = zbar * (zbar⁻¹ * π g) := by group
            _ = zbar * (π y) ^ m := by rw [← hm]
          have hbar_pow : (π g) ^ (3 ^ b) = 1 := by rw [← map_pow, hgb, map_one]
          have hz_c : ∀ x : H ⧸ K, x * zbar = zbar * x := fun x => by
            obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K x
            change π w * π z = π z * π w; rw [← map_mul, ← map_mul, hz_cent w]
          have hc_zy : Commute zbar ((π y) ^ m) := (hz_c _).symm
          rw [hg_eq, hc_zy.mul_pow] at hbar_pow
          have hodd_z : zbar ^ (3 ^ b) = zbar := by
            rcases Odd.pow (by decide : Odd 3) (n := b) with ⟨q, hq⟩
            rw [hq, pow_add, pow_one, pow_mul, hzbar2, one_pow, one_mul]
          have hy_3b : ((π y) ^ m) ^ (3 ^ b) = 1 := by
            by_cases hb0 : b = 0
            · rw [hb0, pow_zero] at hgb; rw [pow_one] at hgb; rw [hgb, map_one] at hg_eq
              rw [hgb, map_one, linearEquiv_one_apply] at hgu; exact absurd (by
                have : (2 : ZMod 13) • u.1 = 0 := by
                  have h1 : (3 : ZMod 13) • u.1 - (1 : ZMod 13) • u.1 = 0 := by rw [← hgu, one_smul, sub_self]
                  rwa [← sub_smul] at h1
                have hu1 : u.1 = 0 := by
                  calc u.1 = ((7 : ZMod 13) * 2) • u.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
                  _ = (7 : ZMod 13) • ((2 : ZMod 13) • u.1) := mul_smul 7 2 _
                  _ = 0 := by rw [this, smul_zero]
                exact hu0 (Subtype.ext hu1)) (by tauto)
            · rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast]
              have hd3 : 3 ∣ 3 ^ b := dvd_pow_self 3 hb0
              rcases hd3 with ⟨c, hc⟩
              rw [hc, pow_mul, ← hy_bar3, pow_orderOf_eq_one, one_pow, one_zpow]
          rw [hodd_z, hy_3b, mul_one] at hbar_pow
          exact hzbar_ne1 hbar_pow
      exact ⟨⟨g, hg_Py⟩, Subtype.ext hgu⟩
    obtain ⟨c, hc3⟩ := scalar3_in_P_of_3eig_cover hWy_nt hPy_pg ρPy hPy_cover
    obtain ⟨t0, ht0_map, ht0_ord⟩ := lift_two_element_exact K hK (e := 2) htbar4
    change orderOf t0 = 4 at ht0_ord
    have ht0_sq : t0 ^ 2 = z := by
      have h4 : t0 ^ 4 = 1 := ht0_ord ▸ pow_orderOf_eq_one t0
      have hne1 : t0 ^ 2 ≠ 1 := fun h1 => by
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [ht0_ord] at hd; exact absurd hd (by decide)
      exact (huniq (t0 ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
    have ht0_inv_K : ∀ k ∈ K, t0 * k * t0⁻¹ = k⁻¹ := by
      have htaL : π (t0 * a0⁻¹) ∈ L := by
        rw [map_mul, map_inv, ht0_map, ha0_map]; exact hcoset_GL tbar htbar_notL
      have hy_notQ : π y ∉ Q := fun h => by
        have hd : orderOf (⟨π y, h⟩ : Q) ∣ 8 := by rw [← hQ_card]; exact orderOf_dvd_card
        rw [Subgroup.orderOf_mk, hy_bar3] at hd; exact absurd hd (by decide)
      have hidx : Fintype.card (L ⧸ Q.subgroupOf L) = 3 := by
        have hm := Subgroup.card_mul_index (Q.subgroupOf L)
        have hcQ : Nat.card (Q.subgroupOf L) = 8 := by
          rw [Nat.card_eq_fintype_card, ← hQ_card]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1.1, w.2⟩
              invFun := fun w => ⟨⟨w.1, hQL w.2⟩, w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcQ, Nat.card_eq_fintype_card, hL_card, Subgroup.index_eq_card] at hm
        rw [← Nat.card_eq_fintype_card]; omega
      let qL := QuotientGroup.mk' (Q.subgroupOf L)
      have hyL_ord : orderOf (qL ⟨π y, hy_barL⟩) = 3 := by
        have hd1 : orderOf (qL ⟨π y, hy_barL⟩) ∣ 3 := by
          have h3 : (⟨π y, hy_barL⟩ : L) ^ 3 = 1 := Subtype.ext (by change (π y) ^ 3 = 1; have h := pow_orderOf_eq_one (π y); rwa [hy_bar3] at h)
          exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h3, map_one])
        have hne1 : qL ⟨π y, hy_barL⟩ ≠ 1 := fun h => hy_notQ ((mk'_eq_one_iff (Q.subgroupOf L) _).mp h)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd1 with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hgen : Subgroup.zpowers (qL ⟨π y, hy_barL⟩) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hyL_ord, Nat.card_eq_fintype_card, hidx]
      rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (qL ⟨π (t0 * a0⁻¹), htaL⟩)) with ⟨m, hm⟩
      let q0 : H := (t0 * a0⁻¹) * (y ^ m)⁻¹
      have hq0Q : π q0 ∈ Q := by
        have h0 : qL (⟨π (t0 * a0⁻¹), htaL⟩ * (⟨π y, hy_barL⟩ ^ m)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
        have h1 := (mk'_eq_one_iff (Q.subgroupOf L) _).mp h0
        change π (t0 * a0⁻¹) * ((π y) ^ m)⁻¹ ∈ Q at h1
        change π ((t0 * a0⁻¹) * (y ^ m)⁻¹) ∈ Q
        rwa [map_mul, map_inv, map_zpow]
      have ht0_eq : t0 = q0 * y ^ m * a0 := by dsimp [q0]; group
      have hym_cent : ∀ k ∈ K, y ^ m * k * (y ^ m)⁻¹ = k := fun k hkK => by
        have hiter : ∀ n : ℤ, y ^ n * k * (y ^ n)⁻¹ = k := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [zpow_add, zpow_one]
            calc y ^ (n : ℤ) * y * k * (y ^ (n : ℤ) * y)⁻¹ = y ^ (n : ℤ) * (y * k * y⁻¹) * (y ^ (n : ℤ))⁻¹ := by group
            _ = y ^ (n : ℤ) * k * (y ^ (n : ℤ))⁻¹ := by rw [hy_cent_K k hkK]
            _ = k := ih
          | pred n ih =>
            have hyinv : y⁻¹ * k * y = k := by
              calc y⁻¹ * k * y = y⁻¹ * (y * k * y⁻¹) * y := by rw [hy_cent_K k hkK]
              _ = k := by group
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
            calc y ^ (-(n : ℤ)) * y⁻¹ * k * (y ^ (-(n : ℤ)) * y⁻¹)⁻¹ = y ^ (-(n : ℤ)) * (y⁻¹ * k * y) * (y ^ (-(n : ℤ)))⁻¹ := by group
            _ = y ^ (-(n : ℤ)) * k * (y ^ (-(n : ℤ)))⁻¹ := by rw [hyinv]
            _ = k := ih
        exact hiter m
      intro k hkK
      rw [ht0_eq]
      calc q0 * y ^ m * a0 * k * (q0 * y ^ m * a0)⁻¹
          = q0 * (y ^ m * (a0 * k * a0⁻¹) * (y ^ m)⁻¹) * q0⁻¹ := by group
      _ = q0 * (y ^ m * k⁻¹ * (y ^ m)⁻¹) * q0⁻¹ := by rw [ha0_inv_K k hkK]
      _ = q0 * k⁻¹ * q0⁻¹ := by rw [hym_cent k⁻¹ (K.inv_mem hkK)]
      _ = k⁻¹ := hQ_cent_K q0 hq0Q k⁻¹ (K.inv_mem hkK)
    have ht0_inv_y : t0 * y * t0⁻¹ = y⁻¹ := by
      let k0 : H := (t0 * y * t0⁻¹) * y
      have hk0K : k0 ∈ K := by
        rw [← mk'_eq_one_iff K]; change π ((t0 * y * t0⁻¹) * y) = 1
        rw [map_mul, map_mul, map_mul, map_inv, ht0_map, htbar_inv, inv_mul_cancel]
      have ht0_y_eq : t0 * y * t0⁻¹ = k0 * y⁻¹ := by dsimp [k0]; group
      have hsq_act : t0 ^ 2 * y * (t0 ^ 2)⁻¹ = y := by rw [ht0_sq, ← hz_cent y]; group
      have hsq_calc : t0 ^ 2 * y * (t0 ^ 2)⁻¹ = k0⁻¹ * (k0⁻¹ * y) := by
        rw [sq]
        calc t0 * t0 * y * (t0 * t0)⁻¹ = t0 * (t0 * y * t0⁻¹) * t0⁻¹ := by group
        _ = t0 * (k0 * y⁻¹) * t0⁻¹ := by rw [ht0_y_eq]
        _ = (t0 * k0 * t0⁻¹) * (t0 * y * t0⁻¹)⁻¹ := by rw [← conj_inv t0]; group
        _ = k0⁻¹ * (k0 * y⁻¹)⁻¹ := by rw [ht0_inv_K k0 hk0K, ht0_y_eq]
        _ = k0⁻¹ * (y * k0⁻¹) := by rw [mul_inv_rev k0 y⁻¹, inv_inv]
        _ = k0⁻¹ * (k0⁻¹ * y) := by
              congr 1
              have hc := hy_cent_K k0⁻¹ (K.inv_mem hk0K)
              calc y * k0⁻¹ = (y * k0⁻¹ * y⁻¹) * y := by group
              _ = k0⁻¹ * y := by rw [hc]
      have hk02 : k0 ^ 2 = 1 := by
        have h1 : k0⁻¹ * (k0⁻¹ * y) = y := hsq_calc.symm.trans hsq_act
        have h2 : (k0 ^ 2)⁻¹ = 1 := by
          calc (k0 ^ 2)⁻¹ = (k0⁻¹ * (k0⁻¹ * y)) * y⁻¹ := by rw [sq, mul_inv_rev]; group
          _ = y * y⁻¹ := by rw [h1]
          _ = 1 := mul_inv_cancel y
        exact inv_eq_one.mp h2
      have hk01 : k0 = 1 := by
        obtain ⟨s, hs⟩ := hK ⟨k0, hk0K⟩
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((by decide : Nat.Coprime 2 3).pow_right s) (orderOf_dvd_of_pow_eq_one hk02)
          (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)))
      rw [ht0_y_eq, hk01, one_mul]
    have ht0_My : t0 ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨-m, ?_⟩
      calc y ^ (-m) = (y⁻¹) ^ m := by rw [zpow_neg, inv_zpow]
      _ = (t0 * y * t0⁻¹) ^ m := by rw [ht0_inv_y]
      _ = t0 * y ^ m * t0⁻¹ := (map_zpow (MulAut.conj t0) y m).symm
    have ht0_inv_c : t0 * c.1 * t0⁻¹ = c.1⁻¹ := by
      rcases Subgroup.mem_zpowers_iff.mp c.2 with ⟨m, hm⟩
      let k0 : H := c.1 * (y ^ m)⁻¹
      have hk0K : k0 ∈ K := by
        rw [← mk'_eq_one_iff K]; change π (c.1 * (y ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
      have hc_eq : c.1 = k0 * y ^ m := by dsimp [k0]; group
      have hc_comm : Commute k0 (y ^ m) := by
        rw [commute_iff_eq]
        have hiter : ∀ n : ℤ, y ^ n * k0 * (y ^ n)⁻¹ = k0 := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [zpow_add, zpow_one]
            calc y ^ (n : ℤ) * y * k0 * (y ^ (n : ℤ) * y)⁻¹ = y ^ (n : ℤ) * (y * k0 * y⁻¹) * (y ^ (n : ℤ))⁻¹ := by group
            _ = y ^ (n : ℤ) * k0 * (y ^ (n : ℤ))⁻¹ := by rw [hy_cent_K k0 hk0K]
            _ = k0 := ih
          | pred n ih =>
            have hyinv : y⁻¹ * k0 * y = k0 := by
              calc y⁻¹ * k0 * y = y⁻¹ * (y * k0 * y⁻¹) * y := by rw [hy_cent_K k0 hk0K]
              _ = k0 := by group
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
            calc y ^ (-(n : ℤ)) * y⁻¹ * k0 * (y ^ (-(n : ℤ)) * y⁻¹)⁻¹ = y ^ (-(n : ℤ)) * (y⁻¹ * k0 * y) * (y ^ (-(n : ℤ)))⁻¹ := by group
            _ = y ^ (-(n : ℤ)) * k0 * (y ^ (-(n : ℤ)))⁻¹ := by rw [hyinv]
            _ = k0 := ih
        calc k0 * y ^ m = (y ^ m * k0 * (y ^ m)⁻¹) * y ^ m := by rw [hiter m]
        _ = y ^ m * k0 := by group
      rw [hc_eq]
      calc t0 * (k0 * y ^ m) * t0⁻¹ = (t0 * k0 * t0⁻¹) * (t0 * y ^ m * t0⁻¹) := by group
      _ = k0⁻¹ * (y ^ m)⁻¹ := by rw [ht0_inv_K k0 hk0K, conj_zpow t0, ht0_inv_y, inv_zpow]
      _ = (k0 * y ^ m)⁻¹ := by rw [mul_inv_rev k0 (y ^ m), hc_comm.inv_left.inv_right.eq]
    obtain ⟨u0, hu0⟩ := hWy_nt
    have hu0_t0 : ρ t0 u0.1 ∈ Wy := hMy_stab t0 ht0_My u0.1 u0.2
    have hlhs : ρ (t0 * c.1 * t0⁻¹) (ρ t0 u0.1) = (3 : ZMod 13) • ρ t0 u0.1 := by
      have h1 : ρ c.1 u0.1 = (3 : ZMod 13) • u0.1 := congrArg Subtype.val (hc3 u0)
      calc ρ (t0 * c.1 * t0⁻¹) (ρ t0 u0.1) = ρ t0 (ρ c.1 u0.1) := by simp [mul_assoc]
      _ = ρ t0 ((3 : ZMod 13) • u0.1) := by rw [h1]
      _ = (3 : ZMod 13) • ρ t0 u0.1 := map_smul _ _ _
    have hrhs : ρ c.1⁻¹ (ρ t0 u0.1) = (9 : ZMod 13) • ρ t0 u0.1 := by
      have h1 : ρ c.1 (ρ t0 u0.1) = (3 : ZMod 13) • ρ t0 u0.1 := congrArg Subtype.val (hc3 ⟨ρ t0 u0.1, hu0_t0⟩)
      have h2 := congrArg (ρ c.1⁻¹) h1
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h2
      have h3 := congrArg (fun v : V => (9 : ZMod 13) • v) h2
      simp only [smul_smul] at h3
      have h93 : (9 : ZMod 13) * 3 = 1 := by decide
      rw [h93, one_smul] at h3
      exact h3.symm
    rw [ht0_inv_c, hrhs] at hlhs
    have h6 : (6 : ZMod 13) • ρ t0 u0.1 = 0 := by
      have : (9 : ZMod 13) • ρ t0 u0.1 - (3 : ZMod 13) • ρ t0 u0.1 = 0 := by rw [hlhs, sub_self]
      rwa [← sub_smul] at this
    have ht0u_0 : ρ t0 u0.1 = 0 := by
      calc ρ t0 u0.1 = ((11 : ZMod 13) * 6) • ρ t0 u0.1 := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
      _ = (11 : ZMod 13) • ((6 : ZMod 13) • ρ t0 u0.1) := mul_smul 11 6 _
      _ = 0 := by rw [h6, smul_zero]
    have hu0_0 : u0.1 = 0 := (ρ t0).injective (ht0u_0.trans (map_zero (ρ t0)).symm)
    exact hu0 (Subtype.ext hu0_0)

/-! ## Section 4: Unified `M_y`-Analysis (`dim C_V(y) = 2` and `M_y ⧸ ker_y ≅ M_72`) -/

/-- **Unified `M_y`-Reduction (`mbar_M72_of_Q8_Q16_SL23`)**:
For `H ⧸ O_3(H) ∈ {Q_8, Q_16, SL_2(3)}` and every `y ∈ O_3(H)` of order `3` with `W_y = C_V(y) ≠ ⊥`:
1. `Module.finrank (ZMod 13) W_y = 2`;
2. `C_K(y) ⧸ (C_K(y) ∩ ker_{W_y})` is abelian (`[C_K(y), C_K(y)] ≤ ker_{W_y}`);
3. There exist `i, j ∈ N_H(⟨y⟩)` (`orderOf i = orderOf j = 4`, `i^2 = j^2 = z`, `j i j⁻¹ = i⁻¹`),
   `c ∈ C_K(y)` centralized by `i` and `j` acting as `3 • I` on `W_y`, and
   `u ∈ C_K(y)` centralized by `i` and inverted by `j` acting non-scalarly (order `3`, eigenvalues `{3, 9}`) on `W_y`. -/
lemma mbar_M72_of_Q8_Q16_SL23 {H V : Type*} [Group H] [Fintype H] [Group.IsSolvable H]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hSR : IsSemiRational H)
    (ρ : H →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (hρz : ∀ v : V, ρ z v = -v)
    (hR39 : Order39RigidityHyp ρ)
    {y : H} (_hyK : y ∈ Op H 3) (hy3 : orderOf y = 3)
    (hv_ex : ∃ v : V, v ≠ 0 ∧ ρ y v = v)
    -- Abstract hypotheses satisfied uniformly by `Q_8`, `Q_16`, `SL_2(3)`:
    (hM_ord4_le6 : (Finset.univ.filter (fun x : H ⧸ Op H 3 =>
      x ∈ (QuotientGroup.mk' (Op H 3)) '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧
      orderOf x = 4)).card ≤ 6)
    (hM_cent_ord4 : ∀ q ∈ Subgroup.normalizer (Subgroup.zpowers y), orderOf q = 4 →
      ∀ x ∈ Subgroup.normalizer (Subgroup.zpowers y), x * q * x⁻¹ = q →
      QuotientGroup.mk' (Op H 3) x ∈ Subgroup.zpowers (QuotientGroup.mk' (Op H 3) q))
    (hM_Q8_or_SL23 : ∀ x ∈ Subgroup.normalizer (Subgroup.zpowers y),
      (∃ e : ℕ, (QuotientGroup.mk' (Op H 3) x) ^ (2 ^ e) = 1) ∨
      (Fintype.card (H ⧸ Op H 3) = 24 ∧
        ∃ (Q : Subgroup (H ⧸ Op H 3)) (i0 j0 c0 : H ⧸ Op H 3), Q.Normal ∧ Fintype.card Q = 8 ∧
          i0 ∈ Q ∧ j0 ∈ Q ∧ orderOf i0 = 4 ∧ orderOf j0 = 4 ∧
          i0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧ j0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧
          j0 * i0 * j0⁻¹ = i0⁻¹ ∧ j0 ∉ Subgroup.zpowers i0 ∧
          (∀ w ∈ Q, w ∈ Subgroup.zpowers i0 ∨ j0⁻¹ * w ∈ Subgroup.zpowers i0) ∧
          orderOf c0 = 3 ∧ c0 * i0 * c0⁻¹ = j0 ∧ c0 * j0 * c0⁻¹ = i0 * j0))
    (hM_ord4_sq : ∀ x ∈ Subgroup.normalizer (Subgroup.zpowers y),
      (∃ e : ℕ, (QuotientGroup.mk' (Op H 3) x) ^ (2 ^ e) = 1) →
      orderOf (QuotientGroup.mk' (Op H 3) x) ≤ 4)
    (hH_q_inv : ∀ q : H, orderOf q = 4 → ∃ g : H, g * q * g⁻¹ = q⁻¹) :
    let Wy : Submodule (ZMod 13) V :=
      { carrier := {v : V | ρ y v = v}
        add_mem' := fun {u w} hu hw => by change ρ y (u + w) = u + w; rw [map_add, hu, hw]
        zero_mem' := map_zero (ρ y)
        smul_mem' := fun r {u} hu => by change ρ y (r • u) = r • u; rw [map_smul, hu] }
    Module.finrank (ZMod 13) Wy = 2 ∧
    (∀ a ∈ Op H 3, ∀ b ∈ Op H 3, Commute a y → Commute b y →
      ∀ v ∈ Wy, ρ (a * b) v = ρ (b * a) v) ∧
    (∃ (i j c u : H),
      i ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧ j ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧
      orderOf i = 4 ∧ orderOf j = 4 ∧ i ^ 2 = z ∧ j ^ 2 = z ∧ j * i * j⁻¹ = i⁻¹ ∧
      c ∈ Op H 3 ∧ Commute c y ∧ i * c * i⁻¹ = c ∧ j * c * j⁻¹ = c ∧
      (∀ v ∈ Wy, ρ c v = (3 : ZMod 13) • v) ∧
      u ∈ Op H 3 ∧ Commute u y ∧ i * u * i⁻¹ = u ∧ j * u * j⁻¹ = u⁻¹ ∧
      (∀ v ∈ Wy, ρ (u ^ 3) v = v) ∧
      (∀ k ∈ Op H 3, Commute k y → ∀ v ∈ Wy, ρ (i * k * i⁻¹) v = ρ k v) ∧
      (∃ v ∈ Wy, v ≠ 0 ∧ ρ i v = (5 : ZMod 13) • v ∧
        (ρ u v = (3 : ZMod 13) • v ∨ ρ u v = (9 : ZMod 13) • v))) := by
  intro Wy
  let K := Op H 3
  have : K.Normal := Op_normal 3
  have hK : IsPGroup 3 K := Op_isPGroup 3
  let π := QuotientGroup.mk' K
  let zbar := π z
  have hz_cent : ∀ x : H, x * z = z * x := fun x => hfaith (by ext v; simp [hρz])
  have hzbar_ne1 : zbar ≠ 1 := by
    intro h1
    have hzK : z ∈ K := (mk'_eq_one_iff K z).mp h1
    obtain ⟨r, hr⟩ := hK ⟨z, hzK⟩
    have hz_ord : orderOf z = 2 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hz2) with h1' | h2
      · exact absurd (orderOf_eq_one_iff.mp h1') hz_ne1
      · exact h2
    have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
      (hz_ord ▸ dvd_rfl) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
    rw [hz_ord] at h1'; omega
  have hzbar2 : zbar ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  let My : Subgroup H := Subgroup.normalizer (Subgroup.zpowers y)
  have hWy_nt : ∃ u : Wy, u ≠ 0 := by
    rcases hv_ex with ⟨v0, hv0, hyv0⟩
    exact ⟨⟨v0, hyv0⟩, fun h => hv0 (congrArg Subtype.val h)⟩
  have hMy_stab : ∀ m ∈ My, ∀ v ∈ Wy, ρ m v ∈ Wy := by
    intro m hm v hv
    change ρ y (ρ m v) = ρ m v
    have hmem : m⁻¹ * y * m ∈ Subgroup.zpowers y := by
      have h1 := (Subgroup.mem_normalizer_iff.mp (inv_mem hm) y).mp (Subgroup.mem_zpowers y)
      simpa using h1
    have hfix_pow : ∀ w ∈ Subgroup.zpowers y, ρ w v = v := by
      rintro w ⟨n, rfl⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hv, ih]
      | pred n ih =>
        have hyinv : ρ y⁻¹ v = v := by
          have h := congrArg (ρ y⁻¹) hv
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
        dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
    have h2 := hfix_pow (m⁻¹ * y * m) hmem
    have h3 := congrArg (ρ m) h2
    rw [← LinearEquiv.mul_apply, ← map_mul, show m * (m⁻¹ * y * m) = y * m by group,
      map_mul, LinearEquiv.mul_apply] at h3
    exact h3
  have hKMy_comm : ∀ k ∈ K, k ∈ My → Commute k y := by
    intro k hkK hkMy
    have hmem : k * y * k⁻¹ ∈ Subgroup.zpowers y :=
      (Subgroup.mem_normalizer_iff.mp hkMy y).mp (Subgroup.mem_zpowers y)
    have hne1 : k * y * k⁻¹ ≠ 1 := fun h1 => by
      have hy1 : y = 1 := by calc y = k⁻¹ * (k * y * k⁻¹) * k := by group
        _ = 1 := by rw [h1]; group
      rw [hy1, orderOf_one] at hy3; omega
    rcases mem_zpowers_of_orderOf_three hy3 hmem with h1 | hcent | hinv
    · exact absurd h1 hne1
    · rw [commute_iff_eq]; calc k * y = (k * y * k⁻¹) * k := by group
      _ = y * k := by rw [hcent]
    · exfalso
      have hk_odd : Odd (orderOf k) := by
        obtain ⟨s, hs⟩ := hK ⟨k, hkK⟩
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
          (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)) with ⟨t, _, ht⟩
        rw [ht]; exact Odd.pow (by decide : Odd 3)
      exact odd_order_not_conj_pow_mod3 hk_odd (fun h => by rw [h, orderOf_one] at hy3; omega)
        ⟨1, by rw [pow_one, ← hy3, pow_orderOf_eq_one]⟩ (by decide : 2 % 3 = 2) hinv
  let ρW : My →* (Wy ≃ₗ[ZMod 13] Wy) :=
    { toFun := fun m =>
        { toFun := fun u => ⟨ρ m.1 u.1, hMy_stab m.1 m.2 u.1 u.2⟩
          invFun := fun u => ⟨ρ m.1⁻¹ u.1, hMy_stab m.1⁻¹ (inv_mem m.2) u.1 u.2⟩
          left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
          map_add' := fun u w => Subtype.ext (map_add (ρ m.1) u.1 w.1)
          map_smul' := fun r u => Subtype.ext (map_smul (ρ m.1) r u.1) }
      map_one' := by ext u; change ρ 1 u.1 = u.1; simp
      map_mul' := fun m1 m2 => by ext u; change ρ (m1.1 * m2.1) u.1 = ρ m1.1 (ρ m2.1 u.1); simp }
  let kerW := ρW.ker
  let Mbar := My ⧸ kerW
  let ρbar : Mbar →* (Wy ≃ₗ[ZMod 13] Wy) := QuotientGroup.lift kerW ρW (fun _ h => h)
  have hρbar_inj : Function.Injective ρbar := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq; obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
    exact (mk'_eq_one_iff kerW m).mpr hq
  have hhalf_ord4 : ∀ (q : H) (hqMy : q ∈ My), orderOf q = 4 →
      2 * Module.finrank (ZMod 13)
        (LinearMap.ker ((ρW ⟨q, hqMy⟩).toLinearMap - (5 : ZMod 13) • 1)) =
      Module.finrank (ZMod 13) Wy := by
    intro q hqMy hq4
    have hq_sq : q ^ 2 = z := by
      have h4 : q ^ 4 = 1 := hq4 ▸ pow_orderOf_eq_one q
      have hne1 : q ^ 2 ≠ 1 := fun h1 => by
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [hq4] at hd; exact absurd hd (by decide)
      exact (huniq (q ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
    have hqW_sq : ∀ u : Wy, ρW ⟨q, hqMy⟩ (ρW ⟨q, hqMy⟩ u) = -u := fun u => Subtype.ext (by
      change ρ q (ρ q u.1) = -u.1
      rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hq_sq, hρz])
    have hmem_y : q * y * q⁻¹ ∈ Subgroup.zpowers y :=
      (Subgroup.mem_normalizer_iff.mp hqMy y).mp (Subgroup.mem_zpowers y)
    have hne1_y : q * y * q⁻¹ ≠ 1 := fun h1 => by
      have hy1 : y = 1 := by calc y = q⁻¹ * (q * y * q⁻¹) * q := by group
        _ = 1 := by rw [h1]; group
      rw [hy1, orderOf_one] at hy3; omega
    rcases mem_zpowers_of_orderOf_three hy3 hmem_y with h1 | hcent | hinv
    · exact absurd h1 hne1_y
    ·
      have hcomm_qy : Commute q y := by
        rw [commute_iff_eq]; calc q * y = (q * y * q⁻¹) * q := by group
        _ = y * q := by rw [hcent]
      obtain ⟨x, k, hk_mod, hxq, hxy⟩ := exists_conj_mod12_of_SR hSR hcomm_qy hq4
        (fun h => by rw [h, orderOf_one] at hy3; omega)
        ⟨1, by rw [pow_one, ← hy3, pow_orderOf_eq_one]⟩
      have hxMy : x ∈ My := by
        refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
        rintro w ⟨m, rfl⟩
        refine ⟨m * (k : ℤ), ?_⟩
        calc y ^ (m * (k : ℤ)) = (y ^ (k : ℤ)) ^ m := by rw [mul_comm, zpow_mul]
        _ = (y ^ k) ^ m := by rw [zpow_natCast]
        _ = (x * y * x⁻¹) ^ m := by rw [← hxy]
        _ = x * y ^ m * x⁻¹ := (map_zpow (MulAut.conj x) y m).symm
      have hk_ne5 : k % 12 ≠ 5 := by
        intro hk5
        have hxq1 : x * q * x⁻¹ = q := by
          rw [hxq, ← pow_mod_orderOf q k, hq4, show k % 4 = 1 by omega, pow_one]
        have hxbar : π x ∈ Subgroup.zpowers (π q) := hM_cent_ord4 q hqMy hq4 x hxMy hxq1
        rcases Subgroup.mem_zpowers_iff.mp hxbar with ⟨m, hm⟩
        let k0 : H := x * (q ^ m)⁻¹
        have hk0K : k0 ∈ K := by
          rw [← mk'_eq_one_iff K]; change π (x * (q ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
        have hk0_y : k0 * y * k0⁻¹ = y ^ 2 := by
          have hqm : (q ^ m)⁻¹ * y * q ^ m = y := by
            have hc := (hcomm_qy.zpow_left m).inv_left
            calc (q ^ m)⁻¹ * y * q ^ m = y * (q ^ m)⁻¹ * q ^ m := by rw [hc.eq]
            _ = y := by group
          dsimp [k0]
          calc x * (q ^ m)⁻¹ * y * (x * (q ^ m)⁻¹)⁻¹
              = x * ((q ^ m)⁻¹ * y * q ^ m) * x⁻¹ := by group
          _ = x * y * x⁻¹ := by rw [hqm]
          _ = y ^ k := hxy
          _ = y ^ (k % orderOf y) := (pow_mod_orderOf y k).symm
          _ = y ^ 2 := by rw [hy3, show k % 3 = 2 by omega]
        have hk0_odd : Odd (orderOf k0) := by
          obtain ⟨s, hs⟩ := hK ⟨k0, hk0K⟩
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
            (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)) with ⟨t, _, ht⟩
          rw [ht]; exact Odd.pow (by decide : Odd 3)
        exact odd_order_not_conj_pow_mod3 hk0_odd (fun h => by rw [h, orderOf_one] at hy3; omega)
          ⟨1, by rw [pow_one, ← hy3, pow_orderOf_eq_one]⟩ (by decide : 2 % 3 = 2) hk0_y
      have hxq_inv : x * q * x⁻¹ = q⁻¹ := by
        rw [hxq, ← pow_mod_orderOf q k, hq4, show k % 4 = 3 by omega]
        calc q ^ 3 = q ^ 4 * q⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
        _ = q⁻¹ := by rw [← hq4, pow_orderOf_eq_one, one_mul]
      have hx_anti : ∀ u : Wy, ρW ⟨x, hxMy⟩ (ρW ⟨q, hqMy⟩ u) =
          -(ρW ⟨q, hqMy⟩ (ρW ⟨x, hxMy⟩ u)) := fun u => Subtype.ext (by
        change ρ x (ρ q u.1) = -(ρ q (ρ x u.1))
        have h1 : x * q = z * q * x := by
          calc x * q = (x * q * x⁻¹) * x := by group
          _ = q⁻¹ * x := by rw [hxq_inv]
          _ = q⁻¹ * q ^ 2 * z * x := by rw [hq_sq, mul_assoc q⁻¹ z z, ← sq z, hz2, mul_one]
          _ = z * q * x := by rw [sq, ← mul_assoc q⁻¹ q q, inv_mul_cancel, one_mul, hz_cent q]
        rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
          LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz])
      exact half_dim_eigenspace_of_anti_comm (ρW ⟨q, hqMy⟩) (ρW ⟨x, hxMy⟩) hqW_sq hx_anti
    ·
      have hqV_sq : ∀ v : V, ρ q (ρ q v) = -v := fun v => by
        rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hq_sq, hρz]
      have hyV_3 : ∀ v : V, ρ y (ρ y (ρ y v)) = v := fun v => by
        have : y ^ 3 = 1 := hy3 ▸ pow_orderOf_eq_one y
        calc ρ y (ρ y (ρ y v)) = ρ (y * y * y) v := by simp
        _ = ρ (y ^ 3) v := by rw [pow_succ, pow_succ, pow_one]
        _ = v := by rw [this, map_one]; rfl
      have hconj_y : ∀ v : V, ρ q (ρ y v) = ρ y (ρ y (ρ q v)) := fun v => by
        have h1 : q * y = y ^ 2 * q := by calc q * y = (q * y * q⁻¹) * q := by group
          _ = y ^ 2 * q := by rw [hinv]
        calc ρ q (ρ y v) = ρ (q * y) v := by simp
        _ = ρ (y ^ 2 * q) v := by rw [h1]
        _ = ρ y (ρ y (ρ q v)) := by rw [sq]; simp
      have hbalV : 2 * Module.finrank (ZMod 13)
          (LinearMap.ker ((ρ q).toLinearMap - (5 : ZMod 13) • LinearMap.id)) =
          Module.finrank (ZMod 13) V := by
        obtain ⟨g, hgq⟩ := hH_q_inv q hq4
        have hg_anti : ∀ v : V, ρ g (ρ q v) = -(ρ q (ρ g v)) := fun v => by
          have h1 : g * q = z * q * g := by
            calc g * q = (g * q * g⁻¹) * g := by group
            _ = q⁻¹ * g := by rw [hgq]
            _ = q⁻¹ * q ^ 2 * z * g := by rw [hq_sq, mul_assoc q⁻¹ z z, ← sq z, hz2, mul_one]
            _ = z * q * g := by rw [sq, ← mul_assoc q⁻¹ q q, inv_mul_cancel, one_mul, hz_cent q]
          rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
            LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz]
        exact half_dim_eigenspace_of_anti_comm (ρ q) (ρ g) hqV_sq hg_anti
      have hhalf := half_dim_eigenspace_on_E1_of_q_inverts_y (ρ q) (ρ y) hqV_sq hyV_3 hconj_y hbalV
      let e_eq : LinearMap.ker ((ρW ⟨q, hqMy⟩).toLinearMap - (5 : ZMod 13) • 1) ≃ₗ[ZMod 13]
          (LinearMap.ker ((ρ y).toLinearMap - LinearMap.id) ⊓
            LinearMap.ker ((ρ q).toLinearMap - (5 : ZMod 13) • LinearMap.id) :
            Submodule (ZMod 13) V) :=
        { toFun := fun u => ⟨u.1.1, ⟨by
            change u.1.1 ∈ LinearMap.ker ((ρ y).toLinearMap - LinearMap.id)
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact u.1.2,
            by change u.1.1 ∈ LinearMap.ker ((ρ q).toLinearMap - (5 : ZMod 13) • LinearMap.id)
               rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
               exact congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp u.2))⟩⟩
          invFun := fun u => ⟨⟨u.1, sub_eq_zero.mp (LinearMap.mem_ker.mp u.2.1)⟩, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
            exact Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp u.2.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eW : Wy ≃ₗ[ZMod 13] LinearMap.ker ((ρ y).toLinearMap - LinearMap.id) :=
        { toFun := fun u => ⟨u.1, by rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact u.2⟩
          invFun := fun u => ⟨u.1, sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e_eq.finrank_eq, eW.finrank_eq]; exact hhalf
  have ⟨u_init, hu_init⟩ := hWy_nt
  obtain ⟨⟨t_init, ht_init4, ht_initMy, _⟩, _, _⟩ :=
    hR39 y u_init.1 hy3 (fun h => hu_init (Subtype.ext h)) u_init.2
  let r : ℕ := Module.finrank (ZMod 13)
    (LinearMap.ker ((ρW ⟨t_init, ht_initMy⟩).toLinearMap - (5 : ZMod 13) • 1))
  have hdim_Wy : Module.finrank (ZMod 13) Wy = 2 * r :=
    (hhalf_ord4 t_init ht_initMy ht_init4).symm
  have hr_pos : 1 ≤ r := by
    have := finrank_pos_of_nontrivial (p := 13) hWy_nt; omega
  let K_My : Subgroup My := K.subgroupOf My
  have hkerW_odd : ∀ m ∈ kerW, Odd (orderOf m.1) := by
    intro m hm
    by_contra heven; rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨s, hs⟩
    have hs_pos : 0 < s := by have := orderOf_pos m.1; omega
    let t := m.1 ^ s
    have ht2 : t ^ 2 = 1 := by
      dsimp [t]; rw [← pow_mul, show s * 2 = s + s by omega, ← hs, pow_orderOf_eq_one]
    have ht_ne1 : t ≠ 1 := fun h1 => by
      have hd := orderOf_dvd_of_pow_eq_one h1; have := Nat.le_of_dvd hs_pos hd; omega
    have ht_z : t = z := (huniq t ht2).resolve_left ht_ne1
    have hzMy : z ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨n, rfl⟩; exact ⟨n, by rw [← hz_cent (y ^ n)]; group⟩
    have hz_ker : (⟨z, hzMy⟩ : My) ∈ kerW := by
      have hpow : m ^ s ∈ kerW := pow_mem hm s
      have heq : m ^ s = ⟨z, hzMy⟩ := Subtype.ext ht_z
      rwa [← heq]
    have h1 : ρ z u_init.1 = u_init.1 := congrArg Subtype.val (LinearEquiv.congr_fun hz_ker u_init)
    rw [hρz] at h1
    have h2u : (2 : ZMod 13) • u_init.1 = 0 := by
      have : u_init.1 + u_init.1 = 0 := by calc u_init.1 + u_init.1 = (-u_init.1) + u_init.1 := by rw [h1]
        _ = 0 := neg_add_cancel _
      simpa [two_smul] using this
    have hu0 : u_init.1 = 0 := by
      calc u_init.1 = ((7 : ZMod 13) * 2) • u_init.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
      _ = (7 : ZMod 13) • ((2 : ZMod 13) • u_init.1) := mul_smul 7 2 _
      _ = 0 := by rw [h2u, smul_zero]
    exact hu_init (Subtype.ext hu0)
  have hkerW_le_K : kerW ≤ K_My := by
    intro m hm
    change m.1 ∈ K
    by_contra hnotK
    have hm_odd := hkerW_odd m hm
    rcases hM_Q8_or_SL23 m.1 m.2 with ⟨e, he⟩ | ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card,
        hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
    · have hbar_odd : Odd (orderOf (π m.1)) := hm_odd.of_dvd_nat (orderOf_map_dvd π m.1)
      have h1 := Nat.eq_one_of_dvd_coprimes
        ((Nat.coprime_two_right.mpr hbar_odd).pow_right e) dvd_rfl (orderOf_dvd_of_pow_eq_one he)
      exact hnotK ((mk'_eq_one_iff K m.1).mp (orderOf_eq_one_iff.mp h1))
    ·
      have ht_bar4 : orderOf (π t_init) = 4 := by
        have hd : orderOf (π t_init) ∣ 4 := by rw [← ht_init4]; exact orderOf_map_dvd π t_init
        have hsq_ne1 : (π t_init) ^ 2 ≠ 1 := by
          intro hsq
          have hmem : t_init ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
          have hord2 : orderOf (t_init ^ 2) = 2 := by
            rw [orderOf_pow_of_dvd (by omega) (by rw [ht_init4]; decide), ht_init4]
          obtain ⟨s, hs⟩ := hK ⟨t_init ^ 2, hmem⟩
          have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
            (show orderOf _ ∣ 2 by rw [hord2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
          rw [hord2] at h1; omega
        have hle4 := Nat.le_of_dvd (by omega) hd
        have hpos := orderOf_pos (π t_init)
        by_contra hne4
        have hd2 : orderOf (π t_init) ∣ 2 := by
          rcases (show orderOf (π t_init) = 1 ∨ orderOf (π t_init) = 2 ∨ orderOf (π t_init) = 3 by omega) with
            h1 | h2 | h3
          · rw [h1]; exact one_dvd 2
          · rw [h2]
          · rw [h3] at hd; exact absurd hd (by decide)
        exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
      have ht_barQ : π t_init ∈ Q := by
        have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
          have h := Subgroup.card_mul_index Q
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
          rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
        have h3 : (QuotientGroup.mk' Q (π t_init)) ^ 3 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (π t_init)); rwa [hidx] at hd)
        have h4 : (QuotientGroup.mk' Q (π t_init)) ^ 4 = 1 := by
          rw [← map_pow, ← ht_bar4, pow_orderOf_eq_one, map_one]
        have h1 : QuotientGroup.mk' Q (π t_init) = 1 := by
          calc QuotientGroup.mk' Q (π t_init) =
              (QuotientGroup.mk' Q (π t_init)) ^ 4 * ((QuotientGroup.mk' Q (π t_init)) ^ 3)⁻¹ := by group
          _ = 1 := by rw [h4, h3]; group
        exact (mk'_eq_one_iff Q (π t_init)).mp h1
      let comm_tm : My := ⟨t_init, ht_initMy⟩ * m * ⟨t_init, ht_initMy⟩⁻¹ * m⁻¹
      have hcomm_ker : comm_tm ∈ kerW :=
        kerW.mul_mem ((inferInstance : kerW.Normal).conj_mem m hm ⟨t_init, ht_initMy⟩) (kerW.inv_mem hm)
      have hcomm_Q : π comm_tm.1 ∈ Q := by
        change π (t_init * m.1 * t_init⁻¹ * m.1⁻¹) ∈ Q
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        have h1 : π t_init * π m.1 * (π t_init)⁻¹ * (π m.1)⁻¹ =
            π t_init * (π m.1 * (π t_init)⁻¹ * (π m.1)⁻¹) := by group
        rw [h1]; exact Q.mul_mem ht_barQ (hQ_norm.conj_mem _ (Q.inv_mem ht_barQ) (π m.1))
      have hcomm_ne1 : π comm_tm.1 ≠ 1 := by
        intro h1
        have hfix : π m.1 * π t_init * (π m.1)⁻¹ = π t_init := by
          have h2 : π t_init * π m.1 * (π t_init)⁻¹ * (π m.1)⁻¹ = 1 := by
            simpa [comm_tm, map_mul, map_inv] using h1
          have h3 := eq_of_mul_inv_eq_one h2
          calc π m.1 * π t_init * (π m.1)⁻¹ = (π t_init * π m.1 * (π t_init)⁻¹) * π t_init * (π m.1)⁻¹ := by rw [h3]
          _ = π t_init := by group
        have hm_notQ : π m.1 ∉ Q := fun hQ => by
          have hd8 : orderOf (π m.1) ∣ 8 := by
            have := orderOf_dvd_card (x := (⟨π m.1, hQ⟩ : Q)); rwa [Subgroup.orderOf_mk, hQ_card] at this
          have hbar_odd := hm_odd.of_dvd_nat (orderOf_map_dvd π m.1)
          have h1' := Nat.eq_one_of_dvd_coprimes
            ((Nat.coprime_two_right.mpr hbar_odd).pow_right 3) dvd_rfl hd8
          exact hnotK ((mk'_eq_one_iff K m.1).mp (orderOf_eq_one_iff.mp h1'))
        have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
        have hc0_notQ : c0 ∉ Q := fun h => by
          have hd := orderOf_dvd_card (x := (⟨c0, h⟩ : Q)); rw [Subgroup.orderOf_mk, hc0_ord, hQ_card] at hd
          exact absurd hd (by decide)
        have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
          have h := Subgroup.card_mul_index Q
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
          rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
        have hc0_bar3 : orderOf (QuotientGroup.mk' Q c0) = 3 := by
          have hd : orderOf (QuotientGroup.mk' Q c0) ∣ 3 := by
            have h := orderOf_map_dvd (QuotientGroup.mk' Q) c0; rwa [hc0_ord] at h
          have hne1 : QuotientGroup.mk' Q c0 ≠ 1 := fun h => hc0_notQ ((mk'_eq_one_iff Q c0).mp h)
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1' | h3
          · exact absurd (orderOf_eq_one_iff.mp h1') hne1
          · exact h3
        have hgen : Subgroup.zpowers (QuotientGroup.mk' Q c0) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hc0_bar3, Nat.card_eq_fintype_card, hidx]
        rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Q (π m.1))) with ⟨n, hn⟩
        have hn3 : (QuotientGroup.mk' Q c0) ^ n = (QuotientGroup.mk' Q c0) ^ (n % 3).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
          have hdiv := Int.mul_ediv_add_emod n 3
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (QuotientGroup.mk' Q c0) ^ (3 : ℤ) = 1 by
            rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; have h := pow_orderOf_eq_one (QuotientGroup.mk' Q c0); rwa [hc0_bar3] at h,
            one_zpow, one_mul]
        rw [hn3] at hn
        have hlt : (n % 3).toNat < 3 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 3); omega
        have hQ_norm_cyc : ∀ u ∈ Q, ∀ w ∈ Q, orderOf w = 4 → u * w * u⁻¹ = w ∨ u * w * u⁻¹ = w⁻¹ := by
          intro u huQ w hwQ hw4
          have hsqw : w ^ 2 = zbar := hq8.2.2.2.2 w hwQ hw4
          have hw_inv : w⁻¹ = w * zbar := by
            calc w⁻¹ = w⁻¹ * w ^ 2 * zbar := by rw [hsqw, mul_assoc, ← sq, hzbar2, mul_one]
            _ = w * zbar := by rw [sq]; group
          have hcomm_mod_z : u * w * u⁻¹ * w⁻¹ = 1 ∨ u * w * u⁻¹ * w⁻¹ = zbar := by
            have hu2_z : ∀ x ∈ Q, x ^ 2 = 1 ∨ x ^ 2 = zbar := fun x hxQ => by
              rcases hq8.1 x hxQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · left; simp
              · right; exact hi02
              · left; exact hzbar2
              · right; rw [inv_pow, hi02]; calc zbar⁻¹ = zbar⁻¹ * zbar ^ 2 := by rw [hzbar2, mul_one]
                _ = zbar := by rw [sq]; group
              · right; exact hj02
              · right; exact hq8.2.2.2.2 (j0 * i0) (Q.mul_mem hj0Q hi0Q) (by
                  have hne1 : j0 * i0 ≠ 1 := fun h => hj0_not (by
                    have : j0 = i0⁻¹ := eq_inv_of_mul_eq_one_left h; rw [this]; exact inv_mem (Subgroup.mem_zpowers i0))
                  have hnez : j0 * i0 ≠ zbar := fun h => hj0_not (by
                    have : j0 = i0 := by calc j0 = (j0 * i0) * i0⁻¹ := by group
                      _ = zbar * i0⁻¹ := by rw [h]
                      _ = i0 ^ 2 * i0⁻¹ := by rw [hi02]
                      _ = i0 := by rw [sq]; group
                    rw [this]; exact Subgroup.mem_zpowers i0)
                  have hord : orderOf (j0 * i0) = 4 := by
                    -- Direct via `hq8.1`:
                    have hji_sq : (j0 * i0) ^ 2 = zbar := by
                      have hi0_inv : i0⁻¹ = i0 * zbar := by
                        calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                        _ = i0 * zbar := by rw [sq]; group
                      have hj0_inv : j0⁻¹ = j0 * zbar := by
                        calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
                        _ = j0 * zbar := by rw [sq]; group
                      have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                        calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                        _ = i0⁻¹ * j0 := by rw [hj0i0]
                        _ = i0 * zbar * j0 := by rw [hi0_inv]
                        _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                      have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
                        calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
                        _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
                        _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
                        _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
                        _ = j0 * zbar := (hq8.2.2.2.1 j0 hj0Q).symm
                        _ = j0⁻¹ := hj0_inv.symm
                      rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
                      _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
                      _ = zbar := by group
                    have hd4 := orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
                      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hji_sq, hzbar2])
                    have hle4 := Nat.le_of_dvd (by omega) hd4
                    have hpos := orderOf_pos (j0 * i0)
                    by_contra hne4
                    have hd2 : orderOf (j0 * i0) ∣ 2 := by
                      rcases (show orderOf (j0 * i0) = 1 ∨ orderOf (j0 * i0) = 2 ∨ orderOf (j0 * i0) = 3 by omega) with
                        h1' | h2' | h3'
                      · rw [h1']; exact one_dvd 2
                      · rw [h2']
                      · rw [h3'] at hd4; exact absurd hd4 (by decide)
                    exact hzbar_ne1 (hji_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
                  exact hord)
              · right; rw [show j0 * zbar = j0⁻¹ by
                  calc j0 * zbar = j0⁻¹ * j0 ^ 2 * zbar := by rw [sq]; group
                  _ = j0⁻¹ := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one], inv_pow, hj02]
                calc zbar⁻¹ = zbar⁻¹ * zbar ^ 2 := by rw [hzbar2, mul_one]
                _ = zbar := by rw [sq]; group
              · right; rw [sq]
                calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
                _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
                _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
                _ = zbar := by rw [hq8.2.2.2.1 i0 hi0Q]; group
            have hinv_z : ∀ x ∈ Q, x⁻¹ = x ∨ x⁻¹ = x * zbar := fun x hxQ => by
              rcases hu2_z x hxQ with h1 | hz'
              · left; calc x⁻¹ = x⁻¹ * x ^ 2 := by rw [h1, mul_one]
                _ = x := by rw [sq]; group
              · right; calc x⁻¹ = x⁻¹ * x ^ 2 * zbar := by rw [hz', mul_assoc, ← sq, hzbar2, mul_one]
                _ = x * zbar := by rw [sq]; group
            have hprod_z : (u * w) ^ 2 = 1 ∨ (u * w) ^ 2 = zbar := hu2_z (u * w) (Q.mul_mem huQ hwQ)
            rcases hinv_z u huQ with hu_i | hu_iz <;> rcases hinv_z w hwQ with hw_i | hw_iz <;>
              rcases hprod_z with hp1 | hpz
            · left; rw [hu_i, hw_i]; simpa [sq, mul_assoc] using hp1
            · right; rw [hu_i, hw_i]; simpa [sq, mul_assoc] using hpz
            · right; rw [hu_i, hw_iz]
              calc u * w * u * (w * zbar) = (u * w) ^ 2 * zbar := by rw [sq]; group
              _ = zbar := by rw [hp1, one_mul]
            · left; rw [hu_i, hw_iz]
              calc u * w * u * (w * zbar) = (u * w) ^ 2 * zbar := by rw [sq]; group
              _ = 1 := by rw [hpz, ← sq, hzbar2]
            · right; rw [hu_iz, hw_i]
              calc u * w * (u * zbar) * w = (u * w) * u * (w * zbar) := by rw [← mul_assoc (u * w) u zbar, mul_assoc (u * w * u) zbar w, ← hq8.2.2.2.1 w hwQ]
              _ = (u * w) ^ 2 * zbar := by rw [sq]; group
              _ = zbar := by rw [hp1, one_mul]
            · left; rw [hu_iz, hw_i]
              calc u * w * (u * zbar) * w = (u * w) * u * (w * zbar) := by rw [← mul_assoc (u * w) u zbar, mul_assoc (u * w * u) zbar w, ← hq8.2.2.2.1 w hwQ]
              _ = (u * w) ^ 2 * zbar := by rw [sq]; group
              _ = 1 := by rw [hpz, ← sq, hzbar2]
            · left; rw [hu_iz, hw_iz]
              calc u * w * (u * zbar) * (w * zbar) = (u * w) * u * (w * zbar) * zbar := by
                    rw [← mul_assoc (u * w) u zbar, mul_assoc (u * w * u) zbar (w * zbar), ← mul_assoc zbar w zbar, ← hq8.2.2.2.1 w hwQ]; group
              _ = (u * w) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
              _ = 1 := by rw [hp1, hzbar2, one_mul]
            · right; rw [hu_iz, hw_iz]
              calc u * w * (u * zbar) * (w * zbar) = (u * w) * u * (w * zbar) * zbar := by
                    rw [← mul_assoc (u * w) u zbar, mul_assoc (u * w * u) zbar (w * zbar), ← mul_assoc zbar w zbar, ← hq8.2.2.2.1 w hwQ]; group
              _ = (u * w) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
              _ = zbar := by rw [hpz, hzbar2, mul_one]
          rcases hcomm_mod_z with h1 | hz'
          · left; exact eq_of_mul_inv_eq_one h1
          · right; rw [hw_inv]; calc u * w * u⁻¹ = (u * w * u⁻¹ * w⁻¹) * w := by group
            _ = zbar * w := by rw [hz']
            _ = w * zbar := (hq8.2.2.2.1 w hwQ).symm
        have hc0_no_norm : ∀ (s : ℕ), s = 1 ∨ s = 2 → ∀ w ∈ Q, orderOf w = 4 →
            c0 ^ s * w * (c0 ^ s)⁻¹ ≠ w ∧ c0 ^ s * w * (c0 ^ s)⁻¹ ≠ w⁻¹ := by
          have hc0_ij_eq : c0 * (i0 * j0) * c0⁻¹ = i0 := by
            have hi0_inv : i0⁻¹ = i0 * zbar := by
              calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i0 * zbar := by rw [sq]; group
            have hij_ji : j0 * i0 = i0 * j0 * zbar := by
              calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
              _ = i0⁻¹ * j0 := by rw [hj0i0]
              _ = i0 * zbar * j0 := by rw [hi0_inv]
              _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
            calc c0 * (i0 * j0) * c0⁻¹ = (c0 * i0 * c0⁻¹) * (c0 * j0 * c0⁻¹) := by group
            _ = j0 * (i0 * j0) := by rw [hc0i0, hc0j0]
            _ = (i0 * j0 * zbar) * j0 := by rw [← mul_assoc, hij_ji]
            _ = i0 * j0 * (j0 * zbar) := by rw [mul_assoc (i0 * j0) zbar j0, ← hq8.2.2.2.1 j0 hj0Q]
            _ = i0 * j0 ^ 2 * zbar := by rw [sq]; group
            _ = i0 * zbar ^ 2 := by rw [hj02]; change i0 * zbar * zbar = i0 * zbar ^ 2; rw [mul_assoc, ← sq]
            _ = i0 := by rw [hzbar2, mul_one]
          have hc0_one : ∀ w ∈ Q, orderOf w = 4 → c0 * w * c0⁻¹ ≠ w ∧ c0 * w * c0⁻¹ ≠ w⁻¹ := by
            intro w hwQ hw4
            have hji_eq : j0 * i0 = (i0 * j0)⁻¹ := by
              have hi0_inv : i0⁻¹ = i0 * zbar := by
                calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                _ = i0 * zbar := by rw [sq]; group
              have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                _ = i0⁻¹ * j0 := by rw [hj0i0]
                _ = i0 * zbar * j0 := by rw [hi0_inv]
                _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
              have hij_sq : (i0 * j0) ^ 2 = zbar := by
                rw [sq]; calc i0 * j0 * (i0 * j0) = i0 * (j0 * i0 * j0⁻¹) * j0 ^ 2 := by group
                _ = i0 * i0⁻¹ * zbar := by rw [hj0i0, hj02]
                _ = zbar := by group
              rw [hij_ji]
              calc i0 * j0 * zbar = (i0 * j0)⁻¹ * (i0 * j0) ^ 2 * zbar := by rw [sq]; group
              _ = (i0 * j0)⁻¹ := by rw [hij_sq, mul_assoc, ← sq, hzbar2, mul_one]
            have hjiinv_eq : j0 * i0⁻¹ = i0 * j0 := by
              have hi0_inv : i0⁻¹ = i0 * zbar := by
                calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                _ = i0 * zbar := by rw [sq]; group
              have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                _ = i0⁻¹ * j0 := by rw [hj0i0]
                _ = i0 * zbar * j0 := by rw [hi0_inv]
                _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
              calc j0 * i0⁻¹ = j0 * (i0 * zbar) := by rw [hi0_inv]
              _ = (j0 * i0) * zbar := by group
              _ = (i0 * j0 * zbar) * zbar := by rw [hij_ji]
              _ = i0 * j0 := by rw [mul_assoc, ← sq, hzbar2, mul_one]
            have hij_not_j : i0 * j0 ∉ Subgroup.zpowers j0 := fun h =>
              by
                have hi_in_j : i0 ∈ Subgroup.zpowers j0 := by
                  have h1 := mul_mem h (inv_mem (Subgroup.mem_zpowers j0)); simpa using h1
                rcases Subgroup.mem_zpowers_iff.mp hi_in_j with ⟨m, hm⟩
                have hc : j0 * i0 * j0⁻¹ = i0 := by rw [← hm]; group
                have hsq : i0 ^ 2 = 1 := by
                  have : i0 = i0⁻¹ := hc.symm.trans hj0i0
                  rw [sq]; calc i0 * i0 = i0 * i0⁻¹ := by rw [← this]
                  _ = 1 := mul_inv_cancel i0
                exact hzbar_ne1 (hi02.symm.trans hsq)
            have hj_inv : j0⁻¹ = j0 * zbar := by
              calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = j0 * zbar := by rw [sq]; group
            have hij_not_i : i0 * j0 ∉ Subgroup.zpowers i0 := fun h =>
              hj0_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i0)) h; simpa using this)
            rcases hq8.1 w hwQ with hw | hw | hw | hw | hw | hw | hw | hw
            · rw [hw, orderOf_one] at hw4; omega
            · rw [hw, hc0i0]; exact ⟨fun h => hj0_not (h.symm ▸ Subgroup.mem_zpowers i0),
                fun h => hj0_not (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · exfalso; rw [hw] at hw4; have h2 := orderOf_dvd_of_pow_eq_one hzbar2; rw [hw4] at h2; exact absurd h2 (by decide)
            · rw [hw, conj_inv c0, hc0i0, inv_inv]
              exact ⟨fun h => hj0_not (inv_inv j0 ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))),
                fun h => hj0_not (inv_inv j0 ▸ inv_mem (h.symm ▸ Subgroup.mem_zpowers i0))⟩
            · rw [hw, hc0j0]; exact ⟨fun h => hij_not_j (h.symm ▸ Subgroup.mem_zpowers j0),
                fun h => hij_not_j (h.symm ▸ inv_mem (Subgroup.mem_zpowers j0))⟩
            · rw [hw, hji_eq, conj_inv c0, hc0_ij_eq, inv_inv]
              exact ⟨fun h => hij_not_i (by
                have h1 : i0 * j0 = i0 := by
                  calc i0 * j0 = ((i0 * j0)⁻¹)⁻¹ := (inv_inv _).symm
                  _ = (i0⁻¹)⁻¹ := by rw [h]
                  _ = i0 := inv_inv i0
                rw [h1]; exact Subgroup.mem_zpowers i0),
                fun h => hij_not_i (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · rw [hw, ← hj_inv, conj_inv c0, hc0j0, inv_inv]
              exact ⟨fun h => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers j0))),
                fun h => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ Subgroup.mem_zpowers j0))⟩
            · rw [hw, hjiinv_eq, hc0_ij_eq]
              exact ⟨fun h => hij_not_i (h ▸ Subgroup.mem_zpowers i0),
                fun h => hij_not_i (inv_inv (i0 * j0) ▸ inv_mem (h ▸ Subgroup.mem_zpowers i0))⟩
          intro s hs w hwQ hw4
          rcases hs with rfl | rfl
          · rw [pow_one]; exact hc0_one w hwQ hw4
          · have hc02 : c0 ^ 2 = c0⁻¹ := by
              have hc03 : c0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
              calc c0 ^ 2 = c0 ^ (2 + 1) * c0⁻¹ := by rw [pow_succ]; group
              _ = c0⁻¹ := by rw [hc03, one_mul]
            rw [hc02]
            constructor
            · intro h; rw [inv_inv] at h; exact (hc0_one w hwQ hw4).1 (by
                calc c0 * w * c0⁻¹ = c0 * (c0⁻¹ * w * c0) * c0⁻¹ := by rw [h]
                _ = w := by group)
            · intro h; rw [inv_inv] at h; exact (hc0_one w hwQ hw4).2 (by
                calc c0 * w * c0⁻¹ = c0 * (c0⁻¹ * w * c0)⁻¹ * c0⁻¹ := by rw [h, inv_inv]
                _ = w⁻¹ := by group)
        interval_cases h : (n % 3).toNat
        · rw [pow_zero] at hn; exact hm_notQ ((mk'_eq_one_iff Q (π m.1)).mp hn.symm)
        · rw [pow_one] at hn
          let u := c0⁻¹ * π m.1
          have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, ← hn, inv_mul_cancel])
          have hm_eq : π m.1 = c0 * u := by dsimp [u]; group
          rw [hm_eq] at hfix
          have h1 : c0 * (u * π t_init * u⁻¹) * c0⁻¹ = π t_init := by simpa [mul_assoc] using hfix
          rcases hQ_norm_cyc u huQ (π t_init) ht_barQ ht_bar4 with hu1 | hu2
          · rw [hu1] at h1; exact (hc0_no_norm 1 (Or.inl rfl) (π t_init) ht_barQ ht_bar4).1 (by rwa [pow_one])
          · rw [hu2, conj_inv c0] at h1
            have h1' : c0 * π t_init * c0⁻¹ = (π t_init)⁻¹ := by rw [← inv_inv (c0 * π t_init * c0⁻¹), h1]
            exact (hc0_no_norm 1 (Or.inl rfl) (π t_init) ht_barQ ht_bar4).2 (by rwa [pow_one])
        · let u := (c0 ^ 2)⁻¹ * π m.1
          have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, map_pow, ← hn, inv_mul_cancel])
          have hm_eq : π m.1 = c0 ^ 2 * u := by dsimp [u]; group
          rw [hm_eq] at hfix
          have h1 : c0 ^ 2 * (u * π t_init * u⁻¹) * (c0 ^ 2)⁻¹ = π t_init := by simpa [mul_assoc] using hfix
          rcases hQ_norm_cyc u huQ (π t_init) ht_barQ ht_bar4 with hu1 | hu2
          · rw [hu1] at h1; exact (hc0_no_norm 2 (Or.inr rfl) (π t_init) ht_barQ ht_bar4).1 h1
          · rw [hu2, conj_inv (c0 ^ 2)] at h1
            have h1' : c0 ^ 2 * π t_init * (c0 ^ 2)⁻¹ = (π t_init)⁻¹ := by
              rw [← inv_inv (c0 ^ 2 * π t_init * (c0 ^ 2)⁻¹), h1]
            exact (hc0_no_norm 2 (Or.inr rfl) (π t_init) ht_barQ ht_bar4).2 h1'
      have hd8 : orderOf (π comm_tm.1) ∣ 8 := by
        have := orderOf_dvd_card (x := (⟨π comm_tm.1, hcomm_Q⟩ : Q)); rwa [Subgroup.orderOf_mk, hQ_card] at this
      have hodd_c := (hkerW_odd comm_tm hcomm_ker).of_dvd_nat (orderOf_map_dvd π comm_tm.1)
      have h1 := Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_right.mpr hodd_c).pow_right 3) dvd_rfl hd8
      exact hcomm_ne1 (orderOf_eq_one_iff.mp h1)
  let Ky : Subgroup Mbar := K_My.map (QuotientGroup.mk' kerW)
  have hKy_norm : Ky.Normal :=
    { conj_mem := fun q hq g => by
        rcases hq with ⟨m, hm, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective kerW g
        exact ⟨x * m * x⁻¹, (Op_normal 3).conj_mem m.1 hm x.1, by rw [map_mul, map_mul, map_inv]⟩ }
  have hKy_pg : IsPGroup 3 Ky := by
    intro ⟨q, hq⟩; rcases hq with ⟨m, hm, rfl⟩
    obtain ⟨s, hs⟩ := hK ⟨m.1, hm⟩
    exact ⟨s, Subtype.ext (by
      change (QuotientGroup.mk' kerW m) ^ (3 ^ s) = 1
      rw [← map_pow, show m ^ (3 ^ s) = 1 from Subtype.ext (by change m.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs), map_one])⟩
  have hkerW_pg : IsPGroup 3 kerW := fun ⟨m, hm⟩ => by
    obtain ⟨s, hs⟩ := hK ⟨m.1, hkerW_le_K hm⟩
    exact ⟨s, Subtype.ext (Subtype.ext (by change m.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs))⟩
  let ψ : Mbar →* H ⧸ K :=
    QuotientGroup.lift kerW (π.comp My.subtype) (fun m hm => (mk'_eq_one_iff K m.1).mpr (hkerW_le_K hm))
  have hψ_ker : ψ.ker = Ky := by
    ext q; obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
    change π m.1 = 1 ↔ QuotientGroup.mk' kerW m ∈ Ky
    rw [mk'_eq_one_iff K]
    constructor
    · intro hmK; exact ⟨m, hmK, rfl⟩
    · rintro ⟨m0, hm0K, heq⟩
      have hdiff : m0⁻¹ * m ∈ kerW := (QuotientGroup.eq (s := kerW)).mp heq
      have h1 := K.mul_mem hm0K (hkerW_le_K hdiff); simpa using h1
  let S4 : Finset Mbar := Finset.univ.filter (fun q : Mbar => orderOf q = 4)
  have hS4_fiber_bd : ∀ x : H ⧸ K, (S4.filter (fun q => ψ q = x)).card ≤ 3 ^ (2 * r - 1) := by
    intro x
    by_cases hne : (S4.filter (fun q => ψ q = x)).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      have hq0_S4 : q0 ∈ S4 := (Finset.mem_filter.mp hq0).1
      have hq0_4 : orderOf q0 = 4 := (Finset.mem_filter.mp hq0_S4).2
      have hq0_x : ψ q0 = x := (Finset.mem_filter.mp hq0).2
      obtain ⟨m0, hm0_map, hm0_ord⟩ := lift_two_element_exact kerW hkerW_pg (e := 2) hq0_4
      have hm0_sq : m0.1 ^ 2 = z := by
        have h4 : m0.1 ^ 4 = 1 := by
          have := pow_orderOf_eq_one m0; rw [hm0_ord] at this; exact congrArg Subtype.val this
        have hne1 : m0.1 ^ 2 ≠ 1 := fun h1 => by
          have hd := orderOf_dvd_of_pow_eq_one (show m0 ^ 2 = 1 from Subtype.ext h1)
          rw [hm0_ord] at hd; exact absurd hd (by decide)
        exact (huniq (m0.1 ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
      have hq0_sq_neg : ∀ u : Wy, ρbar q0 (ρbar q0 u) = -u := fun u => Subtype.ext (by
        rw [← hm0_map]; change ρ m0.1 (ρ m0.1 u.1) = -u.1
        rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hm0_sq, hρz])
      let σ : MulAut Ky :=
        { toFun := fun k => ⟨q0 * k.1 * q0⁻¹, hKy_norm.conj_mem k.1 k.2 q0⟩
          invFun := fun k => ⟨q0⁻¹ * k.1 * q0, by have h := hKy_norm.conj_mem k.1 k.2 q0⁻¹; rwa [inv_inv] at h⟩
          left_inv := fun k => Subtype.ext (by group)
          right_inv := fun k => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change q0 * (a.1 * b.1) * q0⁻¹ = (q0 * a.1 * q0⁻¹) * (q0 * b.1 * q0⁻¹); group) }
      have hσ2 : ∀ k : Ky, σ (σ k) = k := fun k => Subtype.ext (by
        change q0 * (q0 * k.1 * q0⁻¹) * q0⁻¹ = k.1
        have hq02_cent : q0 ^ 2 * k.1 = k.1 * q0 ^ 2 := by
          apply hρbar_inj; apply LinearEquiv.ext; intro u
          have hneg : ∀ w : Wy, ρbar (q0 ^ 2) w = -w := fun w => by
            rw [sq, map_mul, LinearEquiv.mul_apply, hq0_sq_neg]
          rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hneg, hneg, map_neg]
        calc q0 * (q0 * k.1 * q0⁻¹) * q0⁻¹ = (q0 ^ 2 * k.1) * (q0 ^ 2)⁻¹ := by rw [sq]; group
        _ = k.1 := by rw [hq02_cent]; group)
      have hmap_inv : ∀ (q : Mbar) (hq : q ∈ S4.filter (fun q => ψ q = x)) (hk_mem : q * q0⁻¹ ∈ Ky),
          (⟨q * q0⁻¹, hk_mem⟩ : Ky) ∈ invSet σ := by
        intro q hq hk_mem
        have hq4 : orderOf q = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        let k : Ky := ⟨q * q0⁻¹, hk_mem⟩
        change k ∈ invSet σ
        rw [mem_invSet_iff]
        have hq02_cent_all : ∀ g : Mbar, q0 ^ 2 * g = g * q0 ^ 2 := fun g => hρbar_inj (by
          apply LinearEquiv.ext; intro u
          have hneg : ∀ w : Wy, ρbar (q0 ^ 2) w = -w := fun w => by
            rw [sq, map_mul, LinearEquiv.mul_apply, hq0_sq_neg]
          rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hneg, hneg, map_neg])
        have hq04 : q0 ^ 4 = 1 := hq0_4 ▸ pow_orderOf_eq_one q0
        have hprod_sq : (k * σ k) ^ 2 = 1 := by
          apply Subtype.ext
          change (k.1 * (q0 * k.1 * q0⁻¹)) ^ 2 = 1
          have hq_eq : k.1 * q0 = q := by dsimp [k]; group
          have hq_sq : q ^ 2 = (k.1 * (q0 * k.1 * q0⁻¹)) * q0 ^ 2 := by
            rw [← hq_eq, sq, sq]; group
          have hq_4 : q ^ 4 = 1 := hq4 ▸ pow_orderOf_eq_one q
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hq_sq] at hq_4
          have hc : Commute (k.1 * (q0 * k.1 * q0⁻¹)) (q0 ^ 2) := (hq02_cent_all _).symm
          rw [hc.mul_pow, ← pow_mul, hq04, mul_one] at hq_4
          exact hq_4
        have hprod1 : k * σ k = 1 := by
          obtain ⟨s, hs⟩ := hKy_pg (k * σ k)
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
            ((by decide : Nat.Coprime 2 3).pow_right s)
            (orderOf_dvd_of_pow_eq_one hprod_sq) (orderOf_dvd_of_pow_eq_one hs))
        exact eq_inv_of_mul_eq_one_right hprod1
      let f : {q : Mbar // q ∈ S4.filter (fun q => ψ q = x)} → {k : Ky // k ∈ invSet σ} := fun q =>
        ⟨⟨q.1 * q0⁻¹, by rw [← hψ_ker]; change ψ (q.1 * q0⁻¹) = 1
                         rw [map_mul, map_inv, (Finset.mem_filter.mp q.2).2, hq0_x, mul_inv_cancel]⟩,
         hmap_inv q.1 q.2 _⟩
      have hf_inj : Function.Injective f := fun a b hab =>
        Subtype.ext (mul_right_cancel (congrArg (fun t => t.1.1) hab))
      have hle_inv : (S4.filter (fun q => ψ q = x)).card ≤ (invSet σ).card := by
        calc (S4.filter (fun q => ψ q = x)).card
            = Fintype.card {q : Mbar // q ∈ S4.filter (fun q => ψ q = x)} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card {k : Ky // k ∈ invSet σ} := Fintype.card_le_of_injective f hf_inj
        _ = (invSet σ).card := Fintype.card_coe _
      have hml2 := universal_involution_index_le_3pow_sub1 (2 * r) Ky Wy hdim_Wy (by omega) hKy_pg
        (ρbar.comp Ky.subtype) (fun a b h => Subtype.ext (hρbar_inj h))
        (ρbar q0) σ hq0_sq_neg hσ2 (fun k u => by
          change ρbar q0 (ρbar k.1 u) = ρbar (q0 * k.1 * q0⁻¹) (ρbar q0 u)
          simp [mul_assoc])
      exact hle_inv.trans hml2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hS4_card_le : S4.card ≤ 2 * 9 ^ r := by
    let T : Finset (H ⧸ K) := Finset.univ.filter (fun x : H ⧸ K =>
      x ∈ π '' (My : Set H) ∧ orderOf x = 4)
    have hmaps : ∀ q ∈ S4, ψ q ∈ T := by
      intro q hq
      have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hq).2
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m.1, m.2, rfl⟩, ?_⟩
      change orderOf (π m.1) = 4
      have hd : orderOf (π m.1) ∣ 4 := by
        rw [← hq4]; exact orderOf_map_dvd ψ (QuotientGroup.mk' kerW m)
      have hsq_ne1 : (π m.1) ^ 2 ≠ 1 := by
        intro hsq
        have hmem : (QuotientGroup.mk' kerW m) ^ 2 ∈ Ky := by
          rw [← hψ_ker]; change ψ ((QuotientGroup.mk' kerW m) ^ 2) = 1; rw [map_pow]; exact hsq
        obtain ⟨s, hs⟩ := hKy_pg ⟨_, hmem⟩
        have hq2_ord : orderOf ((QuotientGroup.mk' kerW m) ^ 2) = 2 := by
          rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
        have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
          (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
        rw [hq2_ord] at h1; omega
      have hle4 := Nat.le_of_dvd (by omega) hd
      have hpos := orderOf_pos (π m.1)
      by_contra hne4
      have hd2 : orderOf (π m.1) ∣ 2 := by
        rcases (show orderOf (π m.1) = 1 ∨ orderOf (π m.1) = 2 ∨ orderOf (π m.1) = 3 by omega) with
          h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd; exact absurd hd (by decide)
      exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    calc S4.card = ∑ x ∈ T, (S4.filter (fun q => ψ q = x)).card := hsum
    _ ≤ ∑ _x ∈ T, 3 ^ (2 * r - 1) := Finset.sum_le_sum (fun x _ => hS4_fiber_bd x)
    _ = T.card * 3 ^ (2 * r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 6 * 3 ^ (2 * r - 1) := Nat.mul_le_mul_right _ hM_ord4_le6
    _ = 2 * 9 ^ r := by
          rw [show 6 = 2 * 3 by rfl, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega),
            pow_mul]; norm_num
  have hdim_S4 : ∀ q ∈ S4, Module.finrank (ZMod 13)
      (LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1)) ≤ r := by
    intro q hq
    have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hq).2
    obtain ⟨m0, hm0_map, hm0_ord⟩ := lift_two_element_exact kerW hkerW_pg (e := 2) hq4
    have hρbar_eq : ρbar q = ρW m0 := by rw [← hm0_map]; rfl
    rw [hρbar_eq]
    have h2 := hhalf_ord4 m0.1 m0.2 (by rwa [Subgroup.orderOf_mk] at hm0_ord)
    rw [hdim_Wy] at h2
    change 2 * Module.finrank (ZMod 13) (LinearMap.ker ((ρW m0).toLinearMap - (5 : ZMod 13) • 1)) = 2 * r at h2
    omega
  have hS4_covers : ∀ u : Wy, u ≠ 0 → ∃ q ∈ S4,
      u ∈ LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1) := by
    intro u hu0
    obtain ⟨⟨t, ht4, htMy, htv⟩, _, _⟩ := hR39 y u.1 hy3 (fun h => hu0 (Subtype.ext h)) u.2
    let qt : Mbar := QuotientGroup.mk' kerW ⟨t, htMy⟩
    have hqt4 : orderOf qt = 4 := by
      have hd : orderOf qt ∣ 4 := by
        have h4 : (⟨t, htMy⟩ : My) ^ 4 = 1 := Subtype.ext (by change t ^ 4 = 1; rw [← ht4, pow_orderOf_eq_one])
        exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, h4, map_one])
      have hsq_ne1 : qt ^ 2 ≠ 1 := by
        intro hsq
        have hmem : (⟨t, htMy⟩ : My) ^ 2 ∈ kerW := (mk'_eq_one_iff kerW _).mp (by rwa [map_pow])
        have ht2_z : t ^ 2 = z := by
          have h4 : t ^ 4 = 1 := ht4 ▸ pow_orderOf_eq_one t
          have hne1 : t ^ 2 ≠ 1 := fun h1 => by
            have hd := orderOf_dvd_of_pow_eq_one h1; rw [ht4] at hd; exact absurd hd (by decide)
          exact (huniq (t ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
        have hz_eq : ρ z u.1 = u.1 := by
          have := congrArg Subtype.val (LinearEquiv.congr_fun hmem u)
          change ρ (t ^ 2) u.1 = u.1 at this; rwa [ht2_z] at this
        rw [hρz] at hz_eq
        have h2u : (2 : ZMod 13) • u.1 = 0 := by
          have : u.1 + u.1 = 0 := by calc u.1 + u.1 = (-u.1) + u.1 := by rw [hz_eq]
            _ = 0 := neg_add_cancel _
          simpa [two_smul] using this
        have hu1 : u.1 = 0 := by
          calc u.1 = ((7 : ZMod 13) * 2) • u.1 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
          _ = (7 : ZMod 13) • ((2 : ZMod 13) • u.1) := mul_smul 7 2 _
          _ = 0 := by rw [h2u, smul_zero]
        exact hu0 (Subtype.ext hu1)
      have hle4 := Nat.le_of_dvd (by omega) hd
      have hpos := orderOf_pos qt
      by_contra hne4
      have hd2 : orderOf qt ∣ 2 := by
        rcases (show orderOf qt = 1 ∨ orderOf qt = 2 ∨ orderOf qt = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd; exact absurd hd (by decide)
      exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
    refine ⟨qt, Finset.mem_filter.mpr ⟨Finset.mem_univ qt, hqt4⟩, ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    exact Subtype.ext htv
  have hr1 : r = 1 := by
    by_contra hne1
    have hr2 : 2 ≤ r := by omega
    obtain ⟨u, hu0, hu_not⟩ := eigensubgroup_union_contradiction_even hr2 hdim_Wy S4
      (fun q => LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1)) hS4_card_le hdim_S4
    obtain ⟨q, hqS4, hqu⟩ := hS4_covers u hu0
    exact hu_not q hqS4 hqu
  have hdim_Wy_2 : Module.finrank (ZMod 13) Wy = 2 := by rw [hdim_Wy, hr1]
  have hS4_ge14 : 14 ≤ S4.card := by
    by_contra hlt14
    obtain ⟨u, hu0, hu_not⟩ := subspace_union_contradiction_of_lt (r := 1) (by omega)
      hdim_Wy_2 S4 (fun q => LinearMap.ker ((ρbar q).toLinearMap - (5 : ZMod 13) • 1))
      (by omega) (fun q hq => by rw [← hr1]; exact hdim_S4 q hq)
    obtain ⟨q, hqS4, hqu⟩ := hS4_covers u hu0
    exact hu_not q hqS4 hqu
  have hKy_le9 : Fintype.card Ky ≤ 9 := by
    have h1 := card_p3_le_gl_F13 hKy_pg (ρbar.comp Ky.subtype) (fun a b h => Subtype.ext (hρbar_inj h))
    rw [hdim_Wy_2] at h1
    have hv : (Nat.factorial 2).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv, add_zero] at h1; exact h1
  have hψ_2group : ∀ q : Mbar, ∃ e : ℕ, (ψ q) ^ (2 ^ e) = 1 := by
    intro q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
    rcases hM_Q8_or_SL23 m.1 m.2 with h2 | ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card,
        hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
    · exact h2
    · by_contra hnot2
      have hm_notQ : π m.1 ∉ Q := fun hmQ => hnot2 (by
        have hd8 := orderOf_dvd_card (x := (⟨π m.1, hmQ⟩ : Q))
        rw [Subgroup.orderOf_mk, hQ_card] at hd8
        exact ⟨3, orderOf_dvd_iff_pow_eq_one.mp hd8⟩)
      have h3_dvd_M : 3 ∣ Fintype.card (Mbar ⧸ Ky) := by
        have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
          have h := Subgroup.card_mul_index Q
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
          rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
        let φQ : Mbar ⧸ Ky →* (H ⧸ K) ⧸ Q :=
          QuotientGroup.lift Ky ((QuotientGroup.mk' Q).comp ψ) (fun k hk => by
            change QuotientGroup.mk' Q (ψ k) = 1; have hk1 : ψ k = 1 := MonoidHom.mem_ker.mp (hψ_ker.symm ▸ hk); rw [hk1, map_one])
        let qm := QuotientGroup.mk' Ky (QuotientGroup.mk' kerW m)
        have hne1 : φQ qm ≠ 1 := fun h => hm_notQ ((mk'_eq_one_iff Q (π m.1)).mp h)
        have hd3 : orderOf (φQ qm) ∣ 3 := by have hd := orderOf_dvd_card (x := φQ qm); rwa [hidx] at hd
        have ho3 : orderOf (φQ qm) = 3 := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with h1 | h3
          · exact absurd (orderOf_eq_one_iff.mp h1) hne1
          · exact h3
        exact dvd_trans (ho3 ▸ orderOf_map_dvd φQ qm) orderOf_dvd_card
      obtain ⟨q3, hq3_ord⟩ := exists_prime_orderOf_dvd_card (G := Mbar ⧸ Ky) 3 h3_dvd_M
      let P3 : Subgroup Mbar := (Subgroup.zpowers q3).comap (QuotientGroup.mk' Ky)
      have hP3_pg : IsPGroup 3 P3 := by
        intro ⟨x, hx⟩
        have hx3 : x ^ 3 ∈ Ky := by
          rw [← mk'_eq_one_iff Ky, map_pow]
          rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
          rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hq3_ord,
            pow_orderOf_eq_one, one_zpow]
        obtain ⟨s, hs⟩ := hKy_pg ⟨x ^ 3, hx3⟩
        exact ⟨s + 1, Subtype.ext (by change x ^ (3 ^ (s + 1)) = 1; rw [pow_succ', pow_mul]; exact congrArg Subtype.val hs)⟩
      have hP3_le9 : Fintype.card P3 ≤ 9 := by
        have h1 := card_p3_le_gl_F13 hP3_pg (ρbar.comp P3.subtype) (fun a b h => Subtype.ext (hρbar_inj h))
        rw [hdim_Wy_2] at h1; have hv : (Nat.factorial 2).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
        rw [hv, add_zero] at h1; exact h1
      have hP3_card : Fintype.card P3 = 3 * Fintype.card Ky := by
        have hmul := Subgroup.card_mul_index (Ky.subgroupOf P3)
        have hKy_eq : Nat.card (Ky.subgroupOf P3) = Fintype.card Ky := by
          rw [Nat.card_eq_fintype_card]
          exact Fintype.card_congr
            { toFun := fun u => ⟨u.1.1, u.2⟩
              invFun := fun u => ⟨⟨u.1, (by change QuotientGroup.mk' Ky u.1 ∈ Subgroup.zpowers q3; rw [(mk'_eq_one_iff Ky u.1).mpr u.2]; exact one_mem _)⟩, u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hidx3 : (Ky.subgroupOf P3).index = 3 := by
          let f : P3 →* Subgroup.zpowers q3 :=
            { toFun := fun x => ⟨QuotientGroup.mk' Ky x.1, x.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
          have hf_surj : Function.Surjective f := fun ⟨u, hu⟩ => by
            obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Ky u
            exact ⟨⟨x, show QuotientGroup.mk' Ky x ∈ Subgroup.zpowers q3 from hx.symm ▸ hu⟩, Subtype.ext hx⟩
          have hf_ker : f.ker = Ky.subgroupOf P3 := by
            ext x; exact Subtype.ext_iff.trans (mk'_eq_one_iff Ky x.1)
          have hq := (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
          rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_zpowers, hq3_ord]
        rw [hKy_eq, hidx3, Nat.card_eq_fintype_card] at hmul; omega
      have hKy_le3 : Fintype.card Ky ≤ 3 := by omega
      have hS4_le6 : S4.card ≤ 6 := by
        have hq_cent_Ky : ∀ q ∈ S4, ∀ k ∈ Ky, q * k * q⁻¹ = k := by
          have hcomm_cent_Ky : ∀ a b : Mbar, ∀ k ∈ Ky,
              (a * b * a⁻¹ * b⁻¹) * k * (a * b * a⁻¹ * b⁻¹)⁻¹ = k := by
            intro a b k hk
            have hact_pm : ∀ g : Mbar, (∀ x ∈ Ky, g * x * g⁻¹ = x) ∨ (∀ x ∈ Ky, g * x * g⁻¹ = x⁻¹) := by
              intro g
              by_cases h1 : Fintype.card Ky = 1
              · left; intro x hx
                have hsub : Subsingleton Ky := Fintype.card_le_one_iff_subsingleton.mp (by omega)
                have hx1 : x = 1 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Ky) 1)
                rw [hx1]; group
              · obtain ⟨e, he⟩ := hKy_pg.exists_card_eq
                rw [Nat.card_eq_fintype_card] at he
                have hcard3 : Fintype.card Ky = 3 := by
                  have : e = 1 := by
                    by_contra hne; have : e = 0 ∨ 2 ≤ e := by omega
                    rcases this with rfl | h2
                    · rw [pow_zero] at he; omega
                    · have : 9 ≤ 3 ^ e := calc 9 = 3 ^ 2 := by norm_num
                        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) h2
                      omega
                  rw [he, this, pow_one]
                obtain ⟨k0, hk0_ord⟩ := exists_prime_orderOf_dvd_card (G := Ky) 3 (by rw [hcard3])
                have hgen : Subgroup.zpowers k0 = ⊤ := by
                  apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hk0_ord, Nat.card_eq_fintype_card, hcard3]
                have hconj_mem : (⟨g * k0.1 * g⁻¹, hKy_norm.conj_mem k0.1 k0.2 g⟩ : Ky) ∈ Subgroup.zpowers k0 :=
                  hgen ▸ Subgroup.mem_top _
                have hk0_ne1 : g * k0.1 * g⁻¹ ≠ 1 := fun h => by
                  have : k0 = 1 := Subtype.ext (by calc k0.1 = g⁻¹ * (g * k0.1 * g⁻¹) * g := by group
                    _ = 1 := by rw [h]; group)
                  rw [this, orderOf_one] at hk0_ord; omega
                rcases mem_zpowers_of_orderOf_three hk0_ord hconj_mem with hbot | hfix | hinv
                · exact absurd (congrArg Subtype.val hbot) hk0_ne1
                · left; intro x hx
                  rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (⟨x, hx⟩ : Ky)) with ⟨n, hn⟩
                  have hx_eq : x = k0.1 ^ n := by have := congrArg Subtype.val hn; simpa using this.symm
                  have hfix' : g * k0.1 * g⁻¹ = k0.1 := congrArg Subtype.val hfix; rw [hx_eq, conj_zpow g, hfix']
                · right; intro x hx
                  rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (⟨x, hx⟩ : Ky)) with ⟨n, hn⟩
                  have hx_eq : x = k0.1 ^ n := by have := congrArg Subtype.val hn; simpa using this.symm
                  have hk0_inv : g * k0.1 * g⁻¹ = k0.1⁻¹ := by
                    have h1' : g * k0.1 * g⁻¹ = k0.1 ^ 2 := congrArg Subtype.val hinv
                    have h3' : k0.1 ^ 3 = 1 := by
                      have := pow_orderOf_eq_one k0; rw [hk0_ord] at this; exact congrArg Subtype.val this
                    rw [h1']; calc k0.1 ^ 2 = k0.1 ^ 3 * k0.1⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
                    _ = k0.1⁻¹ := by rw [h3', one_mul]
                  rw [hx_eq, conj_zpow g, hk0_inv, inv_zpow]
            have hconj_inv : ∀ g : Mbar, (∀ x ∈ Ky, g * x * g⁻¹ = x) → ∀ x ∈ Ky, g⁻¹ * x * g = x := fun g hg x hx => by
              calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [hg x hx]
              _ = x := by group
            have hconj_inv2 : ∀ g : Mbar, (∀ x ∈ Ky, g * x * g⁻¹ = x⁻¹) → ∀ x ∈ Ky, g⁻¹ * x * g = x⁻¹ := fun g hg x hx => by
              calc g⁻¹ * x * g = g⁻¹ * (g * x⁻¹ * g⁻¹) * g := by rw [hg x⁻¹ (Ky.inv_mem hx), inv_inv]
              _ = x⁻¹ := by group
            have hstep : (a * b * a⁻¹ * b⁻¹) * k * (a * b * a⁻¹ * b⁻¹)⁻¹ =
                a * (b * (a⁻¹ * (b⁻¹ * k * b) * a) * b⁻¹) * a⁻¹ := by group
            rw [hstep]
            rcases hact_pm a with ha | ha <;> rcases hact_pm b with hb | hb
            · rw [hconj_inv b hb k hk, hconj_inv a ha k hk, hb k hk, ha k hk]
            · rw [hconj_inv2 b hb k hk, hconj_inv a ha k⁻¹ (Ky.inv_mem hk), hb k⁻¹ (Ky.inv_mem hk), inv_inv, ha k hk]
            · rw [hconj_inv b hb k hk, hconj_inv2 a ha k hk, hb k⁻¹ (Ky.inv_mem hk), ha k⁻¹ (Ky.inv_mem hk), inv_inv]
            · rw [hconj_inv2 b hb k hk, hconj_inv2 a ha k⁻¹ (Ky.inv_mem hk), inv_inv, hb k hk, ha k⁻¹ (Ky.inv_mem hk), inv_inv]
          have hKy_cent_Ky : ∀ k1 ∈ Ky, ∀ k2 ∈ Ky, k1 * k2 * k1⁻¹ = k2 := by
            intro k1 hk1 k2 hk2
            by_cases h1 : Fintype.card Ky = 1
            · have hsub : Subsingleton Ky := Fintype.card_le_one_iff_subsingleton.mp (by omega)
              have : k1 = 1 := congrArg Subtype.val (Subsingleton.elim (⟨k1, hk1⟩ : Ky) 1); rw [this]; group
            · obtain ⟨e, he⟩ := hKy_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at he
              have hcard3 : Fintype.card Ky = 3 := by
                have : e = 1 := by
                  by_contra hne; have : e = 0 ∨ 2 ≤ e := by omega
                  rcases this with rfl | h2
                  · rw [pow_zero] at he; omega
                  · have : 9 ≤ 3 ^ e := calc 9 = 3 ^ 2 := by norm_num
                      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) h2
                    omega
                rw [he, this, pow_one]
              have := isCyclic_of_prime_card (α := Ky) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hcard3)
              have hc := (IsCyclic.commGroup (α := Ky)).mul_comm ⟨k1, hk1⟩ ⟨k2, hk2⟩
              have hc' : k1 * k2 = k2 * k1 := congrArg Subtype.val hc
              rw [hc']; group
          obtain ⟨g3, hg3⟩ := QuotientGroup.mk'_surjective Ky q3
          have hg3_notQ : ψ g3 ∉ Q := by
            intro hQ
            have hd8 := orderOf_dvd_card (x := (⟨ψ g3, hQ⟩ : Q))
            rw [Subgroup.orderOf_mk, hQ_card] at hd8
            have h8 : (ψ g3) ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd8
            have hg3_8 : g3 ^ 8 ∈ Ky := by rw [← hψ_ker]; change ψ (g3 ^ 8) = 1; rwa [map_pow]
            have hq3_8 : q3 ^ 8 = 1 := by rw [← hg3, ← map_pow]; exact (mk'_eq_one_iff Ky _).mpr hg3_8
            have hd := orderOf_dvd_of_pow_eq_one hq3_8; rw [hq3_ord] at hd; exact absurd hd (by decide)
          intro q hqS4 k hkKy
          let x1 : Mbar := g3 * q * g3⁻¹ * q⁻¹
          let x2 : Mbar := g3 * x1 * g3⁻¹ * x1⁻¹
          let x3 : Mbar := g3 * x2 * g3⁻¹ * x2⁻¹
          have hx3_cent : ∀ w ∈ Ky, x3 * w * x3⁻¹ = w := hcomm_cent_Ky g3 x2
          have hψq_ord4 : orderOf (ψ q) = 4 := by
            have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hqS4).2
            have hd : orderOf (ψ q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd ψ q
            have hsq_ne1 : (ψ q) ^ 2 ≠ 1 := by
              intro hsq
              have hmem : q ^ 2 ∈ Ky := by rw [← hψ_ker]; change ψ (q ^ 2) = 1; rwa [map_pow]
              obtain ⟨s, hs⟩ := hKy_pg ⟨q ^ 2, hmem⟩
              have hq2_ord : orderOf (q ^ 2) = 2 := by
                rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
              have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
                (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
              rw [hq2_ord] at h1; omega
            have hle4 := Nat.le_of_dvd (by omega) hd
            have hpos := orderOf_pos (ψ q)
            by_contra hne4
            have hd2 : orderOf (ψ q) ∣ 2 := by
              rcases (show orderOf (ψ q) = 1 ∨ orderOf (ψ q) = 2 ∨ orderOf (ψ q) = 3 by omega) with h1 | h2 | h3
              · rw [h1]; exact one_dvd 2
              · rw [h2]
              · rw [h3] at hd; exact absurd hd (by decide)
            exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
          have hψq_Q : ψ q ∈ Q := by
            have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
              have h := Subgroup.card_mul_index Q
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
              rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
            have h3 : (QuotientGroup.mk' Q (ψ q)) ^ 3 = 1 :=
              orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (ψ q)); rwa [hidx] at hd)
            have h4 : (QuotientGroup.mk' Q (ψ q)) ^ 4 = 1 := by
              rw [← map_pow, ← hψq_ord4, pow_orderOf_eq_one, map_one]
            exact (mk'_eq_one_iff Q _).mp (by
              calc QuotientGroup.mk' Q (ψ q) =
                  (QuotientGroup.mk' Q (ψ q)) ^ 4 * ((QuotientGroup.mk' Q (ψ q)) ^ 3)⁻¹ := by group
              _ = 1 := by rw [h4, h3]; group)
          have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
          have hψx3_eq : ψ x3 = ψ q ∨ ψ x3 = (ψ q)⁻¹ := by
            let Z : Subgroup (H ⧸ K) := Subgroup.zpowers zbar
            have hZ_norm : Z.Normal :=
              { conj_mem := fun w hw g => by
                  rcases Subgroup.mem_zpowers_iff.mp hw with ⟨n, rfl⟩
                  have hz_c : g * zbar = zbar * g := by
                    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective K g
                    change π h * π z = π z * π h; rw [← map_mul, ← map_mul, hz_cent h]
                  exact ⟨n, by
                    have hc : Commute g (zbar ^ n) := (show Commute g zbar from hz_c).zpow_right n
                    dsimp only; rw [hc.eq]; group⟩ }
            let mkZ := QuotientGroup.mk' Z
            have hQZ_sq1 : ∀ w ∈ Q, (mkZ w) ^ 2 = 1 := fun w hwQ => by
              rw [← map_pow]
              rcases hq8.1 w hwQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · rw [hi02]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar)
              · rw [hzbar2]; simp
              · rw [inv_pow, hi02, map_inv, (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar), inv_one]
              · rw [hj02]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar)
              · have hsq : (j0 * i0) ^ 2 = zbar := hq8.2.2.2.2 (j0 * i0) (Q.mul_mem hj0Q hi0Q) (by
                  -- direct from `q8_basic_props`: `j0 * i0` has order `4`
                  have hji_sq : (j0 * i0) ^ 2 = zbar := by
                    have hi0_inv : i0⁻¹ = i0 * zbar := by
                      calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                      _ = i0 * zbar := by rw [sq]; group
                    have hj0_inv : j0⁻¹ = j0 * zbar := by
                      calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
                      _ = j0 * zbar := by rw [sq]; group
                    have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                      calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                      _ = i0⁻¹ * j0 := by rw [hj0i0]
                      _ = i0 * zbar * j0 := by rw [hi0_inv]
                      _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                    have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
                      calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
                      _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
                      _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
                      _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
                      _ = j0 * zbar := (hq8.2.2.2.1 j0 hj0Q).symm
                      _ = j0⁻¹ := hj0_inv.symm
                    rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
                    _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
                    _ = zbar := by group
                  have hd4 := orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
                    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hji_sq, hzbar2])
                  have hle4 := Nat.le_of_dvd (by omega) hd4
                  have hpos := orderOf_pos (j0 * i0)
                  by_contra hne4
                  have hd2 : orderOf (j0 * i0) ∣ 2 := by
                    rcases (show orderOf (j0 * i0) = 1 ∨ orderOf (j0 * i0) = 2 ∨ orderOf (j0 * i0) = 3 by omega) with
                      h1 | h2 | h3
                    · rw [h1]; exact one_dvd 2
                    · rw [h2]
                    · rw [h3] at hd4; exact absurd hd4 (by decide)
                  exact hzbar_ne1 (hji_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2))
                rw [hsq]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar)
              · rw [show j0 * zbar = j0⁻¹ by
                  calc j0 * zbar = j0⁻¹ * j0 ^ 2 * zbar := by rw [sq]; group
                  _ = j0⁻¹ := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one], inv_pow, hj02, map_inv,
                  (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar), inv_one]
              · have hsq : (j0 * i0⁻¹) ^ 2 = zbar := by
                  rw [sq]; calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
                  _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
                  _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
                  _ = zbar := by rw [hq8.2.2.2.1 i0 hi0Q]; group
                rw [hsq]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar)
            have hQZ_comm : ∀ a ∈ Q, ∀ b ∈ Q, mkZ a * mkZ b = mkZ b * mkZ a := fun a ha b hb => by
              have hinv : ∀ x ∈ Q, (mkZ x)⁻¹ = mkZ x := fun x hx => by
                calc (mkZ x)⁻¹ = (mkZ x)⁻¹ * (mkZ x) ^ 2 := by rw [hQZ_sq1 x hx, mul_one]
                _ = mkZ x := by rw [sq]; group
              calc mkZ a * mkZ b = (mkZ (a * b))⁻¹ := by rw [hinv (a * b) (Q.mul_mem ha hb), map_mul]
              _ = (mkZ b)⁻¹ * (mkZ a)⁻¹ := by rw [map_mul, mul_inv_rev]
              _ = mkZ b * mkZ a := by rw [hinv a ha, hinv b hb]
            let g := ψ g3
            have hg3_Q : g ^ 3 ∈ Q := by
              have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
                have h := Subgroup.card_mul_index Q
                rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
                rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
              have h3 : (QuotientGroup.mk' Q g) ^ 3 = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q g); rwa [hidx] at hd)
              rw [← map_pow] at h3; exact (mk'_eq_one_iff Q _).mp h3
            have hT3 : ∀ w ∈ Q, mkZ (g ^ 3 * w * (g ^ 3)⁻¹) = mkZ w := fun w hwQ => by
              rw [map_mul, map_mul, map_inv, hQZ_comm (g ^ 3) hg3_Q w hwQ]; group
            have hT_sum : ∀ w ∈ Q, mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * mkZ (g * w * g⁻¹) * mkZ w = 1 := by
              intro w hwQ
              let p : H ⧸ K := (g ^ 2 * w * (g ^ 2)⁻¹) * (g * w * g⁻¹) * w
              have hpQ : p ∈ Q :=
                Q.mul_mem (Q.mul_mem (hQ_norm.conj_mem w hwQ (g ^ 2)) (hQ_norm.conj_mem w hwQ g)) hwQ
              have hTp : mkZ (g * p * g⁻¹) = mkZ p := by
                have heq : g * p * g⁻¹ = (g ^ 3 * w * (g ^ 3)⁻¹) * (g ^ 2 * w * (g ^ 2)⁻¹) * (g * w * g⁻¹) := by
                  dsimp [p]; rw [show g ^ 3 = g * g ^ 2 by rw [pow_succ'], sq]; group
                rw [heq, map_mul, map_mul, hT3 w hwQ]
                dsimp [p]; rw [map_mul, map_mul]
                have h1 := hQ_norm.conj_mem w hwQ (g ^ 2)
                have h2 := hQ_norm.conj_mem w hwQ g
                calc mkZ w * mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * mkZ (g * w * g⁻¹)
                    = mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * mkZ w * mkZ (g * w * g⁻¹) := by rw [hQZ_comm w hwQ _ h1]
                _ = mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * (mkZ (g * w * g⁻¹) * mkZ w) := by rw [mul_assoc, hQZ_comm w hwQ _ h2]
                _ = mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * mkZ (g * w * g⁻¹) * mkZ w := by group
              by_contra hp_ne1
              have hp_mk : mkZ p = mkZ (g ^ 2 * w * (g ^ 2)⁻¹) * mkZ (g * w * g⁻¹) * mkZ w := by
                dsimp [p]; rw [map_mul, map_mul]
              have hp_ne_1 : p ≠ 1 := fun h => hp_ne1 (by rw [← hp_mk, h, map_one])
              have hp_ne_z : p ≠ zbar := fun h => hp_ne1 (by rw [← hp_mk, h]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar))
              have hp4 : orderOf p = 4 := by
                have hsq := hq8.2.2.2.2
                rcases hq8.1 p hpQ with h | h | h | h | h | h | h | h
                · exact absurd h hp_ne_1
                · rw [h]; exact hi0_ord
                · exact absurd h hp_ne_z
                · rw [h, orderOf_inv, hi0_ord]
                · rw [h]; exact hj0_ord
                · rw [h]; have hji_sq : (j0 * i0) ^ 2 = zbar := by
                    have hi0_inv : i0⁻¹ = i0 * zbar := by
                      calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                      _ = i0 * zbar := by rw [sq]; group
                    have hj0_inv : j0⁻¹ = j0 * zbar := by
                      calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
                      _ = j0 * zbar := by rw [sq]; group
                    have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                      calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                      _ = i0⁻¹ * j0 := by rw [hj0i0]
                      _ = i0 * zbar * j0 := by rw [hi0_inv]
                      _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                    have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
                      calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
                      _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
                      _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
                      _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
                      _ = j0 * zbar := (hq8.2.2.2.1 j0 hj0Q).symm
                      _ = j0⁻¹ := hj0_inv.symm
                    rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
                    _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
                    _ = zbar := by group
                  have hd4 := orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
                    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hji_sq, hzbar2])
                  have hle4 := Nat.le_of_dvd (by omega) hd4
                  have hpos := orderOf_pos (j0 * i0)
                  by_contra hne4
                  have hd2 : orderOf (j0 * i0) ∣ 2 := by
                    rcases (show orderOf (j0 * i0) = 1 ∨ orderOf (j0 * i0) = 2 ∨ orderOf (j0 * i0) = 3 by omega) with
                      h1 | h2 | h3
                    · rw [h1]; exact one_dvd 2
                    · rw [h2]
                    · rw [h3] at hd4; exact absurd hd4 (by decide)
                  exact hzbar_ne1 (hji_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
                · rw [h, show j0 * zbar = j0⁻¹ by
                    calc j0 * zbar = j0⁻¹ * j0 ^ 2 * zbar := by rw [sq]; group
                    _ = j0⁻¹ := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one], orderOf_inv, hj0_ord]
                · rw [h]; have hsq : (j0 * i0⁻¹) ^ 2 = zbar := by
                    rw [sq]; calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
                    _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
                    _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
                    _ = zbar := by rw [hq8.2.2.2.1 i0 hi0Q]; group
                  have hd4 := orderOf_dvd_of_pow_eq_one (show (j0 * i0⁻¹) ^ 4 = 1 by
                    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hzbar2])
                  have hle4 := Nat.le_of_dvd (by omega) hd4
                  have hpos := orderOf_pos (j0 * i0⁻¹)
                  by_contra hne4
                  have hd2 : orderOf (j0 * i0⁻¹) ∣ 2 := by
                    rcases (show orderOf (j0 * i0⁻¹) = 1 ∨ orderOf (j0 * i0⁻¹) = 2 ∨ orderOf (j0 * i0⁻¹) = 3 by omega) with
                      h1 | h2 | h3
                    · rw [h1]; exact one_dvd 2
                    · rw [h2]
                    · rw [h3] at hd4; exact absurd hd4 (by decide)
                  exact hzbar_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
              have hidx : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
                have h := Subgroup.card_mul_index Q
                rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
                rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
              have hc0_notQ : c0 ∉ Q := fun h => by
                have hd := orderOf_dvd_card (x := (⟨c0, h⟩ : Q)); rw [Subgroup.orderOf_mk, hc0_ord, hQ_card] at hd
                exact absurd hd (by decide)
              have hc0_bar3 : orderOf (QuotientGroup.mk' Q c0) = 3 := by
                have hd : orderOf (QuotientGroup.mk' Q c0) ∣ 3 := by
                  have h := orderOf_map_dvd (QuotientGroup.mk' Q) c0; rwa [hc0_ord] at h
                have hne1 : QuotientGroup.mk' Q c0 ≠ 1 := fun h => hc0_notQ ((mk'_eq_one_iff Q c0).mp h)
                rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
                · exact absurd (orderOf_eq_one_iff.mp h1) hne1
                · exact h3
              have hgen : Subgroup.zpowers (QuotientGroup.mk' Q c0) = ⊤ := by
                apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hc0_bar3, Nat.card_eq_fintype_card, hidx]
              rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Q g)) with ⟨n, hn⟩
              have hn3 : (QuotientGroup.mk' Q c0) ^ n = (QuotientGroup.mk' Q c0) ^ (n % 3).toNat := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
                have hdiv := Int.mul_ediv_add_emod n 3
                conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (QuotientGroup.mk' Q c0) ^ (3 : ℤ) = 1 by
                  rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; have h := pow_orderOf_eq_one (QuotientGroup.mk' Q c0); rwa [hc0_bar3] at h,
                  one_zpow, one_mul]
              rw [hn3] at hn
              have hlt : (n % 3).toNat < 3 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 3); omega
              have hQ_triv_Z : ∀ u ∈ Q, ∀ x ∈ Q, mkZ (u * x * u⁻¹) = mkZ x := fun u huQ x hxQ => by
                rw [map_mul, map_mul, map_inv, hQZ_comm u huQ x hxQ]; group
              have hc0_moves_Z : ∀ x ∈ Q, mkZ x ≠ 1 → mkZ (c0 * x * c0⁻¹) ≠ mkZ x := by
                intro x hxQ hx1 heq
                have hdiff : c0 * x * c0⁻¹ * x⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by
                  rw [map_mul, map_inv, heq, mul_inv_cancel])
                have hx_eq : c0 * x * c0⁻¹ = x ∨ c0 * x * c0⁻¹ = x * zbar := by
                  rcases Subgroup.mem_zpowers_iff.mp hdiff with ⟨m, hm⟩
                  have hm2 : zbar ^ m = 1 ∨ zbar ^ m = zbar := by
                    have hdiv := Int.mul_ediv_add_emod m 2
                    have hpow : zbar ^ m = zbar ^ (m % 2).toNat := by
                      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
                      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show zbar ^ (2 : ℤ) = 1 by
                        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, hzbar2], one_zpow, one_mul]
                    rw [hpow]; have hlt2 : (m % 2).toNat < 2 := by
                      have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 2); omega
                    interval_cases (m % 2).toNat; left; simp; right; simp
                  rcases hm2 with h1 | hz'
                  · left; rw [h1] at hm; exact eq_of_mul_inv_eq_one hm.symm
                  · right; rw [hz'] at hm
                    calc c0 * x * c0⁻¹ = (c0 * x * c0⁻¹ * x⁻¹) * x := by group
                    _ = zbar * x := by rw [← hm]
                    _ = x * zbar := (hq8.2.2.2.1 x hxQ).symm
                have hne_1 : x ≠ 1 := fun h => hx1 (by rw [h, map_one])
                have hne_z : x ≠ zbar := fun h => hx1 (by rw [h]; exact (mk'_eq_one_iff Z zbar).mpr (Subgroup.mem_zpowers zbar))
                have hc0_ij_eq : c0 * (i0 * j0) * c0⁻¹ = i0 := by
                  have hi0_inv : i0⁻¹ = i0 * zbar := by
                    calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                    _ = i0 * zbar := by rw [sq]; group
                  have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                    calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                    _ = i0⁻¹ * j0 := by rw [hj0i0]
                    _ = i0 * zbar * j0 := by rw [hi0_inv]
                    _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                  calc c0 * (i0 * j0) * c0⁻¹ = (c0 * i0 * c0⁻¹) * (c0 * j0 * c0⁻¹) := by group
                  _ = j0 * (i0 * j0) := by rw [hc0i0, hc0j0]
                  _ = (i0 * j0 * zbar) * j0 := by rw [← mul_assoc, hij_ji]
                  _ = i0 * j0 * (j0 * zbar) := by rw [mul_assoc (i0 * j0) zbar j0, ← hq8.2.2.2.1 j0 hj0Q]
                  _ = i0 * j0 ^ 2 * zbar := by rw [sq]; group
                  _ = i0 * zbar ^ 2 := by rw [hj02]; change i0 * zbar * zbar = i0 * zbar ^ 2; rw [mul_assoc, ← sq]
                  _ = i0 := by rw [hzbar2, mul_one]
                have hij_not_i : i0 * j0 ∉ Subgroup.zpowers i0 := fun h =>
                  hj0_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i0)) h; simpa using this)
                have hij_not_j : i0 * j0 ∉ Subgroup.zpowers j0 := fun h => by
                  have hi_in_j : i0 ∈ Subgroup.zpowers j0 := by
                    have h1 := mul_mem h (inv_mem (Subgroup.mem_zpowers j0)); simpa using h1
                  rcases Subgroup.mem_zpowers_iff.mp hi_in_j with ⟨m, hm⟩
                  have hc : j0 * i0 * j0⁻¹ = i0 := by rw [← hm]; group
                  have hsq : i0 ^ 2 = 1 := by
                    have : i0 = i0⁻¹ := hc.symm.trans hj0i0
                    rw [sq]; calc i0 * i0 = i0 * i0⁻¹ := by rw [← this]
                    _ = 1 := mul_inv_cancel i0
                  exact hzbar_ne1 (hi02.symm.trans hsq)
                have hi0_inv : i0⁻¹ = i0 * zbar := by
                  calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = i0 * zbar := by rw [sq]; group
                have hj0_inv : j0⁻¹ = j0 * zbar := by
                  calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = j0 * zbar := by rw [sq]; group
                rcases hq8.1 x hxQ with hx | hx | hx | hx | hx | hx | hx | hx
                · exact hne_1 hx
                · rw [hx, hc0i0] at hx_eq
                  rcases hx_eq with h | h
                  · exact hj0_not (h.symm ▸ Subgroup.mem_zpowers i0)
                  · exact hj0_not (by rw [h, ← hi0_inv]; exact inv_mem (Subgroup.mem_zpowers i0))
                · exact hne_z hx
                · rw [hx, conj_inv c0, hc0i0] at hx_eq
                  rcases hx_eq with h | h
                  · exact hj0_not (inv_inv j0 ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0)))
                  · exact hj0_not (inv_inv j0 ▸ inv_mem (by rw [h, hi0_inv, mul_assoc, ← sq, hzbar2, mul_one]; exact Subgroup.mem_zpowers i0))
                · rw [hx, hc0j0] at hx_eq
                  rcases hx_eq with h | h
                  · exact hij_not_j (h.symm ▸ Subgroup.mem_zpowers j0)
                  · exact hij_not_j (by rw [h, ← hj0_inv]; exact inv_mem (Subgroup.mem_zpowers j0))
                · rw [hx] at hx_eq
                  have hji_eq : j0 * i0 = i0 * j0 * zbar := by
                    calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                    _ = i0⁻¹ * j0 := by rw [hj0i0]
                    _ = i0 * zbar * j0 := by rw [hi0_inv]
                    _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                  have hc_ji : c0 * (j0 * i0) * c0⁻¹ = i0 * zbar := by
                    rw [hji_eq]
                    have hz_c : c0 * zbar * c0⁻¹ = zbar := by
                      obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective K c0
                      rw [← hh]; change π h * π z * (π h)⁻¹ = π z
                      rw [← map_inv, ← map_mul, ← map_mul, hz_cent h]; group
                    calc c0 * (i0 * j0 * zbar) * c0⁻¹ = (c0 * (i0 * j0) * c0⁻¹) * (c0 * zbar * c0⁻¹) := by group
                    _ = i0 * zbar := by rw [hc0_ij_eq, hz_c]
                  rw [hc_ji, hji_eq] at hx_eq
                  rcases hx_eq with h | h
                  · exact hij_not_i (by
                      have h1 : i0 * j0 = i0 := mul_right_cancel h.symm
                      rw [h1]; exact Subgroup.mem_zpowers i0)
                  · rw [mul_assoc (i0 * j0), ← sq, hzbar2, mul_one] at h
                    exact hij_not_i (by rw [← h, ← hi0_inv]; exact inv_mem (Subgroup.mem_zpowers i0))
                · rw [hx, ← hj0_inv, conj_inv c0, hc0j0] at hx_eq
                  rcases hx_eq with h | h
                  · exact hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers j0)))
                  · rw [hj0_inv, mul_assoc, ← sq, hzbar2, mul_one] at h
                    exact hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ Subgroup.mem_zpowers j0))
                · rw [hx] at hx_eq
                  have hjiinv_eq : j0 * i0⁻¹ = i0 * j0 := by
                    have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                      calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                      _ = i0⁻¹ * j0 := by rw [hj0i0]
                      _ = i0 * zbar * j0 := by rw [hi0_inv]
                      _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
                    calc j0 * i0⁻¹ = j0 * (i0 * zbar) := by rw [hi0_inv]
                    _ = (j0 * i0) * zbar := by group
                    _ = (i0 * j0 * zbar) * zbar := by rw [hij_ji]
                    _ = i0 * j0 := by rw [mul_assoc, ← sq, hzbar2, mul_one]
                  rw [hjiinv_eq, hc0_ij_eq] at hx_eq
                  rcases hx_eq with h | h
                  · exact hij_not_i (h ▸ Subgroup.mem_zpowers i0)
                  · exact hij_not_i (by
                      have h1 : i0 * j0 = i0 * zbar := by
                        calc i0 * j0 = (i0 * j0 * zbar) * zbar := by rw [mul_assoc, ← sq, hzbar2, mul_one]
                        _ = i0 * zbar := by rw [← h]
                      rw [h1, ← hi0_inv]; exact inv_mem (Subgroup.mem_zpowers i0))
              interval_cases h : (n % 3).toNat
              · rw [pow_zero] at hn; exact hg3_notQ ((mk'_eq_one_iff Q g).mp hn.symm)
              · rw [pow_one] at hn
                let u := c0⁻¹ * g
                have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, ← hn, inv_mul_cancel])
                have hg_eq : g = c0 * u := by dsimp [u]; group
                rw [hg_eq] at hTp
                have hTp' : mkZ (c0 * p * c0⁻¹) = mkZ p := by
                  have h1 : mkZ (c0 * (u * p * u⁻¹) * c0⁻¹) = mkZ p := by simpa [mul_assoc] using hTp
                  have h2 : mkZ (u * p * u⁻¹) = mkZ p := hQ_triv_Z u huQ p hpQ
                  have hdiff : u * p * u⁻¹ * p⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by rw [map_mul, map_inv, h2, mul_inv_cancel])
                  have hconj_Z : c0 * (u * p * u⁻¹ * p⁻¹) * c0⁻¹ ∈ Z := hZ_norm.conj_mem _ hdiff c0
                  have h3 : mkZ (c0 * (u * p * u⁻¹) * c0⁻¹) = mkZ (c0 * p * c0⁻¹) := by
                    have h0 : mkZ (c0 * (u * p * u⁻¹ * p⁻¹) * c0⁻¹) = 1 := (mk'_eq_one_iff Z _).mpr hconj_Z
                    have hsplit : c0 * (u * p * u⁻¹ * p⁻¹) * c0⁻¹ = (c0 * (u * p * u⁻¹) * c0⁻¹) * (c0 * p * c0⁻¹)⁻¹ := by group
                    rw [hsplit, map_mul, map_inv] at h0; exact eq_of_mul_inv_eq_one h0
                  exact h3.symm.trans h1
                exact hc0_moves_Z p hpQ hp_ne1 hTp'
              · let u := (c0 ^ 2)⁻¹ * g
                have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, map_pow, ← hn, inv_mul_cancel])
                have hg_eq : g = c0 ^ 2 * u := by dsimp [u]; group
                rw [hg_eq] at hTp
                have hTp' : mkZ (c0 ^ 2 * p * (c0 ^ 2)⁻¹) = mkZ p := by
                  have h1 : mkZ (c0 ^ 2 * (u * p * u⁻¹) * (c0 ^ 2)⁻¹) = mkZ p := by simpa [mul_assoc] using hTp
                  have h2 : mkZ (u * p * u⁻¹) = mkZ p := hQ_triv_Z u huQ p hpQ
                  have hdiff : u * p * u⁻¹ * p⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by rw [map_mul, map_inv, h2, mul_inv_cancel])
                  have hconj_Z : c0 ^ 2 * (u * p * u⁻¹ * p⁻¹) * (c0 ^ 2)⁻¹ ∈ Z := hZ_norm.conj_mem _ hdiff (c0 ^ 2)
                  have h3 : mkZ (c0 ^ 2 * (u * p * u⁻¹) * (c0 ^ 2)⁻¹) = mkZ (c0 ^ 2 * p * (c0 ^ 2)⁻¹) := by
                    have h0 : mkZ (c0 ^ 2 * (u * p * u⁻¹ * p⁻¹) * (c0 ^ 2)⁻¹) = 1 := (mk'_eq_one_iff Z _).mpr hconj_Z
                    have hsplit : c0 ^ 2 * (u * p * u⁻¹ * p⁻¹) * (c0 ^ 2)⁻¹ =
                        (c0 ^ 2 * (u * p * u⁻¹) * (c0 ^ 2)⁻¹) * (c0 ^ 2 * p * (c0 ^ 2)⁻¹)⁻¹ := by group
                    rw [hsplit, map_mul, map_inv] at h0; exact eq_of_mul_inv_eq_one h0
                  exact h3.symm.trans h1
                have hc0_p : mkZ (c0 * p * c0⁻¹) = mkZ p := by
                  have hdiff : c0 ^ 2 * p * (c0 ^ 2)⁻¹ * p⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by
                    rw [map_mul, map_inv, hTp', mul_inv_cancel])
                  have hconj := hZ_norm.conj_mem _ hdiff c0
                  have h0 : mkZ (c0 * (c0 ^ 2 * p * (c0 ^ 2)⁻¹ * p⁻¹) * c0⁻¹) = 1 := (mk'_eq_one_iff Z _).mpr hconj
                  have hsplit : c0 * (c0 ^ 2 * p * (c0 ^ 2)⁻¹ * p⁻¹) * c0⁻¹ =
                      (c0 ^ 3 * p * (c0 ^ 3)⁻¹) * (c0 * p * c0⁻¹)⁻¹ := by rw [show c0 ^ 3 = c0 * c0 ^ 2 by rw [pow_succ'], sq]; group
                  have hc03 : c0 ^ 3 = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
                  rw [hsplit, hc03, one_mul, inv_one, mul_one, map_mul, map_inv] at h0
                  exact (eq_of_mul_inv_eq_one h0).symm
                exact hc0_moves_Z p hpQ hp_ne1 hc0_p
            have hinv_Z : ∀ w ∈ Q, (mkZ w)⁻¹ = mkZ w := fun w hw => by
              calc (mkZ w)⁻¹ = (mkZ w)⁻¹ * (mkZ w) ^ 2 := by rw [hQZ_sq1 w hw, mul_one]
              _ = mkZ w := by rw [sq]; group
            have hT_hom : ∀ a ∈ Q, ∀ b ∈ Q,
                mkZ (g * (a * b) * g⁻¹) = mkZ (g * a * g⁻¹) * mkZ (g * b * g⁻¹) := fun a _ b _ => by
              rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group, map_mul]
            have hψx1_eq : ψ x1 = (g * ψ q * g⁻¹) * (ψ q)⁻¹ := by
              change ψ (g3 * q * g3⁻¹ * q⁻¹) = (ψ g3 * ψ q * (ψ g3)⁻¹) * (ψ q)⁻¹
              simp [map_mul, map_inv]
            have hψx1 : mkZ (ψ x1) = mkZ (g * ψ q * g⁻¹) * mkZ (ψ q) := by
              rw [hψx1_eq, map_mul, map_inv, hinv_Z (ψ q) hψq_Q]
            have hψx1Q : ψ x1 ∈ Q := by
              rw [hψx1_eq]; exact Q.mul_mem (hQ_norm.conj_mem (ψ q) hψq_Q g) (Q.inv_mem hψq_Q)
            have hψx2_eq : ψ x2 = (g * ψ x1 * g⁻¹) * (ψ x1)⁻¹ := by
              change ψ (g3 * x1 * g3⁻¹ * x1⁻¹) = (ψ g3 * ψ x1 * (ψ g3)⁻¹) * (ψ x1)⁻¹
              simp [map_mul, map_inv]
            have hψx2 : mkZ (ψ x2) = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (ψ q) := by
              have h1 : mkZ (ψ x2) = mkZ (g * ψ x1 * g⁻¹) * mkZ (ψ x1) := by
                rw [hψx2_eq, map_mul, map_inv, hinv_Z (ψ x1) hψx1Q]
              have h2 : mkZ (g * ψ x1 * g⁻¹) = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (g * ψ q * g⁻¹) := by
                have hd : ψ x1 * ((g * ψ q * g⁻¹) * ψ q)⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by
                  change mkZ (ψ x1 * ((g * ψ q * g⁻¹) * ψ q)⁻¹) = 1
                  rw [map_mul mkZ (ψ x1), map_inv, hψx1, map_mul mkZ (g * ψ q * g⁻¹), mul_inv_cancel])
                have hconj : mkZ (g * (ψ x1 * ((g * ψ q * g⁻¹) * ψ q)⁻¹) * g⁻¹) = 1 :=
                  (mk'_eq_one_iff Z _).mpr (hZ_norm.conj_mem _ hd g)
                have hsplit : g * (ψ x1 * ((g * ψ q * g⁻¹) * ψ q)⁻¹) * g⁻¹ =
                    (g * ψ x1 * g⁻¹) * ((g ^ 2 * ψ q * (g ^ 2)⁻¹) * (g * ψ q * g⁻¹))⁻¹ := by
                  rw [sq]; group
                rw [hsplit, map_mul, map_inv, map_mul] at hconj
                exact eq_of_mul_inv_eq_one hconj
              rw [h1, h2, hψx1]
              have hsq1 := hQZ_sq1 (g * ψ q * g⁻¹) (hQ_norm.conj_mem (ψ q) hψq_Q g)
              calc mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (g * ψ q * g⁻¹) *
                    (mkZ (g * ψ q * g⁻¹) * mkZ (ψ q))
                  = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * (mkZ (g * ψ q * g⁻¹)) ^ 2 * mkZ (ψ q) := by
                      rw [sq (mkZ (g * ψ q * g⁻¹))]; group
              _ = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (ψ q) := by rw [hsq1, mul_one]
            have hψx2Q : ψ x2 ∈ Q := by
              rw [hψx2_eq]; exact Q.mul_mem (hQ_norm.conj_mem (ψ x1) hψx1Q g) (Q.inv_mem hψx1Q)
            have hψx3_eq : ψ x3 = (g * ψ x2 * g⁻¹) * (ψ x2)⁻¹ := by
              change ψ (g3 * x2 * g3⁻¹ * x2⁻¹) = (ψ g3 * ψ x2 * (ψ g3)⁻¹) * (ψ x2)⁻¹
              simp [map_mul, map_inv]
            have hψx3_Z : mkZ (ψ x3) = mkZ (ψ q) := by
              have h1 : mkZ (ψ x3) = mkZ (g * ψ x2 * g⁻¹) * mkZ (ψ x2) := by
                rw [hψx3_eq, map_mul, map_inv, hinv_Z (ψ x2) hψx2Q]
              have h2 : mkZ (g * ψ x2 * g⁻¹) = mkZ (ψ q) * mkZ (g * ψ q * g⁻¹) := by
                have hd : ψ x2 * ((g ^ 2 * ψ q * (g ^ 2)⁻¹) * ψ q)⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by
                  change mkZ (ψ x2 * ((g ^ 2 * ψ q * (g ^ 2)⁻¹) * ψ q)⁻¹) = 1
                  rw [map_mul mkZ (ψ x2), map_inv, hψx2, map_mul mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹), mul_inv_cancel])
                have hconj : mkZ (g * (ψ x2 * ((g ^ 2 * ψ q * (g ^ 2)⁻¹) * ψ q)⁻¹) * g⁻¹) = 1 :=
                  (mk'_eq_one_iff Z _).mpr (hZ_norm.conj_mem _ hd g)
                have hsplit : g * (ψ x2 * ((g ^ 2 * ψ q * (g ^ 2)⁻¹) * ψ q)⁻¹) * g⁻¹ =
                    (g * ψ x2 * g⁻¹) * ((g ^ 3 * ψ q * (g ^ 3)⁻¹) * (g * ψ q * g⁻¹))⁻¹ := by
                  rw [show g ^ 3 = g * g ^ 2 by rw [pow_succ'], sq]; group
                rw [hsplit] at hconj
                rw [map_mul mkZ (g * ψ x2 * g⁻¹), map_inv, map_mul mkZ (g ^ 3 * ψ q * (g ^ 3)⁻¹), hT3 (ψ q) hψq_Q] at hconj
                exact eq_of_mul_inv_eq_one hconj
              rw [h1, h2, hψx2]
              have hsum := hT_sum (ψ q) hψq_Q
              have hc1 := hQZ_comm (ψ q) hψq_Q (g * ψ q * g⁻¹) (hQ_norm.conj_mem (ψ q) hψq_Q g)
              have hc2 := hQZ_comm (g ^ 2 * ψ q * (g ^ 2)⁻¹) (hQ_norm.conj_mem (ψ q) hψq_Q (g ^ 2))
                (g * ψ q * g⁻¹) (hQ_norm.conj_mem (ψ q) hψq_Q g)
              have hc3 := hQZ_comm (ψ q) hψq_Q (g ^ 2 * ψ q * (g ^ 2)⁻¹) (hQ_norm.conj_mem (ψ q) hψq_Q (g ^ 2))
              have hsqq := hQZ_sq1 (ψ q) hψq_Q
              calc mkZ (ψ q) * mkZ (g * ψ q * g⁻¹) * (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (ψ q))
                  = (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (g * ψ q * g⁻¹) * mkZ (ψ q)) * mkZ (ψ q) := by
                    calc mkZ (ψ q) * mkZ (g * ψ q * g⁻¹) * (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (ψ q))
                        = mkZ (ψ q) * (mkZ (g * ψ q * g⁻¹) * mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹)) * mkZ (ψ q) := by group
                    _ = mkZ (ψ q) * (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (g * ψ q * g⁻¹)) * mkZ (ψ q) := by rw [← hc2]
                    _ = (mkZ (ψ q) * mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹)) * mkZ (g * ψ q * g⁻¹) * mkZ (ψ q) := by group
                    _ = (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (ψ q)) * mkZ (g * ψ q * g⁻¹) * mkZ (ψ q) := by rw [hc3]
                    _ = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * (mkZ (ψ q) * mkZ (g * ψ q * g⁻¹)) * mkZ (ψ q) := by group
                    _ = mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * (mkZ (g * ψ q * g⁻¹) * mkZ (ψ q)) * mkZ (ψ q) := by rw [hc1]
                    _ = (mkZ (g ^ 2 * ψ q * (g ^ 2)⁻¹) * mkZ (g * ψ q * g⁻¹) * mkZ (ψ q)) * mkZ (ψ q) := by group
              _ = mkZ (ψ q) := by rw [hsum, one_mul]
            have hdiff : ψ x3 * (ψ q)⁻¹ ∈ Z := (mk'_eq_one_iff Z _).mp (by
              rw [map_mul, map_inv, hψx3_Z, mul_inv_cancel])
            rcases Subgroup.mem_zpowers_iff.mp hdiff with ⟨n, hn⟩
            have hn2 : zbar ^ n = 1 ∨ zbar ^ n = zbar := by
              have hdiv := Int.mul_ediv_add_emod n 2
              have hpow : zbar ^ n = zbar ^ (n % 2).toNat := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
                conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show zbar ^ (2 : ℤ) = 1 by
                  rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, hzbar2], one_zpow, one_mul]
              rw [hpow]; have hlt2 : (n % 2).toNat < 2 := by
                have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 2); omega
              interval_cases (n % 2).toNat; left; simp; right; simp
            rcases hn2 with h1 | hz'
            · left; rw [h1] at hn; exact eq_of_mul_inv_eq_one hn.symm
            · right; rw [hz'] at hn
              have hsq : (ψ q) ^ 2 = zbar := hq8.2.2.2.2 (ψ q) hψq_Q hψq_ord4
              calc ψ x3 = (ψ x3 * (ψ q)⁻¹) * ψ q := by group
              _ = zbar * ψ q := by rw [← hn]
              _ = (ψ q) ^ 2 * ψ q := by rw [hsq]
              _ = (ψ q) ^ 4 * (ψ q)⁻¹ := by rw [show (4 : ℕ) = 2 + 1 + 1 by rfl, pow_add, pow_add, pow_one]; group
              _ = (ψ q)⁻¹ := by rw [← hψq_ord4, pow_orderOf_eq_one, one_mul]
          rcases hψx3_eq with h1 | h2
          · have hk0 : q * x3⁻¹ ∈ Ky := by
              rw [← hψ_ker]; change ψ (q * x3⁻¹) = 1; rw [map_mul, map_inv, h1, mul_inv_cancel]
            have hq_eq : q = (q * x3⁻¹) * x3 := by group
            rw [hq_eq]
            calc (q * x3⁻¹) * x3 * k * ((q * x3⁻¹) * x3)⁻¹
                = (q * x3⁻¹) * (x3 * k * x3⁻¹) * (q * x3⁻¹)⁻¹ := by group
            _ = (q * x3⁻¹) * k * (q * x3⁻¹)⁻¹ := by rw [hx3_cent k hkKy]
            _ = k := hKy_cent_Ky _ hk0 k hkKy
          · have hk0 : q * x3 ∈ Ky := by
              rw [← hψ_ker]; change ψ (q * x3) = 1; rw [map_mul, h2, mul_inv_cancel]
            have hq_eq : q = (q * x3) * x3⁻¹ := by group
            have hx3inv_cent : x3⁻¹ * k * x3 = k := by
              calc x3⁻¹ * k * x3 = x3⁻¹ * (x3 * k * x3⁻¹) * x3 := by rw [hx3_cent k hkKy]
              _ = k := by group
            rw [hq_eq]
            calc (q * x3) * x3⁻¹ * k * ((q * x3) * x3⁻¹)⁻¹
                = (q * x3) * (x3⁻¹ * k * x3) * (q * x3)⁻¹ := by group
            _ = (q * x3) * k * (q * x3)⁻¹ := by rw [hx3inv_cent]
            _ = k := hKy_cent_Ky _ hk0 k hkKy
        have hψ_inj_S4 : Set.InjOn ψ (S4 : Set Mbar) := by
          intro q1 hq1 q2 hq2 heq
          have h1_4 : orderOf q1 = 4 := (Finset.mem_filter.mp hq1).2
          have h2_4 : orderOf q2 = 4 := (Finset.mem_filter.mp hq2).2
          let d := q2 * q1⁻¹
          have hdKy : d ∈ Ky := by
            rw [← hψ_ker]; change ψ (q2 * q1⁻¹) = 1; rw [map_mul, map_inv, heq, mul_inv_cancel]
          have hcomm : Commute d q1 := by
            rw [commute_iff_eq]
            calc d * q1 = q1 * (q1⁻¹ * d * q1) := by group
            _ = q1 * d := by
                  have hc : q1⁻¹ * d * q1 = d := by
                    calc q1⁻¹ * d * q1 = q1⁻¹ * (q1 * d * q1⁻¹) * q1 := by rw [hq_cent_Ky q1 hq1 d hdKy]
                    _ = d := by group
                  rw [hc]
          have hd4 : d ^ 4 = 1 := by
            have hq2_eq : q2 = d * q1 := by dsimp [d]; group
            have h4 : (d * q1) ^ 4 = 1 := by rw [← hq2_eq, ← h2_4, pow_orderOf_eq_one]
            have hq1_4 : q1 ^ 4 = 1 := h1_4 ▸ pow_orderOf_eq_one q1; rw [hcomm.mul_pow, hq1_4, mul_one] at h4; exact h4
          obtain ⟨s, hs⟩ := hKy_pg ⟨d, hdKy⟩
          have hd1 : d = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
            ((by decide : Nat.Coprime 4 3).pow_right s)
            (orderOf_dvd_of_pow_eq_one hd4) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)))
          exact (mul_inv_eq_one.mp hd1).symm
        calc S4.card = (S4.image ψ).card := (Finset.card_image_of_injOn hψ_inj_S4).symm
        _ ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (My : Set H) ∧ orderOf x = 4)).card := by
              apply Finset.card_le_card
              intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
              obtain ⟨m0, rfl⟩ := QuotientGroup.mk'_surjective kerW q
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m0.1, m0.2, rfl⟩, ?_⟩
              have hq4 : orderOf (QuotientGroup.mk' kerW m0) = 4 := (Finset.mem_filter.mp hq).2
              have hd : orderOf (π m0.1) ∣ 4 := by
                rw [← hq4]; exact orderOf_map_dvd ψ (QuotientGroup.mk' kerW m0)
              have hsq_ne1 : (π m0.1) ^ 2 ≠ 1 := by
                intro hsq
                have hmem : (QuotientGroup.mk' kerW m0) ^ 2 ∈ Ky := by
                  rw [← hψ_ker]; change ψ ((QuotientGroup.mk' kerW m0) ^ 2) = 1; rw [map_pow]; exact hsq
                obtain ⟨s, hs⟩ := hKy_pg ⟨_, hmem⟩
                have hq2_ord : orderOf ((QuotientGroup.mk' kerW m0) ^ 2) = 2 := by
                  rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
                have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
                  (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
                rw [hq2_ord] at h1; omega
              have hle4 := Nat.le_of_dvd (by omega) hd
              have hpos := orderOf_pos (π m0.1)
              change orderOf (π m0.1) = 4
              by_contra hne4
              have hd2 : orderOf (π m0.1) ∣ 2 := by
                rcases (show orderOf (π m0.1) = 1 ∨ orderOf (π m0.1) = 2 ∨ orderOf (π m0.1) = 3 by omega) with
                  h1 | h2 | h3
                · rw [h1]; exact one_dvd 2
                · rw [h2]
                · rw [h3] at hd; exact absurd hd (by decide)
              exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
        _ ≤ 6 := hM_ord4_le6
      omega
  have hKy_cover3 : ∀ u : Wy, u ≠ 0 → ∃ k : Ky, ρbar k.1 u = (3 : ZMod 13) • u := by
    intro u hu0
    obtain ⟨_, ⟨g, ⟨b, hgb⟩, hcomm_gy, hgu⟩, _⟩ := hR39 y u.1 hy3 (fun h => hu0 (Subtype.ext h)) u.2
    have hgMy : g ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      have hc := hcomm_gy.zpow_right n
      dsimp only; rw [hc.eq]; group
    have hgK : g ∈ K := by
      obtain ⟨e, he⟩ := hψ_2group (QuotientGroup.mk' kerW ⟨g, hgMy⟩)
      change (π g) ^ (2 ^ e) = 1 at he
      have h3b : (π g) ^ (3 ^ b) = 1 := by rw [← map_pow, hgb, map_one]
      have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow e b)
        (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one h3b)
      exact (mk'_eq_one_iff K g).mp (orderOf_eq_one_iff.mp h1)
    exact ⟨⟨QuotientGroup.mk' kerW ⟨g, hgMy⟩, ⟨⟨g, hgMy⟩, hgK, rfl⟩⟩, Subtype.ext hgu⟩
  obtain ⟨cbar, hcbar3⟩ := scalar3_in_P_of_3eig_cover hWy_nt hKy_pg
    (ρbar.comp Ky.subtype) hKy_cover3
  have hcbar_cent : ∀ g : Mbar, g * cbar.1 * g⁻¹ = cbar.1 := fun g => hρbar_inj (by
    apply LinearEquiv.ext; intro u
    have h1 : ∀ w : Wy, ρbar cbar.1 w = (3 : ZMod 13) • w := hcbar3
    rw [map_mul, map_mul, map_inv, LinearEquiv.mul_apply, LinearEquiv.mul_apply, h1, map_smul,
      ← LinearEquiv.mul_apply, mul_inv_cancel, linearEquiv_one_apply, h1])
  have hcbar_ne1 : cbar.1 ≠ 1 := by
    intro h1
    have h3 : (3 : ZMod 13) • u_init = u_init := by
      have h3' : ρbar cbar.1 u_init = (3 : ZMod 13) • u_init := hcbar3 u_init
      rw [h1, map_one, linearEquiv_one_apply] at h3'; exact h3'.symm
    have h2 : (2 : ZMod 13) • u_init = 0 := by
      have : (3 : ZMod 13) • u_init - (1 : ZMod 13) • u_init = 0 := by rw [h3, one_smul, sub_self]
      rwa [← sub_smul] at this
    have hu0 : u_init = 0 := by
      calc u_init = ((7 : ZMod 13) * 2) • u_init := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
      _ = (7 : ZMod 13) • ((2 : ZMod 13) • u_init) := mul_smul 7 2 _
      _ = 0 := by rw [h2, smul_zero]
    exact hu_init hu0
  have hcbar_ord3 : orderOf cbar.1 = 3 := by
    have h3 : cbar.1 ^ 3 = 1 := hρbar_inj (by
      apply LinearEquiv.ext; intro u
      have h1 : ∀ w : Wy, ρbar cbar.1 w = (3 : ZMod 13) • w := hcbar3
      rw [pow_succ, pow_succ, pow_one, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        h1, h1, h1, smul_smul, smul_smul]
      have : (3 : ZMod 13) * 3 * 3 = 1 := by decide
      rw [this, one_smul, map_one, linearEquiv_one_apply])
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one h3) with h1 | h3'
    · exact absurd (orderOf_eq_one_iff.mp h1) hcbar_ne1
    · exact h3'
  have hKy_card9 : Fintype.card Ky = 9 := by
    obtain ⟨e, he⟩ := hKy_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at he
    have he_le2 : e ≤ 2 := by
      by_contra h3; push Not at h3
      have : 27 ≤ 3 ^ e := calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) h3
      omega
    have he_ge1 : 1 ≤ e := by
      by_contra h0; push Not at h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he
      have hsub : Subsingleton Ky := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hcbar_ne1 (congrArg Subtype.val (Subsingleton.elim cbar 1))
    have he_ne1 : e ≠ 1 := by
      intro he1
      rw [he1, pow_one] at he
      have hgen : Subgroup.zpowers cbar = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3, Nat.card_eq_fintype_card, he]
      have hKy_cent : ∀ g : Mbar, ∀ k ∈ Ky, g * k * g⁻¹ = k := fun g k hk => by
        rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (⟨k, hk⟩ : Ky)) with ⟨n, hn⟩
        have hk_eq : k = cbar.1 ^ n := by have := congrArg Subtype.val hn; simpa using this.symm
        rw [hk_eq, conj_zpow g, hcbar_cent g]
      have hψ_inj : Set.InjOn ψ (S4 : Set Mbar) := by
        intro q1 hq1 q2 hq2 heq
        have h1_4 : orderOf q1 = 4 := (Finset.mem_filter.mp hq1).2
        have h2_4 : orderOf q2 = 4 := (Finset.mem_filter.mp hq2).2
        let d := q2 * q1⁻¹
        have hdKy : d ∈ Ky := by rw [← hψ_ker]; change ψ (q2 * q1⁻¹) = 1; rw [map_mul, map_inv, heq, mul_inv_cancel]
        have hcomm : Commute d q1 := by
          rw [commute_iff_eq]; calc d * q1 = (q1 * d * q1⁻¹) * q1 := by rw [hKy_cent q1 d hdKy]
          _ = q1 * d := by group
        have hd4 : d ^ 4 = 1 := by
          have hq2_eq : q2 = d * q1 := by dsimp [d]; group
          have h4 : (d * q1) ^ 4 = 1 := by rw [← hq2_eq, ← h2_4, pow_orderOf_eq_one]
          have hq1_4 : q1 ^ 4 = 1 := h1_4 ▸ pow_orderOf_eq_one q1; rw [hcomm.mul_pow, hq1_4, mul_one] at h4; exact h4
        obtain ⟨s, hs⟩ := hKy_pg ⟨d, hdKy⟩
        exact (mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((by decide : Nat.Coprime 4 3).pow_right s)
          (orderOf_dvd_of_pow_eq_one hd4) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))))).symm
      have hle6 : S4.card ≤ 6 := by
        calc S4.card = (S4.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
        _ ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (My : Set H) ∧ orderOf x = 4)).card := by
              apply Finset.card_le_card; intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
              obtain ⟨m0, rfl⟩ := QuotientGroup.mk'_surjective kerW q
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m0.1, m0.2, rfl⟩, ?_⟩
              have hq4 : orderOf (QuotientGroup.mk' kerW m0) = 4 := (Finset.mem_filter.mp hq).2
              have hd : orderOf (π m0.1) ∣ 4 := by
                rw [← hq4]; exact orderOf_map_dvd ψ (QuotientGroup.mk' kerW m0)
              have hsq_ne1 : (π m0.1) ^ 2 ≠ 1 := by
                intro hsq
                have hmem : (QuotientGroup.mk' kerW m0) ^ 2 ∈ Ky := by
                  rw [← hψ_ker]; change ψ ((QuotientGroup.mk' kerW m0) ^ 2) = 1; rw [map_pow]; exact hsq
                obtain ⟨s, hs⟩ := hKy_pg ⟨_, hmem⟩
                have hq2_ord : orderOf ((QuotientGroup.mk' kerW m0) ^ 2) = 2 := by
                  rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
                have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
                  (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
                rw [hq2_ord] at h1; omega
              have hle4 := Nat.le_of_dvd (by omega) hd
              have hpos := orderOf_pos (π m0.1)
              change orderOf (π m0.1) = 4
              by_contra hne4
              have hd2 : orderOf (π m0.1) ∣ 2 := by
                rcases (show orderOf (π m0.1) = 1 ∨ orderOf (π m0.1) = 2 ∨ orderOf (π m0.1) = 3 by omega) with
                  h1 | h2 | h3
                · rw [h1]; exact one_dvd 2
                · rw [h2]
                · rw [h3] at hd; exact absurd hd (by decide)
              exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
        _ ≤ 6 := hM_ord4_le6
      omega
    have he2 : e = 2 := by omega
    rw [he, he2]; norm_num
  have hKy_abel : ∀ a b : Ky, a * b = b * a := by
    have hZ_ne : Subgroup.center Ky ≠ ⊥ := by
      have := inf_center_ne_bot_of_isPGroup hKy_pg (N := ⊤) (by
        intro hbot
        have h1 : Fintype.card Ky = 1 := by
          have : Subsingleton Ky := ⟨fun a b => by
            have ha : a ∈ (⊥ : Subgroup Ky) := hbot ▸ Subgroup.mem_top a
            have hb : b ∈ (⊥ : Subgroup Ky) := hbot ▸ Subgroup.mem_top b
            rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩
          exact Fintype.card_le_one_iff_subsingleton.mpr this |> fun h => Nat.le_antisymm h Fintype.card_pos
        omega)
      simpa using this
    have ⟨z0, hz0_mem, hz0_ne1⟩ : ∃ z0 ∈ Subgroup.center Ky, z0 ≠ 1 := by by_contra h; push Not at h; exact hZ_ne ((Subgroup.eq_bot_iff_forall _).mpr h)
    have hZ_dvd : Fintype.card (Subgroup.center Ky) ∣ 9 := by
      have := Subgroup.card_subgroup_dvd_card (Subgroup.center Ky)
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKy_card9] at this
    have hZ_gt1 : 1 < Fintype.card (Subgroup.center Ky) := by
      by_contra hle1
      have hsub := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card (Subgroup.center Ky) ≤ 1)
      exact hz0_ne1 (congrArg Subtype.val (Subsingleton.elim (⟨z0, hz0_mem⟩ : Subgroup.center Ky) 1))
    have hq_cyc : IsCyclic (Ky ⧸ Subgroup.center Ky) := by
      have hmul := Subgroup.card_mul_index (Subgroup.center Ky)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hKy_card9] at hmul
      have hcard_q : Fintype.card (Ky ⧸ Subgroup.center Ky) = 1 ∨
          Fintype.card (Ky ⧸ Subgroup.center Ky) = 3 := by
        have hq_eq : Fintype.card (Ky ⧸ Subgroup.center Ky) = (Subgroup.center Ky).index := by
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
        have hZ_cases : Fintype.card (Subgroup.center Ky) = 3 ∨ Fintype.card (Subgroup.center Ky) = 9 := by
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (show Fintype.card (Subgroup.center Ky) ∣ 3 ^ 2 from hZ_dvd) with ⟨k, hk2, hk⟩
          interval_cases k
          · omega
          · left; exact hk
          · right; exact hk
        rw [← hq_eq] at hmul
        rcases hZ_cases with h3 | h9
        · right; rw [h3] at hmul; omega
        · left; rw [h9] at hmul; omega
      rcases hcard_q with h1 | h3
      · have : Subsingleton (Ky ⧸ Subgroup.center Ky) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
      · exact isCyclic_of_prime_card (α := Ky ⧸ Subgroup.center Ky) (p := 3) (by rw [Nat.card_eq_fintype_card]; exact h3)
    obtain ⟨g0, hg0⟩ := hq_cyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Ky) g0
    intro a b
    obtain ⟨m, hm⟩ := hg0 (QuotientGroup.mk' (Subgroup.center Ky) a)
    obtain ⟨n, hn⟩ := hg0 (QuotientGroup.mk' (Subgroup.center Ky) b)
    let za : Ky := a * (g ^ m)⁻¹
    let zb : Ky := b * (g ^ n)⁻¹
    have hza : za ∈ Subgroup.center Ky := (mk'_eq_one_iff _ _).mp (by
      change QuotientGroup.mk' (Subgroup.center Ky) (a * (g ^ m)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, ← hm, mul_inv_cancel])
    have hzb : zb ∈ Subgroup.center Ky := (mk'_eq_one_iff _ _).mp (by
      change QuotientGroup.mk' (Subgroup.center Ky) (b * (g ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, ← hn, mul_inv_cancel])
    have ha_eq : a = za * g ^ m := by dsimp [za]; group
    have hb_eq : b = zb * g ^ n := by dsimp [zb]; group
    rw [ha_eq, hb_eq]
    have hza_c := Subgroup.mem_center_iff.mp hza
    have hzb_c := Subgroup.mem_center_iff.mp hzb
    calc za * g ^ m * (zb * g ^ n) = za * (g ^ m * zb) * g ^ n := by group
    _ = za * (zb * g ^ m) * g ^ n := by rw [hzb_c (g ^ m)]
    _ = (za * zb) * (g ^ m * g ^ n) := by group
    _ = (zb * za) * (g ^ n * g ^ m) := by rw [← hza_c zb, ← zpow_add, add_comm m n, zpow_add]
    _ = zb * (za * g ^ n) * g ^ m := by group
    _ = zb * (g ^ n * za) * g ^ m := by rw [← hza_c (g ^ n)]
    _ = zb * g ^ n * (za * g ^ m) := by group
  have hCK_comm_Wy : ∀ a ∈ K, ∀ b ∈ K, Commute a y → Commute b y → ∀ v ∈ Wy, ρ (a * b) v = ρ (b * a) v := by
    intro a ha b hb hay hby v hv
    have haMy : a ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨n, rfl⟩; exact ⟨n, by dsimp only; rw [(hay.zpow_right n).eq]; group⟩
    have hbMy : b ∈ My := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
      rintro w ⟨n, rfl⟩; exact ⟨n, by dsimp only; rw [(hby.zpow_right n).eq]; group⟩
    have h1 := hKy_abel ⟨QuotientGroup.mk' kerW ⟨a, haMy⟩, ⟨⟨a, haMy⟩, ha, rfl⟩⟩
      ⟨QuotientGroup.mk' kerW ⟨b, hbMy⟩, ⟨⟨b, hbMy⟩, hb, rfl⟩⟩
    have h2 : ρbar (QuotientGroup.mk' kerW ⟨a, haMy⟩ * QuotientGroup.mk' kerW ⟨b, hbMy⟩) ⟨v, hv⟩ =
        ρbar (QuotientGroup.mk' kerW ⟨b, hbMy⟩ * QuotientGroup.mk' kerW ⟨a, haMy⟩) ⟨v, hv⟩ := by
      have h1' : QuotientGroup.mk' kerW ⟨a, haMy⟩ * QuotientGroup.mk' kerW ⟨b, hbMy⟩ =
          QuotientGroup.mk' kerW ⟨b, hbMy⟩ * QuotientGroup.mk' kerW ⟨a, haMy⟩ := congrArg Subtype.val h1
      rw [h1']
    exact congrArg Subtype.val h2
  let Qbar : Subgroup (H ⧸ K) := ψ.range
  have hQbar_ord4_ge5 : 5 ≤ (S4.image ψ).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := S4) (t := S4.image ψ)
      (fun q hq => Finset.mem_image_of_mem ψ hq)
    have hle : S4.card ≤ (S4.image ψ).card * 3 := by
      calc S4.card = ∑ x ∈ S4.image ψ, (S4.filter (fun q => ψ q = x)).card := hsum
      _ ≤ ∑ _x ∈ S4.image ψ, 3 := Finset.sum_le_sum (fun x _ => by
            have := hS4_fiber_bd x; rw [hr1] at this; simpa using this)
      _ = (S4.image ψ).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hQbar_pg : IsPGroup 2 Qbar := by
    rintro ⟨_, ⟨q, rfl⟩⟩; obtain ⟨e, he⟩ := hψ_2group q
    exact ⟨e, Subtype.ext he⟩
  have hQbar_uniq : ∀ x : Qbar, x ^ 2 = 1 → x = 1 ∨ x.1 = zbar := by
    rintro ⟨_, ⟨q, rfl⟩⟩ hx2
    have hq2 : (ψ q) ^ 2 = 1 := congrArg Subtype.val hx2
    by_cases h1 : ψ q = 1
    · left; exact Subtype.ext h1
    · right
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      have hm2_ord : orderOf (π m.1) = 2 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hq2) with ha | hb
        · exact absurd (orderOf_eq_one_iff.mp ha) h1
        · exact hb
      obtain ⟨t, ht_map, ht_ord⟩ := lift_two_element_exact K hK (e := 1) hm2_ord
      change orderOf t = 2 at ht_ord
      have ht2 : t ^ 2 = 1 := by rw [← ht_ord, pow_orderOf_eq_one]
      have ht_ne1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht_ord; omega
      have htz : t = z := (huniq t ht2).resolve_left ht_ne1
      change π m.1 = zbar; rw [← ht_map, htz]
  have hQbar_card8 : Fintype.card Qbar = 8 := by
    obtain ⟨e, he⟩ := hQbar_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at he
    have hge7 : 7 ≤ Fintype.card Qbar := by
      have hsub : (S4.image ψ ∪ {1, zbar}) ⊆ Finset.univ.filter (fun x : H ⧸ K => x ∈ Qbar) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rcases Finset.mem_union.mp hx with hS | h1z
        · rcases Finset.mem_image.mp hS with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1z
          rcases h1z with rfl | rfl
          · exact Qbar.one_mem
          · have hzMy : z ∈ My := by
              refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
              rintro w ⟨n, rfl⟩; exact ⟨n, by rw [← hz_cent (y ^ n)]; group⟩
            exact ⟨QuotientGroup.mk' kerW ⟨z, hzMy⟩, rfl⟩
      have hdisj : Disjoint (S4.image ψ) {1, zbar} := by
        rw [Finset.disjoint_left]; intro x hxS hx1z
        rcases Finset.mem_image.mp hxS with ⟨q, hqS4, rfl⟩
        have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hqS4).2
        have hψq4 : orderOf (ψ q) = 4 := by
          have hd : orderOf (ψ q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd ψ q
          have hsq_ne1 : (ψ q) ^ 2 ≠ 1 := by
            intro hsq
            have hmem : q ^ 2 ∈ Ky := by rw [← hψ_ker]; change ψ (q ^ 2) = 1; rwa [map_pow]
            obtain ⟨s, hs⟩ := hKy_pg ⟨q ^ 2, hmem⟩
            have hq2_ord : orderOf (q ^ 2) = 2 := by
              rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
            have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
              (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
            rw [hq2_ord] at h1; omega
          have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (ψ q)
          by_contra hne4
          have hd2 : orderOf (ψ q) ∣ 2 := by
            rcases (show orderOf (ψ q) = 1 ∨ orderOf (ψ q) = 2 ∨ orderOf (ψ q) = 3 by omega) with h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd; exact absurd hd (by decide)
          exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1z
        rcases hx1z with h1 | hz'
        · rw [h1, orderOf_one] at hψq4; omega
        · rw [hz'] at hψq4; have hd2 := orderOf_dvd_of_pow_eq_one hzbar2; rw [hψq4] at hd2; exact absurd hd2 (by decide)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hzbar_ne1.symm] at hcard
      have hQ_fin : (Finset.univ.filter (fun x : H ⧸ K => x ∈ Qbar)).card = Fintype.card Qbar := by
        rw [← Fintype.card_subtype]
      omega
    have hle8 : Fintype.card Qbar ≤ 8 := by
      have hsub : (Finset.univ.filter (fun x : H ⧸ K => x ∈ Qbar)) ⊆
          (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (My : Set H) ∧ orderOf x = 4)) ∪ {1, zbar} := by
        intro x hx
        have hxQ : x ∈ Qbar := (Finset.mem_filter.mp hx).2
        rcases hxQ with ⟨q, rfl⟩
        obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        have hle4 := hM_ord4_sq m.1 m.2 (hψ_2group (QuotientGroup.mk' kerW m))
        obtain ⟨s, hs⟩ := hψ_2group (QuotientGroup.mk' kerW m)
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hs) with ⟨t, _, ht⟩
        have ht_le2 : t ≤ 2 := by
          by_contra h3; push Not at h3
          have : 8 ≤ 2 ^ t := calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h3
          change orderOf (π m.1) ≤ 4 at hle4; change orderOf (π m.1) = 2 ^ t at ht; omega
        interval_cases t
        · right; left; exact orderOf_eq_one_iff.mp ht
        · right; right
          have h2 : (ψ (QuotientGroup.mk' kerW m)) ^ 2 = 1 := by rw [show (2 : ℕ) = 2 ^ 1 by rfl, ← ht]; exact pow_orderOf_eq_one _
          have hne1 : ψ (QuotientGroup.mk' kerW m) ≠ 1 := fun h => by rw [h, orderOf_one] at ht; omega
          exact (hQbar_uniq ⟨ψ (QuotientGroup.mk' kerW m), ⟨_, rfl⟩⟩ (Subtype.ext h2)).resolve_left
            (fun h => hne1 (congrArg Subtype.val h))
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m.1, m.2, rfl⟩, ht⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_pair hzbar_ne1.symm] at hcard
      have hQ_fin : (Finset.univ.filter (fun x : H ⧸ K => x ∈ Qbar)).card = Fintype.card Qbar := by
        rw [← Fintype.card_subtype]
      have hle6 : (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (My : Set H) ∧ orderOf x = 4)).card ≤ 6 := hM_ord4_le6
      omega
    rw [he] at hge7 hle8 ⊢
    have he3 : e = 3 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ e ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    rw [he3]; norm_num
  let Cbar : Subgroup Ky := Subgroup.zpowers cbar
  have hCbar_norm : Cbar.Normal := ⟨fun x hx g => by
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
    exact ⟨n, Subtype.ext (by change cbar.1 ^ n = g.1 * cbar.1 ^ n * g.1⁻¹
                              rw [conj_zpow g.1, hcbar_cent g.1])⟩⟩
  have hQ_act_Ky : ∀ g : Qbar, ∃ ε : ZMod 2, ∀ k : Ky,
      QuotientGroup.mk' Cbar (⟨(g.2.choose) * k.1 * (g.2.choose)⁻¹, hKy_norm.conj_mem k.1 k.2 _⟩ : Ky) =
      if ε = 0 then QuotientGroup.mk' Cbar k else (QuotientGroup.mk' Cbar k)⁻¹ := by
    intro g
    let g0 : Mbar := g.2.choose
    have hcard_q : Fintype.card (Ky ⧸ Cbar) = 3 := by
      have hm := Subgroup.card_mul_index Cbar
      have hc : Nat.card Cbar = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3]
      rw [hc, Nat.card_eq_fintype_card, hKy_card9, Subgroup.index_eq_card] at hm; rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨u0, hu0_ord⟩ := exists_prime_orderOf_dvd_card (G := Ky ⧸ Cbar) 3 (by rw [hcard_q])
    obtain ⟨k0, hk0⟩ := QuotientGroup.mk'_surjective Cbar u0
    have hgen : Subgroup.zpowers u0 = ⊤ := by
      apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hu0_ord, Nat.card_eq_fintype_card, hcard_q]
    let img0 : Ky ⧸ Cbar := QuotientGroup.mk' Cbar ⟨g0 * k0.1 * g0⁻¹, hKy_norm.conj_mem k0.1 k0.2 g0⟩
    have himg_ne1 : img0 ≠ 1 := by
      intro h1
      have hmem : (⟨g0 * k0.1 * g0⁻¹, hKy_norm.conj_mem k0.1 k0.2 g0⟩ : Ky) ∈ Cbar := (mk'_eq_one_iff Cbar _).mp h1
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, hn⟩
      have hk0_eq : k0.1 = cbar.1 ^ n := by
        have h2 : g0 * k0.1 * g0⁻¹ = cbar.1 ^ n := congrArg Subtype.val hn |>.symm
        calc k0.1 = g0⁻¹ * (g0 * k0.1 * g0⁻¹) * g0 := by group
        _ = g0⁻¹ * cbar.1 ^ n * g0 := by rw [h2]
        _ = cbar.1 ^ n := by
              have hc' : g0⁻¹ * cbar.1 * g0 = cbar.1 := by
                calc g0⁻¹ * cbar.1 * g0 = g0⁻¹ * (g0 * cbar.1 * g0⁻¹) * g0 := by rw [hcbar_cent g0]
                _ = cbar.1 := by group
              calc g0⁻¹ * cbar.1 ^ n * g0 = g0⁻¹ * cbar.1 ^ n * (g0⁻¹)⁻¹ := by rw [inv_inv]
              _ = (g0⁻¹ * cbar.1 * (g0⁻¹)⁻¹) ^ n := conj_zpow g0⁻¹ cbar.1 n
              _ = cbar.1 ^ n := by rw [inv_inv, hc']
      have hk0_C : k0 ∈ Cbar := ⟨n, Subtype.ext hk0_eq.symm⟩
      have hu0_1 : u0 = 1 := by rw [← hk0]; exact (mk'_eq_one_iff Cbar k0).mpr hk0_C
      rw [hu0_1, orderOf_one] at hu0_ord; omega
    have hact_hom : ∀ a b : Ky,
        QuotientGroup.mk' Cbar (⟨g0 * (a * b).1 * g0⁻¹, hKy_norm.conj_mem _ (a * b).2 g0⟩ : Ky) =
        QuotientGroup.mk' Cbar ⟨g0 * a.1 * g0⁻¹, hKy_norm.conj_mem a.1 a.2 g0⟩ *
        QuotientGroup.mk' Cbar ⟨g0 * b.1 * g0⁻¹, hKy_norm.conj_mem b.1 b.2 g0⟩ := fun a b => by
      rw [← map_mul]; congr 1; apply Subtype.ext
      change g0 * (a.1 * b.1) * g0⁻¹ = (g0 * a.1 * g0⁻¹) * (g0 * b.1 * g0⁻¹); group
    have hact_zpow : ∀ n : ℤ,
        QuotientGroup.mk' Cbar (⟨g0 * (k0 ^ n).1 * g0⁻¹, hKy_norm.conj_mem _ (k0 ^ n).2 g0⟩ : Ky) = img0 ^ n := fun n => by
      induction n using Int.induction_on with
      | zero =>
        rw [zpow_zero, zpow_zero]
        have heq : (⟨g0 * (1 : Ky).1 * g0⁻¹, hKy_norm.conj_mem _ (1 : Ky).2 g0⟩ : Ky) = 1 := Subtype.ext (by simp)
        rw [heq, map_one]
      | succ n ih => rw [zpow_add, zpow_one, hact_hom, ih, zpow_add, zpow_one]
      | pred n ih =>
        have hinv0 : QuotientGroup.mk' Cbar (⟨g0 * k0⁻¹.1 * g0⁻¹, hKy_norm.conj_mem _ k0⁻¹.2 g0⟩ : Ky) = img0⁻¹ := by
          have h := hact_hom k0 k0⁻¹
          rw [mul_inv_cancel] at h
          have h1 : QuotientGroup.mk' Cbar (⟨g0 * (1 : Ky).1 * g0⁻¹, hKy_norm.conj_mem _ (1 : Ky).2 g0⟩ : Ky) = 1 := by
            have heq : (⟨g0 * (1 : Ky).1 * g0⁻¹, hKy_norm.conj_mem _ (1 : Ky).2 g0⟩ : Ky) = 1 := Subtype.ext (by simp)
            rw [heq, map_one]
          rw [h1] at h; exact eq_inv_of_mul_eq_one_right h.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hact_hom, ih, hinv0, zpow_add, zpow_neg_one]
    have hact_C : ∀ x ∈ Cbar, QuotientGroup.mk' Cbar (⟨g0 * x.1 * g0⁻¹, hKy_norm.conj_mem x.1 x.2 g0⟩ : Ky) = 1 := by
      intro x hx; rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
      refine (mk'_eq_one_iff Cbar _).mpr ⟨n, Subtype.ext ?_⟩
      change cbar.1 ^ n = g0 * cbar.1 ^ n * g0⁻¹
      rw [conj_zpow g0, hcbar_cent g0]
    rcases mem_zpowers_of_orderOf_three hu0_ord (hgen ▸ Subgroup.mem_top img0) with h1 | hfix | hsq
    · exact absurd h1 himg_ne1
    · refine ⟨0, fun k => ?_⟩; simp only [↓reduceIte]
      rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Cbar k)) with ⟨n, hn⟩
      let d := k * (k0 ^ n)⁻¹
      have hdC : d ∈ Cbar := (mk'_eq_one_iff Cbar _).mp (by
        change QuotientGroup.mk' Cbar (k * (k0 ^ n)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hk0, hn, mul_inv_cancel])
      have hk_eq : k = d * k0 ^ n := by dsimp [d]; group
      rw [hk_eq, hact_hom, hact_C d hdC, one_mul, hact_zpow n, hfix, map_mul, (mk'_eq_one_iff Cbar d).mpr hdC,
        one_mul, map_zpow, hk0]
    · refine ⟨1, fun k => ?_⟩; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      have himg_inv : img0 = u0⁻¹ := by
        have hu03 : u0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one u0; rwa [hu0_ord] at h
        rw [hsq]; calc u0 ^ 2 = u0 ^ (2 + 1) * u0⁻¹ := by rw [pow_succ]; group
        _ = u0⁻¹ := by rw [hu03, one_mul]
      rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Cbar k)) with ⟨n, hn⟩
      let d := k * (k0 ^ n)⁻¹
      have hdC : d ∈ Cbar := (mk'_eq_one_iff Cbar _).mp (by
        change QuotientGroup.mk' Cbar (k * (k0 ^ n)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hk0, hn, mul_inv_cancel])
      have hk_eq : k = d * k0 ^ n := by dsimp [d]; group
      rw [hk_eq, hact_hom, hact_C d hdC, one_mul, hact_zpow n, himg_inv, inv_zpow, map_mul,
        (mk'_eq_one_iff Cbar d).mpr hdC, one_mul, map_zpow, hk0]
  let sgn_fun : Qbar → ZMod 2 := fun g => (hQ_act_Ky g).choose
  have hsgn_spec : ∀ (g : Qbar) (g0 : Mbar), ψ g0 = g.1 → ∀ k : Ky,
      QuotientGroup.mk' Cbar (⟨g0 * k.1 * g0⁻¹, hKy_norm.conj_mem k.1 k.2 g0⟩ : Ky) =
      if sgn_fun g = 0 then QuotientGroup.mk' Cbar k else (QuotientGroup.mk' Cbar k)⁻¹ := by
    intro g g0 hg0 k
    have hdiff : g0 * (g.2.choose)⁻¹ ∈ Ky := by
      rw [← hψ_ker]; change ψ (g0 * (g.2.choose)⁻¹) = 1
      rw [map_mul, map_inv, hg0, g.2.choose_spec, mul_inv_cancel]
    have hsame : g0 * k.1 * g0⁻¹ = g.2.choose * k.1 * (g.2.choose)⁻¹ := by
      have hg0_eq : g0 = (g0 * (g.2.choose)⁻¹) * g.2.choose := by group
      rw [hg0_eq]
      let w : Ky := ⟨g.2.choose * k.1 * (g.2.choose)⁻¹, hKy_norm.conj_mem k.1 k.2 g.2.choose⟩
      have hc := hKy_abel ⟨g0 * (g.2.choose)⁻¹, hdiff⟩ w
      have hc' : (g0 * (g.2.choose)⁻¹) * w.1 = w.1 * (g0 * (g.2.choose)⁻¹) := congrArg Subtype.val hc
      calc (g0 * (g.2.choose)⁻¹) * g.2.choose * k.1 * ((g0 * (g.2.choose)⁻¹) * g.2.choose)⁻¹
          = (g0 * (g.2.choose)⁻¹) * w.1 * (g0 * (g.2.choose)⁻¹)⁻¹ := by dsimp [w]; group
      _ = w.1 := by rw [hc']; group
    have hsub : (⟨g0 * k.1 * g0⁻¹, hKy_norm.conj_mem k.1 k.2 g0⟩ : Ky) =
        ⟨g.2.choose * k.1 * (g.2.choose)⁻¹, hKy_norm.conj_mem k.1 k.2 g.2.choose⟩ := Subtype.ext hsame
    rw [hsub]; exact (hQ_act_Ky g).choose_spec k
  let sgn : Qbar →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (sgn_fun g)
      map_one' := by
        apply Multiplicative.toAdd.injective; change sgn_fun 1 = 0
        by_contra hne
        have hcard_q : Fintype.card (Ky ⧸ Cbar) = 3 := by
          have hm := Subgroup.card_mul_index Cbar
          have hc : Nat.card Cbar = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3]
          rw [hc, Nat.card_eq_fintype_card, hKy_card9, Subgroup.index_eq_card] at hm; rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨u0, hu0_ord⟩ := exists_prime_orderOf_dvd_card (G := Ky ⧸ Cbar) 3 (by rw [hcard_q])
        obtain ⟨k0, hk0⟩ := QuotientGroup.mk'_surjective Cbar u0
        have h1 := hsgn_spec 1 1 (map_one ψ) k0
        simp only [one_mul, inv_one, mul_one, hne, ↓reduceIte, hk0] at h1
        have hsq : u0 ^ 2 = 1 := by rw [sq]; calc u0 * u0 = u0 * u0⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel u0
        have hd := orderOf_dvd_of_pow_eq_one hsq; rw [hu0_ord] at hd; exact absurd hd (by decide)
      map_mul' := fun g1 g2 => by
        apply Multiplicative.toAdd.injective; change sgn_fun (g1 * g2) = sgn_fun g1 + sgn_fun g2
        have hcard_q : Fintype.card (Ky ⧸ Cbar) = 3 := by
          have hm := Subgroup.card_mul_index Cbar
          have hc : Nat.card Cbar = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3]
          rw [hc, Nat.card_eq_fintype_card, hKy_card9, Subgroup.index_eq_card] at hm; rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨u0, hu0_ord⟩ := exists_prime_orderOf_dvd_card (G := Ky ⧸ Cbar) 3 (by rw [hcard_q])
        obtain ⟨k0, hk0⟩ := QuotientGroup.mk'_surjective Cbar u0
        let x1 := g1.2.choose; let x2 := g2.2.choose
        let k2 : Ky := ⟨x2 * k0.1 * x2⁻¹, hKy_norm.conj_mem k0.1 k0.2 x2⟩
        have h12 := hsgn_spec (g1 * g2) (x1 * x2) (by rw [map_mul, g1.2.choose_spec, g2.2.choose_spec]; rfl) k0
        have h2 : QuotientGroup.mk' Cbar k2 = if sgn_fun g2 = 0 then QuotientGroup.mk' Cbar k0 else (QuotientGroup.mk' Cbar k0)⁻¹ :=
          hsgn_spec g2 x2 g2.2.choose_spec k0
        have h1 := hsgn_spec g1 x1 g1.2.choose_spec k2
        have hconj_eq : (⟨x1 * k2.1 * x1⁻¹, hKy_norm.conj_mem k2.1 k2.2 x1⟩ : Ky) =
            ⟨(x1 * x2) * k0.1 * (x1 * x2)⁻¹, hKy_norm.conj_mem k0.1 k0.2 (x1 * x2)⟩ := Subtype.ext (by dsimp [k2]; group)
        rw [hconj_eq, h12, h2] at h1
        have hu_ne : u0 ≠ u0⁻¹ := fun h => by
          have hsq : u0 ^ 2 = 1 := by rw [sq]; calc u0 * u0 = u0 * u0⁻¹ := by rw [← h]
            _ = 1 := mul_inv_cancel u0
          have hd := orderOf_dvd_of_pow_eq_one hsq; rw [hu0_ord] at hd; exact absurd hd (by decide)
        rw [hk0] at h1
        have hcases : ∀ a b c : ZMod 2,
            ((if c = 0 then u0 else u0⁻¹) = if a = 0 then (if b = 0 then u0 else u0⁻¹) else (if b = 0 then u0 else u0⁻¹)⁻¹) →
            c = a + b := by
          intro a b c h
          have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          have hite0 : ∀ (x y : Ky ⧸ Cbar), (if (0 : ZMod 2) = 0 then x else y) = x := fun x y => by simp
          have hite1 : ∀ (x y : Ky ⧸ Cbar), (if (1 : ZMod 2) = 0 then x else y) = y := fun x y => by simp
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> rcases hz2 c with rfl | rfl
          · decide
          · rw [hite1, hite0, hite0] at h; exact absurd h.symm hu_ne
          · rw [hite0, hite0, hite1] at h; exact absurd h hu_ne
          · decide
          · rw [hite0, hite1] at h; exact absurd h hu_ne
          · decide
          · decide
          · rw [hite1, hite1, inv_inv] at h; exact absurd h.symm hu_ne
        exact hcases (sgn_fun g1) (sgn_fun g2) (sgn_fun (g1 * g2)) h1 }
  have hsgn_nt : ∃ jbar : Qbar, sgn_fun jbar = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ g : Qbar, sgn_fun g = 0 := fun g => by
      have h := hall g; generalize sgn_fun g = s at h ⊢; fin_cases s
      · rfl
      · exact absurd rfl h
    have hS4_cent_Ky : ∀ q ∈ S4, ∀ k : Ky, q * k.1 * q⁻¹ = k.1 := by
      intro q hqS4 k
      have hq4 : orderOf q = 4 := (Finset.mem_filter.mp hqS4).2
      have hq2_cent : q ^ 2 * k.1 * (q ^ 2)⁻¹ = k.1 := by
        obtain ⟨m0, hm0_map, hm0_ord⟩ := lift_two_element_exact kerW hkerW_pg (e := 2) hq4
        have hm0_sq : m0.1 ^ 2 = z := by
          have h4 : m0.1 ^ 4 = 1 := by
            have := pow_orderOf_eq_one m0; rw [hm0_ord] at this; exact congrArg Subtype.val this
          have hne1 : m0.1 ^ 2 ≠ 1 := fun h1 => by
            have hd := orderOf_dvd_of_pow_eq_one (show m0 ^ 2 = 1 from Subtype.ext h1)
            rw [hm0_ord] at hd; exact absurd hd (by decide)
          exact (huniq (m0.1 ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
        apply hρbar_inj; apply LinearEquiv.ext; intro u
        have hneg : ∀ w : Wy, ρbar (q ^ 2) w = -w := fun w => Subtype.ext (by
          rw [← hm0_map, ← map_pow]; change ρ (m0.1 ^ 2) w.1 = -w.1; rw [hm0_sq, hρz])
        have hneg_inv : ∀ w : Wy, ρbar (q ^ 2)⁻¹ w = -w := fun w => by
          have h1 := hneg (ρbar (q ^ 2)⁻¹ w)
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, linearEquiv_one_apply] at h1
          exact neg_eq_iff_eq_neg.mp h1.symm
        change (ρbar (q ^ 2 * k.1 * (q ^ 2)⁻¹)) u = (ρbar k.1) u
        rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hneg_inv, map_neg, hneg, neg_neg]
      have hmodC := hsgn_spec ⟨ψ q, ⟨q, rfl⟩⟩ q rfl k
      rw [hall0] at hmodC; simp only [↓reduceIte] at hmodC
      let c0 : Ky := ⟨q * k.1 * q⁻¹, hKy_norm.conj_mem k.1 k.2 q⟩ * k⁻¹
      have hc0C : c0 ∈ Cbar := (mk'_eq_one_iff Cbar _).mp (by
        change QuotientGroup.mk' Cbar (⟨_, _⟩ * k⁻¹) = 1; rw [map_mul, map_inv, hmodC, mul_inv_cancel])
      have hc0_fix : q * c0.1 * q⁻¹ = c0.1 := by
        rcases Subgroup.mem_zpowers_iff.mp hc0C with ⟨n, hn⟩
        have hc0_eq : c0.1 = cbar.1 ^ n := by have := congrArg Subtype.val hn; simpa using this.symm
        rw [hc0_eq, conj_zpow q, hcbar_cent q]
      have hstep : q * k.1 * q⁻¹ = c0.1 * k.1 := by dsimp [c0]; group
      have hsq_act : q ^ 2 * k.1 * (q ^ 2)⁻¹ = c0.1 ^ 2 * k.1 := by
        rw [sq]
        calc q * q * k.1 * (q * q)⁻¹ = q * (q * k.1 * q⁻¹) * q⁻¹ := by group
        _ = q * (c0.1 * k.1) * q⁻¹ := by rw [hstep]
        _ = (q * c0.1 * q⁻¹) * (q * k.1 * q⁻¹) := by group
        _ = c0.1 * (c0.1 * k.1) := by rw [hc0_fix, hstep]
        _ = c0.1 ^ 2 * k.1 := by rw [sq]; group
      have hc02 : c0.1 ^ 2 = 1 := mul_right_cancel ((hsq_act.symm.trans hq2_cent).trans (one_mul k.1).symm)
      obtain ⟨s, hs⟩ := hKy_pg c0
      have hc01 : c0.1 = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        ((by decide : Nat.Coprime 2 3).pow_right s)
        (orderOf_dvd_of_pow_eq_one hc02) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)))
      rw [hstep, hc01, one_mul]
    have hψ_inj : Set.InjOn ψ (S4 : Set Mbar) := by
      intro q1 hq1 q2 hq2 heq
      have h1_4 : orderOf q1 = 4 := (Finset.mem_filter.mp hq1).2
      have h2_4 : orderOf q2 = 4 := (Finset.mem_filter.mp hq2).2
      let d := q2 * q1⁻¹
      have hdKy : d ∈ Ky := by rw [← hψ_ker]; change ψ (q2 * q1⁻¹) = 1; rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hcomm : Commute d q1 := by
        rw [commute_iff_eq]; calc d * q1 = (q1 * d * q1⁻¹) * q1 := by rw [hS4_cent_Ky q1 hq1 ⟨d, hdKy⟩]
        _ = q1 * d := by group
      have hd4 : d ^ 4 = 1 := by
        have hq2_eq : q2 = d * q1 := by dsimp [d]; group
        have h4 : (d * q1) ^ 4 = 1 := by rw [← hq2_eq, ← h2_4, pow_orderOf_eq_one]
        have hq1_4 : q1 ^ 4 = 1 := h1_4 ▸ pow_orderOf_eq_one q1; rw [hcomm.mul_pow, hq1_4, mul_one] at h4; exact h4
      obtain ⟨s, hs⟩ := hKy_pg ⟨d, hdKy⟩
      exact (mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        ((by decide : Nat.Coprime 4 3).pow_right s)
        (orderOf_dvd_of_pow_eq_one hd4) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))))).symm
    have hle6 : S4.card ≤ 6 := by
      calc S4.card = (S4.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (My : Set H) ∧ orderOf x = 4)).card := by
            apply Finset.card_le_card; intro x hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            obtain ⟨m0, rfl⟩ := QuotientGroup.mk'_surjective kerW q
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m0.1, m0.2, rfl⟩, ?_⟩
            have hq4 : orderOf (QuotientGroup.mk' kerW m0) = 4 := (Finset.mem_filter.mp hq).2
            have hd : orderOf (π m0.1) ∣ 4 := by
              rw [← hq4]; exact orderOf_map_dvd ψ (QuotientGroup.mk' kerW m0)
            have hsq_ne1 : (π m0.1) ^ 2 ≠ 1 := by
              intro hsq
              have hmem : (QuotientGroup.mk' kerW m0) ^ 2 ∈ Ky := by
                rw [← hψ_ker]; change ψ ((QuotientGroup.mk' kerW m0) ^ 2) = 1; rw [map_pow]; exact hsq
              obtain ⟨s, hs⟩ := hKy_pg ⟨_, hmem⟩
              have hq2_ord : orderOf ((QuotientGroup.mk' kerW m0) ^ 2) = 2 := by
                rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
              have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
                (show orderOf _ ∣ 2 by rw [hq2_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
              rw [hq2_ord] at h1; omega
            have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π m0.1)
            change orderOf (π m0.1) = 4
            by_contra hne4
            have hd2 : orderOf (π m0.1) ∣ 2 := by
              rcases (show orderOf (π m0.1) = 1 ∨ orderOf (π m0.1) = 2 ∨ orderOf (π m0.1) = 3 by omega) with
                h1 | h2 | h3
              · rw [h1]; exact one_dvd 2
              · rw [h2]
              · rw [h3] at hd; exact absurd hd (by decide)
            exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
      _ ≤ 6 := hM_ord4_le6
    omega
  have hsgn_ker4 : Fintype.card sgn.ker = 4 := by
    have hsgn_surj : Function.Surjective sgn := by
      intro x
      obtain ⟨jb, hjb⟩ := hsgn_nt
      generalize h : Multiplicative.toAdd x = s
      fin_cases s
      · exact ⟨1, by apply Multiplicative.toAdd.injective; rw [map_one, toAdd_one, h]; rfl⟩
      · exact ⟨jb, by apply Multiplicative.toAdd.injective; change sgn_fun jb = Multiplicative.toAdd x; rw [hjb, h]; rfl⟩
    have hq := QuotientGroup.quotientKerEquivOfSurjective sgn hsgn_surj
    have hmul := Subgroup.card_mul_index sgn.ker
    have hidx : sgn.ker.index = 2 := by
      rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, Nat.card_eq_fintype_card]; decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQbar_card8, hidx] at hmul; omega
  obtain ⟨jbar, hjbar_sgn⟩ := hsgn_nt
  have hex_ibar : ∃ ibar : Qbar, sgn_fun ibar = 0 ∧ orderOf ibar.1 = 4 := by
    have hgt2 : 2 < (Finset.univ.filter (fun x : Qbar => x ∈ sgn.ker)).card := by
      rw [← Fintype.card_subtype]; omega
    let bad : Finset Qbar := Finset.univ.filter (fun x : Qbar => x = 1 ∨ x.1 = zbar)
    have hbad_le2 : bad.card ≤ 2 := by
      have hsub : bad ⊆ {1, ⟨zbar, by
          have hzMy : z ∈ My := by
            refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
            rintro w ⟨n, rfl⟩; exact ⟨n, by rw [← hz_cent (y ^ n)]; group⟩
          exact ⟨QuotientGroup.mk' kerW ⟨z, hzMy⟩, rfl⟩⟩} := by
        intro x hx; rcases (Finset.mem_filter.mp hx).2 with rfl | hz'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hz'))
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hne : ((Finset.univ.filter (fun x : Qbar => x ∈ sgn.ker)) \ bad).Nonempty := by
      apply Finset.card_pos.mp
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun x : Qbar => x ∈ sgn.ker)) bad
      have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.univ.filter (fun x : Qbar => x ∈ sgn.ker)) (s₂ := bad))
      omega
    obtain ⟨ib, hib⟩ := hne
    rcases Finset.mem_sdiff.mp hib with ⟨hib_ker, hib_nbad⟩
    have hib_sgn : sgn_fun ib = 0 := by
      have h1 : sgn ib = 1 := (Finset.mem_filter.mp hib_ker).2
      exact congrArg Multiplicative.toAdd h1
    have hib_ne1 : ib ≠ 1 := fun h => hib_nbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hib_nez : ib.1 ≠ zbar := fun h => hib_nbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    have hib_ord4 : orderOf ib.1 = 4 := by
      obtain ⟨q, hq⟩ := ib.2
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      have hle4 : orderOf ib.1 ≤ 4 := by
        rw [← hq]; exact hM_ord4_sq m.1 m.2 (hψ_2group (QuotientGroup.mk' kerW m))
      obtain ⟨s, hs⟩ := hQbar_pg ib
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)) with ⟨t, _, ht⟩
      have ht_le2 : t ≤ 2 := by
        by_contra h3; push Not at h3
        have : 8 ≤ 2 ^ t := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h3
        omega
      interval_cases t
      · exfalso; exact hib_ne1 (Subtype.ext (orderOf_eq_one_iff.mp ht))
      · exfalso
        have h2 : ib ^ 2 = 1 := Subtype.ext (by change ib.1 ^ 2 = 1; rw [show (2 : ℕ) = 2 ^ 1 by rfl, ← ht]; exact pow_orderOf_eq_one _)
        exact hib_nez ((hQbar_uniq ib h2).resolve_left hib_ne1)
      · exact ht
    exact ⟨ib, hib_sgn, hib_ord4⟩
  obtain ⟨ibar, hibar_sgn, hibar_ord4⟩ := hex_ibar
  have hjbar_ord4 : orderOf jbar.1 = 4 := by
    have hne1 : jbar ≠ 1 := fun h => by
      have : sgn_fun jbar = 0 := by rw [h]; exact congrArg Multiplicative.toAdd (map_one sgn)
      rw [hjbar_sgn] at this; exact absurd this (by decide)
    have hnez : jbar.1 ≠ zbar := fun h => by
      have hib2 : ibar.1 ^ 2 = zbar := by
        have h4 : ibar.1 ^ 4 = 1 := hibar_ord4 ▸ pow_orderOf_eq_one ibar.1
        have hne1' : ibar.1 ^ 2 ≠ 1 := fun h1 => by
          have hd := orderOf_dvd_of_pow_eq_one h1; rw [hibar_ord4] at hd; exact absurd hd (by decide)
        exact (hQbar_uniq (ibar ^ 2) (Subtype.ext (by change (ibar.1 ^ 2) ^ 2 = 1; rw [← pow_mul]; exact h4))).resolve_left
          (fun h1 => hne1' (congrArg Subtype.val h1))
      have heq : jbar = ibar ^ 2 := Subtype.ext (h.trans hib2.symm)
      have hs0 : sgn_fun jbar = 0 := by
        rw [heq]; change Multiplicative.toAdd (sgn (ibar ^ 2)) = 0
        rw [map_pow, show sgn ibar = 1 from by apply Multiplicative.toAdd.injective; exact hibar_sgn, one_pow]; rfl
      rw [hjbar_sgn] at hs0; exact absurd hs0 (by decide)
    obtain ⟨q, hq⟩ := jbar.2
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
    have hle4 : orderOf jbar.1 ≤ 4 := by
      rw [← hq]; exact hM_ord4_sq m.1 m.2 (hψ_2group (QuotientGroup.mk' kerW m))
    obtain ⟨s, hs⟩ := hQbar_pg jbar
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)) with ⟨t, _, ht⟩
    have ht_le2 : t ≤ 2 := by
      by_contra h3; push Not at h3
      have : 8 ≤ 2 ^ t := calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h3
      omega
    interval_cases t
    · exfalso; exact hne1 (Subtype.ext (orderOf_eq_one_iff.mp ht))
    · exfalso
      have h2 : jbar ^ 2 = 1 := Subtype.ext (by change jbar.1 ^ 2 = 1; rw [show (2 : ℕ) = 2 ^ 1 by rfl, ← ht]; exact pow_orderOf_eq_one _)
      exact hnez ((hQbar_uniq jbar h2).resolve_left hne1)
    · exact ht
  have hMy_card : Fintype.card My = 8 * Fintype.card K_My := by
    let φM : My →* Qbar :=
      { toFun := fun m => ⟨π m.1, ⟨QuotientGroup.mk' kerW m, rfl⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
    have hφM_surj : Function.Surjective φM := by
      rintro ⟨_, ⟨q, rfl⟩⟩
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective kerW q
      exact ⟨m, rfl⟩
    have hφM_ker : φM.ker = K_My := by
      ext m; change φM m = 1 ↔ m.1 ∈ K; rw [Subtype.ext_iff]; change π m.1 = 1 ↔ m.1 ∈ K; exact mk'_eq_one_iff K m.1
    have hq := (QuotientGroup.quotientMulEquivOfEq hφM_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φM hφM_surj)
    have hmul := Subgroup.card_mul_index K_My
    have hidx : K_My.index = 8 := (Nat.card_congr hq.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; exact hQbar_card8)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx] at hmul; omega
  obtain ⟨P2⟩ := (inferInstance : Nonempty (Sylow 2 My))
  have hP2_card : Fintype.card P2 = 8 := by
    have hK_My_pg : IsPGroup 3 K_My := fun ⟨m, hm⟩ => by
      obtain ⟨s, hs⟩ := hK ⟨m.1, hm⟩; exact ⟨s, Subtype.ext (Subtype.ext (by change m.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs))⟩
    obtain ⟨s, hs⟩ := hK_My_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hs
    have hcard_P2 := P2.card_eq_multiplicity
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hMy_card, hs,
      show 8 * 3 ^ s = 2 ^ 3 * 3 ^ s by norm_num,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3)] at hcard_P2
    simpa using hcard_P2
  let proj2 : P2 →* Qbar :=
    { toFun := fun x => ⟨π x.1.1, ⟨QuotientGroup.mk' kerW x.1, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b => Subtype.ext (map_mul π a.1.1 b.1.1) }
  have hproj2_inj : Function.Injective proj2 := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    have hxK : x.1.1 ∈ K := (mk'_eq_one_iff K x.1.1).mp (congrArg Subtype.val hx)
    obtain ⟨s, hs⟩ := hK ⟨x.1.1, hxK⟩
    obtain ⟨t, ht⟩ := P2.isPGroup' x
    have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow t s)
      (orderOf_dvd_of_pow_eq_one ht)
      (orderOf_dvd_of_pow_eq_one (show x ^ (3 ^ s) = 1 from Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hs))))
    exact orderOf_eq_one_iff.mp h1
  have hproj2_bij : Function.Bijective proj2 :=
    (Fintype.bijective_iff_injective_and_card proj2).mpr ⟨hproj2_inj, hP2_card.trans hQbar_card8.symm⟩
  obtain ⟨iP, hiP⟩ := hproj2_bij.2 ibar
  obtain ⟨jP, hjP⟩ := hproj2_bij.2 jbar
  let i : H := iP.1.1
  let j : H := jP.1.1
  have hiMy : i ∈ My := iP.1.2
  have hjMy : j ∈ My := jP.1.2
  have hi_ord : orderOf i = 4 := by
    have h1 : orderOf iP = orderOf (proj2 iP) := (MulEquiv.ofBijective proj2 hproj2_bij).orderOf_eq iP |>.symm
    rw [hiP, ← Subgroup.orderOf_coe ibar, hibar_ord4, ← Subgroup.orderOf_coe iP, ← Subgroup.orderOf_coe iP.1] at h1
    exact h1
  have hj_ord : orderOf j = 4 := by
    have h1 : orderOf jP = orderOf (proj2 jP) := (MulEquiv.ofBijective proj2 hproj2_bij).orderOf_eq jP |>.symm
    rw [hjP, ← Subgroup.orderOf_coe jbar, hjbar_ord4, ← Subgroup.orderOf_coe jP, ← Subgroup.orderOf_coe jP.1] at h1
    exact h1
  have hi2 : i ^ 2 = z := by
    have h4 : i ^ 4 = 1 := hi_ord ▸ pow_orderOf_eq_one i
    have hne1 : i ^ 2 ≠ 1 := fun h1 => by
      have hd := orderOf_dvd_of_pow_eq_one h1; rw [hi_ord] at hd; exact absurd hd (by decide)
    exact (huniq (i ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
  have hj2 : j ^ 2 = z := by
    have h4 : j ^ 4 = 1 := hj_ord ▸ pow_orderOf_eq_one j
    have hne1 : j ^ 2 ≠ 1 := fun h1 => by
      have hd := orderOf_dvd_of_pow_eq_one h1; rw [hj_ord] at hd; exact absurd hd (by decide)
    exact (huniq (j ^ 2) (by rw [← pow_mul]; exact h4)).resolve_left hne1
  have hjij : j * i * j⁻¹ = i⁻¹ := by
    have hj_not_i : jP ∉ Subgroup.zpowers iP := by
      intro hmem
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨n, hn⟩
      have hbar : jbar = ibar ^ n := by rw [← hjP, ← hiP, ← map_zpow, hn]
      have hs0 : sgn_fun jbar = 0 := by
        rw [hbar]; change Multiplicative.toAdd (sgn (ibar ^ n)) = 0
        rw [map_zpow, show sgn ibar = 1 from by apply Multiplicative.toAdd.injective; exact hibar_sgn, one_zpow]; rfl
      rw [hjbar_sgn] at hs0; exact absurd hs0 (by decide)
    have hnorm : (Subgroup.zpowers iP).Normal := by
      have hidx2 : (Subgroup.zpowers iP).index = 2 := by
        have hm := Subgroup.card_mul_index (Subgroup.zpowers iP)
        have hc4 : Nat.card (Subgroup.zpowers iP) = 4 := by
          rw [Nat.card_zpowers]; change orderOf iP = 4; simpa [i] using hi_ord
        rw [hc4, Nat.card_eq_fintype_card, hP2_card] at hm; omega
      exact Subgroup.normal_of_index_eq_two hidx2
    have hmem : jP * iP * jP⁻¹ ∈ Subgroup.zpowers iP := hnorm.conj_mem iP (Subgroup.mem_zpowers iP) jP
    have hord_iP : orderOf iP = 4 := by simpa [i] using hi_ord
    have hcases : jP * iP * jP⁻¹ = iP ∨ jP * iP * jP⁻¹ = iP⁻¹ := by
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hm4 : iP ^ m = iP ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show iP ^ (4 : ℤ) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hord_iP, pow_orderOf_eq_one], one_zpow, one_mul]
      rw [hm4] at hm
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      have ho : orderOf (jP * iP * jP⁻¹) = 4 := by rw [orderOf_conj_eq, hord_iP]
      interval_cases (m % 4).toNat
      · rw [pow_zero] at hm; rw [← hm, orderOf_one] at ho; omega
      · left; rw [pow_one] at hm; exact hm.symm
      · exfalso
        have hsq : (iP ^ 2) ^ 2 = 1 := by rw [← pow_mul, show (2 * 2 : ℕ) = 4 by rfl, ← hord_iP, pow_orderOf_eq_one]
        have hd2 := orderOf_dvd_of_pow_eq_one hsq
        rw [hm, ho] at hd2; exact absurd hd2 (by decide)
      · right; rw [← hm]
        calc iP ^ 3 = iP ^ 4 * iP⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
        _ = iP⁻¹ := by rw [← hord_iP, pow_orderOf_eq_one, one_mul]
    rcases hcases with hcomm | hinv
    · exfalso
      have hc : Commute j i := by
        rw [commute_iff_eq]; have h1 : j * i * j⁻¹ = i := congrArg (fun u => u.1.1) hcomm
        calc j * i = (j * i * j⁻¹) * j := by group
        _ = i * j := by rw [h1]
      have hsq : (j * i⁻¹) ^ 2 = 1 := by
        rw [hc.inv_right.mul_pow, hj2, inv_pow, hi2, mul_inv_cancel]
      rcases huniq (j * i⁻¹) hsq with h1 | hz'
      · exact hj_not_i ⟨1, by dsimp only; rw [zpow_one]; exact Subtype.ext (Subtype.ext (mul_inv_eq_one.mp h1).symm)⟩
      · exact hj_not_i ⟨3, Subtype.ext (Subtype.ext (by
          change i ^ (3 : ℤ) = j
          have h1 : j = z * i := by calc j = (j * i⁻¹) * i := by group
            _ = z * i := by rw [hz']
          rw [h1, ← hi2, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]))⟩
    · exact congrArg (fun u => u.1.1) hinv
  have hP2_cop : Nat.Coprime (Fintype.card P2) (Fintype.card K_My) := by
    have hK_My_pg : IsPGroup 3 K_My := fun ⟨m, hm⟩ => by
      obtain ⟨s, hs⟩ := hK ⟨m.1, hm⟩; exact ⟨s, Subtype.ext (Subtype.ext (by change m.1 ^ (3 ^ s) = 1; exact congrArg Subtype.val hs))⟩
    obtain ⟨s, hs⟩ := hK_My_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hs
    rw [hP2_card, hs, show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (by decide : Nat.Coprime 2 3).pow 3 s
  let ker_K : Subgroup K_My := kerW.subgroupOf K_My
  have hker_K_norm : ker_K.Normal := inferInstance
  let φP2 : P2 →* MulAut K_My :=
    { toFun := fun q =>
        { toFun := fun k => ⟨q.1 * k.1 * q.1⁻¹, (Op_normal 3).conj_mem k.1.1 k.2 q.1.1⟩
          invFun := fun k => ⟨q.1⁻¹ * k.1 * q.1, by have h := (Op_normal 3).conj_mem k.1.1 k.2 q.1.1⁻¹; rwa [inv_inv] at h⟩
          left_inv := fun k => Subtype.ext (by group)
          right_inv := fun k => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change q.1 * (a.1 * b.1) * q.1⁻¹ = (q.1 * a.1 * q.1⁻¹) * (q.1 * b.1 * q.1⁻¹); group) }
      map_one' := by ext k; simp
      map_mul' := fun a b => by
        apply MulEquiv.ext; intro k; apply Subtype.ext; apply Subtype.ext
        change (a.1.1 * b.1.1) * k.1.1 * (a.1.1 * b.1.1)⁻¹ = a.1.1 * (b.1.1 * k.1.1 * b.1.1⁻¹) * a.1.1⁻¹; group }
  obtain ⟨c_raw, hc_raw_K, hc_raw_eq⟩ := cbar.2
  have hc_fix_mod : ∀ q : P2, φP2 q ⟨c_raw, hc_raw_K⟩ * (⟨c_raw, hc_raw_K⟩ : K_My)⁻¹ ∈ ker_K := by
    intro q
    change q.1 * c_raw * q.1⁻¹ * c_raw⁻¹ ∈ kerW
    rw [← mk'_eq_one_iff kerW, map_mul, map_mul, map_mul, map_inv, map_inv, hc_raw_eq, hcbar_cent, mul_inv_cancel]
  obtain ⟨cK, hcK_fix, hcK_mod⟩ :=
    coprime_fixed_lift_solvable (Fintype.card ker_K) K_My ker_K rfl hP2_cop φP2
      (fun q n hn => (inferInstance : kerW.Normal).conj_mem n.1 hn q.1)
      ⟨c_raw, hc_raw_K⟩ hc_fix_mod
  let c : H := cK.1.1
  have hcK_mem : c ∈ K := cK.2
  have hc_comm_y : Commute c y := hKMy_comm c hcK_mem cK.1.2
  have hi_c : i * c * i⁻¹ = c := congrArg (fun x => x.1.1) (hcK_fix iP)
  have hj_c : j * c * j⁻¹ = c := congrArg (fun x => x.1.1) (hcK_fix jP)
  have hc_act : ∀ v ∈ Wy, ρ c v = (3 : ZMod 13) • v := by
    intro v hv
    have hsame : QuotientGroup.mk' kerW cK.1 = cbar.1 := by
      rw [← hc_raw_eq]; apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul]; exact (mk'_eq_one_iff kerW _).mpr hcK_mod
    have h1 : ρbar cbar.1 ⟨v, hv⟩ = (3 : ZMod 13) • ⟨v, hv⟩ := hcbar3 ⟨v, hv⟩
    rw [← hsame] at h1
    exact congrArg Subtype.val h1
  have hiP_cent_Ky : ∀ k : Ky, QuotientGroup.mk' kerW iP.1 * k.1 * (QuotientGroup.mk' kerW iP.1)⁻¹ = k.1 := by
    intro k
    let qi := QuotientGroup.mk' kerW iP.1
    have hqi2_cent : qi ^ 2 * k.1 * (qi ^ 2)⁻¹ = k.1 := by
      apply hρbar_inj; apply LinearEquiv.ext; intro w
      have hneg : ∀ w' : Wy, ρbar (qi ^ 2) w' = -w' := fun w' => Subtype.ext (by
        rw [← map_pow]; change ρ (i ^ 2) w'.1 = -w'.1; rw [hi2, hρz])
      have hneg_inv : ∀ w' : Wy, ρbar (qi ^ 2)⁻¹ w' = -w' := fun w' => by
        have h1 := hneg (ρbar (qi ^ 2)⁻¹ w')
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, linearEquiv_one_apply] at h1
        exact neg_eq_iff_eq_neg.mp h1.symm
      change (ρbar (qi ^ 2 * k.1 * (qi ^ 2)⁻¹)) w = (ρbar k.1) w
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hneg_inv, map_neg, hneg, neg_neg]
    have hmodC := hsgn_spec ibar qi (congrArg Subtype.val hiP) k
    rw [hibar_sgn] at hmodC; simp only [↓reduceIte] at hmodC
    let c0 : Ky := ⟨qi * k.1 * qi⁻¹, hKy_norm.conj_mem k.1 k.2 qi⟩ * k⁻¹
    have hc0C : c0 ∈ Cbar := (mk'_eq_one_iff Cbar _).mp (by
      change QuotientGroup.mk' Cbar (⟨_, _⟩ * k⁻¹) = 1; rw [map_mul, map_inv, hmodC, mul_inv_cancel])
    have hc0_fix : qi * c0.1 * qi⁻¹ = c0.1 := by
      rcases Subgroup.mem_zpowers_iff.mp hc0C with ⟨n, hn⟩
      have hc0_eq : c0.1 = cbar.1 ^ n := by have := congrArg Subtype.val hn; simpa using this.symm
      rw [hc0_eq, conj_zpow qi, hcbar_cent qi]
    have hstep : qi * k.1 * qi⁻¹ = c0.1 * k.1 := by dsimp [c0]; group
    have hsq_act : qi ^ 2 * k.1 * (qi ^ 2)⁻¹ = c0.1 ^ 2 * k.1 := by
      rw [sq]
      calc qi * qi * k.1 * (qi * qi)⁻¹ = qi * (qi * k.1 * qi⁻¹) * qi⁻¹ := by group
      _ = qi * (c0.1 * k.1) * qi⁻¹ := by rw [hstep]
      _ = (qi * c0.1 * qi⁻¹) * (qi * k.1 * qi⁻¹) := by group
      _ = c0.1 * (c0.1 * k.1) := by rw [hc0_fix, hstep]
      _ = c0.1 ^ 2 * k.1 := by rw [sq]; group
    have hc02 : c0.1 ^ 2 = 1 := mul_right_cancel ((hsq_act.symm.trans hqi2_cent).trans (one_mul k.1).symm)
    obtain ⟨s, hs⟩ := hKy_pg c0
    have hc01 : c0.1 = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      ((by decide : Nat.Coprime 2 3).pow_right s)
      (orderOf_dvd_of_pow_eq_one hc02) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs)))
    rw [hstep, hc01, one_mul]
  have hex_u0 : ∃ u0 : K_My, (⟨QuotientGroup.mk' kerW u0.1, ⟨u0.1, u0.2, rfl⟩⟩ : Ky) ∉ Cbar := by
    by_contra hall; push Not at hall
    have hC_top : Cbar = ⊤ := by
      rw [Subgroup.eq_top_iff']; rintro ⟨_, ⟨m, hm, rfl⟩⟩; exact hall ⟨m, hm⟩
    have hc3 : Nat.card Cbar = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3]
    rw [hC_top, Subgroup.card_top, Nat.card_eq_fintype_card, hKy_card9] at hc3; omega
  obtain ⟨u0, hu0_notC⟩ := hex_u0
  let Qi : Subgroup P2 := Subgroup.zpowers iP
  have hQi_cop : Nat.Coprime (Fintype.card Qi) (Fintype.card K_My) := by
    have hd : Fintype.card Qi ∣ Fintype.card P2 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card Qi
    exact Nat.Coprime.coprime_dvd_left hd hP2_cop
  have hu0_fix_mod : ∀ q : Qi, φP2 q.1 u0 * u0⁻¹ ∈ ker_K := by
    intro q
    rcases Subgroup.mem_zpowers_iff.mp q.2 with ⟨n, hn⟩
    have hiter : ∀ m : ℤ, (QuotientGroup.mk' kerW iP.1) ^ m * QuotientGroup.mk' kerW u0.1 *
        ((QuotientGroup.mk' kerW iP.1) ^ m)⁻¹ = QuotientGroup.mk' kerW u0.1 := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [zpow_add, zpow_one]
        calc (QuotientGroup.mk' kerW iP.1) ^ (m : ℤ) * QuotientGroup.mk' kerW iP.1 *
              QuotientGroup.mk' kerW u0.1 * ((QuotientGroup.mk' kerW iP.1) ^ (m : ℤ) * QuotientGroup.mk' kerW iP.1)⁻¹
            = (QuotientGroup.mk' kerW iP.1) ^ (m : ℤ) *
              (QuotientGroup.mk' kerW iP.1 * QuotientGroup.mk' kerW u0.1 * (QuotientGroup.mk' kerW iP.1)⁻¹) *
              ((QuotientGroup.mk' kerW iP.1) ^ (m : ℤ))⁻¹ := by group
        _ = QuotientGroup.mk' kerW u0.1 := by rw [hiP_cent_Ky ⟨_, ⟨u0.1, u0.2, rfl⟩⟩, ih]
      | pred m ih =>
        have hinv1 : (QuotientGroup.mk' kerW iP.1)⁻¹ * QuotientGroup.mk' kerW u0.1 * QuotientGroup.mk' kerW iP.1 =
            QuotientGroup.mk' kerW u0.1 := by
          calc (QuotientGroup.mk' kerW iP.1)⁻¹ * QuotientGroup.mk' kerW u0.1 * QuotientGroup.mk' kerW iP.1
              = (QuotientGroup.mk' kerW iP.1)⁻¹ * (QuotientGroup.mk' kerW iP.1 * QuotientGroup.mk' kerW u0.1 *
                  (QuotientGroup.mk' kerW iP.1)⁻¹) * QuotientGroup.mk' kerW iP.1 := by
                    rw [hiP_cent_Ky ⟨_, ⟨u0.1, u0.2, rfl⟩⟩]
          _ = QuotientGroup.mk' kerW u0.1 := by group
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
        calc (QuotientGroup.mk' kerW iP.1) ^ (-(m : ℤ)) * (QuotientGroup.mk' kerW iP.1)⁻¹ *
              QuotientGroup.mk' kerW u0.1 * ((QuotientGroup.mk' kerW iP.1) ^ (-(m : ℤ)) * (QuotientGroup.mk' kerW iP.1)⁻¹)⁻¹
            = (QuotientGroup.mk' kerW iP.1) ^ (-(m : ℤ)) *
              ((QuotientGroup.mk' kerW iP.1)⁻¹ * QuotientGroup.mk' kerW u0.1 * QuotientGroup.mk' kerW iP.1) *
              ((QuotientGroup.mk' kerW iP.1) ^ (-(m : ℤ)))⁻¹ := by group
        _ = QuotientGroup.mk' kerW u0.1 := by rw [hinv1, ih]
    change q.1.1 * u0.1 * q.1.1⁻¹ * u0.1⁻¹ ∈ kerW
    rw [← mk'_eq_one_iff kerW, map_mul, map_mul, map_mul, map_inv, map_inv]
    have hq_eq : QuotientGroup.mk' kerW q.1.1 = (QuotientGroup.mk' kerW iP.1) ^ n := by
      have : q.1 = iP ^ n := hn.symm
      rw [this]; change QuotientGroup.mk' kerW (iP.1 ^ n) = _; rw [map_zpow]
    rw [hq_eq, hiter n, mul_inv_cancel]
  obtain ⟨u1, hu1_fix, hu1_mod⟩ :=
    coprime_fixed_lift_solvable (Fintype.card ker_K) K_My ker_K rfl hQi_cop (φP2.comp Qi.subtype)
      (fun q n hn => (inferInstance : kerW.Normal).conj_mem n.1 hn q.1.1) u0 hu0_fix_mod
  let uK : K_My := u1 * (φP2 jP u1)⁻¹
  let u : H := uK.1.1
  have huK_mem : u ∈ K := uK.2
  have hu_comm_y : Commute u y := hKMy_comm u huK_mem uK.1.2
  have hi_u1 : i * u1.1.1 * i⁻¹ = u1.1.1 :=
    congrArg (fun x => x.1.1) (hu1_fix ⟨iP, Subgroup.mem_zpowers iP⟩)
  have hi_u : i * u * i⁻¹ = u := by
    have hi_inv_u1 : i⁻¹ * u1.1.1 * i = u1.1.1 := by
      calc i⁻¹ * u1.1.1 * i = i⁻¹ * (i * u1.1.1 * i⁻¹) * i := by rw [hi_u1]
      _ = u1.1.1 := by group
    have hi_ju1 : i * (j * u1.1.1 * j⁻¹) * i⁻¹ = j * u1.1.1 * j⁻¹ := by
      have hij : i * j = j * i⁻¹ := by
        calc i * j = j * (j⁻¹ * i * j) := by group
        _ = j * i⁻¹ := by
              have h1 : j⁻¹ * i * j = i⁻¹ := by
                have h2 := congrArg (fun x => j⁻¹ * x * j) hjij
                have h3 : j⁻¹ * (j * i * j⁻¹) * j = i := by group
                rw [h3] at h2
                calc j⁻¹ * i * j = j⁻¹ * (j * i⁻¹ * j⁻¹) * j := by
                      have hj2_c : j * i⁻¹ * j⁻¹ = i := by
                        rw [conj_inv j, hjij, inv_inv]
                      rw [hj2_c]
                _ = i⁻¹ := by group
              rw [h1]
      calc i * (j * u1.1.1 * j⁻¹) * i⁻¹ = (i * j) * u1.1.1 * (i * j)⁻¹ := by group
      _ = (j * i⁻¹) * u1.1.1 * (j * i⁻¹)⁻¹ := by rw [hij]
      _ = j * (i⁻¹ * u1.1.1 * i) * j⁻¹ := by group
      _ = j * u1.1.1 * j⁻¹ := by rw [hi_inv_u1]
    change i * (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹) * i⁻¹ = u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹
    calc i * (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹) * i⁻¹
        = (i * u1.1.1 * i⁻¹) * (i * (j * u1.1.1 * j⁻¹) * i⁻¹)⁻¹ := by group
    _ = u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹ := by rw [hi_u1, hi_ju1]
  have hj_u : j * u * j⁻¹ = u⁻¹ := by
    change j * (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹) * j⁻¹ = (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹)⁻¹
    have hj2_u1 : j * (j * u1.1.1 * j⁻¹) * j⁻¹ = u1.1.1 := by
      calc j * (j * u1.1.1 * j⁻¹) * j⁻¹ = j ^ 2 * u1.1.1 * (j ^ 2)⁻¹ := by rw [sq]; group
      _ = z * u1.1.1 * z⁻¹ := by rw [hj2]
      _ = u1.1.1 := by rw [← hz_cent u1.1.1]; group
    calc j * (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹) * j⁻¹
        = (j * u1.1.1 * j⁻¹) * (j * (j * u1.1.1 * j⁻¹) * j⁻¹)⁻¹ := by group
    _ = (j * u1.1.1 * j⁻¹) * u1.1.1⁻¹ := by rw [hj2_u1]
    _ = (u1.1.1 * (j * u1.1.1 * j⁻¹)⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
  let ubar : Ky := ⟨QuotientGroup.mk' kerW uK.1, ⟨uK.1, uK.2, rfl⟩⟩
  have hubar_notC : ubar ∉ Cbar := by
    let u1bar : Ky := ⟨QuotientGroup.mk' kerW u1.1, ⟨u1.1, u1.2, rfl⟩⟩
    have hu1_eq_u0 : u1bar = ⟨QuotientGroup.mk' kerW u0.1, ⟨u0.1, u0.2, rfl⟩⟩ := Subtype.ext (by
      apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul]; exact (mk'_eq_one_iff kerW _).mpr hu1_mod)
    have hu1_notC : u1bar ∉ Cbar := hu1_eq_u0.symm ▸ hu0_notC
    have hju1_mod : QuotientGroup.mk' Cbar (⟨QuotientGroup.mk' kerW (φP2 jP u1).1, ⟨(φP2 jP u1).1, (φP2 jP u1).2, rfl⟩⟩ : Ky) =
        (QuotientGroup.mk' Cbar u1bar)⁻¹ := by
      have h1 := hsgn_spec jbar (QuotientGroup.mk' kerW jP.1) (congrArg Subtype.val hjP) u1bar
      rw [hjbar_sgn] at h1; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h1
      have hsame : (⟨QuotientGroup.mk' kerW (φP2 jP u1).1, ⟨(φP2 jP u1).1, (φP2 jP u1).2, rfl⟩⟩ : Ky) =
          ⟨QuotientGroup.mk' kerW jP.1 * u1bar.1 * (QuotientGroup.mk' kerW jP.1)⁻¹,
            hKy_norm.conj_mem u1bar.1 u1bar.2 (QuotientGroup.mk' kerW jP.1)⟩ := Subtype.ext (by
        change QuotientGroup.mk' kerW (jP.1 * u1.1 * jP.1⁻¹) =
          QuotientGroup.mk' kerW jP.1 * QuotientGroup.mk' kerW u1.1 * (QuotientGroup.mk' kerW jP.1)⁻¹
        rw [map_mul, map_mul, map_inv])
      rw [hsame]; exact h1
    have hubar_mod : QuotientGroup.mk' Cbar ubar = (QuotientGroup.mk' Cbar u1bar) ^ 2 := by
      have hu_prod : ubar = u1bar * (⟨QuotientGroup.mk' kerW (φP2 jP u1).1, ⟨(φP2 jP u1).1, (φP2 jP u1).2, rfl⟩⟩ : Ky)⁻¹ :=
        Subtype.ext (by
          change QuotientGroup.mk' kerW (u1.1 * (φP2 jP u1).1⁻¹) =
            QuotientGroup.mk' kerW u1.1 * (QuotientGroup.mk' kerW (φP2 jP u1).1)⁻¹
          rw [map_mul, map_inv])
      rw [hu_prod, map_mul, map_inv, hju1_mod, inv_inv, sq]
    intro hC
    have hsq1 : (QuotientGroup.mk' Cbar u1bar) ^ 2 = 1 := by
      rw [← hubar_mod]; exact (mk'_eq_one_iff Cbar ubar).mpr hC
    have hcard_q : Fintype.card (Ky ⧸ Cbar) = 3 := by
      have hm := Subgroup.card_mul_index Cbar
      have hc : Nat.card Cbar = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hcbar_ord3]
      rw [hc, Nat.card_eq_fintype_card, hKy_card9, Subgroup.index_eq_card] at hm; rw [← Nat.card_eq_fintype_card]; omega
    have h3 : (QuotientGroup.mk' Cbar u1bar) ^ 3 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Cbar u1bar); rwa [hcard_q] at hd)
    have h1 : QuotientGroup.mk' Cbar u1bar = 1 := by
      calc QuotientGroup.mk' Cbar u1bar =
          (QuotientGroup.mk' Cbar u1bar) ^ 3 * ((QuotientGroup.mk' Cbar u1bar) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, hsq1]; group
    exact hu1_notC ((mk'_eq_one_iff Cbar u1bar).mp h1)
  have hiW_sq : ∀ w : Wy, ρW ⟨i, hiMy⟩ (ρW ⟨i, hiMy⟩ w) = -w := fun w => Subtype.ext (by
    change ρ i (ρ i w.1) = -w.1; rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hi2, hρz])
  have hjW_anti : ∀ w : Wy, ρW ⟨j, hjMy⟩ (ρW ⟨i, hiMy⟩ w) = -(ρW ⟨i, hiMy⟩ (ρW ⟨j, hjMy⟩ w)) := fun w => Subtype.ext (by
    change ρ j (ρ i w.1) = -(ρ i (ρ j w.1))
    have h1 : j * i = z * i * j := by
      calc j * i = (j * i * j⁻¹) * j := by group
      _ = i⁻¹ * j := by rw [hjij]
      _ = i⁻¹ * i ^ 2 * z * j := by rw [hi2, mul_assoc i⁻¹ z z, ← sq z, hz2, mul_one]
      _ = z * i * j := by rw [sq, ← mul_assoc i⁻¹ i i, inv_mul_cancel, one_mul, hz_cent i]
    rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz])
  let E5i : Submodule (ZMod 13) Wy := LinearMap.ker ((ρW ⟨i, hiMy⟩).toLinearMap - (5 : ZMod 13) • 1)
  have hE5i_dim : Module.finrank (ZMod 13) E5i = 1 := by
    have h2 := half_dim_eigenspace_of_anti_comm (ρW ⟨i, hiMy⟩) (ρW ⟨j, hjMy⟩) hiW_sq hjW_anti
    change 2 * Module.finrank (ZMod 13) E5i = Module.finrank (ZMod 13) Wy at h2
    omega
  have hE5i_nt : ∃ w : E5i, w ≠ 0 := by
    have hc : Fintype.card E5i = 13 := by rw [card_eq_prime_pow_finrank (p := 13), hE5i_dim, pow_one]
    have hnt : Nontrivial E5i := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne 0
  obtain ⟨w5, hw5_ne⟩ := hE5i_nt
  have hw5_i : ρ i w5.1.1 = (5 : ZMod 13) • w5.1.1 :=
    congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp w5.2))
  have hu_stab_E5i : ρW uK.1 w5.1 ∈ E5i := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    apply Subtype.ext; change ρ i (ρ u w5.1.1) = (5 : ZMod 13) • ρ u w5.1.1
    have hiu : i * u = u * i := by calc i * u = (i * u * i⁻¹) * i := by group
      _ = u * i := by rw [hi_u]
    calc ρ i (ρ u w5.1.1) = ρ (i * u) w5.1.1 := by simp
    _ = ρ (u * i) w5.1.1 := by rw [hiu]
    _ = ρ u (ρ i w5.1.1) := by simp
    _ = ρ u ((5 : ZMod 13) • w5.1.1) := by rw [hw5_i]
    _ = (5 : ZMod 13) • ρ u w5.1.1 := map_smul _ _ _
  have hspan_w5 : Submodule.span (ZMod 13) ({w5} : Set E5i) = ⊤ := by
    have hdim_span : Module.finrank (ZMod 13) (Submodule.span (ZMod 13) ({w5} : Set E5i)) = 1 :=
      finrank_span_singleton hw5_ne
    exact Submodule.eq_top_of_finrank_eq (hdim_span.trans hE5i_dim.symm)
  have hmem_sp : (⟨ρW uK.1 w5.1, hu_stab_E5i⟩ : E5i) ∈ Submodule.span (ZMod 13) ({w5} : Set E5i) := by
    rw [hspan_w5]; exact Submodule.mem_top
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hmem_sp
  have hlam_eq : ρ u w5.1.1 = lam • w5.1.1 := congrArg (fun x : E5i => x.1.1) hlam.symm
  have hlam3 : lam ^ 3 = 1 := by
    obtain ⟨s, hs⟩ := hK ⟨u, huK_mem⟩
    have hu_pow : u ^ (3 ^ s) = 1 := congrArg Subtype.val hs
    have hiter : ∀ n : ℕ, ρ (u ^ n) w5.1.1 = lam ^ n • w5.1.1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', map_mul, LinearEquiv.mul_apply, ih, map_smul, hlam_eq, smul_smul, mul_comm, ← pow_succ']
    have h1 := hiter (3 ^ s)
    rw [hu_pow, map_one] at h1
    change w5.1.1 = lam ^ (3 ^ s) • w5.1.1 at h1
    have hlam_s : lam ^ (3 ^ s) = 1 := by
      have h0 : (lam ^ (3 ^ s) - 1) • w5.1.1 = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      rcases smul_eq_zero.mp h0 with h | hw0
      · exact sub_eq_zero.mp h
      · exact absurd (Subtype.ext (Subtype.ext hw0)) hw5_ne
    have hlam_ne0 : lam ≠ 0 := fun h0 => by
      by_cases hs0 : s = 0
      · rw [hs0, pow_zero, pow_one] at hlam_s; rw [h0] at hlam_s; exact absurd hlam_s (by decide)
      · rw [h0, zero_pow (by positivity)] at hlam_s; exact absurd hlam_s (by decide)
    have hlam12 : lam ^ 12 = 1 := by
      have hcheck : ∀ x : ZMod 13, x ≠ 0 → x ^ 12 = 1 := by decide
      exact hcheck lam hlam_ne0
    have h3 : ∀ x : ZMod 13, x ^ 12 = 1 → (x ^ 3 = 1 ∨ x ^ 4 = 1 ∨ x ^ 6 = 1 ∨ x ^ 12 = 1) := by decide
    have hcheck3 : ∀ x : ZMod 13, x ≠ 0 → x ^ 3 ≠ 1 → ∀ k : ℕ, x ^ (3 ^ k) ≠ 1 := by
      intro x hx0 hx3 k
      have hne1 : ∀ m : ℕ, x ^ (3 ^ m) = x ∨ x ^ (3 ^ m) = x ^ 3 ∨ x ^ (3 ^ m) = x ^ 9 := fun m => by
        induction m with
        | zero => left; simp
        | succ m ih =>
          rw [pow_succ, pow_mul]
          rcases ih with h | h | h
          · rw [h]; right; left; rfl
          · rw [h, ← pow_mul]; right; right; rfl
          · rw [h, ← pow_mul]
            have h27 : x ^ 27 = x ^ 3 := by
              have h12 : x ^ 12 = 1 := (by decide : ∀ y : ZMod 13, y ≠ 0 → y ^ 12 = 1) x hx0
              calc x ^ 27 = (x ^ 12) ^ 2 * x ^ 3 := by rw [← pow_mul, ← pow_add]
              _ = x ^ 3 := by rw [h12, one_pow, one_mul]
            right; left; exact h27
      have hbad : ∀ y : ZMod 13, y ≠ 0 → y ^ 3 ≠ 1 → y ≠ 1 ∧ y ^ 3 ≠ 1 ∧ y ^ 9 ≠ 1 := by decide
      rcases hne1 k with h | h | h
      · rw [h]; exact (hbad x hx0 hx3).1
      · rw [h]; exact (hbad x hx0 hx3).2.1
      · rw [h]; exact (hbad x hx0 hx3).2.2
    by_contra hne3
    exact hcheck3 lam hlam_ne0 hne3 s hlam_s
  have hu_jw5 : ρ u (ρ j w5.1.1) = lam⁻¹ • (ρ j w5.1.1) := by
    have hju : u * j = j * u⁻¹ := by
      calc u * j = j * (j⁻¹ * u * j) := by group
      _ = j * u⁻¹ := by
            have h1 : j⁻¹ * u * j = u⁻¹ := by
              have h2 := hj_u
              calc j⁻¹ * u * j = j⁻¹ * (j * u⁻¹ * j⁻¹) * j := by
                    have h3 : j * u⁻¹ * j⁻¹ = u := by rw [conj_inv j, hj_u, inv_inv]
                    rw [h3]
              _ = u⁻¹ := by group
            rw [h1]
    have huinv_w5 : ρ u⁻¹ w5.1.1 = lam⁻¹ • w5.1.1 := by
      have hne0 : lam ≠ 0 := fun h0 => by rw [h0] at hlam3; exact absurd hlam3 (by decide)
      have h1 := congrArg (ρ u⁻¹) hlam_eq
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h1
      have h2 := congrArg (fun v : V => lam⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ hne0, one_smul] at h2
      exact h2.symm
    calc ρ u (ρ j w5.1.1) = ρ (u * j) w5.1.1 := by simp
    _ = ρ (j * u⁻¹) w5.1.1 := by rw [hju]
    _ = ρ j (ρ u⁻¹ w5.1.1) := by simp
    _ = ρ j (lam⁻¹ • w5.1.1) := by rw [huinv_w5]
    _ = lam⁻¹ • ρ j w5.1.1 := map_smul _ _ _
  let E8i : Submodule (ZMod 13) Wy := LinearMap.ker ((ρW ⟨i, hiMy⟩).toLinearMap - (8 : ZMod 13) • 1)
  have hjw5_in_E8 : ρW ⟨j, hjMy⟩ w5.1 ∈ E8i := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    have hanti := hjW_anti w5.1
    have hw5_iW : ρW ⟨i, hiMy⟩ w5.1 = (5 : ZMod 13) • w5.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp w5.2)
    rw [hw5_iW, map_smul] at hanti
    have h1' : ρW ⟨i, hiMy⟩ (ρW ⟨j, hjMy⟩ w5.1) = -((5 : ZMod 13) • ρW ⟨j, hjMy⟩ w5.1) := by
      rw [← neg_eq_iff_eq_neg]; exact hanti.symm
    change ρW ⟨i, hiMy⟩ (ρW ⟨j, hjMy⟩ w5.1) = (8 : ZMod 13) • ρW ⟨j, hjMy⟩ w5.1
    rw [h1', ← neg_smul]; congr 1
  have hjw5_ne0 : (⟨ρW ⟨j, hjMy⟩ w5.1, hjw5_in_E8⟩ : E8i) ≠ 0 := fun h => by
    have h1' : ρW ⟨j, hjMy⟩ w5.1 = 0 := congrArg Subtype.val h
    exact hw5_ne (Subtype.ext ((ρW ⟨j, hjMy⟩).injective (h1'.trans (map_zero _).symm)))
  have hE8_dim : Module.finrank (ZMod 13) E8i = 1 := by
    have hcompl := eigenspace_decomp_of_sq_neg_one_ZMod13 (ρW ⟨i, hiMy⟩) hiW_sq
    have hs := hcompl.2.2
    change Module.finrank (ZMod 13) E5i + Module.finrank (ZMod 13) E8i = Module.finrank (ZMod 13) Wy at hs
    omega
  have hspan_jw5 : Submodule.span (ZMod 13) ({⟨ρW ⟨j, hjMy⟩ w5.1, hjw5_in_E8⟩} : Set E8i) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hjw5_ne0).trans hE8_dim.symm)
  have hWy_decomp : ∀ v ∈ Wy, ∃ a5 a8 : ZMod 13, v = a5 • w5.1.1 + a8 • ρ j w5.1.1 := by
    intro v hv
    have hdecomp := (eigenspace_decomp_of_sq_neg_one_ZMod13 (ρW ⟨i, hiMy⟩) hiW_sq).1
    have hv_sup : (⟨v, hv⟩ : Wy) ∈ LinearMap.ker ((ρW ⟨i, hiMy⟩).toLinearMap - (5 : ZMod 13) • LinearMap.id) ⊔
        LinearMap.ker ((ρW ⟨i, hiMy⟩).toLinearMap - (8 : ZMod 13) • LinearMap.id) := by
      rw [hdecomp]; trivial
    rcases Submodule.mem_sup.mp hv_sup with ⟨v5, hv5, v8, hv8, hsum⟩
    change v5 ∈ E5i at hv5; change v8 ∈ E8i at hv8
    have hv_eq : v = v5.1 + v8.1 := congrArg Subtype.val hsum.symm
    have hmem5 : (⟨v5, hv5⟩ : E5i) ∈ Submodule.span (ZMod 13) ({w5} : Set E5i) := by
      rw [hspan_w5]; exact Submodule.mem_top
    obtain ⟨a5, ha5⟩ := Submodule.mem_span_singleton.mp hmem5
    have hmem8 : (⟨v8, hv8⟩ : E8i) ∈ Submodule.span (ZMod 13) ({⟨ρW ⟨j, hjMy⟩ w5.1, hjw5_in_E8⟩} : Set E8i) := by
      rw [hspan_jw5]; exact Submodule.mem_top
    obtain ⟨a8, ha8⟩ := Submodule.mem_span_singleton.mp hmem8
    exact ⟨a5, a8, by rw [hv_eq, congrArg (fun x : E5i => x.1.1) ha5.symm, congrArg (fun x : E8i => x.1.1) ha8.symm]; rfl⟩
  have hu3_Wy : ∀ v ∈ Wy, ρ (u ^ 3) v = v := by
    intro v hv
    obtain ⟨a5, a8, rfl⟩ := hWy_decomp v hv
    have hu3_w5 : ρ (u ^ 3) w5.1.1 = w5.1.1 := by
      rw [pow_succ, pow_succ, pow_one, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        hlam_eq, map_smul, map_smul, hlam_eq, map_smul, hlam_eq, smul_smul, smul_smul,
        show lam * lam * lam = lam ^ 3 by ring, hlam3, one_smul]
    have hu3_jw5 : ρ (u ^ 3) (ρ j w5.1.1) = ρ j w5.1.1 := by
      have hlam_inv3 : (lam⁻¹) ^ 3 = 1 := by rw [inv_pow, hlam3, inv_one]
      rw [pow_succ, pow_succ, pow_one, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        hu_jw5, map_smul, map_smul, hu_jw5, map_smul, hu_jw5, smul_smul, smul_smul,
        show lam⁻¹ * lam⁻¹ * lam⁻¹ = (lam⁻¹) ^ 3 by ring, hlam_inv3, one_smul]
    rw [map_add, map_smul, map_smul, hu3_w5, hu3_jw5]
  have hlam_ne1 : lam ≠ 1 := by
    intro h1
    have hu_triv : uK.1 ∈ kerW := by
      rw [MonoidHom.mem_ker]; apply LinearEquiv.ext; rintro ⟨v, hv⟩
      apply Subtype.ext; change ρ u v = v
      obtain ⟨a5, a8, rfl⟩ := hWy_decomp v hv
      rw [map_add, map_smul, map_smul, hlam_eq, hu_jw5, h1, inv_one, one_smul, one_smul]
    have hubar1 : ubar = 1 := Subtype.ext ((mk'_eq_one_iff kerW uK.1).mpr hu_triv)
    exact hubar_notC (hubar1.symm ▸ Cbar.one_mem)
  have hlam_39 : lam = 3 ∨ lam = 9 := by
    have hcheck : ∀ x : ZMod 13, x ^ 3 = 1 → x ≠ 1 → x = 3 ∨ x = 9 := by decide
    exact hcheck lam hlam3 hlam_ne1
  have hi_cent_CK_Wy : ∀ k ∈ K, Commute k y → ∀ v ∈ Wy, ρ (i * k * i⁻¹) v = ρ k v := by
    intro k hkK hky v hv
    have hkMy : k ∈ My := Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) fun w hw => by
      rcases Subgroup.mem_zpowers_iff.mp hw with ⟨n, rfl⟩
      exact ⟨n, by dsimp only; rw [(hky.zpow_right n).eq]; group⟩
    have h1 := hiP_cent_Ky ⟨QuotientGroup.mk' kerW ⟨k, hkMy⟩, ⟨⟨k, hkMy⟩, hkK, rfl⟩⟩
    have h2 : ρbar (QuotientGroup.mk' kerW iP.1 * QuotientGroup.mk' kerW ⟨k, hkMy⟩ *
        (QuotientGroup.mk' kerW iP.1)⁻¹) ⟨v, hv⟩ = ρbar (QuotientGroup.mk' kerW ⟨k, hkMy⟩) ⟨v, hv⟩ := by
      rw [h1]
    exact congrArg Subtype.val h2
  exact ⟨hdim_Wy_2, hCK_comm_Wy, ⟨i, j, c, u, hiMy, hjMy, hi_ord, hj_ord, hi2, hj2, hjij,
    hcK_mem, hc_comm_y, hi_c, hj_c, hc_act, huK_mem, hu_comm_y, hi_u, hj_u, hu3_Wy, hi_cent_CK_Wy,
    ⟨w5.1.1, w5.1.2, fun h => hw5_ne (Subtype.ext (Subtype.ext h)), hw5_i,
      by rcases hlam_39 with rfl | rfl; exact Or.inl hlam_eq; exact Or.inr hlam_eq⟩⟩⟩

/-! ## Section 5: Unified Elimination of `Q_8`, `Q_16`, `SL_2(3)` via `Ω_1(Z(K))` Dichotomy -/

/-- **Elimination of the types `H ⧸ O_3(H) ∈ {Q_8, Q_16, SL_2(3)}`**:
Combines Section 4 (`mbar_M72_of_Q8_Q16_SL23`) with the dichotomy on `Ω = Ω_1(Z(K))`:
- **Case I (`∃ y ∈ Ω \ {1}` with `C_V(y) ≠ ⊥`)**: `K ≤ C_H(y)` ⇒ `K` acts trivially mod `ker_{W_y}`.
  - `Q_8 / SL_2(3)`: apply `exists_conj_mod12_of_SR` to `i * (c * u)` → the cases `k ∈ {5, 7, 11}` are impossible.
  - `Q_16`: `a ∉ M_y` forces `i = a^2` to invert `y`; pick `b' ∈ {j, i*j}` centralizing `y`,
    apply `exists_conj_mod12_of_SR` to `b' * (c * y)` → the cases `k ∈ {5, 7, 11}` are impossible.
- **Case II (`|Ω| = 3`, `Ω = ⟨z_3⟩`, `C_V(z_3) = ⊥`)**:
  - `K` non-cyclic ⇒ `noncyclic_abelian_normal_of_odd_pgroup` + `inf_center_ne_bot_of_isPGroup`
    yields `y_0 ∈ K \ Z(K)` of order `3` with `[K, y_0] = ⟨z_3⟩` and `[K : C_K(y_0)] = 3`.
  - Hence `dim V = 3 * dim C_V(y_0) = 6`.
  - `Q_16`: `even_finrank_of_sq_eq_5_ZMod13` forces `4 ∣ dim V = 6`, a contradiction.
  - `Q_8 / SL_2(3)`:
    - Subcase (a) (`Q` centralizes `z_3`): `V = E_3(z_3)` ⇒ `z_3 ∈ Z(H)` ⇒ `i * (z_3 * u)` forces
      `k % 12 = 11`, `k_x ∉ C_K(y_0)`, `u^3 = 1` on `V`, `[k_x, u] = z_3⁻¹`, so `w = u * y_0^s ∈ Ω \ ⟨z_3⟩`,
      contradicting `|Ω| = 3`.
    - Subcase (b) (`Q` does not centralize `z_3`, only `Q_8`): pick `i' ∈ Q` centralizing `z_3` and `j' ∈ Q`
      inverting `z_3`; apply `exists_conj_mod12_of_SR` to `i' * (c * z_3)`: `k = 5, 11` are impossible by odd order,
      and `k = 7` gives `w' = c * y_0^s ∈ Ω \ ⟨z_3⟩`, contradicting `|Ω| = 3`. -/
theorem kill_Q8_Q16_SL23 {H V : Type*} [Group H] [Fintype H] [Group.IsSolvable H]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hSR : IsSemiRational H)
    (ρ : H →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (hρz : ∀ v : V, ρ z v = -v)
    (hex_y : ∃ (y : H) (v : V), orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v)
    (hR39 : Order39RigidityHyp ρ)
    (hType :
      -- Case 2: `Q_8`
      (Fintype.card (H ⧸ Op H 3) = 8 ∧ ∃ i0 j0 : H ⧸ Op H 3, orderOf i0 = 4 ∧ orderOf j0 = 4 ∧
        i0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧ j0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧
        j0 * i0 * j0⁻¹ = i0⁻¹ ∧ j0 ∉ Subgroup.zpowers i0 ∧
        ∀ x : H ⧸ Op H 3, x ∈ Subgroup.zpowers i0 ∨ j0⁻¹ * x ∈ Subgroup.zpowers i0) ∨
      -- Case 3: `Q_16`
      (Fintype.card (H ⧸ Op H 3) = 16 ∧ ∃ a0 b0 : H ⧸ Op H 3, orderOf a0 = 8 ∧
        a0 ^ 4 = QuotientGroup.mk' (Op H 3) z ∧ b0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧
        b0 * a0 * b0⁻¹ = a0⁻¹ ∧ b0 ∉ Subgroup.zpowers a0 ∧
        ∀ x : H ⧸ Op H 3, x ∈ Subgroup.zpowers a0 ∨ b0⁻¹ * x ∈ Subgroup.zpowers a0) ∨
      -- Case 4: `SL_2(3)`
      (Fintype.card (H ⧸ Op H 3) = 24 ∧ ∃ (Q : Subgroup (H ⧸ Op H 3)) (i0 j0 c0 : H ⧸ Op H 3),
        Q.Normal ∧ Fintype.card Q = 8 ∧ i0 ∈ Q ∧ j0 ∈ Q ∧ orderOf i0 = 4 ∧ orderOf j0 = 4 ∧
        i0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧ j0 ^ 2 = QuotientGroup.mk' (Op H 3) z ∧
        j0 * i0 * j0⁻¹ = i0⁻¹ ∧ j0 ∉ Subgroup.zpowers i0 ∧
        (∀ x ∈ Q, x ∈ Subgroup.zpowers i0 ∨ j0⁻¹ * x ∈ Subgroup.zpowers i0) ∧
        orderOf c0 = 3 ∧ c0 * i0 * c0⁻¹ = j0 ∧ c0 * j0 * c0⁻¹ = i0 * j0)) : False := by
  let K := Op H 3
  have : K.Normal := Op_normal 3
  have hK : IsPGroup 3 K := Op_isPGroup 3
  let π := QuotientGroup.mk' K
  let zbar := π z
  have hz_cent : ∀ x : H, x * z = z * x := fun x => hfaith (by ext v; simp [hρz])
  have hzbar_ne1 : zbar ≠ 1 := by
    intro h1
    have hzK : z ∈ K := (mk'_eq_one_iff K z).mp h1
    obtain ⟨r, hr⟩ := hK ⟨z, hzK⟩
    have hz_ord : orderOf z = 2 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hz2) with h1' | h2
      · exact absurd (orderOf_eq_one_iff.mp h1') hz_ne1
      · exact h2
    have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
      (hz_ord ▸ dvd_rfl) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
    rw [hz_ord] at h1'; omega
  have hzbar2 : zbar ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  have hQ16_props : ∀ (hcard16 : Fintype.card (H ⧸ K) = 16) (a0 b0 : H ⧸ K),
      orderOf a0 = 8 → a0 ^ 4 = zbar → b0 ^ 2 = zbar → b0 * a0 * b0⁻¹ = a0⁻¹ →
      b0 ∉ Subgroup.zpowers a0 →
      (∀ x : H ⧸ K, x ∈ Subgroup.zpowers a0 ∨ b0⁻¹ * x ∈ Subgroup.zpowers a0) →
      -- (a) `C_{Q_16}(a0) = ⟨a0⟩` & `Cl(a0) ∩ ⟨a0⟩ = {a0, a0⁻¹}`
      (∀ q : H ⧸ K, q * a0 * q⁻¹ = a0 → q ∈ Subgroup.zpowers a0) ∧
      (∀ (q : H ⧸ K) (k : ℕ), q * a0 * q⁻¹ = a0 ^ k → k % 8 = 1 ∨ k % 8 = 7) ∧
      -- (b) `∀ x : H ⧸ K, x ∈ ⟨a0⟩ → orderOf x ≤ 8`, `x ∉ ⟨a0⟩ → orderOf x = 4 ∧ x^2 = zbar`
      (∀ x : H ⧸ K, x ∉ Subgroup.zpowers a0 → orderOf x = 4 ∧ x ^ 2 = zbar) ∧
      (∀ y ∈ K, orderOf y = 3 → (∃ v : V, v ≠ 0 ∧ ρ y v = v) →
        ∀ m ∈ Subgroup.normalizer (Subgroup.zpowers y), orderOf (π m) ≤ 4) := by
    intro hcard16 a0 b0 ha0_ord ha04 hb02 hb0a0 hb0_not hQ16_cosets
    have hC_a0 : ∀ q : H ⧸ K, q * a0 * q⁻¹ = a0 → q ∈ Subgroup.zpowers a0 := by
      intro q hqa
      rcases hQ16_cosets q with h | h
      · exact h
      · exfalso
        rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
        have hq_eq : q = b0 * a0 ^ m := by calc q = b0 * (b0⁻¹ * q) := by group
          _ = b0 * a0 ^ m := by rw [← hm]
        have hinv : q * a0 * q⁻¹ = a0⁻¹ := by
          rw [hq_eq]; calc b0 * a0 ^ m * a0 * (b0 * a0 ^ m)⁻¹ = b0 * (a0 ^ m * a0 * (a0 ^ m)⁻¹) * b0⁻¹ := by group
          _ = b0 * a0 * b0⁻¹ := by congr 2; group
          _ = a0⁻¹ := hb0a0
        have ha2 : a0 ^ 2 = 1 := by
          have : a0 = a0⁻¹ := hqa.symm.trans hinv
          rw [sq]; calc a0 * a0 = a0 * a0⁻¹ := by rw [← this]
          _ = 1 := mul_inv_cancel a0
        have hd := orderOf_dvd_of_pow_eq_one ha2; rw [ha0_ord] at hd; exact absurd hd (by decide)
    have hCl_a0 : ∀ (q : H ⧸ K) (k : ℕ), q * a0 * q⁻¹ = a0 ^ k → k % 8 = 1 ∨ k % 8 = 7 := by
      intro q k hqk
      have hconj : q * a0 * q⁻¹ = a0 ∨ q * a0 * q⁻¹ = a0⁻¹ := by
        rcases hQ16_cosets q with h | h
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩; left; group
        · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
          have hq_eq : q = b0 * a0 ^ m := by calc q = b0 * (b0⁻¹ * q) := by group
            _ = b0 * a0 ^ m := by rw [← hm]
          right; rw [hq_eq]
          calc b0 * a0 ^ m * a0 * (b0 * a0 ^ m)⁻¹ = b0 * (a0 ^ m * a0 * (a0 ^ m)⁻¹) * b0⁻¹ := by group
          _ = b0 * a0 * b0⁻¹ := by congr 2; group
          _ = a0⁻¹ := hb0a0
      rcases hconj with h1 | hinv
      · left; have hmod := pow_inj_mod.mp ((hqk.symm.trans h1).trans (pow_one a0).symm)
        rwa [ha0_ord] at hmod
      · right
        have ha7 : a0⁻¹ = a0 ^ 7 := by
          calc a0⁻¹ = a0⁻¹ * a0 ^ 8 := by rw [← ha0_ord, pow_orderOf_eq_one, mul_one]
          _ = a0 ^ 7 := by rw [show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one]; group
        have hmod := pow_inj_mod.mp ((hqk.symm.trans hinv).trans ha7)
        rwa [ha0_ord] at hmod
    have hout_ord4 : ∀ x : H ⧸ K, x ∉ Subgroup.zpowers a0 → orderOf x = 4 ∧ x ^ 2 = zbar := by
      intro x hx
      rcases (hQ16_cosets x).resolve_left hx with h
      rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
      have hx_eq : x = b0 * a0 ^ m := by calc x = b0 * (b0⁻¹ * x) := by group
        _ = b0 * a0 ^ m := by rw [← hm]
      have hsq : x ^ 2 = zbar := by
        rw [hx_eq, sq]
        have hbm : b0 * a0 ^ m * b0⁻¹ = (a0 ^ m)⁻¹ := by
          rw [conj_zpow b0, hb0a0, inv_zpow]
        calc b0 * a0 ^ m * (b0 * a0 ^ m) = (b0 * a0 ^ m * b0⁻¹) * b0 ^ 2 * a0 ^ m := by group
        _ = (a0 ^ m)⁻¹ * zbar * a0 ^ m := by rw [hbm, hb02]
        _ = (a0 ^ m)⁻¹ * a0 ^ 4 * a0 ^ m := by rw [ha04]
        _ = a0 ^ 4 := by rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; omega
        _ = zbar := ha04
      have h4 : x ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hzbar2]
      have hd4 := orderOf_dvd_of_pow_eq_one h4
      have hle4 := Nat.le_of_dvd (by omega) hd4; have hpos := orderOf_pos x
      refine ⟨?_, hsq⟩
      by_contra hne4
      have hd2 : orderOf x ∣ 2 := by
        rcases (show orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd4; exact absurd hd4 (by decide)
      exact hzbar_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hMy_le4 : ∀ y ∈ K, orderOf y = 3 → (∃ v : V, v ≠ 0 ∧ ρ y v = v) →
        ∀ m ∈ Subgroup.normalizer (Subgroup.zpowers y), orderOf (π m) ≤ 4 := by
      intro y hyK hy3 ⟨v0, hv0, hyv0⟩ m hmMy
      by_contra hgt4
      have hm_in_a0 : π m ∈ Subgroup.zpowers a0 := by
        by_contra hnot; exact hgt4 (by rw [(hout_ord4 (π m) hnot).1])
      have hm_ord8 : orderOf (π m) = 8 := by
        rcases Subgroup.mem_zpowers_iff.mp hm_in_a0 with ⟨n, hn⟩
        have hd8 : orderOf (π m) ∣ 8 := by
          rw [← hn]; exact orderOf_dvd_of_pow_eq_one (by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha0_ord, pow_orderOf_eq_one, one_zpow])
        have hle8 := Nat.le_of_dvd (by omega) hd8
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show orderOf (π m) ∣ 2 ^ 3 from hd8) with ⟨e, he3, he⟩
        interval_cases e <;> simp_all
      have h8K : m ^ 8 ∈ K := (mk'_eq_one_iff K _).mp (by rw [map_pow, ← hm_ord8, pow_orderOf_eq_one])
      obtain ⟨s, hs⟩ := hK ⟨m ^ 8, h8K⟩
      let m0 : H := m ^ (3 ^ s)
      have hm0My : m0 ∈ Subgroup.normalizer (Subgroup.zpowers y) := pow_mem hmMy _
      have hm0_8 : m0 ^ 8 = 1 := by
        dsimp [m0]; rw [← pow_mul, mul_comm (3 ^ s) 8, pow_mul]; exact congrArg Subtype.val hs
      have hm0_bar_ord : orderOf (π m0) = 8 := by
        dsimp [m0]; rw [map_pow, orderOf_pow_eq_of_coprime (π m)
          (by rw [hm_ord8]; exact ((by decide : Nat.Coprime 3 8).pow_left s)), hm_ord8]
      have hm0_ord : orderOf m0 = 8 :=
        Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hm0_8) (hm0_bar_ord ▸ orderOf_map_dvd π m0)
      have hgen_m0 : Subgroup.zpowers (π m0) = Subgroup.zpowers a0 := by
        have hle : Subgroup.zpowers (π m0) ≤ Subgroup.zpowers a0 := by
          rw [Subgroup.zpowers_le]; dsimp [m0]; rw [map_pow]; exact pow_mem hm_in_a0 _
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hm0_bar_ord, ha0_ord])
      have hC_m0 : ∀ q : H ⧸ K, q * π m0 * q⁻¹ = π m0 → q ∈ Subgroup.zpowers (π m0) := by
        intro q hq; rw [hgen_m0]
        rcases Subgroup.mem_zpowers_iff.mp (hgen_m0 ▸ Subgroup.mem_zpowers a0) with ⟨n, hn⟩
        apply hC_a0
        rw [← hn, conj_zpow q, hq]
      have hCl_m0 : ∀ (q : H ⧸ K) (k : ℕ), q * π m0 * q⁻¹ = (π m0) ^ k → k % 8 = 1 ∨ k % 8 = 7 := by
        intro q k hqk
        rcases Subgroup.mem_zpowers_iff.mp (hgen_m0 ▸ Subgroup.mem_zpowers a0) with ⟨n, hn⟩
        have h1 : q * a0 * q⁻¹ = a0 ^ k := by
          rw [← hn, conj_zpow q, hqk, ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ) n, zpow_mul, zpow_natCast]
        exact hCl_a0 q k h1
      let Wy : Submodule (ZMod 13) V :=
        { carrier := {v : V | ρ y v = v}
          add_mem' := fun {u w} hu hw => by change ρ y (u + w) = u + w; rw [map_add, hu, hw]
          zero_mem' := map_zero (ρ y)
          smul_mem' := fun r {u} hu => by change ρ y (r • u) = r • u; rw [map_smul, hu] }
      let My : Subgroup H := Subgroup.normalizer (Subgroup.zpowers y)
      let K_My : Subgroup My := K.subgroupOf My
      have hMy_stab : ∀ x ∈ My, ∀ v ∈ Wy, ρ x v ∈ Wy := by
        intro x hx v hv; change ρ y (ρ x v) = ρ x v
        have hmem : x⁻¹ * y * x ∈ Subgroup.zpowers y := by
          have h1 := (Subgroup.mem_normalizer_iff.mp (inv_mem hx) y).mp (Subgroup.mem_zpowers y); simpa using h1
        have hfix : ∀ w ∈ Subgroup.zpowers y, ρ w v = v := by
          rintro w ⟨n, rfl⟩
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hv, ih]
          | pred n ih =>
            have hyinv : ρ y⁻¹ v = v := by
              have h := congrArg (ρ y⁻¹) hv
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
            dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
        have h2 := congrArg (ρ x) (hfix _ hmem)
        rw [← LinearEquiv.mul_apply, ← map_mul, show x * (x⁻¹ * y * x) = y * x by group,
          map_mul, LinearEquiv.mul_apply] at h2; exact h2
      let ρK : K_My →* (Wy ≃ₗ[ZMod 13] Wy) :=
        { toFun := fun k =>
            { toFun := fun u => ⟨ρ k.1.1 u.1, hMy_stab k.1.1 k.1.2 u.1 u.2⟩
              invFun := fun u => ⟨ρ k.1.1⁻¹ u.1, hMy_stab k.1.1⁻¹ (inv_mem k.1.2) u.1 u.2⟩
              left_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
              right_inv := fun u => Subtype.ext (by dsimp only; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
              map_add' := fun u w => Subtype.ext (map_add _ u.1 w.1)
              map_smul' := fun r u => Subtype.ext (map_smul _ r u.1) }
          map_one' := by ext u; change ρ 1 u.1 = u.1; simp
          map_mul' := fun a b => by ext u; change ρ (a.1.1 * b.1.1) u.1 = ρ a.1.1 (ρ b.1.1 u.1); simp }
      have hK_My_pg : IsPGroup 3 K_My := fun ⟨x, hx⟩ => by
        obtain ⟨t, ht⟩ := hK ⟨x.1, hx⟩; exact ⟨t, Subtype.ext (Subtype.ext (by change x.1 ^ (3 ^ t) = 1; exact congrArg Subtype.val ht))⟩
      have hK_cover : ∀ u : Wy, u ≠ 0 → ∃ k : K_My, ρK k u = (3 : ZMod 13) • u := by
        intro u hu0
        obtain ⟨_, ⟨g, ⟨b, hgb⟩, hcomm_gy, hgu⟩, _⟩ := hR39 y u.1 hy3 (fun h => hu0 (Subtype.ext h)) u.2
        have hgMy : g ∈ My := Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) fun w hw => by
          rcases Subgroup.mem_zpowers_iff.mp hw with ⟨n, rfl⟩
          exact ⟨n, by dsimp only; rw [(hcomm_gy.zpow_right n).eq]; group⟩
        have hgK : g ∈ K := by
          have hd16 : (π g) ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcard16 ▸ orderOf_dvd_card)
          have h3b : (π g) ^ (3 ^ b) = 1 := by rw [← map_pow, hgb, map_one]
          exact (mk'_eq_one_iff K g).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
            ((by decide : Nat.Coprime 16 3).pow_right b) (orderOf_dvd_of_pow_eq_one hd16)
            (orderOf_dvd_of_pow_eq_one h3b)))
        exact ⟨⟨⟨g, hgMy⟩, hgK⟩, Subtype.ext hgu⟩
      obtain ⟨cK, hcK3⟩ := scalar3_in_P_of_3eig_cover ⟨⟨v0, hyv0⟩, fun h => hv0 (congrArg Subtype.val h)⟩
        hK_My_pg ρK hK_cover
      let Qm : Subgroup My := Subgroup.zpowers ⟨m0, hm0My⟩
      have hQm_cop : Nat.Coprime (Fintype.card Qm) (Fintype.card K_My) := by
        obtain ⟨t, ht⟩ := hK_My_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at ht
        have hcQ : Fintype.card Qm = 8 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk, hm0_ord]
        rw [hcQ, ht, show (8 : ℕ) = 2 ^ 3 by norm_num]; exact (by decide : Nat.Coprime 2 3).pow 3 t
      let φm : Qm →* MulAut K_My :=
        { toFun := fun q =>
            { toFun := fun k => ⟨q.1 * k.1 * q.1⁻¹, (Op_normal 3).conj_mem k.1.1 k.2 q.1.1⟩
              invFun := fun k => ⟨q.1⁻¹ * k.1 * q.1, by have h := (Op_normal 3).conj_mem k.1.1 k.2 q.1.1⁻¹; rwa [inv_inv] at h⟩
              left_inv := fun k => Subtype.ext (by group)
              right_inv := fun k => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change q.1 * (a.1 * b.1) * q.1⁻¹ = (q.1 * a.1 * q.1⁻¹) * (q.1 * b.1 * q.1⁻¹); group) }
          map_one' := by ext k; simp
          map_mul' := fun a b => by
            apply MulEquiv.ext; intro k; apply Subtype.ext
            change (a.1 * b.1) * k.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * k.1 * b.1⁻¹) * a.1⁻¹; group }
      have hker_inv : ∀ q : Qm, ∀ n ∈ ρK.ker, φm q n ∈ ρK.ker := by
        intro q n hn; ext u
        change ρ (q.1.1 * n.1.1 * q.1.1⁻¹) u.1 = u.1
        have hqu : ρ q.1.1⁻¹ u.1 ∈ Wy := hMy_stab q.1.1⁻¹ (inv_mem q.1.2) u.1 u.2
        have hn_act : ρ n.1.1 (ρ q.1.1⁻¹ u.1) = ρ q.1.1⁻¹ u.1 :=
          congrArg Subtype.val (LinearEquiv.congr_fun hn ⟨ρ q.1.1⁻¹ u.1, hqu⟩)
        calc ρ (q.1.1 * n.1.1 * q.1.1⁻¹) u.1 = ρ q.1.1 (ρ n.1.1 (ρ q.1.1⁻¹ u.1)) := by simp [mul_assoc]
        _ = ρ q.1.1 (ρ q.1.1⁻¹ u.1) := by rw [hn_act]
        _ = u.1 := by rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have hcK_mod : ∀ q : Qm, φm q cK * cK⁻¹ ∈ ρK.ker := by
        intro q; ext u
        change ρ (q.1.1 * cK.1.1 * q.1.1⁻¹ * cK.1.1⁻¹) u.1 = u.1
        have hqu : ρ q.1.1⁻¹ (ρ cK.1.1⁻¹ u.1) ∈ Wy :=
          hMy_stab q.1.1⁻¹ (inv_mem q.1.2) _ (hMy_stab cK.1.1⁻¹ (inv_mem cK.1.2) u.1 u.2)
        have hc3_all : ∀ w : Wy, ρ cK.1.1 w.1 = (3 : ZMod 13) • w.1 := fun w => congrArg Subtype.val (hcK3 w)
        have hcinv : ρ cK.1.1⁻¹ u.1 = (9 : ZMod 13) • u.1 := by
          have h1 := hc3_all ⟨ρ cK.1.1⁻¹ u.1, hMy_stab cK.1.1⁻¹ (inv_mem cK.1.2) u.1 u.2⟩
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h1
          have h2 := congrArg (fun w : V => (9 : ZMod 13) • w) h1
          simp only [smul_smul] at h2
          have : (9 : ZMod 13) * 3 = 1 := by decide
          rw [this, one_smul] at h2; exact h2.symm
        calc ρ (q.1.1 * cK.1.1 * q.1.1⁻¹ * cK.1.1⁻¹) u.1
            = ρ q.1.1 (ρ cK.1.1 (ρ q.1.1⁻¹ (ρ cK.1.1⁻¹ u.1))) := by simp [mul_assoc]
        _ = ρ q.1.1 ((3 : ZMod 13) • ρ q.1.1⁻¹ (ρ cK.1.1⁻¹ u.1)) := by rw [hc3_all ⟨_, hqu⟩]
        _ = (3 : ZMod 13) • ρ q.1.1 (ρ q.1.1⁻¹ (ρ cK.1.1⁻¹ u.1)) := map_smul _ _ _
        _ = (3 : ZMod 13) • ρ cK.1.1⁻¹ u.1 := by rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        _ = (3 : ZMod 13) • ((9 : ZMod 13) • u.1) := by rw [hcinv]
        _ = u.1 := by rw [smul_smul]; have : (3 : ZMod 13) * 9 = 1 := (by decide); rw [this, one_smul]
      obtain ⟨c0, hc0_fix, hc0_mod⟩ :=
        coprime_fixed_lift_solvable (Fintype.card ρK.ker) K_My ρK.ker rfl hQm_cop φm hker_inv cK hcK_mod
      have hc0_ne1 : c0.1.1 ≠ 1 := by
        intro h1
        have hc0_1 : c0 = 1 := Subtype.ext (Subtype.ext h1)
        rw [hc0_1, one_mul] at hc0_mod
        have hcinv_ker : cK ∈ ρK.ker := by simpa using ρK.ker.inv_mem hc0_mod
        have h3 : (3 : ZMod 13) • v0 = v0 := by
          have := hcK3 ⟨v0, hyv0⟩
          have htriv := LinearEquiv.congr_fun hcinv_ker ⟨v0, hyv0⟩
          exact congrArg Subtype.val (this.symm.trans htriv)
        have h2 : (2 : ZMod 13) • v0 = 0 := by
          have : (3 : ZMod 13) • v0 - (1 : ZMod 13) • v0 = 0 := by rw [h3, one_smul, sub_self]
          rwa [← sub_smul] at this
        exact hv0 (by
          calc v0 = ((7 : ZMod 13) * 2) • v0 := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
          _ = (7 : ZMod 13) • ((2 : ZMod 13) • v0) := mul_smul 7 2 _
          _ = 0 := by rw [h2, smul_zero])
      have hcomm : Commute m0 c0.1.1 := by
        rw [commute_iff_eq]
        have hf : m0 * c0.1.1 * m0⁻¹ = c0.1.1 :=
          congrArg (fun x => x.1.1) (hc0_fix ⟨⟨m0, hm0My⟩, Subgroup.mem_zpowers _⟩)
        calc m0 * c0.1.1 = (m0 * c0.1.1 * m0⁻¹) * m0 := by group
        _ = c0.1.1 * m0 := by rw [hf]
      exact no_order24_of_conj_pm1 hSR K hK hm0_ord hC_m0 hCl_m0 c0.1.1 c0.2 hc0_ne1 hcomm
    exact ⟨hC_a0, hCl_a0, hout_ord4, hMy_le4⟩
  have hH_q_inv_all : ∀ q : H, orderOf q = 4 → ∃ g : H, g * q * g⁻¹ = q⁻¹ := by
    intro q hq4
    have hq_pg : IsPGroup 2 (Subgroup.zpowers q) := by
      rintro ⟨_, ⟨m, rfl⟩⟩
      refine ⟨2, Subtype.ext ?_⟩
      change (q ^ m) ^ (2 ^ 2) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show (2 ^ 2 : ℕ) = 4 by norm_num, ← hq4, pow_orderOf_eq_one, one_zpow]
    obtain ⟨S2, hqS2⟩ := hq_pg.exists_le_sylow
    have hq_in : q ∈ S2 := hqS2 (Subgroup.mem_zpowers q)
    let πS : S2 →* H ⧸ K := π.comp S2.toSubgroup.subtype
    have hπS_inj : Function.Injective πS := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      have hxK : x.1 ∈ K := (mk'_eq_one_iff K x.1).mp hx
      obtain ⟨a, ha⟩ := S2.isPGroup' x
      obtain ⟨b, hb⟩ := hK ⟨x.1, hxK⟩
      exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        ((by decide : Nat.Coprime 2 3).pow a b)
        (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ha))
        (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hb))))
    have hq_bar4 : orderOf (π q) = 4 := by
      have h1 : orderOf (πS ⟨q, hq_in⟩) = orderOf (⟨q, hq_in⟩ : S2) :=
        orderOf_injective πS hπS_inj ⟨q, hq_in⟩
      rwa [Subgroup.orderOf_mk, hq4] at h1
    have hq4_pow : q ^ 4 = 1 := by have h := pow_orderOf_eq_one q; rwa [hq4] at h
    have hqS4 : (⟨q, hq_in⟩ : S2) ^ 4 = 1 := Subtype.ext hq4_pow
    rcases hType with ⟨hcard8, i0, j0, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ8_cosets⟩ |
        ⟨hcard16, a0, b0, ha0_ord, ha04, hb02, hb0a0, hb0_not, hQ16_cosets⟩ |
        ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card, hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02,
          hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
    ·
      have hS2_card : Fintype.card S2 = 8 := by
        obtain ⟨k, hk⟩ := hK.exists_card_eq; rw [Nat.card_eq_fintype_card] at hk
        have hH_card : Fintype.card H = 2 ^ 3 * 3 ^ k := by
          have hm := Subgroup.card_mul_index K
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hk, Subgroup.index_eq_card,
            Nat.card_eq_fintype_card, hcard8] at hm
          omega
        rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, Nat.card_eq_fintype_card, hH_card,
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hq8 := q8_basic_props hzbar_ne1 hzbar2 (Q := ⊤)
        (by rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]; exact hcard8)
        trivial trivial hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not (fun x _ => hQ8_cosets x)
      let C4 : Subgroup S2 := Subgroup.zpowers (⟨q, hq_in⟩ : S2)
      have hC4_card : Fintype.card C4 = 4 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk, hq4]
      have hC4_idx : C4.index = 2 := by
        have hm := Subgroup.card_mul_index C4
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hC4_card, hS2_card] at hm; omega
      have hC4_norm : C4.Normal := Subgroup.normal_of_index_eq_two hC4_idx
      have hex_g : ∃ g : S2, g ∉ C4 := by
        by_contra hall; push Not at hall
        have htop : C4 = ⊤ := (Subgroup.eq_top_iff' C4).mpr hall
        have hc := hC4_card; rw [← Nat.card_eq_fintype_card, htop, Subgroup.card_top, Nat.card_eq_fintype_card, hS2_card] at hc
        omega
      obtain ⟨g, hg_not⟩ := hex_g
      have hmem : g * ⟨q, hq_in⟩ * g⁻¹ ∈ C4 := hC4_norm.conj_mem _ (Subgroup.mem_zpowers _) g
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hord_c : orderOf (g * ⟨q, hq_in⟩ * g⁻¹) = 4 := by rw [orderOf_conj_eq, Subgroup.orderOf_mk, hq4]
      have hm4 : (⟨q, hq_in⟩ : S2) ^ m = (⟨q, hq_in⟩ : S2) ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (⟨q, hq_in⟩ : S2) ^ (4 : ℤ) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; exact hqS4,
          one_zpow, one_mul]
      rw [hm4] at hm
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      interval_cases h : (m % 4).toNat
      · rw [pow_zero] at hm; rw [← hm, orderOf_one] at hord_c; omega
      · exfalso; rw [pow_one] at hm
        have hcent_bar : π g.1 * π q * (π g.1)⁻¹ = π q := by
          have := congrArg (fun x : S2 => πS x) hm
          simpa [πS, map_mul, map_inv] using this.symm
        rcases Subgroup.mem_zpowers_iff.mp (hq8.2.2.1 (π q) trivial hq_bar4 (π g.1) trivial hcent_bar) with ⟨n, hn⟩
        have hgn : g = (⟨q, hq_in⟩ : S2) ^ n := hπS_inj (by
          change π g.1 = πS ((⟨q, hq_in⟩ : S2) ^ n); rw [map_zpow]; exact hn.symm)
        exact hg_not (hgn.symm ▸ ⟨n, rfl⟩)
      · exfalso
        have h2 : ((⟨q, hq_in⟩ : S2) ^ 2) ^ 2 = 1 := by
          rw [← pow_mul, show (2 * 2 : ℕ) = 4 by rfl]; exact hqS4
        have hd := orderOf_dvd_of_pow_eq_one h2; rw [hm, hord_c] at hd; exact absurd hd (by decide)
      · refine ⟨g.1, ?_⟩
        have h3 : (⟨q, hq_in⟩ : S2) ^ 3 = (⟨q, hq_in⟩ : S2)⁻¹ := by
          calc (⟨q, hq_in⟩ : S2) ^ 3 = (⟨q, hq_in⟩ : S2) ^ 4 * (⟨q, hq_in⟩ : S2)⁻¹ := by
                rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = (⟨q, hq_in⟩ : S2)⁻¹ := by rw [hqS4, one_mul]
        exact congrArg Subtype.val (hm.symm.trans h3)
    ·
      have hS2_card : Fintype.card S2 = 16 := by
        obtain ⟨k, hk⟩ := hK.exists_card_eq; rw [Nat.card_eq_fintype_card] at hk
        have hH_card : Fintype.card H = 2 ^ 4 * 3 ^ k := by
          have hm := Subgroup.card_mul_index K
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hk, Subgroup.index_eq_card,
            Nat.card_eq_fintype_card, hcard16] at hm
          omega
        rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, Nat.card_eq_fintype_card, hH_card,
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hbij : Function.Bijective πS :=
        (Fintype.bijective_iff_injective_and_card πS).mpr ⟨hπS_inj, hS2_card.trans hcard16.symm⟩
      let eS : S2 ≃* H ⧸ K := MulEquiv.ofBijective πS hbij
      have hex_bar : ∃ gbar : H ⧸ K, gbar * π q * gbar⁻¹ = (π q)⁻¹ := by
        rcases hQ16_cosets (π q) with h | h
        · refine ⟨b0, ?_⟩
          rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
          rw [← hm, conj_zpow b0, hb0a0, inv_zpow]
        · refine ⟨a0 ^ 2, ?_⟩
          rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
          have hq_eq : π q = b0 * a0 ^ m := by calc π q = b0 * (b0⁻¹ * π q) := by group
            _ = b0 * a0 ^ m := by rw [← hm]
          have ha2_b0 : a0 ^ 2 * b0 * (a0 ^ 2)⁻¹ = zbar * b0 := by
            have hab : a0 * b0 * a0⁻¹ = a0 ^ 2 * b0 := by
              have h1 : b0 * a0⁻¹ = a0 * b0 := by
                have h2 := congrArg (· * b0) hb0a0
                have h3 : b0 * a0 = a0⁻¹ * b0 := by simpa [mul_assoc] using h2
                calc b0 * a0⁻¹ = a0 * (a0⁻¹ * b0) * a0⁻¹ := by group
                _ = a0 * (b0 * a0) * a0⁻¹ := by rw [← h3]
                _ = a0 * b0 := by group
              calc a0 * b0 * a0⁻¹ = a0 * (b0 * a0⁻¹) := by group
              _ = a0 * (a0 * b0) := by rw [h1]
              _ = a0 ^ 2 * b0 := by rw [sq]; group
            have h1 : a0 ^ 2 * b0 * (a0 ^ 2)⁻¹ = a0 ^ 4 * b0 := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
              calc a0 ^ 2 * b0 * (a0 ^ 2)⁻¹ = a0 * (a0 * b0 * a0⁻¹) * a0⁻¹ := by rw [sq]; group
              _ = a0 * (a0 ^ 2 * b0) * a0⁻¹ := by rw [hab]
              _ = a0 ^ 2 * (a0 * b0 * a0⁻¹) := by rw [sq]; group
              _ = a0 ^ 2 * (a0 ^ 2 * b0) := by rw [hab]
              _ = a0 ^ 2 * a0 ^ 2 * b0 := by group
            rwa [ha04] at h1
          have hq_sq : (π q) ^ 2 = zbar := by
            have h1 : (π q) ^ 4 = 1 := hq_bar4 ▸ pow_orderOf_eq_one (π q)
            have h2 : (π q) ^ 2 ≠ 1 := fun hs => by
              have hd := orderOf_dvd_of_pow_eq_one hs; rw [hq_bar4] at hd; exact absurd hd (by decide)
            have hq2_z : q ^ 2 = z := (huniq (q ^ 2) (by rw [← pow_mul, show (2 * 2 : ℕ) = 4 by rfl]; exact hq4_pow)).resolve_left
              (fun hs => h2 (by rw [← map_pow, hs, map_one]))
            rw [← map_pow, hq2_z]
          have hq_inv : (π q)⁻¹ = zbar * π q := by
            have hz_c : ∀ w : H ⧸ K, w * zbar = zbar * w := fun w => by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K w
              change π x * π z = π z * π x; rw [← map_mul, ← map_mul, hz_cent x]
            calc (π q)⁻¹ = (π q)⁻¹ * (π q) ^ 2 * zbar := by rw [hq_sq, mul_assoc, ← sq, hzbar2, mul_one]
            _ = π q * zbar := by rw [sq]; group
            _ = zbar * π q := hz_c (π q)
          rw [hq_inv, hq_eq]
          calc a0 ^ 2 * (b0 * a0 ^ m) * (a0 ^ 2)⁻¹
              = (a0 ^ 2 * b0 * (a0 ^ 2)⁻¹) * (a0 ^ 2 * a0 ^ m * (a0 ^ 2)⁻¹) := by group
          _ = (zbar * b0) * a0 ^ m := by
                rw [ha2_b0]; congr 1
                have hc : Commute (a0 ^ 2) (a0 ^ m) := by
                  rw [commute_iff_eq, ← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
                rw [hc.eq]; group
          _ = zbar * (b0 * a0 ^ m) := by group
      obtain ⟨gbar, hgbar⟩ := hex_bar
      refine ⟨(eS.symm gbar).1, ?_⟩
      have heq : eS.symm gbar * ⟨q, hq_in⟩ * (eS.symm gbar)⁻¹ = (⟨q, hq_in⟩ : S2)⁻¹ :=
        eS.injective (by rw [map_mul, map_mul, map_inv, map_inv, eS.apply_symm_apply]; exact hgbar)
      exact congrArg Subtype.val heq
    ·
      have hS2_card : Fintype.card S2 = 8 := by
        obtain ⟨k, hk⟩ := hK.exists_card_eq; rw [Nat.card_eq_fintype_card] at hk
        have hH_card : Fintype.card H = 2 ^ 3 * 3 ^ (k + 1) := by
          have hm := Subgroup.card_mul_index K
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hk, Subgroup.index_eq_card,
            Nat.card_eq_fintype_card, hcard24] at hm
          calc Fintype.card H = 3 ^ k * 24 := hm.symm
          _ = 2 ^ 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
        rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, Nat.card_eq_fintype_card, hH_card,
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hidx_Q : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
        have h := Subgroup.card_mul_index Q
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
        rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
      have hS2_in_Q : ∀ x : S2, π x.1 ∈ Q := fun x => by
        obtain ⟨e, he⟩ := S2.isPGroup' x
        have h2e : (QuotientGroup.mk' Q (π x.1)) ^ (2 ^ e) = 1 := by
          have hx2e : x.1 ^ (2 ^ e) = 1 := by simpa using congrArg Subtype.val he
          rw [← map_pow, ← map_pow, hx2e, map_one, map_one]
        have h3 : (QuotientGroup.mk' Q (π x.1)) ^ 3 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (π x.1)); rwa [hidx_Q] at hd)
        exact (mk'_eq_one_iff Q _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((by decide : Nat.Coprime 2 3).pow_left e) (orderOf_dvd_of_pow_eq_one h2e) (orderOf_dvd_of_pow_eq_one h3)))
      have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
      let C4 : Subgroup S2 := Subgroup.zpowers (⟨q, hq_in⟩ : S2)
      have hC4_card : Fintype.card C4 = 4 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk, hq4]
      have hC4_idx : C4.index = 2 := by
        have hm := Subgroup.card_mul_index C4
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hC4_card, hS2_card] at hm; omega
      have hC4_norm : C4.Normal := Subgroup.normal_of_index_eq_two hC4_idx
      have hex_g : ∃ g : S2, g ∉ C4 := by
        by_contra hall; push Not at hall
        have htop : C4 = ⊤ := (Subgroup.eq_top_iff' C4).mpr hall
        have hc := hC4_card; rw [← Nat.card_eq_fintype_card, htop, Subgroup.card_top, Nat.card_eq_fintype_card, hS2_card] at hc
        omega
      obtain ⟨g, hg_not⟩ := hex_g
      have hmem : g * ⟨q, hq_in⟩ * g⁻¹ ∈ C4 := hC4_norm.conj_mem _ (Subgroup.mem_zpowers _) g
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      have hord_c : orderOf (g * ⟨q, hq_in⟩ * g⁻¹) = 4 := by rw [orderOf_conj_eq, Subgroup.orderOf_mk, hq4]
      have hm4 : (⟨q, hq_in⟩ : S2) ^ m = (⟨q, hq_in⟩ : S2) ^ (m % 4).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        have hdiv := Int.mul_ediv_add_emod m 4
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (⟨q, hq_in⟩ : S2) ^ (4 : ℤ) = 1 by
          rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; exact hqS4,
          one_zpow, one_mul]
      rw [hm4] at hm
      have hlt : (m % 4).toNat < 4 := by have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 4); omega
      interval_cases h : (m % 4).toNat
      · rw [pow_zero] at hm; rw [← hm, orderOf_one] at hord_c; omega
      · exfalso; rw [pow_one] at hm
        have hcent_bar : π g.1 * π q * (π g.1)⁻¹ = π q := by
          have := congrArg (fun x : S2 => πS x) hm
          simpa [πS, map_mul, map_inv] using this.symm
        rcases Subgroup.mem_zpowers_iff.mp (hq8.2.2.1 (π q) (hS2_in_Q ⟨q, hq_in⟩) hq_bar4 (π g.1) (hS2_in_Q g) hcent_bar) with ⟨n, hn⟩
        have hgn : g = (⟨q, hq_in⟩ : S2) ^ n := hπS_inj (by
          change π g.1 = πS ((⟨q, hq_in⟩ : S2) ^ n); rw [map_zpow]; exact hn.symm)
        exact hg_not (hgn.symm ▸ ⟨n, rfl⟩)
      · exfalso
        have h2 : ((⟨q, hq_in⟩ : S2) ^ 2) ^ 2 = 1 := by
          rw [← pow_mul, show (2 * 2 : ℕ) = 4 by rfl]; exact hqS4
        have hd := orderOf_dvd_of_pow_eq_one h2; rw [hm, hord_c] at hd; exact absurd hd (by decide)
      · refine ⟨g.1, ?_⟩
        have h3 : (⟨q, hq_in⟩ : S2) ^ 3 = (⟨q, hq_in⟩ : S2)⁻¹ := by
          calc (⟨q, hq_in⟩ : S2) ^ 3 = (⟨q, hq_in⟩ : S2) ^ 4 * (⟨q, hq_in⟩ : S2)⁻¹ := by
                rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = (⟨q, hq_in⟩ : S2)⁻¹ := by rw [hqS4, one_mul]
        exact congrArg Subtype.val (hm.symm.trans h3)
  have hmbar_apply : ∀ y ∈ K, orderOf y = 3 → (∃ v : V, v ≠ 0 ∧ ρ y v = v) →
      let Wy : Submodule (ZMod 13) V :=
        { carrier := {v : V | ρ y v = v}
          add_mem' := fun {u w} hu hw => by change ρ y (u + w) = u + w; rw [map_add, hu, hw]
          zero_mem' := map_zero (ρ y)
          smul_mem' := fun r {u} hu => by change ρ y (r • u) = r • u; rw [map_smul, hu] }
      Module.finrank (ZMod 13) Wy = 2 ∧
      (∀ a ∈ K, ∀ b ∈ K, Commute a y → Commute b y → ∀ v ∈ Wy, ρ (a * b) v = ρ (b * a) v) ∧
      (∃ (i j c u : H),
        i ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧ j ∈ Subgroup.normalizer (Subgroup.zpowers y) ∧
        orderOf i = 4 ∧ orderOf j = 4 ∧ i ^ 2 = z ∧ j ^ 2 = z ∧ j * i * j⁻¹ = i⁻¹ ∧
        c ∈ K ∧ Commute c y ∧ i * c * i⁻¹ = c ∧ j * c * j⁻¹ = c ∧
        (∀ v ∈ Wy, ρ c v = (3 : ZMod 13) • v) ∧
        u ∈ K ∧ Commute u y ∧ i * u * i⁻¹ = u ∧ j * u * j⁻¹ = u⁻¹ ∧
        (∀ v ∈ Wy, ρ (u ^ 3) v = v) ∧
        (∀ k ∈ K, Commute k y → ∀ v ∈ Wy, ρ (i * k * i⁻¹) v = ρ k v) ∧
        (∃ v ∈ Wy, v ≠ 0 ∧ ρ i v = (5 : ZMod 13) • v ∧
          (ρ u v = (3 : ZMod 13) • v ∨ ρ u v = (9 : ZMod 13) • v))) := by
    intro y hyK hy3 hv_ex
    rcases hType with ⟨hcard8, i0, j0, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ8_cosets⟩ |
        ⟨hcard16, a0, b0, ha0_ord, ha04, hb02, hb0a0, hb0_not, hQ16_cosets⟩ |
        ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card, hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02,
          hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
    · -- `H ⧸ K ≅ Q_8`:
      have hq8 := q8_basic_props hzbar_ne1 hzbar2 (Q := ⊤)
        (by rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]; exact hcard8)
        trivial trivial hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not (fun x _ => hQ8_cosets x)
      refine mbar_M72_of_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hR39 hyK hy3 hv_ex ?_ ?_ ?_ ?_ hH_q_inv_all
      · calc (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧ orderOf x = 4)).card
            ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ (⊤ : Subgroup (H ⧸ K)) ∧ orderOf x = 4)).card :=
              Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, trivial, (Finset.mem_filter.mp hx).2.2⟩)
        _ = 6 := hq8.2.1
      · intro q _ hq4 x _ hxq
        have hqbar4 : orderOf (π q) = 4 := by
          have hd : orderOf (π q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd π q
          have hsq : (π q) ^ 2 ≠ 1 := by
            intro h1; have hmem : q ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
            have ho2 : orderOf (q ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
            obtain ⟨s, hs⟩ := hK ⟨q ^ 2, hmem⟩
            have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
              (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
            rw [ho2] at h1'; omega
          have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π q)
          by_contra hne4
          have hd2 : orderOf (π q) ∣ 2 := by
            rcases (show orderOf (π q) = 1 ∨ orderOf (π q) = 2 ∨ orderOf (π q) = 3 by omega) with h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd; exact absurd hd (by decide)
          exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
        exact hq8.2.2.1 (π q) trivial hqbar4 (π x) trivial (by
          have h := congrArg π hxq; simpa [map_mul, map_inv] using h)
      · intro x _; left; exact ⟨3, orderOf_dvd_iff_pow_eq_one.mp (by rw [show (2 ^ 3 : ℕ) = 8 by norm_num, ← hcard8]; exact orderOf_dvd_card)⟩
      · intro x _ _
        rcases hq8.1 (π x) trivial with h | h | h | h | h | h | h | h
        · rw [h, orderOf_one]; omega
        · rw [h, hi0_ord]
        · rw [h]; exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hzbar2)) (by omega)
        · rw [h, orderOf_inv, hi0_ord]
        · rw [h, hj0_ord]
        · rw [h]
          have hd4 := orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
            have h1 := hq8.2.2.2.2 (j0 * i0) trivial (by
              -- `j0 * i0` has order `4`
              have hne1 : j0 * i0 ≠ 1 := fun h1 => hj0_not (by
                have : j0 = i0⁻¹ := eq_inv_of_mul_eq_one_left h1; rw [this]; exact inv_mem (Subgroup.mem_zpowers i0))
              have hnez : j0 * i0 ≠ zbar := fun h1 => hj0_not (by
                have : j0 = i0 := by calc j0 = (j0 * i0) * i0⁻¹ := by group
                  _ = zbar * i0⁻¹ := by rw [h1]
                  _ = i0 ^ 2 * i0⁻¹ := by rw [hi02]
                  _ = i0 := by rw [sq]; group
                rw [this]; exact Subgroup.mem_zpowers i0)
              have hji_sq : (j0 * i0) ^ 2 = zbar := by
                have hi0_inv : i0⁻¹ = i0 * zbar := by
                  calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = i0 * zbar := by rw [sq]; group
                have hj0_inv : j0⁻¹ = j0 * zbar := by
                  calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
                  _ = j0 * zbar := by rw [sq]; group
                have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                  calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                  _ = i0⁻¹ * j0 := by rw [hj0i0]
                  _ = i0 * zbar * j0 := by rw [hi0_inv]
                  _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 trivial, ← mul_assoc]
                have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
                  calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
                  _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
                  _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
                  _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
                  _ = j0 * zbar := (hq8.2.2.2.1 j0 trivial).symm
                  _ = j0⁻¹ := hj0_inv.symm
                rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
                _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
                _ = zbar := by group
              have hd := orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hji_sq, hzbar2])
              have hle := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (j0 * i0)
              by_contra hne4
              have hd2 : orderOf (j0 * i0) ∣ 2 := by
                rcases (show orderOf (j0 * i0) = 1 ∨ orderOf (j0 * i0) = 2 ∨ orderOf (j0 * i0) = 3 by omega) with
                  h1' | h2' | h3'
                · rw [h1']; exact one_dvd 2
                · rw [h2']
                · rw [h3'] at hd; exact absurd hd (by decide)
              exact hzbar_ne1 (hji_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2))
            rw [h1, hzbar2])
          exact Nat.le_of_dvd (by omega) hd4
        · rw [h, show j0 * zbar = j0⁻¹ by
            calc j0 * zbar = j0⁻¹ * j0 ^ 2 * zbar := by rw [sq]; group
            _ = j0⁻¹ := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one], orderOf_inv, hj0_ord]
        · rw [h]
          have hsq : (j0 * i0⁻¹) ^ 2 = zbar := by
            rw [sq]; calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
            _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
            _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
            _ = zbar := by rw [hq8.2.2.2.1 i0 trivial]; group
          exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (show (j0 * i0⁻¹) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hzbar2]))
    · -- `H ⧸ K ≅ Q_16`:
      obtain ⟨hC_a0, hCl_a0, hout_ord4, hMy_le4⟩ :=
        hQ16_props hcard16 a0 b0 ha0_ord ha04 hb02 hb0a0 hb0_not hQ16_cosets
      have hM_le4 := hMy_le4 y hyK hy3 hv_ex
      have hord4_le6 : (Finset.univ.filter (fun x : H ⧸ K =>
          x ∈ π '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧ orderOf x = 4)).card ≤ 6 := by
        let Mbar_q : Subgroup (H ⧸ K) := (Subgroup.normalizer (Subgroup.zpowers y)).map π
        have hM_not_a0 : a0 ∉ Mbar_q := by
          rintro ⟨m, hmMy, hma⟩
          have := hM_le4 m hmMy; rw [hma, ha0_ord] at this; omega
        have hM_lt16 : Fintype.card Mbar_q < 16 := by
          by_contra hge16
          have heq16 : Fintype.card Mbar_q = 16 :=
            Nat.le_antisymm (hcard16 ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective) (by omega)
          have htop : Mbar_q = ⊤ := Subgroup.eq_top_of_card_eq Mbar_q (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, heq16, hcard16])
          exact hM_not_a0 (htop ▸ Subgroup.mem_top a0)
        have hM_dvd16 : Fintype.card Mbar_q ∣ 16 := by
          have := Subgroup.card_subgroup_dvd_card Mbar_q; rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard16] at this
        have hM_le8 : Fintype.card Mbar_q ≤ 8 := by
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (show Fintype.card Mbar_q ∣ 2 ^ 4 from hM_dvd16) with ⟨e, he4, he⟩
          have he3 : e ≤ 3 := by
            by_contra h4; have : e = 4 := by omega
            rw [this] at he; omega
          rw [he]; exact Nat.pow_le_pow_right (by omega) he3
        by_cases hM_le4' : Fintype.card Mbar_q ≤ 4
        · calc (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧ orderOf x = 4)).card
              ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ Mbar_q)).card :=
                Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
          _ = Fintype.card Mbar_q := by rw [← Fintype.card_subtype]
          _ ≤ 6 := by omega
        · have hzM : zbar ∈ Mbar_q := by
            refine ⟨z, ?_, rfl⟩
            refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
            rintro w ⟨n, rfl⟩; exact ⟨n, by rw [← hz_cent (y ^ n)]; group⟩
          have hsub : Finset.univ.filter (fun x : H ⧸ K =>
              x ∈ π '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧ orderOf x = 4) ⊆
              (Finset.univ.filter (fun x : H ⧸ K => x ∈ Mbar_q)) \ {1, zbar} := by
            intro x hx
            rcases (Finset.mem_filter.mp hx).2 with ⟨hxM, hx4⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxM⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => by rw [h, orderOf_one] at hx4; omega,
              fun h => by rw [h] at hx4; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [hx4] at hd; exact absurd hd (by decide)⟩
          have h1z_sub : ({1, zbar} : Finset (H ⧸ K)) ⊆ Finset.univ.filter (fun x : H ⧸ K => x ∈ Mbar_q) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
            rcases hx with rfl | rfl; exact Mbar_q.one_mem; exact hzM
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1z_sub, Finset.card_pair hzbar_ne1.symm] at hle
          have hM_fin : (Finset.univ.filter (fun x : H ⧸ K => x ∈ Mbar_q)).card = Fintype.card Mbar_q := by
            rw [← Fintype.card_subtype]
          omega
      refine mbar_M72_of_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hR39 hyK hy3 hv_ex hord4_le6 ?_ ?_ (fun x hx _ => hM_le4 x hx) hH_q_inv_all
      · intro q hqMy hq4 x hxMy hxq
        have hqbar4 : orderOf (π q) = 4 := by
          have hd : orderOf (π q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd π q
          have hsq : (π q) ^ 2 ≠ 1 := by
            intro h1; have hmem : q ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
            have ho2 : orderOf (q ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
            obtain ⟨s, hs⟩ := hK ⟨q ^ 2, hmem⟩
            have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
              (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
            rw [ho2] at h1'; omega
          have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π q)
          by_contra hne4
          have hd2 : orderOf (π q) ∣ 2 := by
            rcases (show orderOf (π q) = 1 ∨ orderOf (π q) = 2 ∨ orderOf (π q) = 3 by omega) with h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd; exact absurd hd (by decide)
          exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
        have hbar_comm : π x * π q * (π x)⁻¹ = π q := by
          have h := congrArg π hxq; simpa [map_mul, map_inv] using h
        have hx_le4 : orderOf (π x) ≤ 4 := hM_le4 x hxMy
        by_cases hq_in : π q ∈ Subgroup.zpowers a0
        ·
          have hq_gen : Subgroup.zpowers (π q) = Subgroup.zpowers (a0 ^ 2) := by
            have hle : Subgroup.zpowers (π q) ≤ Subgroup.zpowers (a0 ^ 2) := by
              rw [Subgroup.zpowers_le]
              rcases Subgroup.mem_zpowers_iff.mp hq_in with ⟨n, hn⟩
              have hn_even : Even n := by
                by_contra hodd; rw [Int.not_even_iff_odd] at hodd
                have ho8 : orderOf (π q) = 8 := by
                  rw [← hn]
                  have hcop : Nat.Coprime n.natAbs 8 := by
                    rcases hodd with ⟨t, ht⟩
                    have hmod2 : n.natAbs % 2 = 1 := by omega
                    have : Nat.Coprime n.natAbs 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hmod2)
                    exact this.pow_right 3
                  rw [orderOf_zpow_eq_of_coprime a0 n (ha0_ord.symm ▸ hcop), ha0_ord]
                omega
              rcases hn_even with ⟨t, rfl⟩
              exact ⟨t, by dsimp only; rw [← hn, ← zpow_natCast, ← zpow_mul]; congr 1; omega⟩
            have ho_a2 : orderOf (a0 ^ 2) = 4 := by
              rw [orderOf_pow_of_dvd (by omega) (by rw [ha0_ord]; decide), ha0_ord]
            exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hqbar4, ho_a2])
          rw [hq_gen]
          have hx_in : π x ∈ Subgroup.zpowers a0 := by
            by_contra hnot
            rcases (hQ16_cosets (π x)).resolve_left hnot with h
            rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
            have hx_eq : π x = b0 * a0 ^ m := by calc π x = b0 * (b0⁻¹ * π x) := by group
              _ = b0 * a0 ^ m := by rw [← hm]
            have hinv : π x * π q * (π x)⁻¹ = (π q)⁻¹ := by
              rcases Subgroup.mem_zpowers_iff.mp hq_in with ⟨n, hn⟩
              rw [← hn, hx_eq]
              calc b0 * a0 ^ m * a0 ^ n * (b0 * a0 ^ m)⁻¹
                  = b0 * (a0 ^ m * a0 ^ n * (a0 ^ m)⁻¹) * b0⁻¹ := by group
              _ = b0 * a0 ^ n * b0⁻¹ := by congr 2; group
              _ = (a0 ^ n)⁻¹ := by rw [conj_zpow b0, hb0a0, inv_zpow]
            have hsq : (π q) ^ 2 = 1 := by
              have : π q = (π q)⁻¹ := hbar_comm.symm.trans hinv
              rw [sq]; calc π q * π q = π q * (π q)⁻¹ := by rw [← this]
              _ = 1 := mul_inv_cancel _
            have hd := orderOf_dvd_of_pow_eq_one hsq; rw [hqbar4] at hd; exact absurd hd (by decide)
          rcases Subgroup.mem_zpowers_iff.mp hx_in with ⟨n, hn⟩
          have hn_even : Even n := by
            by_contra hodd; rw [Int.not_even_iff_odd] at hodd
            have ho8 : orderOf (π x) = 8 := by
              rw [← hn]
              have hcop : Nat.Coprime n.natAbs 8 := by
                rcases hodd with ⟨t, ht⟩
                have hmod2 : n.natAbs % 2 = 1 := by omega
                exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hmod2)).pow_right 3
              rw [orderOf_zpow_eq_of_coprime a0 n (ha0_ord.symm ▸ hcop), ha0_ord]
            omega
          rcases hn_even with ⟨t, rfl⟩
          exact ⟨t, by dsimp only; rw [← hn, ← zpow_natCast, ← zpow_mul]; congr 1; omega⟩
        ·
          rcases (hQ16_cosets (π q)).resolve_left hq_in with hq_c
          rcases Subgroup.mem_zpowers_iff.mp hq_c with ⟨r0, hr0⟩
          have hq_eq : π q = b0 * a0 ^ r0 := by calc π q = b0 * (b0⁻¹ * π q) := by group
            _ = b0 * a0 ^ r0 := by rw [← hr0]
          have hq_sq : (π q) ^ 2 = zbar := (hout_ord4 (π q) hq_in).2
          rcases hQ16_cosets (π x) with hx_in | hx_out
          ·
            rcases Subgroup.mem_zpowers_iff.mp hx_in with ⟨m, hm⟩
            have hconj : a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹ = b0 * a0 ^ (r0 - 2 * m) := by
              have hbm : b0⁻¹ * a0 ^ m * b0 = (a0 ^ m)⁻¹ := by
                have h1 : b0 * (a0 ^ m)⁻¹ * b0⁻¹ = a0 ^ m := by
                  rw [conj_inv b0, conj_zpow b0, hb0a0, inv_zpow, inv_inv]
                calc b0⁻¹ * a0 ^ m * b0 = b0⁻¹ * (b0 * (a0 ^ m)⁻¹ * b0⁻¹) * b0 := by rw [h1]
                _ = (a0 ^ m)⁻¹ := by group
              calc a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹
                  = b0 * (b0⁻¹ * a0 ^ m * b0) * a0 ^ r0 * (a0 ^ m)⁻¹ := by group
              _ = b0 * (a0 ^ m)⁻¹ * a0 ^ r0 * (a0 ^ m)⁻¹ := by rw [hbm]
              _ = b0 * a0 ^ (r0 - 2 * m) := by
                    rw [mul_assoc b0, mul_assoc b0, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 2; omega
            rw [← hm, hq_eq, hconj] at hbar_comm
            have ha2m : a0 ^ (2 * m) = 1 := by
              have h1 : a0 ^ (r0 - 2 * m) = a0 ^ r0 := mul_left_cancel hbar_comm
              have h2 := congrArg (fun u => a0 ^ r0 * u⁻¹) h1
              rw [mul_inv_cancel, ← zpow_neg, ← zpow_add] at h2
              have : r0 + -(r0 - 2 * m) = 2 * m := by omega
              rwa [this] at h2
            have hm4 : (4 : ℤ) ∣ m := by
              have h8 : (8 : ℤ) ∣ 2 * m := by
                have h8' : (orderOf a0 : ℤ) ∣ 2 * m := orderOf_dvd_iff_zpow_eq_one.mpr ha2m
                rwa [ha0_ord] at h8'
              omega
            rcases hm4 with ⟨t, rfl⟩
            have hx_eq : π x = zbar ^ t := by
              rw [← hm, show 4 * t = (4 : ℕ) * t by rfl, zpow_mul, zpow_natCast, ha04]
            rw [hx_eq, ← hq_sq, ← zpow_natCast, ← zpow_mul]
            exact ⟨2 * t, rfl⟩
          ·
            have hdiff_in : π x * (π q)⁻¹ ∈ Subgroup.zpowers a0 := by
              rcases Subgroup.mem_zpowers_iff.mp hx_out with ⟨m, hm⟩
              have hx_eq : π x = b0 * a0 ^ m := by calc π x = b0 * (b0⁻¹ * π x) := by group
                _ = b0 * a0 ^ m := by rw [← hm]
              rw [hx_eq, hq_eq]
              have h1 : b0 * a0 ^ m * (b0 * a0 ^ r0)⁻¹ = b0 * a0 ^ (m - r0) * b0⁻¹ := by
                rw [mul_inv_rev, ← mul_assoc, mul_assoc b0, ← zpow_sub]
              rw [h1, conj_zpow b0, hb0a0, inv_zpow, ← zpow_neg]
              exact ⟨-(m - r0), rfl⟩
            have hdiff_comm : (π x * (π q)⁻¹) * π q * (π x * (π q)⁻¹)⁻¹ = π q := by
              calc π x * (π q)⁻¹ * π q * (π x * (π q)⁻¹)⁻¹ = π x * π q * (π x)⁻¹ := by group
              _ = π q := hbar_comm
            rcases Subgroup.mem_zpowers_iff.mp hdiff_in with ⟨m, hm⟩
            have hconj : a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹ = b0 * a0 ^ (r0 - 2 * m) := by
              have hbm : b0⁻¹ * a0 ^ m * b0 = (a0 ^ m)⁻¹ := by
                have h1 : b0 * (a0 ^ m)⁻¹ * b0⁻¹ = a0 ^ m := by
                  rw [conj_inv b0, conj_zpow b0, hb0a0, inv_zpow, inv_inv]
                calc b0⁻¹ * a0 ^ m * b0 = b0⁻¹ * (b0 * (a0 ^ m)⁻¹ * b0⁻¹) * b0 := by rw [h1]
                _ = (a0 ^ m)⁻¹ := by group
              calc a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹
                  = b0 * (b0⁻¹ * a0 ^ m * b0) * a0 ^ r0 * (a0 ^ m)⁻¹ := by group
              _ = b0 * (a0 ^ m)⁻¹ * a0 ^ r0 * (a0 ^ m)⁻¹ := by rw [hbm]
              _ = b0 * a0 ^ (r0 - 2 * m) := by
                    rw [mul_assoc b0, mul_assoc b0, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 2; omega
            rw [← hm, hq_eq, hconj] at hdiff_comm
            have ha2m : a0 ^ (2 * m) = 1 := by
              have h1 : a0 ^ (r0 - 2 * m) = a0 ^ r0 := mul_left_cancel hdiff_comm
              have h2 := congrArg (fun u => a0 ^ r0 * u⁻¹) h1
              rw [mul_inv_cancel, ← zpow_neg, ← zpow_add] at h2
              have : r0 + -(r0 - 2 * m) = 2 * m := by omega
              rwa [this] at h2
            have hm4 : (4 : ℤ) ∣ m := by
              have h8 : (8 : ℤ) ∣ 2 * m := by
                have h8' : (orderOf a0 : ℤ) ∣ 2 * m := orderOf_dvd_iff_zpow_eq_one.mpr ha2m
                rwa [ha0_ord] at h8'
              omega
            rcases hm4 with ⟨t, rfl⟩
            have hdiff_mem : π x * (π q)⁻¹ ∈ Subgroup.zpowers (π q) := by
              have h1 : π x * (π q)⁻¹ = zbar ^ t := by
                rw [← hm, show 4 * t = (4 : ℕ) * t by rfl, zpow_mul, zpow_natCast, ha04]
              rw [h1, ← hq_sq, ← zpow_natCast, ← zpow_mul]; exact ⟨2 * t, rfl⟩
            have h2 := mul_mem hdiff_mem (Subgroup.mem_zpowers (π q))
            exact (by simpa using h2 : π x ∈ Subgroup.zpowers (π q))
      · intro x _; left; exact ⟨4, orderOf_dvd_iff_pow_eq_one.mp (by rw [show (2 ^ 4 : ℕ) = 16 by norm_num, ← hcard16]; exact orderOf_dvd_card)⟩
    · -- `H ⧸ K ≅ SL_2(3)`:
      have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
      have hidx_Q : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
        have h := Subgroup.card_mul_index Q
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
        rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
      have h2_in_Q : ∀ x : H ⧸ K, (∃ e : ℕ, x ^ (2 ^ e) = 1) → x ∈ Q := by
        intro x ⟨e, he⟩
        have h3 : (QuotientGroup.mk' Q x) ^ 3 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q x); rwa [hidx_Q] at hd)
        have h2e : (QuotientGroup.mk' Q x) ^ (2 ^ e) = 1 := by rw [← map_pow, he, map_one]
        exact (mk'_eq_one_iff Q x).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((by decide : Nat.Coprime 2 3).pow_left e)
          (orderOf_dvd_of_pow_eq_one h2e) (orderOf_dvd_of_pow_eq_one h3)))
      have hSL_cent_ord4 : ∀ q ∈ Q, orderOf q = 4 → ∀ x : H ⧸ K, x * q * x⁻¹ = q → x ∈ Subgroup.zpowers q := by
        intro q hqQ hq4 x hxq
        have hxQ : x ∈ Q := by
          by_contra hx_notQ
          have hc0_notQ : c0 ∉ Q := fun h => by
            have hd := orderOf_dvd_card (x := (⟨c0, h⟩ : Q)); rw [Subgroup.orderOf_mk, hc0_ord, hQ_card] at hd
            exact absurd hd (by decide)
          have hc0_bar3 : orderOf (QuotientGroup.mk' Q c0) = 3 := by
            have hd : orderOf (QuotientGroup.mk' Q c0) ∣ 3 := by
              have h := orderOf_map_dvd (QuotientGroup.mk' Q) c0; rwa [hc0_ord] at h
            have hne1 : QuotientGroup.mk' Q c0 ≠ 1 := fun h => hc0_notQ ((mk'_eq_one_iff Q c0).mp h)
            rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
            · exact absurd (orderOf_eq_one_iff.mp h1) hne1
            · exact h3
          have hgen : Subgroup.zpowers (QuotientGroup.mk' Q c0) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hc0_bar3, Nat.card_eq_fintype_card, hidx_Q]
          rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Q x)) with ⟨n, hn⟩
          have hn3 : (QuotientGroup.mk' Q c0) ^ n = (QuotientGroup.mk' Q c0) ^ (n % 3).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
            have hdiv := Int.mul_ediv_add_emod n 3
            conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (QuotientGroup.mk' Q c0) ^ (3 : ℤ) = 1 by
              rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; have h := pow_orderOf_eq_one (QuotientGroup.mk' Q c0); rwa [hc0_bar3] at h,
              one_zpow, one_mul]
          rw [hn3] at hn
          have hlt : (n % 3).toNat < 3 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 3); omega
          have hQ_norm_q : ∀ u ∈ Q, u * q * u⁻¹ = q ∨ u * q * u⁻¹ = q⁻¹ := by
            intro u huQ
            have hsqq : q ^ 2 = zbar := hq8.2.2.2.2 q hqQ hq4
            have hq_inv : q⁻¹ = q * zbar := by
              calc q⁻¹ = q⁻¹ * q ^ 2 * zbar := by rw [hsqq, mul_assoc, ← sq, hzbar2, mul_one]
              _ = q * zbar := by rw [sq]; group
            have hinv_z := q8_inv_eq_or_mul_z hzbar2 hi02 hj02 hj0i0 hq8.1 hq8.2.2.2.1 hi0Q hj0Q
            have hprod_sq : (u * q) ^ 2 = 1 ∨ (u * q) ^ 2 = zbar := by
              rcases hinv_z (u * q) (Q.mul_mem huQ hqQ) with h1 | hz'
              · left; rw [sq]; calc u * q * (u * q) = u * q * (u * q)⁻¹ := by rw [h1]
                _ = 1 := mul_inv_cancel _
              · right; rw [sq]
                calc u * q * (u * q) = u * q * ((u * q)⁻¹ * zbar) := by
                      have : u * q = (u * q)⁻¹ * zbar := by rw [hz', mul_assoc, ← sq, hzbar2, mul_one]
                      rw [← this]
                _ = zbar := by group
            have hcomm : u * q * u⁻¹ * q⁻¹ = 1 ∨ u * q * u⁻¹ * q⁻¹ = zbar := by
              rcases hinv_z u huQ with hu_i | hu_iz <;> rcases hprod_sq with hp1 | hpz
              · right; rw [hu_i, hq_inv]
                calc u * q * u * (q * zbar) = (u * q) ^ 2 * zbar := by rw [sq]; group
                _ = zbar := by rw [hp1, one_mul]
              · left; rw [hu_i, hq_inv]
                calc u * q * u * (q * zbar) = (u * q) ^ 2 * zbar := by rw [sq]; group
                _ = 1 := by rw [hpz, ← sq, hzbar2]
              · left; rw [hu_iz, hq_inv]
                calc u * q * (u * zbar) * (q * zbar) = (u * q) * u * (q * zbar) * zbar := by
                      rw [← mul_assoc (u * q) u zbar, mul_assoc (u * q * u) zbar (q * zbar), ← mul_assoc zbar q zbar, ← hq8.2.2.2.1 q hqQ]; group
                _ = (u * q) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
                _ = 1 := by rw [hp1, hzbar2, one_mul]
              · right; rw [hu_iz, hq_inv]
                calc u * q * (u * zbar) * (q * zbar) = (u * q) * u * (q * zbar) * zbar := by
                      rw [← mul_assoc (u * q) u zbar, mul_assoc (u * q * u) zbar (q * zbar), ← mul_assoc zbar q zbar, ← hq8.2.2.2.1 q hqQ]; group
                _ = (u * q) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
                _ = zbar := by rw [hpz, hzbar2, mul_one]
            rcases hcomm with h1 | hz'
            · left; exact eq_of_mul_inv_eq_one h1
            · right; rw [hq_inv]; calc u * q * u⁻¹ = (u * q * u⁻¹ * q⁻¹) * q := by group
              _ = zbar * q := by rw [hz']
              _ = q * zbar := (hq8.2.2.2.1 q hqQ).symm
          have hc0_no : c0 * q * c0⁻¹ ≠ q ∧ c0 * q * c0⁻¹ ≠ q⁻¹ := by
            have hc0_ij_eq : c0 * (i0 * j0) * c0⁻¹ = i0 := by
              have hi0_inv : i0⁻¹ = i0 * zbar := by
                calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                _ = i0 * zbar := by rw [sq]; group
              have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                _ = i0⁻¹ * j0 := by rw [hj0i0]
                _ = i0 * zbar * j0 := by rw [hi0_inv]
                _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
              calc c0 * (i0 * j0) * c0⁻¹ = (c0 * i0 * c0⁻¹) * (c0 * j0 * c0⁻¹) := by group
              _ = j0 * (i0 * j0) := by rw [hc0i0, hc0j0]
              _ = (i0 * j0 * zbar) * j0 := by rw [← mul_assoc, hij_ji]
              _ = i0 * j0 * (j0 * zbar) := by rw [mul_assoc (i0 * j0) zbar j0, ← hq8.2.2.2.1 j0 hj0Q]
              _ = i0 * j0 ^ 2 * zbar := by rw [sq]; group
              _ = i0 * zbar ^ 2 := by rw [hj02]; change i0 * zbar * zbar = i0 * zbar ^ 2; rw [mul_assoc, ← sq]
              _ = i0 := by rw [hzbar2, mul_one]
            have hij_not_i : i0 * j0 ∉ Subgroup.zpowers i0 := fun h =>
              hj0_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i0)) h; simpa using this)
            have hij_not_j : i0 * j0 ∉ Subgroup.zpowers j0 := fun h => by
              have hi_in_j : i0 ∈ Subgroup.zpowers j0 := by
                have h1 := mul_mem h (inv_mem (Subgroup.mem_zpowers j0)); simpa using h1
              rcases Subgroup.mem_zpowers_iff.mp hi_in_j with ⟨m, hm⟩
              have hc : j0 * i0 * j0⁻¹ = i0 := by rw [← hm]; group
              have hsq : i0 ^ 2 = 1 := by
                have : i0 = i0⁻¹ := hc.symm.trans hj0i0
                rw [sq]; calc i0 * i0 = i0 * i0⁻¹ := by rw [← this]
                _ = 1 := mul_inv_cancel i0
              exact hzbar_ne1 (hi02.symm.trans hsq)
            have hi0_inv : i0⁻¹ = i0 * zbar := by
              calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i0 * zbar := by rw [sq]; group
            have hj0_inv : j0⁻¹ = j0 * zbar := by
              calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = j0 * zbar := by rw [sq]; group
            have hij_ji : j0 * i0 = i0 * j0 * zbar := by
              calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
              _ = i0⁻¹ * j0 := by rw [hj0i0]
              _ = i0 * zbar * j0 := by rw [hi0_inv]
              _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
            rcases hq8.1 q hqQ with hq | hq | hq | hq | hq | hq | hq | hq
            · rw [hq, orderOf_one] at hq4; omega
            · rw [hq, hc0i0]; exact ⟨fun h => hj0_not (h.symm ▸ Subgroup.mem_zpowers i0),
                fun h => hj0_not (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · exfalso; rw [hq] at hq4; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [hq4] at hd; exact absurd hd (by decide)
            · rw [hq, conj_inv c0, hc0i0, inv_inv]
              exact ⟨fun h => hj0_not (inv_inv j0 ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))),
                fun h => hj0_not (inv_inv j0 ▸ inv_mem (h.symm ▸ Subgroup.mem_zpowers i0))⟩
            · rw [hq, hc0j0]; exact ⟨fun h => hij_not_j (h.symm ▸ Subgroup.mem_zpowers j0),
                fun h => hij_not_j (h.symm ▸ inv_mem (Subgroup.mem_zpowers j0))⟩
            · rw [hq]
              have hji_inv : j0 * i0 = (i0 * j0)⁻¹ := by
                have hij_sq : (i0 * j0) ^ 2 = zbar := by
                  rw [sq]; calc i0 * j0 * (i0 * j0) = i0 * (j0 * i0 * j0⁻¹) * j0 ^ 2 := by group
                  _ = i0 * i0⁻¹ * zbar := by rw [hj0i0, hj02]
                  _ = zbar := by group
                rw [hij_ji]; calc i0 * j0 * zbar = (i0 * j0)⁻¹ * (i0 * j0) ^ 2 * zbar := by rw [sq]; group
                _ = (i0 * j0)⁻¹ := by rw [hij_sq, mul_assoc, ← sq, hzbar2, mul_one]
              rw [hji_inv, conj_inv c0, hc0_ij_eq, inv_inv]
              exact ⟨fun h => hij_not_i (by
                  have h1 : i0 * j0 = i0 := by
                    calc i0 * j0 = ((i0 * j0)⁻¹)⁻¹ := (inv_inv _).symm
                    _ = (i0⁻¹)⁻¹ := by rw [h]
                    _ = i0 := inv_inv i0
                  rw [h1]; exact Subgroup.mem_zpowers i0),
                fun h => hij_not_i (h.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · rw [hq, ← hj0_inv, conj_inv c0, hc0j0, inv_inv]
              exact ⟨fun h => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ inv_mem (Subgroup.mem_zpowers j0))),
                fun h => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h.symm ▸ Subgroup.mem_zpowers j0))⟩
            · rw [hq]
              have hjiinv_eq : j0 * i0⁻¹ = i0 * j0 := by
                calc j0 * i0⁻¹ = j0 * (i0 * zbar) := by rw [hi0_inv]
                _ = (j0 * i0) * zbar := by group
                _ = (i0 * j0 * zbar) * zbar := by rw [hij_ji]
                _ = i0 * j0 := by rw [mul_assoc, ← sq, hzbar2, mul_one]
              rw [hjiinv_eq, hc0_ij_eq]
              exact ⟨fun h => hij_not_i (h ▸ Subgroup.mem_zpowers i0),
                fun h => hij_not_i (inv_inv (i0 * j0) ▸ inv_mem (h ▸ Subgroup.mem_zpowers i0))⟩
          interval_cases h : (n % 3).toNat
          · rw [pow_zero] at hn; exact hx_notQ ((mk'_eq_one_iff Q x).mp hn.symm)
          · rw [pow_one] at hn
            let u := c0⁻¹ * x
            have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, ← hn, inv_mul_cancel])
            have hx_eq : x = c0 * u := by dsimp [u]; group
            rw [hx_eq] at hxq
            have h1 : c0 * (u * q * u⁻¹) * c0⁻¹ = q := by simpa [mul_assoc] using hxq
            rcases hQ_norm_q u huQ with hu1 | hu2
            · rw [hu1] at h1; exact hc0_no.1 h1
            · rw [hu2, conj_inv c0] at h1
              exact hc0_no.2 (by rw [← inv_inv (c0 * q * c0⁻¹), h1])
          · let u := (c0 ^ 2)⁻¹ * x
            have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, map_pow, ← hn, inv_mul_cancel])
            have hx_eq : x = c0 ^ 2 * u := by dsimp [u]; group
            have hc02 : c0 ^ 2 = c0⁻¹ := by
              have hc03 : c0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
              calc c0 ^ 2 = c0 ^ (2 + 1) * c0⁻¹ := by rw [pow_succ]; group
              _ = c0⁻¹ := by rw [hc03, one_mul]
            rw [hx_eq, hc02] at hxq
            have h1 : c0⁻¹ * (u * q * u⁻¹) * c0 = q := by simpa [mul_assoc] using hxq
            rcases hQ_norm_q u huQ with hu1 | hu2
            · rw [hu1] at h1
              exact hc0_no.1 (by calc c0 * q * c0⁻¹ = c0 * (c0⁻¹ * q * c0) * c0⁻¹ := by rw [h1]
                _ = q := by group)
            · rw [hu2] at h1
              have h1' : (c0⁻¹ * q * c0)⁻¹ = q := by calc (c0⁻¹ * q * c0)⁻¹ = c0⁻¹ * q⁻¹ * c0 := by group
                _ = q := h1
              have h2 : c0⁻¹ * q * c0 = q⁻¹ := by rw [← inv_inv (c0⁻¹ * q * c0), h1']
              exact hc0_no.2 (by calc c0 * q * c0⁻¹ = c0 * (c0⁻¹ * q * c0)⁻¹ * c0⁻¹ := by rw [h2, inv_inv]
                _ = q⁻¹ := by group)
        exact hq8.2.2.1 q hqQ hq4 x hxQ hxq
      refine mbar_M72_of_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hR39 hyK hy3 hv_ex ?_ ?_ ?_ ?_ hH_q_inv_all
      · calc (Finset.univ.filter (fun x : H ⧸ K => x ∈ π '' (Subgroup.normalizer (Subgroup.zpowers y)).carrier ∧ orderOf x = 4)).card
            ≤ (Finset.univ.filter (fun x : H ⧸ K => x ∈ Q ∧ orderOf x = 4)).card := by
              apply Finset.card_le_card; intro x hx
              have hx4 : orderOf x = 4 := (Finset.mem_filter.mp hx).2.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2_in_Q x ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hx4]; exact pow_orderOf_eq_one x⟩, hx4⟩
        _ = 6 := hq8.2.1
      · intro q _ hq4 x _ hxq
        have hqbar4 : orderOf (π q) = 4 := by
          have hd : orderOf (π q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd π q
          have hsq : (π q) ^ 2 ≠ 1 := by
            intro h1; have hmem : q ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
            have ho2 : orderOf (q ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
            obtain ⟨s, hs⟩ := hK ⟨q ^ 2, hmem⟩
            have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
              (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
            rw [ho2] at h1'; omega
          have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π q)
          by_contra hne4
          have hd2 : orderOf (π q) ∣ 2 := by
            rcases (show orderOf (π q) = 1 ∨ orderOf (π q) = 2 ∨ orderOf (π q) = 3 by omega) with h1 | h2 | h3
            · rw [h1]; exact one_dvd 2
            · rw [h2]
            · rw [h3] at hd; exact absurd hd (by decide)
          exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
        exact hSL_cent_ord4 (π q) (h2_in_Q (π q) ⟨2, by rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← hqbar4]; exact pow_orderOf_eq_one _⟩) hqbar4 (π x)
          (by have h := congrArg π hxq; simpa [map_mul, map_inv] using h)
      · intro _ _; right
        exact ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card, hi0Q, hj0Q, hi0_ord, hj0_ord,
          hi02, hj02, hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
      · intro x _ hx2
        have hxQ := h2_in_Q (π x) hx2
        rcases hq8.1 (π x) hxQ with h | h | h | h | h | h | h | h
        · rw [h, orderOf_one]; omega
        · rw [h, hi0_ord]
        · rw [h]; exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hzbar2)) (by omega)
        · rw [h, orderOf_inv, hi0_ord]
        · rw [h, hj0_ord]
        · rw [h]
          have hji_sq : (j0 * i0) ^ 2 = zbar := by
            have hi0_inv : i0⁻¹ = i0 * zbar := by
              calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i0 * zbar := by rw [sq]; group
            have hj0_inv : j0⁻¹ = j0 * zbar := by
              calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = j0 * zbar := by rw [sq]; group
            have hij_ji : j0 * i0 = i0 * j0 * zbar := by
              calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
              _ = i0⁻¹ * j0 := by rw [hj0i0]
              _ = i0 * zbar * j0 := by rw [hi0_inv]
              _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
            have hi_conj_j : i0 * j0 * i0⁻¹ = j0⁻¹ := by
              calc i0 * j0 * i0⁻¹ = i0 * (j0 * (i0 * zbar)) := by rw [hi0_inv]; group
              _ = i0 * (i0 * j0 * zbar * zbar) := by rw [← mul_assoc j0 i0 zbar, hij_ji]
              _ = i0 ^ 2 * j0 * zbar ^ 2 := by rw [sq, sq]; group
              _ = zbar * j0 := by rw [hi02, hzbar2, mul_one]
              _ = j0 * zbar := (hq8.2.2.2.1 j0 hj0Q).symm
              _ = j0⁻¹ := hj0_inv.symm
            rw [sq]; calc j0 * i0 * (j0 * i0) = j0 * (i0 * j0 * i0⁻¹) * i0 ^ 2 := by group
            _ = j0 * j0⁻¹ * zbar := by rw [hi_conj_j, hi02]
            _ = zbar := by group
          exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (show (j0 * i0) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hji_sq, hzbar2]))
        · rw [h, show j0 * zbar = j0⁻¹ by
            calc j0 * zbar = j0⁻¹ * j0 ^ 2 * zbar := by rw [sq]; group
            _ = j0⁻¹ := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one], orderOf_inv, hj0_ord]
        · rw [h]
          have hsq : (j0 * i0⁻¹) ^ 2 = zbar := by
            rw [sq]; calc j0 * i0⁻¹ * (j0 * i0⁻¹) = (j0 * i0⁻¹ * j0⁻¹) * j0 ^ 2 * i0⁻¹ := by group
            _ = (j0 * i0 * j0⁻¹)⁻¹ * zbar * i0⁻¹ := by rw [conj_inv j0, hj02]
            _ = i0 * zbar * i0⁻¹ := by rw [hj0i0, inv_inv]
            _ = zbar := by rw [hq8.2.2.2.1 i0 hi0Q]; group
          exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (show (j0 * i0⁻¹) ^ 4 = 1 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hzbar2]))
  have hex_yK : ∃ (y : H) (v : V), y ∈ K ∧ orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v := by
    obtain ⟨y, v, hy3, hv0, hyv⟩ := hex_y
    refine ⟨y, v, ?_, hy3, hv0, hyv⟩
    rcases hType with ⟨hcard8, _⟩ | ⟨hcard16, _⟩ | ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card,
        hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
    · have h8 : (π y) ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcard8 ▸ orderOf_dvd_card)
      have h3 : (π y) ^ 3 = 1 := by rw [← map_pow, ← hy3, pow_orderOf_eq_one, map_one]
      exact (mk'_eq_one_iff K y).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        (by decide : Nat.Coprime 8 3) (orderOf_dvd_of_pow_eq_one h8) (orderOf_dvd_of_pow_eq_one h3)))
    · have h16 : (π y) ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcard16 ▸ orderOf_dvd_card)
      have h3 : (π y) ^ 3 = 1 := by rw [← map_pow, ← hy3, pow_orderOf_eq_one, map_one]
      exact (mk'_eq_one_iff K y).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
        (by decide : Nat.Coprime 16 3) (orderOf_dvd_of_pow_eq_one h16) (orderOf_dvd_of_pow_eq_one h3)))
    ·
      by_contra hy_notK
      obtain ⟨⟨t, ht4, htMy, _⟩, _, _⟩ := hR39 y v hy3 hv0 hyv
      have ht_bar4 : orderOf (π t) = 4 := by
        have hd : orderOf (π t) ∣ 4 := by rw [← ht4]; exact orderOf_map_dvd π t
        have hsq : (π t) ^ 2 ≠ 1 := by
          intro h1; have hmem : t ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
          have ho2 : orderOf (t ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [ht4]; decide), ht4]
          obtain ⟨s, hs⟩ := hK ⟨t ^ 2, hmem⟩
          have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
            (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
          rw [ho2] at h1'; omega
        have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π t)
        by_contra hne4
        have hd2 : orderOf (π t) ∣ 2 := by
          rcases (show orderOf (π t) = 1 ∨ orderOf (π t) = 2 ∨ orderOf (π t) = 3 by omega) with h1 | h2 | h3
          · rw [h1]; exact one_dvd 2
          · rw [h2]
          · rw [h3] at hd; exact absurd hd (by decide)
        exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
      have hidx_Q : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
        have h := Subgroup.card_mul_index Q
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
        rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
      have htQ : π t ∈ Q := by
        have h3 : (QuotientGroup.mk' Q (π t)) ^ 3 = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (π t)); rwa [hidx_Q] at hd)
        have h4 : (QuotientGroup.mk' Q (π t)) ^ 4 = 1 := by rw [← map_pow, ← ht_bar4, pow_orderOf_eq_one, map_one]
        exact (mk'_eq_one_iff Q (π t)).mp (by
          calc QuotientGroup.mk' Q (π t) =
              (QuotientGroup.mk' Q (π t)) ^ 4 * ((QuotientGroup.mk' Q (π t)) ^ 3)⁻¹ := by group
          _ = 1 := by rw [h4, h3]; group)
      have hy_bar3 : orderOf (π y) = 3 := by
        have hd : orderOf (π y) ∣ 3 := by rw [← hy3]; exact orderOf_map_dvd π y
        have hne1 : π y ≠ 1 := fun h => hy_notK ((mk'_eq_one_iff K y).mp h)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hty_mem : t * y * t⁻¹ ∈ Subgroup.zpowers y :=
        (Subgroup.mem_normalizer_iff.mp htMy y).mp (Subgroup.mem_zpowers y)
      have hty_ne1 : t * y * t⁻¹ ≠ 1 := fun h => by
        have hy1 : y = 1 := by calc y = t⁻¹ * (t * y * t⁻¹) * t := by group
          _ = 1 := by rw [h]; group
        rw [hy1, orderOf_one] at hy3; omega
      have hcomm_bar : π y * π t * (π y)⁻¹ = π t := by
        rcases mem_zpowers_of_orderOf_three hy3 hty_mem with h1 | hfix | hsq
        · exact absurd h1 hty_ne1
        · have h := congrArg π hfix; rw [map_mul, map_mul, map_inv] at h
          calc π y * π t * (π y)⁻¹ = (π t * π y * (π t)⁻¹) * π t * (π y)⁻¹ := by rw [h]
          _ = π t * (π y * (π t)⁻¹ * π t) * (π y)⁻¹ := by group
          _ = π t := by group
        · exfalso
          have h := congrArg π hsq; rw [map_mul, map_mul, map_inv, map_pow] at h
          have hcommQ : π t * π y * (π t)⁻¹ * (π y)⁻¹ ∈ Q := by
            have heq : π t * π y * (π t)⁻¹ * (π y)⁻¹ = π t * (π y * (π t)⁻¹ * (π y)⁻¹) := by group
            rw [heq]; exact Q.mul_mem htQ (hQ_norm.conj_mem _ (Q.inv_mem htQ) (π y))
          rw [h, sq, mul_inv_cancel_right] at hcommQ
          have hd8 := orderOf_dvd_card (x := (⟨π y, hcommQ⟩ : Q))
          rw [Subgroup.orderOf_mk, hy_bar3, hQ_card] at hd8; exact absurd hd8 (by decide)
      have hy_notQ : π y ∉ Q := fun hQ => by
        have hd8 := orderOf_dvd_card (x := (⟨π y, hQ⟩ : Q))
        rw [Subgroup.orderOf_mk, hy_bar3, hQ_card] at hd8; exact absurd hd8 (by decide)
      have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
      have hc0_in : c0 * (π y)⁻¹ ∈ Q ∨ c0 * ((π y) ^ 2)⁻¹ ∈ Q := by
        have hy_barQ3 : orderOf (QuotientGroup.mk' Q (π y)) = 3 := by
          have hd : orderOf (QuotientGroup.mk' Q (π y)) ∣ 3 := by
            have h := orderOf_map_dvd (QuotientGroup.mk' Q) (π y); rwa [hy_bar3] at h
          have hne1 : QuotientGroup.mk' Q (π y) ≠ 1 := fun h => hy_notQ ((mk'_eq_one_iff Q (π y)).mp h)
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
          · exact absurd (orderOf_eq_one_iff.mp h1) hne1
          · exact h3
        have hgen : Subgroup.zpowers (QuotientGroup.mk' Q (π y)) = ⊤ := by
          apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hy_barQ3, Nat.card_eq_fintype_card, hidx_Q]
        rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Q c0)) with ⟨n, hn⟩
        have hn3 : (QuotientGroup.mk' Q (π y)) ^ n = (QuotientGroup.mk' Q (π y)) ^ (n % 3).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
          have hdiv := Int.mul_ediv_add_emod n 3
          conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (QuotientGroup.mk' Q (π y)) ^ (3 : ℤ) = 1 by
            rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; have h := pow_orderOf_eq_one (QuotientGroup.mk' Q (π y)); rwa [hy_barQ3] at h,
            one_zpow, one_mul]
        rw [hn3] at hn
        have hlt : (n % 3).toNat < 3 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 3); omega
        interval_cases (n % 3).toNat
        · exfalso; rw [pow_zero] at hn
          have hc0Q : c0 ∈ Q := (mk'_eq_one_iff Q c0).mp hn.symm
          have hd8 := orderOf_dvd_card (x := (⟨c0, hc0Q⟩ : Q))
          rw [Subgroup.orderOf_mk, hc0_ord, hQ_card] at hd8; exact absurd hd8 (by decide)
        · left; rw [pow_one] at hn; exact (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, ← hn, mul_inv_cancel])
        · right; exact (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, map_pow, ← hn, mul_inv_cancel])
      have hc0_t_pm : c0 * π t * c0⁻¹ = π t ∨ c0 * π t * c0⁻¹ = (π t)⁻¹ := by
        have hQ_pm : ∀ u ∈ Q, u * π t * u⁻¹ = π t ∨ u * π t * u⁻¹ = (π t)⁻¹ := by
          intro u huQ
          have hsqt : (π t) ^ 2 = zbar := hq8.2.2.2.2 (π t) htQ ht_bar4
          have ht_inv : (π t)⁻¹ = π t * zbar := by
            calc (π t)⁻¹ = (π t)⁻¹ * (π t) ^ 2 * zbar := by rw [hsqt, mul_assoc, ← sq, hzbar2, mul_one]
            _ = π t * zbar := by rw [sq]; group
          have hinv_z := q8_inv_eq_or_mul_z hzbar2 hi02 hj02 hj0i0 hq8.1 hq8.2.2.2.1 hi0Q hj0Q
          have hprod_sq : (u * π t) ^ 2 = 1 ∨ (u * π t) ^ 2 = zbar := by
            rcases hinv_z (u * π t) (Q.mul_mem huQ htQ) with h1 | hz'
            · left; rw [sq]; calc u * π t * (u * π t) = u * π t * (u * π t)⁻¹ := by rw [h1]
              _ = 1 := mul_inv_cancel _
            · right; rw [sq]
              calc u * π t * (u * π t) = u * π t * ((u * π t)⁻¹ * zbar) := by
                    have : u * π t = (u * π t)⁻¹ * zbar := by rw [hz', mul_assoc, ← sq, hzbar2, mul_one]
                    rw [← this]
              _ = zbar := by group
          have hcomm : u * π t * u⁻¹ * (π t)⁻¹ = 1 ∨ u * π t * u⁻¹ * (π t)⁻¹ = zbar := by
            rcases hinv_z u huQ with hu_i | hu_iz <;> rcases hprod_sq with hp1 | hpz
            · right; rw [hu_i, ht_inv]
              calc u * π t * u * (π t * zbar) = (u * π t) ^ 2 * zbar := by rw [sq]; group
              _ = zbar := by rw [hp1, one_mul]
            · left; rw [hu_i, ht_inv]
              calc u * π t * u * (π t * zbar) = (u * π t) ^ 2 * zbar := by rw [sq]; group
              _ = 1 := by rw [hpz, ← sq, hzbar2]
            · left; rw [hu_iz, ht_inv]
              calc u * π t * (u * zbar) * (π t * zbar) = (u * π t) * u * (π t * zbar) * zbar := by
                    rw [← mul_assoc (u * π t) u zbar, mul_assoc (u * π t * u) zbar (π t * zbar), ← mul_assoc zbar (π t) zbar, ← hq8.2.2.2.1 (π t) htQ]; group
              _ = (u * π t) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
              _ = 1 := by rw [hp1, hzbar2, one_mul]
            · right; rw [hu_iz, ht_inv]
              calc u * π t * (u * zbar) * (π t * zbar) = (u * π t) * u * (π t * zbar) * zbar := by
                    rw [← mul_assoc (u * π t) u zbar, mul_assoc (u * π t * u) zbar (π t * zbar), ← mul_assoc zbar (π t) zbar, ← hq8.2.2.2.1 (π t) htQ]; group
              _ = (u * π t) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
              _ = zbar := by rw [hpz, hzbar2, mul_one]
          rcases hcomm with h1 | hz'
          · left; exact eq_of_mul_inv_eq_one h1
          · right; rw [ht_inv]; calc u * π t * u⁻¹ = (u * π t * u⁻¹ * (π t)⁻¹) * π t := by group
            _ = zbar * π t := by rw [hz']
            _ = π t * zbar := (hq8.2.2.2.1 (π t) htQ).symm
        rcases hc0_in with h1 | h2
        · let u := c0 * (π y)⁻¹
          have hc0_eq : c0 = u * π y := by dsimp [u]; group
          rw [hc0_eq, show u * π y * π t * (u * π y)⁻¹ = u * (π y * π t * (π y)⁻¹) * u⁻¹ by group, hcomm_bar]
          exact hQ_pm u h1
        · let u := c0 * ((π y) ^ 2)⁻¹
          have hc0_eq : c0 = u * (π y) ^ 2 := by dsimp [u]; group
          have hcomm2 : (π y) ^ 2 * π t * ((π y) ^ 2)⁻¹ = π t := by
            rw [sq]; calc π y * π y * π t * (π y * π y)⁻¹ = π y * (π y * π t * (π y)⁻¹) * (π y)⁻¹ := by group
            _ = π t := by rw [hcomm_bar, hcomm_bar]
          rw [hc0_eq, show u * (π y) ^ 2 * π t * (u * (π y) ^ 2)⁻¹ = u * ((π y) ^ 2 * π t * ((π y) ^ 2)⁻¹) * u⁻¹ by group, hcomm2]
          exact hQ_pm u h2
      have hc0_ij_eq : c0 * (i0 * j0) * c0⁻¹ = i0 := by
        have hi0_inv : i0⁻¹ = i0 * zbar := by
          calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
          _ = i0 * zbar := by rw [sq]; group
        have hij_ji : j0 * i0 = i0 * j0 * zbar := by
          calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
          _ = i0⁻¹ * j0 := by rw [hj0i0]
          _ = i0 * zbar * j0 := by rw [hi0_inv]
          _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
        calc c0 * (i0 * j0) * c0⁻¹ = (c0 * i0 * c0⁻¹) * (c0 * j0 * c0⁻¹) := by group
        _ = j0 * (i0 * j0) := by rw [hc0i0, hc0j0]
        _ = (i0 * j0 * zbar) * j0 := by rw [← mul_assoc, hij_ji]
        _ = i0 * j0 * (j0 * zbar) := by rw [mul_assoc (i0 * j0) zbar j0, ← hq8.2.2.2.1 j0 hj0Q]
        _ = i0 * j0 ^ 2 * zbar := by rw [sq]; group
        _ = i0 * zbar ^ 2 := by rw [hj02]; change i0 * zbar * zbar = i0 * zbar ^ 2; rw [mul_assoc, ← sq]
        _ = i0 := by rw [hzbar2, mul_one]
      have hij_not_i : i0 * j0 ∉ Subgroup.zpowers i0 := fun h =>
        hj0_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i0)) h; simpa using this)
      have hij_not_j : i0 * j0 ∉ Subgroup.zpowers j0 := fun h => by
        have hi_in_j : i0 ∈ Subgroup.zpowers j0 := by
          have h1 := mul_mem h (inv_mem (Subgroup.mem_zpowers j0)); simpa using h1
        rcases Subgroup.mem_zpowers_iff.mp hi_in_j with ⟨m, hm⟩
        have hc : j0 * i0 * j0⁻¹ = i0 := by rw [← hm]; group
        have hsq : i0 ^ 2 = 1 := by
          have : i0 = i0⁻¹ := hc.symm.trans hj0i0
          rw [sq]; calc i0 * i0 = i0 * i0⁻¹ := by rw [← this]
          _ = 1 := mul_inv_cancel i0
        exact hzbar_ne1 (hi02.symm.trans hsq)
      have hi0_inv : i0⁻¹ = i0 * zbar := by
        calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
        _ = i0 * zbar := by rw [sq]; group
      have hj0_inv : j0⁻¹ = j0 * zbar := by
        calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
        _ = j0 * zbar := by rw [sq]; group
      have hij_ji : j0 * i0 = i0 * j0 * zbar := by
        calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
        _ = i0⁻¹ * j0 := by rw [hj0i0]
        _ = i0 * zbar * j0 := by rw [hi0_inv]
        _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
      rcases hq8.1 (π t) htQ with h | h | h | h | h | h | h | h
      · rw [h, orderOf_one] at ht_bar4; omega
      · rw [h, hc0i0] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hj0_not (h1.symm ▸ Subgroup.mem_zpowers i0)
        · exact hj0_not (h2.symm ▸ inv_mem (Subgroup.mem_zpowers i0))
      · rw [h] at ht_bar4; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [ht_bar4] at hd; exact absurd hd (by decide)
      · rw [h, conj_inv c0, hc0i0, inv_inv] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hj0_not (inv_inv j0 ▸ inv_mem (h1.symm ▸ inv_mem (Subgroup.mem_zpowers i0)))
        · exact hj0_not (inv_inv j0 ▸ inv_mem (h2.symm ▸ Subgroup.mem_zpowers i0))
      · rw [h, hc0j0] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hij_not_j (h1.symm ▸ Subgroup.mem_zpowers j0)
        · exact hij_not_j (h2.symm ▸ inv_mem (Subgroup.mem_zpowers j0))
      · have hji_inv : j0 * i0 = (i0 * j0)⁻¹ := by
          have hij_sq : (i0 * j0) ^ 2 = zbar := by
            rw [sq]; calc i0 * j0 * (i0 * j0) = i0 * (j0 * i0 * j0⁻¹) * j0 ^ 2 := by group
            _ = i0 * i0⁻¹ * zbar := by rw [hj0i0, hj02]
            _ = zbar := by group
          rw [hij_ji]; calc i0 * j0 * zbar = (i0 * j0)⁻¹ * (i0 * j0) ^ 2 * zbar := by rw [sq]; group
          _ = (i0 * j0)⁻¹ := by rw [hij_sq, mul_assoc, ← sq, hzbar2, mul_one]
        rw [h, hji_inv, conj_inv c0, hc0_ij_eq, inv_inv] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hij_not_i (by
            have h1' : i0 * j0 = i0 := by calc i0 * j0 = ((i0 * j0)⁻¹)⁻¹ := (inv_inv _).symm
              _ = (i0⁻¹)⁻¹ := by rw [h1]
              _ = i0 := inv_inv i0
            rw [h1']; exact Subgroup.mem_zpowers i0)
        · exact hij_not_i (h2.symm ▸ inv_mem (Subgroup.mem_zpowers i0))
      · rw [h, ← hj0_inv, conj_inv c0, hc0j0, inv_inv] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h1.symm ▸ inv_mem (Subgroup.mem_zpowers j0)))
        · exact hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h2.symm ▸ Subgroup.mem_zpowers j0))
      · have hjiinv_eq : j0 * i0⁻¹ = i0 * j0 := by
          calc j0 * i0⁻¹ = j0 * (i0 * zbar) := by rw [hi0_inv]
          _ = (j0 * i0) * zbar := by group
          _ = (i0 * j0 * zbar) * zbar := by rw [hij_ji]
          _ = i0 * j0 := by rw [mul_assoc, ← sq, hzbar2, mul_one]
        rw [h, hjiinv_eq, hc0_ij_eq] at hc0_t_pm
        rcases hc0_t_pm with h1 | h2
        · exact hij_not_i (h1 ▸ Subgroup.mem_zpowers i0)
        · exact hij_not_i (inv_inv (i0 * j0) ▸ inv_mem (h2 ▸ Subgroup.mem_zpowers i0))
  let Ω : Subgroup H :=
    { carrier := {x : H | x ∈ K ∧ (∀ k ∈ K, x * k = k * x) ∧ x ^ 3 = 1}
      one_mem' := ⟨K.one_mem, fun k _ => by simp, one_pow 3⟩
      mul_mem' := fun {a b} ⟨haK, haZ, ha3⟩ ⟨hbK, hbZ, hb3⟩ =>
        ⟨K.mul_mem haK hbK, fun k hk => by rw [mul_assoc, hbZ k hk, ← mul_assoc, haZ k hk, mul_assoc],
         by have hcomm : Commute a b := haZ b hbK; rw [hcomm.mul_pow, ha3, hb3, one_mul]⟩
      inv_mem' := fun {a} ⟨haK, haZ, ha3⟩ =>
        ⟨K.inv_mem haK, fun k hk => by calc a⁻¹ * k = a⁻¹ * (k * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * k) * a⁻¹ := by rw [haZ k hk]
          _ = k * a⁻¹ := by group, by rw [inv_pow, ha3, inv_one]⟩ }
  have hΩ_norm : Ω.Normal :=
    { conj_mem := fun x ⟨hxK, hxZ, hx3⟩ g =>
        ⟨(Op_normal 3).conj_mem x hxK g,
         fun k hk => by
           have hk' := (Op_normal 3).conj_mem k hk g⁻¹
           have hc := hxZ (g⁻¹ * k * g) (by simpa using hk')
           calc g * x * g⁻¹ * k = g * (x * (g⁻¹ * k * g)) * g⁻¹ := by group
           _ = g * ((g⁻¹ * k * g) * x) * g⁻¹ := by rw [hc]
           _ = k * (g * x * g⁻¹) := by group,
         by rw [← conj_pow g, hx3]; group⟩ }
  have hΩ_comm : ∀ a b : Ω, a * b = b * a := fun a b => Subtype.ext (a.2.2.1 b.1 b.2.1)
  have hnorm_ord4_Q8_SL23 : ∀ (hnot16 : ¬ (Fintype.card (H ⧸ K) = 16)),
      ∀ (i j : H), orderOf i = 4 → orderOf j = 4 → i ^ 2 = z → j ^ 2 = z → j * i * j⁻¹ = i⁻¹ →
      (∀ x : H, x * i * x⁻¹ = i → π x ∈ Subgroup.zpowers (π i)) ∧
      (∀ x : H, x * i * x⁻¹ = i⁻¹ → π x * (π j)⁻¹ ∈ Subgroup.zpowers (π i)) := by
    intro hnot16 i j hi4 hj4 hi2 hj2 hjij
    have hi_bar4 : orderOf (π i) = 4 := by
      have hd : orderOf (π i) ∣ 4 := by rw [← hi4]; exact orderOf_map_dvd π i
      have hsq : (π i) ^ 2 ≠ 1 := by
        intro h1; rw [← map_pow, hi2] at h1; exact hzbar_ne1 h1
      have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π i)
      by_contra hne4
      have hd2 : orderOf (π i) ∣ 2 := by
        rcases (show orderOf (π i) = 1 ∨ orderOf (π i) = 2 ∨ orderOf (π i) = 3 by omega) with h1 | h2 | h3
        · rw [h1]; exact one_dvd 2
        · rw [h2]
        · rw [h3] at hd; exact absurd hd (by decide)
      exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
    have hC_i : ∀ x : H, x * i * x⁻¹ = i → π x ∈ Subgroup.zpowers (π i) := by
      intro x hxi
      have hxi_bar : π x * π i * (π x)⁻¹ = π i := by
        have h := congrArg π hxi; simpa [map_mul, map_inv] using h
      rcases hType with ⟨hcard8, i0, j0, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ8_cosets⟩ |
          ⟨hcard16, _⟩ |
          ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card, hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02,
            hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
      · have hq8 := q8_basic_props hzbar_ne1 hzbar2 (Q := ⊤) (by rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]; exact hcard8)
          trivial trivial hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not (fun w _ => hQ8_cosets w)
        exact hq8.2.2.1 (π i) trivial hi_bar4 (π x) trivial hxi_bar
      · exact absurd hcard16 hnot16
      · have hq8 := q8_basic_props hzbar_ne1 hzbar2 hQ_card hi0Q hj0Q hi0_ord hj0_ord hi02 hj02 hj0i0 hj0_not hQ_cosets
        have hidx_Q : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
          have h := Subgroup.card_mul_index Q
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
          rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
        have hiQ : π i ∈ Q := by
          have h3 : (QuotientGroup.mk' Q (π i)) ^ 3 = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (π i)); rwa [hidx_Q] at hd)
          have h4 : (QuotientGroup.mk' Q (π i)) ^ 4 = 1 := by rw [← map_pow, ← hi_bar4, pow_orderOf_eq_one, map_one]
          exact (mk'_eq_one_iff Q _).mp (by
            calc QuotientGroup.mk' Q (π i) =
                (QuotientGroup.mk' Q (π i)) ^ 4 * ((QuotientGroup.mk' Q (π i)) ^ 3)⁻¹ := by group
            _ = 1 := by rw [h4, h3]; group)
        have hxQ : π x ∈ Q := by
          by_contra hx_notQ
          have hc0_notQ : c0 ∉ Q := fun h => by
            have hd := orderOf_dvd_card (x := (⟨c0, h⟩ : Q)); rw [Subgroup.orderOf_mk, hc0_ord, hQ_card] at hd
            exact absurd hd (by decide)
          have hc0_bar3 : orderOf (QuotientGroup.mk' Q c0) = 3 := by
            have hd : orderOf (QuotientGroup.mk' Q c0) ∣ 3 := by
              have h := orderOf_map_dvd (QuotientGroup.mk' Q) c0; rwa [hc0_ord] at h
            have hne1 : QuotientGroup.mk' Q c0 ≠ 1 := fun h => hc0_notQ ((mk'_eq_one_iff Q c0).mp h)
            rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
            · exact absurd (orderOf_eq_one_iff.mp h1) hne1
            · exact h3
          have hgen : Subgroup.zpowers (QuotientGroup.mk' Q c0) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers, hc0_bar3, Nat.card_eq_fintype_card, hidx_Q]
          rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (QuotientGroup.mk' Q (π x))) with ⟨n, hn⟩
          have hn3 : (QuotientGroup.mk' Q c0) ^ n = (QuotientGroup.mk' Q c0) ^ (n % 3).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
            have hdiv := Int.mul_ediv_add_emod n 3
            conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (QuotientGroup.mk' Q c0) ^ (3 : ℤ) = 1 by
              rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; have h := pow_orderOf_eq_one (QuotientGroup.mk' Q c0); rwa [hc0_bar3] at h,
              one_zpow, one_mul]
          rw [hn3] at hn
          have hlt : (n % 3).toNat < 3 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 3); omega
          have hQ_pm : ∀ u ∈ Q, u * π i * u⁻¹ = π i ∨ u * π i * u⁻¹ = (π i)⁻¹ := by
            intro u huQ
            have hsqi : (π i) ^ 2 = zbar := by rw [← map_pow, hi2]
            have hi_inv : (π i)⁻¹ = π i * zbar := by
              calc (π i)⁻¹ = (π i)⁻¹ * (π i) ^ 2 * zbar := by rw [hsqi, mul_assoc, ← sq, hzbar2, mul_one]
              _ = π i * zbar := by rw [sq]; group
            have hinv_z := q8_inv_eq_or_mul_z hzbar2 hi02 hj02 hj0i0 hq8.1 hq8.2.2.2.1 hi0Q hj0Q
            have hprod_sq : (u * π i) ^ 2 = 1 ∨ (u * π i) ^ 2 = zbar := by
              rcases hinv_z (u * π i) (Q.mul_mem huQ hiQ) with h1 | hz'
              · left; rw [sq]; calc u * π i * (u * π i) = u * π i * (u * π i)⁻¹ := by rw [h1]
                _ = 1 := mul_inv_cancel _
              · right; rw [sq]
                calc u * π i * (u * π i) = u * π i * ((u * π i)⁻¹ * zbar) := by
                      have : u * π i = (u * π i)⁻¹ * zbar := by rw [hz', mul_assoc, ← sq, hzbar2, mul_one]
                      rw [← this]
                _ = zbar := by group
            have hcomm : u * π i * u⁻¹ * (π i)⁻¹ = 1 ∨ u * π i * u⁻¹ * (π i)⁻¹ = zbar := by
              rcases hinv_z u huQ with hu_i | hu_iz <;> rcases hprod_sq with hp1 | hpz
              · right; rw [hu_i, hi_inv]
                calc u * π i * u * (π i * zbar) = (u * π i) ^ 2 * zbar := by rw [sq]; group
                _ = zbar := by rw [hp1, one_mul]
              · left; rw [hu_i, hi_inv]
                calc u * π i * u * (π i * zbar) = (u * π i) ^ 2 * zbar := by rw [sq]; group
                _ = 1 := by rw [hpz, ← sq, hzbar2]
              · left; rw [hu_iz, hi_inv]
                calc u * π i * (u * zbar) * (π i * zbar) = (u * π i) * u * (π i * zbar) * zbar := by
                      rw [← mul_assoc (u * π i) u zbar, mul_assoc (u * π i * u) zbar (π i * zbar), ← mul_assoc zbar (π i) zbar, ← hq8.2.2.2.1 (π i) hiQ]; group
                _ = (u * π i) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
                _ = 1 := by rw [hp1, hzbar2, one_mul]
              · right; rw [hu_iz, hi_inv]
                calc u * π i * (u * zbar) * (π i * zbar) = (u * π i) * u * (π i * zbar) * zbar := by
                      rw [← mul_assoc (u * π i) u zbar, mul_assoc (u * π i * u) zbar (π i * zbar), ← mul_assoc zbar (π i) zbar, ← hq8.2.2.2.1 (π i) hiQ]; group
                _ = (u * π i) ^ 2 * zbar ^ 2 := by rw [sq, sq]; group
                _ = zbar := by rw [hpz, hzbar2, mul_one]
            rcases hcomm with h1 | hz'
            · left; exact eq_of_mul_inv_eq_one h1
            · right; rw [hi_inv]; calc u * π i * u⁻¹ = (u * π i * u⁻¹ * (π i)⁻¹) * π i := by group
              _ = zbar * π i := by rw [hz']
              _ = π i * zbar := (hq8.2.2.2.1 (π i) hiQ).symm
          have hc0_no : c0 * π i * c0⁻¹ ≠ π i ∧ c0 * π i * c0⁻¹ ≠ (π i)⁻¹ := by
            have hc0_ij_eq : c0 * (i0 * j0) * c0⁻¹ = i0 := by
              have hi0_inv : i0⁻¹ = i0 * zbar := by
                calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
                _ = i0 * zbar := by rw [sq]; group
              have hij_ji : j0 * i0 = i0 * j0 * zbar := by
                calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                _ = i0⁻¹ * j0 := by rw [hj0i0]
                _ = i0 * zbar * j0 := by rw [hi0_inv]
                _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
              calc c0 * (i0 * j0) * c0⁻¹ = (c0 * i0 * c0⁻¹) * (c0 * j0 * c0⁻¹) := by group
              _ = j0 * (i0 * j0) := by rw [hc0i0, hc0j0]
              _ = (i0 * j0 * zbar) * j0 := by rw [← mul_assoc, hij_ji]
              _ = i0 * j0 * (j0 * zbar) := by rw [mul_assoc (i0 * j0) zbar j0, ← hq8.2.2.2.1 j0 hj0Q]
              _ = i0 * j0 ^ 2 * zbar := by rw [sq]; group
              _ = i0 * zbar ^ 2 := by rw [hj02]; change i0 * zbar * zbar = i0 * zbar ^ 2; rw [mul_assoc, ← sq]
              _ = i0 := by rw [hzbar2, mul_one]
            have hij_not_i : i0 * j0 ∉ Subgroup.zpowers i0 := fun h =>
              hj0_not (by have := mul_mem (inv_mem (Subgroup.mem_zpowers i0)) h; simpa using this)
            have hij_not_j : i0 * j0 ∉ Subgroup.zpowers j0 := fun h => by
              have hi_in_j : i0 ∈ Subgroup.zpowers j0 := by
                have h1 := mul_mem h (inv_mem (Subgroup.mem_zpowers j0)); simpa using h1
              rcases Subgroup.mem_zpowers_iff.mp hi_in_j with ⟨m, hm⟩
              have hc : j0 * i0 * j0⁻¹ = i0 := by rw [← hm]; group
              have hsq : i0 ^ 2 = 1 := by
                have : i0 = i0⁻¹ := hc.symm.trans hj0i0
                rw [sq]; calc i0 * i0 = i0 * i0⁻¹ := by rw [← this]
                _ = 1 := mul_inv_cancel i0
              exact hzbar_ne1 (hi02.symm.trans hsq)
            have hi0_inv : i0⁻¹ = i0 * zbar := by
              calc i0⁻¹ = i0⁻¹ * i0 ^ 2 * zbar := by rw [hi02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = i0 * zbar := by rw [sq]; group
            have hj0_inv : j0⁻¹ = j0 * zbar := by
              calc j0⁻¹ = j0⁻¹ * j0 ^ 2 * zbar := by rw [hj02, mul_assoc, ← sq, hzbar2, mul_one]
              _ = j0 * zbar := by rw [sq]; group
            have hij_ji : j0 * i0 = i0 * j0 * zbar := by
              calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
              _ = i0⁻¹ * j0 := by rw [hj0i0]
              _ = i0 * zbar * j0 := by rw [hi0_inv]
              _ = i0 * j0 * zbar := by rw [mul_assoc, ← hq8.2.2.2.1 j0 hj0Q, ← mul_assoc]
            rcases hq8.1 (π i) hiQ with h | h | h | h | h | h | h | h
            · rw [h, orderOf_one] at hi_bar4; omega
            · rw [h, hc0i0]; exact ⟨fun h' => hj0_not (h'.symm ▸ Subgroup.mem_zpowers i0),
                fun h' => hj0_not (h'.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · exfalso; rw [h] at hi_bar4; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [hi_bar4] at hd; exact absurd hd (by decide)
            · rw [h, conj_inv c0, hc0i0, inv_inv]
              exact ⟨fun h' => hj0_not (inv_inv j0 ▸ inv_mem (h'.symm ▸ inv_mem (Subgroup.mem_zpowers i0))),
                fun h' => hj0_not (inv_inv j0 ▸ inv_mem (h'.symm ▸ Subgroup.mem_zpowers i0))⟩
            · rw [h, hc0j0]; exact ⟨fun h' => hij_not_j (h'.symm ▸ Subgroup.mem_zpowers j0),
                fun h' => hij_not_j (h'.symm ▸ inv_mem (Subgroup.mem_zpowers j0))⟩
            · have hji_inv : j0 * i0 = (i0 * j0)⁻¹ := by
                have hij_sq : (i0 * j0) ^ 2 = zbar := by
                  rw [sq]; calc i0 * j0 * (i0 * j0) = i0 * (j0 * i0 * j0⁻¹) * j0 ^ 2 := by group
                  _ = i0 * i0⁻¹ * zbar := by rw [hj0i0, hj02]
                  _ = zbar := by group
                rw [hij_ji]; calc i0 * j0 * zbar = (i0 * j0)⁻¹ * (i0 * j0) ^ 2 * zbar := by rw [sq]; group
                _ = (i0 * j0)⁻¹ := by rw [hij_sq, mul_assoc, ← sq, hzbar2, mul_one]
              rw [h, hji_inv, conj_inv c0, hc0_ij_eq, inv_inv]
              exact ⟨fun h' => hij_not_i (by
                  have h1' : i0 * j0 = i0 := by calc i0 * j0 = ((i0 * j0)⁻¹)⁻¹ := (inv_inv _).symm
                    _ = (i0⁻¹)⁻¹ := by rw [h']
                    _ = i0 := inv_inv i0
                  rw [h1']; exact Subgroup.mem_zpowers i0),
                fun h' => hij_not_i (h'.symm ▸ inv_mem (Subgroup.mem_zpowers i0))⟩
            · rw [h, ← hj0_inv, conj_inv c0, hc0j0, inv_inv]
              exact ⟨fun h' => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h'.symm ▸ inv_mem (Subgroup.mem_zpowers j0))),
                fun h' => hij_not_j (inv_inv (i0 * j0) ▸ inv_mem (h'.symm ▸ Subgroup.mem_zpowers j0))⟩
            · have hjiinv_eq : j0 * i0⁻¹ = i0 * j0 := by
                calc j0 * i0⁻¹ = j0 * (i0 * zbar) := by rw [hi0_inv]
                _ = (j0 * i0) * zbar := by group
                _ = (i0 * j0 * zbar) * zbar := by rw [hij_ji]
                _ = i0 * j0 := by rw [mul_assoc, ← sq, hzbar2, mul_one]
              rw [h, hjiinv_eq, hc0_ij_eq]
              exact ⟨fun h' => hij_not_i (h' ▸ Subgroup.mem_zpowers i0),
                fun h' => hij_not_i (inv_inv (i0 * j0) ▸ inv_mem (h' ▸ Subgroup.mem_zpowers i0))⟩
          interval_cases (n % 3).toNat
          · rw [pow_zero] at hn; exact hx_notQ ((mk'_eq_one_iff Q _).mp hn.symm)
          · rw [pow_one] at hn
            let u := c0⁻¹ * π x
            have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, ← hn, inv_mul_cancel])
            have hx_eq : π x = c0 * u := by dsimp [u]; group
            rw [hx_eq] at hxi_bar
            have h1 : c0 * (u * π i * u⁻¹) * c0⁻¹ = π i := by simpa [mul_assoc] using hxi_bar
            rcases hQ_pm u huQ with hu1 | hu2
            · rw [hu1] at h1; exact hc0_no.1 h1
            · rw [hu2, conj_inv c0] at h1
              exact hc0_no.2 (by rw [← inv_inv (c0 * π i * c0⁻¹), h1])
          · let u := (c0 ^ 2)⁻¹ * π x
            have huQ : u ∈ Q := (mk'_eq_one_iff Q _).mp (by rw [map_mul, map_inv, map_pow, ← hn, inv_mul_cancel])
            have hx_eq : π x = c0 ^ 2 * u := by dsimp [u]; group
            have hc02 : c0 ^ 2 = c0⁻¹ := by
              have hc03 : c0 ^ (2 + 1) = 1 := by have h := pow_orderOf_eq_one c0; rwa [hc0_ord] at h
              calc c0 ^ 2 = c0 ^ (2 + 1) * c0⁻¹ := by rw [pow_succ]; group
              _ = c0⁻¹ := by rw [hc03, one_mul]
            rw [hx_eq, hc02] at hxi_bar
            have h1 : c0⁻¹ * (u * π i * u⁻¹) * c0 = π i := by simpa [mul_assoc] using hxi_bar
            rcases hQ_pm u huQ with hu1 | hu2
            · rw [hu1] at h1
              exact hc0_no.1 (by calc c0 * π i * c0⁻¹ = c0 * (c0⁻¹ * π i * c0) * c0⁻¹ := by rw [h1]
                _ = π i := by group)
            · rw [hu2] at h1
              have h1' : (c0⁻¹ * π i * c0)⁻¹ = π i := by calc (c0⁻¹ * π i * c0)⁻¹ = c0⁻¹ * (π i)⁻¹ * c0 := by group
                _ = π i := h1
              have h2 : c0⁻¹ * π i * c0 = (π i)⁻¹ := by rw [← inv_inv (c0⁻¹ * π i * c0), h1']
              exact hc0_no.2 (by calc c0 * π i * c0⁻¹ = c0 * (c0⁻¹ * π i * c0)⁻¹ * c0⁻¹ := by rw [h2, inv_inv]
                _ = (π i)⁻¹ := by group)
        exact hq8.2.2.1 (π i) hiQ hi_bar4 (π x) hxQ hxi_bar
    refine ⟨hC_i, fun x hxi_inv => ?_⟩
    have hfix : (x * j⁻¹) * i * (x * j⁻¹)⁻¹ = i := by
      have hjinv : j⁻¹ * i * j = i⁻¹ := by
        have h1 : j * i⁻¹ * j⁻¹ = i := by rw [conj_inv j, hjij, inv_inv]
        calc j⁻¹ * i * j = j⁻¹ * (j * i⁻¹ * j⁻¹) * j := by rw [h1]
        _ = i⁻¹ := by group
      calc x * j⁻¹ * i * (x * j⁻¹)⁻¹ = x * (j⁻¹ * i * j) * x⁻¹ := by group
      _ = x * i⁻¹ * x⁻¹ := by rw [hjinv]
      _ = (x * i * x⁻¹)⁻¹ := map_inv (MulAut.conj x) i
      _ = i := by rw [hxi_inv, inv_inv]
    have h := hC_i (x * j⁻¹) hfix
    simpa [map_mul, map_inv] using h
  by_cases hCaseI : ∃ y ∈ Ω, y ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ ρ y v = v
  · -- ========================================================================
    rcases hCaseI with ⟨y, ⟨hyK, hyZ, hy3_pow⟩, hy_ne1, hv_ex⟩
    have hy3 : orderOf y = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hy3_pow) with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hy_ne1
      · exact h3
    obtain ⟨hdim_Wy, hCK_comm_Wy, i, j, c, u, hiMy, hjMy, hi4, hj4, hi2, hj2, hjij,
      hcK, hc_y, hi_c, hj_c, hc_act, huK, hu_y, hi_u, hj_u, hu3_Wy, hi_cent_CK_Wy,
      ⟨w5, hw5_Wy, hw5_ne, hw5_i, hw5_u⟩⟩ :=
      hmbar_apply y hyK hy3 hv_ex
    have hK_stab_Wy : ∀ k ∈ K, ∀ v ∈ ({v : V | ρ y v = v} : Set V), ρ k v ∈ ({v : V | ρ y v = v} : Set V) := by
      intro k hkK v hv; change ρ y (ρ k v) = ρ k v
      rw [← LinearEquiv.mul_apply, ← map_mul, hyZ k hkK, map_mul, LinearEquiv.mul_apply, hv]
    have hK_comm_Wy : ∀ a ∈ K, ∀ b ∈ K, ∀ v : V, ρ y v = v → ρ (a * b) v = ρ (b * a) v := fun a ha b hb v hv =>
      hCK_comm_Wy a ha b hb (hyZ a ha).symm (hyZ b hb).symm v hv
    have hkill_from_Ni :
        (∀ x : H, x * i * x⁻¹ = i → π x ∈ Subgroup.zpowers (π i)) →
        (∀ x : H, x * i * x⁻¹ = i⁻¹ → π x * (π j)⁻¹ ∈ Subgroup.zpowers (π i)) →
        False := by
      intro hCi hNi
      have hcomm_i_cu : Commute i (c * u) := by
        rw [commute_iff_eq]
        calc i * (c * u) = (i * c * i⁻¹) * (i * u * i⁻¹) * i := by group
        _ = c * u * i := by rw [hi_c, hi_u]
      have hcu_K : c * u ∈ K := K.mul_mem hcK huK
      have hcu_ne1 : c * u ≠ 1 := by
        intro h1
        have hjw5_Wy : ρ j w5 ∈ ({v : V | ρ y v = v} : Set V) := by
          change ρ y (ρ j w5) = ρ j w5
          have hmem : j⁻¹ * y * j ∈ Subgroup.zpowers y := by
            have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hjMy) y).mp (Subgroup.mem_zpowers y); simpa using h
          have hfix : ∀ w ∈ Subgroup.zpowers y, ρ w w5 = w5 := by
            rintro w ⟨n, rfl⟩
            induction n using Int.induction_on with
            | zero => simp
            | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hw5_Wy, ih]
            | pred n ih =>
              have hyinv : ρ y⁻¹ w5 = w5 := by
                have h := congrArg (ρ y⁻¹) hw5_Wy
                rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
              dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
          have h2 := congrArg (ρ j) (hfix _ hmem)
          rw [← LinearEquiv.mul_apply, ← map_mul, show j * (j⁻¹ * y * j) = y * j by group,
            map_mul, LinearEquiv.mul_apply] at h2; exact h2
        rcases hw5_u with hu3 | hu9
        · have hcu_w5 : ρ (c * u) w5 = (9 : ZMod 13) • w5 := by
            rw [map_mul, LinearEquiv.mul_apply, hu3, map_smul, hc_act w5 hw5_Wy, smul_smul]; rfl
          rw [h1, map_one] at hcu_w5
          have h8 : (8 : ZMod 13) • w5 = 0 := by
            have : (9 : ZMod 13) • w5 - (1 : ZMod 13) • w5 = 0 := by rw [← hcu_w5, one_smul]; simp
            rwa [← sub_smul] at this
          exact hw5_ne (by
            calc w5 = ((5 : ZMod 13) * 8) • w5 := by have : (5 : ZMod 13) * 8 = 1 := (by decide); rw [this, one_smul]
            _ = (5 : ZMod 13) • ((8 : ZMod 13) • w5) := mul_smul 5 8 _
            _ = 0 := by rw [h8, smul_zero])
        · have hu_jw5 : ρ u (ρ j w5) = (3 : ZMod 13) • ρ j w5 := by
            have huj : u * j = j * u⁻¹ := by
              have hju' : j⁻¹ * u * j = u⁻¹ := by
                have h2 : j * u⁻¹ * j⁻¹ = u := by rw [conj_inv j, hj_u, inv_inv]
                calc j⁻¹ * u * j = j⁻¹ * (j * u⁻¹ * j⁻¹) * j := by rw [h2]
                _ = u⁻¹ := by group
              calc u * j = j * (j⁻¹ * u * j) := by group
              _ = j * u⁻¹ := by rw [hju']
            have huinv_w5 : ρ u⁻¹ w5 = (3 : ZMod 13) • w5 := by
              have h2 := congrArg (ρ u⁻¹) hu9
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h2
              have h3 := congrArg (fun v : V => (3 : ZMod 13) • v) h2
              simp only [smul_smul] at h3
              have : (3 : ZMod 13) * 9 = 1 := by decide
              rw [this, one_smul] at h3; exact h3.symm
            calc ρ u (ρ j w5) = ρ (u * j) w5 := by simp
            _ = ρ (j * u⁻¹) w5 := by rw [huj]
            _ = ρ j (ρ u⁻¹ w5) := by simp
            _ = ρ j ((3 : ZMod 13) • w5) := by rw [huinv_w5]
            _ = (3 : ZMod 13) • ρ j w5 := map_smul _ _ _
          have hcu_jw5 : ρ (c * u) (ρ j w5) = (9 : ZMod 13) • ρ j w5 := by
            rw [map_mul, LinearEquiv.mul_apply, hu_jw5, map_smul, hc_act (ρ j w5) hjw5_Wy, smul_smul]; rfl
          rw [h1, map_one] at hcu_jw5
          have h8 : (8 : ZMod 13) • ρ j w5 = 0 := by
            have : (9 : ZMod 13) • ρ j w5 - (1 : ZMod 13) • ρ j w5 = 0 := by rw [← hcu_jw5, one_smul]; simp
            rwa [← sub_smul] at this
          have hjw0 : ρ j w5 = 0 := by
            calc ρ j w5 = ((5 : ZMod 13) * 8) • ρ j w5 := by have : (5 : ZMod 13) * 8 = 1 := (by decide); rw [this, one_smul]
            _ = (5 : ZMod 13) • ((8 : ZMod 13) • ρ j w5) := mul_smul 5 8 _
            _ = 0 := by rw [h8, smul_zero]
          exact hw5_ne ((ρ j).injective (hjw0.trans (map_zero (ρ j)).symm))
      obtain ⟨s_cu, hs_cu⟩ := hK ⟨c * u, hcu_K⟩
      obtain ⟨x, k, hk_mod, hxi, hxcu⟩ := exists_conj_mod12_of_SR hSR hcomm_i_cu hi4 hcu_ne1
        ⟨s_cu, congrArg Subtype.val hs_cu⟩
      rcases hk_mod with hk5 | hk7 | hk11
      · have hxi1 : x * i * x⁻¹ = i := by rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 1 by omega, pow_one]
        rcases Subgroup.mem_zpowers_iff.mp (hCi x hxi1) with ⟨m, hm⟩
        let kx := x * (i ^ m)⁻¹
        have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by change π (x * (_ ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
        have hx_eq : x = kx * i ^ m := by dsimp [kx]; group
        have him_cu : i ^ m * (c * u) * (i ^ m)⁻¹ = c * u := by
          have hc := hcomm_i_cu.zpow_left m
          calc i ^ m * (c * u) * (i ^ m)⁻¹ = (c * u) * i ^ m * (i ^ m)⁻¹ := by rw [hc.eq]
          _ = c * u := by group
        have hkx_cu : kx * (c * u) * kx⁻¹ = (c * u) ^ k := by
          rw [← hxcu, hx_eq]
          symm
          calc kx * i ^ m * (c * u) * (kx * i ^ m)⁻¹ = kx * (i ^ m * (c * u) * (i ^ m)⁻¹) * kx⁻¹ := by group
          _ = kx * (c * u) * kx⁻¹ := by rw [him_cu]
        have hkx_odd : Odd (orderOf kx) := by
          obtain ⟨t, ht⟩ := hK ⟨kx, hkxK⟩
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
            (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)) with ⟨e, _, he⟩
          rw [he]; exact Odd.pow (by decide : Odd 3)
        exact odd_order_not_conj_pow_mod3 hkx_odd hcu_ne1 ⟨s_cu, congrArg Subtype.val hs_cu⟩ (by omega) hkx_cu
      · have hxi_inv : x * i * x⁻¹ = i⁻¹ := by
          rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 3 by omega]
          calc i ^ 3 = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = i⁻¹ := by rw [← hi4, pow_orderOf_eq_one, one_mul]
        rcases Subgroup.mem_zpowers_iff.mp (hNi x hxi_inv) with ⟨m, hm⟩
        let kx := x * (i ^ m * j)⁻¹
        have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
          change π (x * (i ^ m * j)⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
        have hx_eq : x = kx * i ^ m * j := by dsimp [kx]; group
        have him_cu' : i ^ m * (c * u⁻¹) * (i ^ m)⁻¹ = c * u⁻¹ := by
          have hc : Commute i (c * u⁻¹) := by
            rw [commute_iff_eq]
            calc i * (c * u⁻¹) = (i * c * i⁻¹) * (i * u * i⁻¹)⁻¹ * i := by group
            _ = c * u⁻¹ * i := by rw [hi_c, hi_u]
          have hcm := hc.zpow_left m
          calc i ^ m * (c * u⁻¹) * (i ^ m)⁻¹ = (c * u⁻¹) * i ^ m * (i ^ m)⁻¹ := by rw [hcm.eq]
          _ = c * u⁻¹ := by group
        have hkx_eq : kx * (c * u⁻¹) * kx⁻¹ = (c * u) ^ k := by
          rw [← hxcu, hx_eq]
          symm
          calc kx * i ^ m * j * (c * u) * (kx * i ^ m * j)⁻¹
              = kx * (i ^ m * ((j * c * j⁻¹) * (j * u * j⁻¹)) * (i ^ m)⁻¹) * kx⁻¹ := by group
          _ = kx * (i ^ m * (c * u⁻¹) * (i ^ m)⁻¹) * kx⁻¹ := by rw [hj_c, hj_u]
          _ = kx * (c * u⁻¹) * kx⁻¹ := by rw [him_cu']
        have hlhs_w5 : ρ (kx * (c * u⁻¹) * kx⁻¹) w5 = ρ (c * u⁻¹) w5 := by
          have hkxinv_Wy : ρ kx⁻¹ w5 ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy kx⁻¹ (K.inv_mem hkxK) w5 hw5_Wy
          have hcomm_w5 := hK_comm_Wy kx hkxK (c * u⁻¹) (K.mul_mem hcK (K.inv_mem huK)) (ρ kx⁻¹ w5) hkxinv_Wy
          calc ρ (kx * (c * u⁻¹) * kx⁻¹) w5 = ρ (kx * (c * u⁻¹)) (ρ kx⁻¹ w5) := by simp [mul_assoc]
          _ = ρ ((c * u⁻¹) * kx) (ρ kx⁻¹ w5) := hcomm_w5
          _ = ρ (c * u⁻¹) w5 := by simp [mul_assoc]
        have hcu_pow_Wy : ∀ n : ℕ, ∀ v : V, ρ y v = v → ρ ((c * u) ^ n) v = (3 : ZMod 13) ^ n • ρ (u ^ n) v := by
          intro n; induction n with
          | zero => intro v _; simp
          | succ n ih =>
            intro v hv
            have hu_Wy : ρ u v ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy u huK v hv
            have hcu_Wy : ρ (c * u) v ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy (c * u) hcu_K v hv
            rw [pow_succ, map_mul, LinearEquiv.mul_apply, ih (ρ (c * u) v) hcu_Wy]
            rw [map_mul, LinearEquiv.mul_apply, hc_act (ρ u v) hu_Wy, map_smul, smul_smul, ← pow_succ]
            congr 1; rw [pow_succ, map_mul, LinearEquiv.mul_apply]
        have hact_eq : ρ (c * u⁻¹) w5 = (3 : ZMod 13) ^ k • ρ (u ^ k) w5 := by
          rw [← hlhs_w5, hkx_eq]; exact hcu_pow_Wy k w5 hw5_Wy
        have h3k : (3 : ZMod 13) ^ k = 3 := by
          have hdiv := (Nat.div_add_mod k 3).symm
          have h33 : (3 : ZMod 13) ^ 3 = 1 := by decide
          rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul, show k % 3 = 1 by omega, pow_one]
        have huk_w5 : ρ (u ^ k) w5 = ρ u w5 := by
          have hdiv := (Nat.div_add_mod k 3).symm
          rw [hdiv, pow_add, pow_mul, map_mul, LinearEquiv.mul_apply, show k % 3 = 1 by omega, pow_one]
          have hu_Wy : ρ u w5 ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy u huK w5 hw5_Wy
          have hiter3' : ∀ t : ℕ, ρ ((u ^ 3) ^ t) (ρ u w5) = ρ u w5 := fun t => by
            induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hu3_Wy (ρ u w5) hu_Wy, ih]
          exact hiter3' (k / 3)
        rw [h3k, huk_w5, map_mul, LinearEquiv.mul_apply, hc_act _ (hK_stab_Wy u⁻¹ (K.inv_mem huK) w5 hw5_Wy)] at hact_eq
        have hu_eq : ρ u⁻¹ w5 = ρ u w5 := by
          have h := congrArg (fun v : V => (9 : ZMod 13) • v) hact_eq
          simp only [smul_smul] at h
          have : (9 : ZMod 13) * 3 = 1 := by decide
          rwa [this, one_smul, one_smul] at h
        rcases hw5_u with hu3 | hu9
        · have huinv : ρ u⁻¹ w5 = (9 : ZMod 13) • w5 := by
            have h := congrArg (ρ u⁻¹) hu3
            rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h
            have h2 := congrArg (fun v : V => (9 : ZMod 13) • v) h
            simp only [smul_smul] at h2; have : (9 : ZMod 13) * 3 = 1 := by decide
            rw [this, one_smul] at h2; exact h2.symm
          rw [huinv, hu3] at hu_eq
          have h6 : (6 : ZMod 13) • w5 = 0 := by
            have : (9 : ZMod 13) • w5 - (3 : ZMod 13) • w5 = 0 := by rw [hu_eq, sub_self]
            rwa [← sub_smul] at this
          exact hw5_ne (by
            calc w5 = ((11 : ZMod 13) * 6) • w5 := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
            _ = (11 : ZMod 13) • ((6 : ZMod 13) • w5) := mul_smul 11 6 _
            _ = 0 := by rw [h6, smul_zero])
        · have huinv : ρ u⁻¹ w5 = (3 : ZMod 13) • w5 := by
            have h := congrArg (ρ u⁻¹) hu9
            rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h
            have h2 := congrArg (fun v : V => (3 : ZMod 13) • v) h
            simp only [smul_smul] at h2; have : (3 : ZMod 13) * 9 = 1 := by decide
            rw [this, one_smul] at h2; exact h2.symm
          rw [huinv, hu9] at hu_eq
          have h6 : (6 : ZMod 13) • w5 = 0 := by
            have : (9 : ZMod 13) • w5 - (3 : ZMod 13) • w5 = 0 := by rw [← hu_eq, sub_self]
            rwa [← sub_smul] at this
          exact hw5_ne (by
            calc w5 = ((11 : ZMod 13) * 6) • w5 := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
            _ = (11 : ZMod 13) • ((6 : ZMod 13) • w5) := mul_smul 11 6 _
            _ = 0 := by rw [h6, smul_zero])
      · have hxi_inv : x * i * x⁻¹ = i⁻¹ := by
          rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 3 by omega]
          calc i ^ 3 = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
          _ = i⁻¹ := by rw [← hi4, pow_orderOf_eq_one, one_mul]
        rcases Subgroup.mem_zpowers_iff.mp (hNi x hxi_inv) with ⟨m, hm⟩
        let kx := x * (i ^ m * j)⁻¹
        have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
          change π (x * (i ^ m * j)⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
        have hx_eq : x = kx * i ^ m * j := by dsimp [kx]; group
        have him_cu' : i ^ m * (c * u⁻¹) * (i ^ m)⁻¹ = c * u⁻¹ := by
          have hc : Commute i (c * u⁻¹) := by
            rw [commute_iff_eq]
            calc i * (c * u⁻¹) = (i * c * i⁻¹) * (i * u * i⁻¹)⁻¹ * i := by group
            _ = c * u⁻¹ * i := by rw [hi_c, hi_u]
          have hcm := hc.zpow_left m
          calc i ^ m * (c * u⁻¹) * (i ^ m)⁻¹ = (c * u⁻¹) * i ^ m * (i ^ m)⁻¹ := by rw [hcm.eq]
          _ = c * u⁻¹ := by group
        have hkx_eq : kx * (c * u⁻¹) * kx⁻¹ = (c * u) ^ k := by
          rw [← hxcu, hx_eq]
          symm
          calc kx * i ^ m * j * (c * u) * (kx * i ^ m * j)⁻¹
              = kx * (i ^ m * ((j * c * j⁻¹) * (j * u * j⁻¹)) * (i ^ m)⁻¹) * kx⁻¹ := by group
          _ = kx * (i ^ m * (c * u⁻¹) * (i ^ m)⁻¹) * kx⁻¹ := by rw [hj_c, hj_u]
          _ = kx * (c * u⁻¹) * kx⁻¹ := by rw [him_cu']
        have hlhs_w5 : ρ (kx * (c * u⁻¹) * kx⁻¹) w5 = ρ (c * u⁻¹) w5 := by
          have hkxinv_Wy : ρ kx⁻¹ w5 ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy kx⁻¹ (K.inv_mem hkxK) w5 hw5_Wy
          have hcomm_w5 := hK_comm_Wy kx hkxK (c * u⁻¹) (K.mul_mem hcK (K.inv_mem huK)) (ρ kx⁻¹ w5) hkxinv_Wy
          calc ρ (kx * (c * u⁻¹) * kx⁻¹) w5 = ρ (kx * (c * u⁻¹)) (ρ kx⁻¹ w5) := by simp [mul_assoc]
          _ = ρ ((c * u⁻¹) * kx) (ρ kx⁻¹ w5) := hcomm_w5
          _ = ρ (c * u⁻¹) w5 := by simp [mul_assoc]
        have hcu_pow_Wy : ∀ n : ℕ, ∀ v : V, ρ y v = v → ρ ((c * u) ^ n) v = (3 : ZMod 13) ^ n • ρ (u ^ n) v := by
          intro n; induction n with
          | zero => intro v _; simp
          | succ n ih =>
            intro v hv
            have hu_Wy : ρ u v ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy u huK v hv
            have hcu_Wy : ρ (c * u) v ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy (c * u) hcu_K v hv
            rw [pow_succ, map_mul, LinearEquiv.mul_apply, ih (ρ (c * u) v) hcu_Wy]
            rw [map_mul, LinearEquiv.mul_apply, hc_act (ρ u v) hu_Wy, map_smul, smul_smul, ← pow_succ]
            congr 1; rw [pow_succ, map_mul, LinearEquiv.mul_apply]
        have hact_eq : ρ (c * u⁻¹) w5 = (3 : ZMod 13) ^ k • ρ (u ^ k) w5 := by
          rw [← hlhs_w5, hkx_eq]; exact hcu_pow_Wy k w5 hw5_Wy
        have h3k : (3 : ZMod 13) ^ k = 9 := by
          have hdiv := (Nat.div_add_mod k 3).symm
          have h33 : (3 : ZMod 13) ^ 3 = 1 := by decide
          rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul, show k % 3 = 2 by omega]; rfl
        have huk_w5 : ρ (u ^ k) w5 = ρ u⁻¹ w5 := by
          have hdiv := (Nat.div_add_mod k 3).symm
          have hu2_Wy : ρ (u ^ 2) w5 ∈ ({v : V | ρ y v = v} : Set V) := hK_stab_Wy (u ^ 2) (pow_mem huK 2) w5 hw5_Wy
          have hiter3' : ∀ t : ℕ, ρ ((u ^ 3) ^ t) (ρ (u ^ 2) w5) = ρ (u ^ 2) w5 := fun t => by
            induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hu3_Wy _ hu2_Wy, ih]
          rw [hdiv, pow_add, pow_mul, map_mul, LinearEquiv.mul_apply, show k % 3 = 2 by omega, hiter3' (k / 3)]
          have h3 := hu3_Wy (ρ u⁻¹ w5) (hK_stab_Wy u⁻¹ (K.inv_mem huK) w5 hw5_Wy)
          calc ρ (u ^ 2) w5 = ρ (u ^ 3 * u⁻¹) w5 := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
          _ = ρ (u ^ 3) (ρ u⁻¹ w5) := by simp
          _ = ρ u⁻¹ w5 := h3
        rw [h3k, huk_w5, map_mul, LinearEquiv.mul_apply, hc_act _ (hK_stab_Wy u⁻¹ (K.inv_mem huK) w5 hw5_Wy)] at hact_eq
        have h6 : (6 : ZMod 13) • ρ u⁻¹ w5 = 0 := by
          have : (9 : ZMod 13) • ρ u⁻¹ w5 - (3 : ZMod 13) • ρ u⁻¹ w5 = 0 := by rw [← hact_eq, sub_self]
          rwa [← sub_smul] at this
        have huinv0 : ρ u⁻¹ w5 = 0 := by
          calc ρ u⁻¹ w5 = ((11 : ZMod 13) * 6) • ρ u⁻¹ w5 := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
          _ = (11 : ZMod 13) • ((6 : ZMod 13) • ρ u⁻¹ w5) := mul_smul 11 6 _
          _ = 0 := by rw [h6, smul_zero]
        exact hw5_ne ((ρ u⁻¹).injective (huinv0.trans (map_zero (ρ u⁻¹)).symm))
    by_cases h16 : Fintype.card (H ⧸ K) = 16
    · -- Case I for `Q_16`:
      rcases hType with ⟨h8, _⟩ | ⟨hcard16, a0, b0, ha0_ord, ha04, hb02, hb0a0, hb0_not, hQ16_cosets⟩ | ⟨h24, _⟩
      · dsimp only [K] at h16; omega
      · obtain ⟨hC_a0, hCl_a0, hout_ord4, hMy_le4⟩ :=
          hQ16_props hcard16 a0 b0 ha0_ord ha04 hb02 hb0a0 hb0_not hQ16_cosets
        obtain ⟨aH, haH_map, haH_ord⟩ := lift_two_element_exact K hK (e := 3) ha0_ord
        have haH_no_fix : ∀ k ∈ K, k ≠ 1 → aH * k * aH⁻¹ ≠ k := by
          intro k hkK hk1 hfix
          have hcomm : Commute aH k := by rw [commute_iff_eq]; calc aH * k = (aH * k * aH⁻¹) * aH := by group
            _ = k * aH := by rw [hfix]
          exact no_order24_of_conj_pm1 hSR K hK haH_ord (haH_map ▸ hC_a0) (haH_map ▸ hCl_a0) k hkK hk1 hcomm
        have haH2_in_My : aH ^ 2 ∈ Subgroup.normalizer (Subgroup.zpowers y) := by
          have hex_a2 : π i ∈ Subgroup.zpowers a0 ∨ π j ∈ Subgroup.zpowers a0 ∨ π (i * j) ∈ Subgroup.zpowers a0 := by
            by_contra hnot; push Not at hnot
            rcases hnot with ⟨hi_out, hj_out, hij_out⟩
            rcases (hQ16_cosets (π i)).resolve_left hi_out with hi_c
            rcases (hQ16_cosets (π j)).resolve_left hj_out with hj_c
            rcases Subgroup.mem_zpowers_iff.mp hi_c with ⟨m, hm⟩
            rcases Subgroup.mem_zpowers_iff.mp hj_c with ⟨n, hn⟩
            have hi_eq : π i = b0 * a0 ^ m := by calc π i = b0 * (b0⁻¹ * π i) := by group
              _ = b0 * a0 ^ m := by rw [← hm]
            have hj_eq : π j = b0 * a0 ^ n := by calc π j = b0 * (b0⁻¹ * π j) := by group
              _ = b0 * a0 ^ n := by rw [← hn]
            apply hij_out
            rw [map_mul, hi_eq, hj_eq]
            have h1 : b0 * a0 ^ m * (b0 * a0 ^ n) = b0 ^ 2 * (b0⁻¹ * a0 ^ m * b0) * a0 ^ n := by group
            have hbm : b0⁻¹ * a0 ^ m * b0 = (a0 ^ m)⁻¹ := by
              have h2 : b0 * (a0 ^ m)⁻¹ * b0⁻¹ = a0 ^ m := by
                rw [conj_inv b0, conj_zpow b0, hb0a0, inv_zpow, inv_inv]
              calc b0⁻¹ * a0 ^ m * b0 = b0⁻¹ * (b0 * (a0 ^ m)⁻¹ * b0⁻¹) * b0 := by rw [h2]
              _ = (a0 ^ m)⁻¹ := by group
            rw [h1, hb02, ← ha04, hbm, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
            exact ⟨4 + -m + n, rfl⟩
          have hq_in_a2 : ∀ q ∈ Subgroup.normalizer (Subgroup.zpowers y), orderOf q = 4 →
              π q ∈ Subgroup.zpowers a0 → aH ^ 2 ∈ Subgroup.normalizer (Subgroup.zpowers y) := by
            intro q hqMy hq4 hqa0
            have hqbar4 : orderOf (π q) = 4 := by
              have hd : orderOf (π q) ∣ 4 := by rw [← hq4]; exact orderOf_map_dvd π q
              have hsq : (π q) ^ 2 ≠ 1 := by
                intro h1; have hmem : q ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
                have ho2 : orderOf (q ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [hq4]; decide), hq4]
                obtain ⟨s, hs⟩ := hK ⟨q ^ 2, hmem⟩
                have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
                  (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
                rw [ho2] at h1'; omega
              have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π q)
              by_contra hne4
              have hd2 : orderOf (π q) ∣ 2 := by
                rcases (show orderOf (π q) = 1 ∨ orderOf (π q) = 2 ∨ orderOf (π q) = 3 by omega) with h1 | h2 | h3
                · rw [h1]; exact one_dvd 2
                · rw [h2]
                · rw [h3] at hd; exact absurd hd (by decide)
              exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
            have hgen_q : Subgroup.zpowers (π q) = Subgroup.zpowers (a0 ^ 2) := by
              have hle : Subgroup.zpowers (π q) ≤ Subgroup.zpowers (a0 ^ 2) := by
                rw [Subgroup.zpowers_le]
                rcases Subgroup.mem_zpowers_iff.mp hqa0 with ⟨n, hn⟩
                have hn_even : Even n := by
                  by_contra hodd; rw [Int.not_even_iff_odd] at hodd
                  have ho8 : orderOf (π q) = 8 := by
                    rw [← hn]; rcases hodd with ⟨t, ht⟩
                    have hcop : Nat.Coprime n.natAbs 8 :=
                      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 3
                    rw [orderOf_zpow_eq_of_coprime a0 n (ha0_ord.symm ▸ hcop), ha0_ord]
                  omega
                rcases hn_even with ⟨t, rfl⟩
                exact ⟨t, by dsimp only; rw [← hn, ← zpow_natCast, ← zpow_mul]; congr 1; omega⟩
              have ho2 : orderOf (a0 ^ 2) = 4 := by
                rw [orderOf_pow_of_dvd (by omega) (by rw [ha0_ord]; decide), ha0_ord]
              exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hqbar4, ho2])
            rcases Subgroup.mem_zpowers_iff.mp (hgen_q.symm ▸ Subgroup.mem_zpowers (a0 ^ 2)) with ⟨m, hm⟩
            let k0 : H := aH ^ 2 * (q ^ m)⁻¹
            have hk0K : k0 ∈ K := by
              rw [← mk'_eq_one_iff K]; change π (aH ^ 2 * (q ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_pow, map_zpow, haH_map, hm, mul_inv_cancel]
            have hk0My : k0 ∈ Subgroup.normalizer (Subgroup.zpowers y) := by
              refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
              rintro w ⟨n, rfl⟩; refine ⟨n, ?_⟩
              have hc : Commute k0 (y ^ n) := (show Commute k0 y from (hyZ k0 hk0K).symm).zpow_right n
              dsimp only; rw [hc.eq]; group
            have ha2_eq : aH ^ 2 = k0 * q ^ m := by
              dsimp [k0]
              group
            rw [ha2_eq]
            exact mul_mem hk0My (zpow_mem hqMy m)
          have hij4 : orderOf (i * j) = 4 := by
            have hsq : (i * j) ^ 2 = z := by
              rw [sq]; calc i * j * (i * j) = i * (j * i * j⁻¹) * j ^ 2 := by group
              _ = i * i⁻¹ * z := by rw [hjij, hj2]
              _ = z := by group
            have hd4 := orderOf_dvd_of_pow_eq_one (show (i * j) ^ 4 = 1 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, hz2])
            have hle4 := Nat.le_of_dvd (by omega) hd4; have hpos := orderOf_pos (i * j)
            by_contra hne4
            have hd2 : orderOf (i * j) ∣ 2 := by
              rcases (show orderOf (i * j) = 1 ∨ orderOf (i * j) = 2 ∨ orderOf (i * j) = 3 by omega) with h1 | h2 | h3
              · rw [h1]; exact one_dvd 2
              · rw [h2]
              · rw [h3] at hd4; exact absurd hd4 (by decide)
            exact hz_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
          rcases hex_a2 with h | h | h
          · exact hq_in_a2 i hiMy hi4 h
          · exact hq_in_a2 j hjMy hj4 h
          · exact hq_in_a2 (i * j) (mul_mem hiMy hjMy) hij4 h
        have haH2_inv_y : aH ^ 2 * y * (aH ^ 2)⁻¹ = y⁻¹ := by
          have hmem : aH ^ 2 * y * (aH ^ 2)⁻¹ ∈ Subgroup.zpowers y :=
            (Subgroup.mem_normalizer_iff.mp haH2_in_My y).mp (Subgroup.mem_zpowers y)
          have hne1 : aH ^ 2 * y * (aH ^ 2)⁻¹ ≠ 1 := fun h => by
            have : y = 1 := by calc y = (aH ^ 2)⁻¹ * (aH ^ 2 * y * (aH ^ 2)⁻¹) * aH ^ 2 := by group
              _ = 1 := by rw [h]; group
            exact hy_ne1 this
          rcases mem_zpowers_of_orderOf_three hy3 hmem with h1 | hfix | hsq
          · exact absurd h1 hne1
          · exfalso
            let w := y * (aH * y * aH⁻¹)
            have hwK : w ∈ K := K.mul_mem hyK ((Op_normal 3).conj_mem y hyK aH)
            have hw_fix : aH * w * aH⁻¹ = w := by
              dsimp [w]
              have h2 : aH * (aH * y * aH⁻¹) * aH⁻¹ = y := by simpa [sq, mul_assoc] using hfix
              calc aH * (y * (aH * y * aH⁻¹)) * aH⁻¹
                  = (aH * y * aH⁻¹) * (aH * (aH * y * aH⁻¹) * aH⁻¹) := by group
              _ = (aH * y * aH⁻¹) * y := by rw [h2]
              _ = y * (aH * y * aH⁻¹) := (hyZ _ ((Op_normal 3).conj_mem y hyK aH)).symm
            have hw1 : w = 1 := by
              by_contra hw_ne1; exact haH_no_fix w hwK hw_ne1 hw_fix
            have haH_inv_y : aH * y * aH⁻¹ = y⁻¹ := eq_inv_of_mul_eq_one_right hw1
            have haH_My : aH ∈ Subgroup.normalizer (Subgroup.zpowers y) := by
              refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
              rintro t ⟨n, rfl⟩; refine ⟨-n, ?_⟩
              calc y ^ (-n) = (y⁻¹) ^ n := by rw [zpow_neg, inv_zpow]
              _ = (aH * y * aH⁻¹) ^ n := by rw [haH_inv_y]
              _ = aH * y ^ n * aH⁻¹ := (map_zpow (MulAut.conj aH) y n).symm
            have hle4 := hMy_le4 y hyK hy3 hv_ex aH haH_My
            rw [haH_map, ha0_ord] at hle4; omega
          · rw [hsq]; calc y ^ 2 = y ^ 3 * y⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
            _ = y⁻¹ := by rw [hy3_pow, one_mul]
        by_cases hi_in : π i ∈ Subgroup.zpowers a0
        · -- SUBCASE 2 (`π i ∈ ⟨a0⟩`):
          have hi_bar4 : orderOf (π i) = 4 := by
            have hd : orderOf (π i) ∣ 4 := by rw [← hi4]; exact orderOf_map_dvd π i
            have hsq : (π i) ^ 2 ≠ 1 := fun h1 => hzbar_ne1 (by rwa [← map_pow, hi2] at h1)
            have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (π i)
            by_contra hne4
            have hd2 : orderOf (π i) ∣ 2 := by
              rcases (show orderOf (π i) = 1 ∨ orderOf (π i) = 2 ∨ orderOf (π i) = 3 by omega) with h1 | h2 | h3
              · rw [h1]; exact one_dvd 2
              · rw [h2]
              · rw [h3] at hd; exact absurd hd (by decide)
            exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
          have hi_a02 : π i = a0 ^ 2 ∨ π i = (a0 ^ 2)⁻¹ := by
            rcases Subgroup.mem_zpowers_iff.mp hi_in with ⟨n, hn⟩
            have hpow : a0 ^ n = a0 ^ (n % 8).toNat := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
              have hdiv := Int.mul_ediv_add_emod n 8
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show a0 ^ (8 : ℤ) = 1 by
                rw [show (8 : ℤ) = (8 : ℕ) from rfl, zpow_natCast, ← ha0_ord, pow_orderOf_eq_one], one_zpow, one_mul]
            rw [← hn, hpow] at hi_bar4 ⊢
            have hlt : (n % 8).toNat < 8 := by have := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < 8); omega
            interval_cases (n % 8).toNat
            · rw [pow_zero, orderOf_one] at hi_bar4; omega
            · rw [pow_one, ha0_ord] at hi_bar4; omega
            · left; rfl
            · rw [orderOf_pow_eq_of_coprime a0 (by rw [ha0_ord]; decide), ha0_ord] at hi_bar4; omega
            · rw [ha04] at hi_bar4; have hd := orderOf_dvd_of_pow_eq_one hzbar2; rw [hi_bar4] at hd; exact absurd hd (by decide)
            · rw [orderOf_pow_eq_of_coprime a0 (by rw [ha0_ord]; decide), ha0_ord] at hi_bar4; omega
            · right; calc a0 ^ 6 = a0 ^ 8 * (a0 ^ 2)⁻¹ := by rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add]; group
              _ = (a0 ^ 2)⁻¹ := by rw [← ha0_ord, pow_orderOf_eq_one, one_mul]
            · rw [orderOf_pow_eq_of_coprime a0 (by rw [ha0_ord]; decide), ha0_ord] at hi_bar4; omega
          let y' : H := aH * y * aH⁻¹
          have hy'_Ω : y' ∈ Ω := hΩ_norm.conj_mem y ⟨hyK, hyZ, hy3_pow⟩ aH
          have hy'K : y' ∈ K := hy'_Ω.1
          have hy'Z : ∀ k ∈ K, y' * k = k * y' := hy'_Ω.2.1
          have hy'3 : y' ^ 3 = 1 := hy'_Ω.2.2
          have haH2_inv_y' : aH ^ 2 * y' * (aH ^ 2)⁻¹ = y'⁻¹ := by
            dsimp [y']
            calc aH ^ 2 * (aH * y * aH⁻¹) * (aH ^ 2)⁻¹
                = aH * (aH ^ 2 * y * (aH ^ 2)⁻¹) * aH⁻¹ := by rw [sq]; group
            _ = aH * y⁻¹ * aH⁻¹ := by rw [haH2_inv_y]
            _ = (aH * y * aH⁻¹)⁻¹ := map_inv (MulAut.conj aH) y
          have hi_inv_y' : i * y' * i⁻¹ = y'⁻¹ := by
            rcases hi_a02 with h2 | h6
            · let k0 := i * (aH ^ 2)⁻¹
              have hk0K : k0 ∈ K := (mk'_eq_one_iff K _).mp (by
                change π (i * (aH ^ 2)⁻¹) = 1; rw [map_mul, map_inv, map_pow, haH_map, h2, mul_inv_cancel])
              have hi_eq : i = k0 * aH ^ 2 := by dsimp [k0]; group
              rw [hi_eq]
              calc k0 * aH ^ 2 * y' * (k0 * aH ^ 2)⁻¹ = k0 * (aH ^ 2 * y' * (aH ^ 2)⁻¹) * k0⁻¹ := by group
              _ = k0 * y'⁻¹ * k0⁻¹ := by rw [haH2_inv_y']
              _ = y'⁻¹ := by have hc := (show Commute k0 y' from (hy'Z k0 hk0K).symm).inv_right; rw [hc.eq]; group
            · let k0 := i * aH ^ 2
              have hk0K : k0 ∈ K := (mk'_eq_one_iff K _).mp (by
                change π (i * aH ^ 2) = 1; rw [map_mul, map_pow, haH_map, h6, inv_mul_cancel])
              have hi_eq : i = k0 * (aH ^ 2)⁻¹ := by dsimp [k0]; group
              have haH2_inv_y'' : (aH ^ 2)⁻¹ * y' * aH ^ 2 = y'⁻¹ := by
                have h1 : aH ^ 2 * y'⁻¹ * (aH ^ 2)⁻¹ = y' := by rw [conj_inv (aH ^ 2), haH2_inv_y', inv_inv]
                calc (aH ^ 2)⁻¹ * y' * aH ^ 2 = (aH ^ 2)⁻¹ * (aH ^ 2 * y'⁻¹ * (aH ^ 2)⁻¹) * aH ^ 2 := by rw [h1]
                _ = y'⁻¹ := by group
              rw [hi_eq]
              calc k0 * (aH ^ 2)⁻¹ * y' * (k0 * (aH ^ 2)⁻¹)⁻¹ = k0 * ((aH ^ 2)⁻¹ * y' * aH ^ 2) * k0⁻¹ := by group
              _ = k0 * y'⁻¹ * k0⁻¹ := by rw [haH2_inv_y'']
              _ = y'⁻¹ := by have hc := (show Commute k0 y' from (hy'Z k0 hk0K).symm).inv_right; rw [hc.eq]; group
          have hy'_fix_Wy : ∀ v : V, ρ y v = v → ρ y' v = v := by
            intro v hv
            have h1 := hi_cent_CK_Wy y' hy'K (hyZ y' hy'K).symm v hv
            rw [hi_inv_y'] at h1
            have h2 := congrArg (ρ y') h1
            rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, linearEquiv_one_apply,
              ← LinearEquiv.mul_apply, ← map_mul] at h2
            have h3 := congrArg (ρ y') h2
            rw [← LinearEquiv.mul_apply, ← map_mul, show y' * (y' * y') = y' ^ 3 by rw [pow_succ, sq]; group,
              hy'3, map_one, linearEquiv_one_apply] at h3
            exact h3
          have haHinv_stab : ∀ v : V, ρ y v = v → ρ y (ρ aH⁻¹ v) = ρ aH⁻¹ v := by
            intro v hv
            calc ρ y (ρ aH⁻¹ v) = ρ (y * aH⁻¹) v := by simp
            _ = ρ (aH⁻¹ * y') v := by dsimp [y']; group
            _ = ρ aH⁻¹ (ρ y' v) := by simp
            _ = ρ aH⁻¹ v := by rw [hy'_fix_Wy v hv]
          have haH_stab : ∀ v : V, ρ y v = v → ρ y (ρ aH v) = ρ aH v := by
            intro v hv
            have hpow : ∀ n : ℕ, ρ y (ρ (aH⁻¹ ^ n) v) = ρ (aH⁻¹ ^ n) v := by
              intro n; induction n with
              | zero => simp [hv]
              | succ n ih =>
                rw [pow_succ', map_mul, LinearEquiv.mul_apply]
                exact haHinv_stab _ ih
            have haH_ord8 : orderOf aH = 8 := by rw [haH_ord]; norm_num
            have haH_eq : aH = aH⁻¹ ^ 7 := by
              rw [inv_pow]; calc aH = aH * (aH ^ 8)⁻¹ := by rw [← haH_ord8, pow_orderOf_eq_one, inv_one, mul_one]
              _ = (aH ^ 7)⁻¹ := by rw [show (8 : ℕ) = 7 + 1 by rfl, pow_succ']; group
            rw [haH_eq]; exact hpow 7
          have haH4 : aH ^ 4 = z := by
            have haH_ord8 : orderOf aH = 8 := by rw [haH_ord]; norm_num
            have hsq : (aH ^ 4) ^ 2 = 1 := by rw [← pow_mul, show 4 * 2 = 8 by rfl, ← haH_ord8, pow_orderOf_eq_one]
            have hne1 : aH ^ 4 ≠ 1 := fun h1 => by
              have hd := orderOf_dvd_of_pow_eq_one h1; rw [haH_ord8] at hd; exact absurd hd (by decide)
            exact (huniq (aH ^ 4) hsq).resolve_left hne1
          let WySub : Submodule (ZMod 13) V :=
            { carrier := {v : V | ρ y v = v}
              add_mem' := fun {u1 u2} h1 h2 => by change ρ y (u1 + u2) = u1 + u2; rw [map_add, h1, h2]
              zero_mem' := map_zero (ρ y)
              smul_mem' := fun r {u1} h1 => by change ρ y (r • u1) = r • u1; rw [map_smul, h1] }
          let fA : WySub ≃ₗ[ZMod 13] WySub :=
            { toFun := fun u => ⟨ρ aH u.1, haH_stab u.1 u.2⟩
              invFun := fun u => ⟨ρ aH⁻¹ u.1, haHinv_stab u.1 u.2⟩
              left_inv := fun u => Subtype.ext (by simp)
              right_inv := fun u => Subtype.ext (by simp)
              map_add' := fun u1 u2 => Subtype.ext (map_add (ρ aH) u1.1 u2.1)
              map_smul' := fun r u => Subtype.ext (map_smul (ρ aH) r u.1) }
          let fA2 : WySub ≃ₗ[ZMod 13] WySub := fA * fA
          have hfA2_apply : ∀ u : WySub, (fA2 u).1 = ρ (aH ^ 2) u.1 := fun u => by
            change ρ aH (ρ aH u.1) = ρ (aH ^ 2) u.1; rw [sq, map_mul]; rfl
          have hfA2_sq : ∀ u : WySub, fA2 (fA2 u) = -u := fun u => Subtype.ext (by
            rw [hfA2_apply, hfA2_apply, ← LinearEquiv.mul_apply, ← map_mul, ← pow_add,
              show 2 + 2 = 4 by rfl, haH4, hρz]; rfl)
          let E5a := LinearMap.ker (fA2.toLinearMap - (5 : ZMod 13) • LinearMap.id)
          let E8a := LinearMap.ker (fA2.toLinearMap - (8 : ZMod 13) • LinearMap.id)
          have hdim_58 : Module.finrank (ZMod 13) E5a + Module.finrank (ZMod 13) E8a = Module.finrank (ZMod 13) WySub :=
            (eigenspace_decomp_of_sq_neg_one_ZMod13 fA2 hfA2_sq).2.2
          have hdim_Wy2 : Module.finrank (ZMod 13) WySub = 2 := hdim_Wy
          have hfA_stab_E5 : ∀ u ∈ E5a, fA u ∈ E5a := fun u hu => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
            change fA2 u = (5 : ZMod 13) • u at hu
            change fA2 (fA u) = (5 : ZMod 13) • fA u
            have hcomm : fA2 (fA u) = fA (fA2 u) := rfl
            rw [hcomm, hu, map_smul]
          have hfAinv_stab_E5 : ∀ u ∈ E5a, fA.symm u ∈ E5a := fun u hu => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
            change fA2 u = (5 : ZMod 13) • u at hu
            change fA2 (fA.symm u) = (5 : ZMod 13) • fA.symm u
            apply fA.injective
            have hcomm : fA (fA2 (fA.symm u)) = fA2 u := by
              change fA (fA (fA (fA.symm u))) = fA (fA u); simp
            rw [hcomm, hu, map_smul, LinearEquiv.apply_symm_apply]
          let fA_E5 : E5a ≃ₗ[ZMod 13] E5a :=
            { toFun := fun u => ⟨fA u.1, hfA_stab_E5 u.1 u.2⟩
              invFun := fun u => ⟨fA.symm u.1, hfAinv_stab_E5 u.1 u.2⟩
              left_inv := fun u => Subtype.ext (fA.symm_apply_apply u.1)
              right_inv := fun u => Subtype.ext (fA.apply_symm_apply u.1)
              map_add' := fun u1 u2 => Subtype.ext (map_add fA u1.1 u2.1)
              map_smul' := fun r u => Subtype.ext (map_smul fA r u.1) }
          have heven_E5 : Even (Module.finrank (ZMod 13) E5a) :=
            even_finrank_of_sq_eq_5_ZMod13 fA_E5 fun u => Subtype.ext (by
              have hu := u.2
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu
              exact hu)
          have hscalar_aH2 : (∀ v : V, ρ y v = v → ρ (aH ^ 2) v = (5 : ZMod 13) • v) ∨
              (∀ v : V, ρ y v = v → ρ (aH ^ 2) v = (8 : ZMod 13) • v) := by
            rcases heven_E5 with ⟨r, hr⟩
            have h02 : Module.finrank (ZMod 13) E5a = 0 ∨ Module.finrank (ZMod 13) E5a = 2 := by omega
            rcases h02 with h0 | h2
            · right
              have hE8_top : E8a = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
              intro v hv
              have hmem : (⟨v, hv⟩ : WySub) ∈ E8a := hE8_top ▸ Submodule.mem_top
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
              have h1 : (fA2 ⟨v, hv⟩).1 = (8 : ZMod 13) • v := congrArg Subtype.val hmem
              rw [hfA2_apply] at h1; exact h1
            · left
              have hE5_top : E5a = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
              intro v hv
              have hmem : (⟨v, hv⟩ : WySub) ∈ E5a := hE5_top ▸ Submodule.mem_top
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hmem
              have h1 : (fA2 ⟨v, hv⟩).1 = (5 : ZMod 13) • v := congrArg Subtype.val hmem
              rw [hfA2_apply] at h1; exact h1
          let w8 : V := ρ j w5
          have hw8_Wy : ρ y w8 = w8 := by
            have hmem : j⁻¹ * y * j ∈ Subgroup.zpowers y := by
              have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hjMy) y).mp (Subgroup.mem_zpowers y); simpa using h
            have hfix : ∀ w ∈ Subgroup.zpowers y, ρ w w5 = w5 := by
              rintro w ⟨n, rfl⟩
              induction n using Int.induction_on with
              | zero => simp
              | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hw5_Wy, ih]
              | pred n ih =>
                have hyinv : ρ y⁻¹ w5 = w5 := by
                  have h := congrArg (ρ y⁻¹) hw5_Wy
                  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
                dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
            have h2 := congrArg (ρ j) (hfix _ hmem)
            rw [← LinearEquiv.mul_apply, ← map_mul, show j * (j⁻¹ * y * j) = y * j by group,
              map_mul, LinearEquiv.mul_apply] at h2; exact h2
          have hw8_ne : w8 ≠ 0 := fun h0 => hw5_ne ((ρ j).injective (h0.trans (map_zero (ρ j)).symm))
          have hw8_i : ρ i w8 = (8 : ZMod 13) • w8 := by
            have hij_eq : i * j = j * z * i := by
              have hiinv : i⁻¹ = z * i := by
                calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
                _ = z * i := by rw [sq, ← mul_assoc i⁻¹ i i, inv_mul_cancel, one_mul, hz_cent i]
              have hji' : j⁻¹ * i * j = i⁻¹ := by
                have h1 : j * i⁻¹ * j⁻¹ = i := by rw [conj_inv j, hjij, inv_inv]
                calc j⁻¹ * i * j = j⁻¹ * (j * i⁻¹ * j⁻¹) * j := by rw [h1]
                _ = i⁻¹ := by group
              calc i * j = j * (j⁻¹ * i * j) := by group
              _ = j * (z * i) := by rw [hji', hiinv]
              _ = j * z * i := by group
            dsimp [w8]
            calc ρ i (ρ j w5) = ρ (i * j) w5 := by simp
            _ = ρ (j * z * i) w5 := by rw [hij_eq]
            _ = ρ j (ρ z (ρ i w5)) := by simp [mul_assoc]
            _ = ρ j (-( (5 : ZMod 13) • w5)) := by rw [hw5_i, hρz]
            _ = (8 : ZMod 13) • ρ j w5 := by rw [← neg_smul, map_smul]; rfl
          have hspan58 : ∀ u : WySub, ∃ a b : ZMod 13, u.1 = a • w5 + b • w8 := by
            let U58 : Submodule (ZMod 13) WySub := Submodule.span (ZMod 13) ({⟨w5, hw5_Wy⟩, ⟨w8, hw8_Wy⟩} : Set WySub)
            have hlin : LinearIndependent (ZMod 13) (fun b : Bool => if b then (⟨w5, hw5_Wy⟩ : WySub) else ⟨w8, hw8_Wy⟩) := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              have hsum : g true • w5 + g false • w8 = 0 := by
                have h := congrArg Subtype.val hg
                simpa [Fintype.sum_bool] using h
              have hi_sum := congrArg (ρ i) hsum
              rw [map_add, map_smul, map_smul, hw5_i, hw8_i, map_zero, smul_smul, smul_smul] at hi_sum
              have h3b : (3 : ZMod 13) • (g false • w8) = 0 := by
                have hsub : (g true * 5) • w5 + (g false * 8) • w8 - (5 : ZMod 13) • (g true • w5 + g false • w8) = 0 := by
                  rw [hi_sum, hsum, smul_zero, sub_zero]
                rw [smul_add, smul_smul, smul_smul, mul_comm (5 : ZMod 13) (g true)] at hsub
                have hsimp : (g true * 5) • w5 + (g false * 8) • w8 - ((g true * 5) • w5 + (5 * g false) • w8) =
                    ((8 - 5 : ZMod 13) * g false) • w8 := by rw [sub_mul, sub_smul, mul_comm (g false) 8]; abel
                rw [hsimp, show (8 : ZMod 13) - 5 = 3 by decide, mul_smul] at hsub; exact hsub
              have hgf0 : g false = 0 :=
                (smul_eq_zero.mp ((smul_eq_zero.mp h3b).resolve_left (by decide))).resolve_right hw8_ne
              rw [hgf0, zero_smul, add_zero] at hsum
              have hgt0 : g true = 0 := (smul_eq_zero.mp hsum).resolve_right hw5_ne
              intro b; cases b; exact hgf0; exact hgt0
            have hU58_top : U58 = ⊤ := by
              apply Submodule.eq_top_of_finrank_eq
              have hge : 2 ≤ Module.finrank (ZMod 13) U58 := by
                have hle := hlin.fintype_card_le_finrank
                have hsp : Submodule.span (ZMod 13) (Set.range (fun b : Bool => if b then (⟨w5, hw5_Wy⟩ : WySub) else ⟨w8, hw8_Wy⟩)) = U58 := by
                  congr 1; ext x
                  constructor
                  · rintro ⟨b, rfl⟩; cases b
                    · exact Set.mem_insert_of_mem _ rfl
                    · exact Set.mem_insert _ _
                  · rintro (rfl | rfl)
                    · exact ⟨true, rfl⟩
                    · exact ⟨false, rfl⟩
                have hfin := finrank_span_eq_card hlin
                rw [hsp, Fintype.card_bool] at hfin; omega
              have hle2 : Module.finrank (ZMod 13) U58 ≤ 2 := by
                rw [← hdim_Wy2]; exact Submodule.finrank_le U58
              omega
            intro u
            have hu_mem : u ∈ U58 := hU58_top ▸ Submodule.mem_top
            rw [Submodule.mem_span_pair] at hu_mem
            rcases hu_mem with ⟨a, b, hab⟩
            exact ⟨a, b, (congrArg Subtype.val hab).symm⟩
          have hzmod3_pow : ∀ (a : ZMod 13) (s : ℕ), a ^ (3 ^ s) = 1 → a ^ 3 = 1 := by
            intro a s; induction s generalizing a with
            | zero => intro h; rw [pow_zero, pow_one] at h; rw [h]; decide
            | succ s ih =>
              intro h
              have h9 : (a ^ 3) ^ 3 = 1 := ih (a ^ 3) (by rwa [← pow_mul, ← pow_succ'])
              have hdec : ∀ c : ZMod 13, (c ^ 3) ^ 3 = 1 → c ^ 3 = 1 := by decide
              exact hdec a h9
          have hka_diag : ∀ ka ∈ K, ∃ lam1 lam2 : ZMod 13, lam1 ^ 3 = 1 ∧ lam2 ^ 3 = 1 ∧
              ρ ka w5 = lam1 • w5 ∧ ρ ka w8 = lam2 • w8 := by
            intro ka hkaK
            have hi_comm_ka : ∀ v : V, ρ y v = v → ρ i (ρ ka v) = ρ ka (ρ i v) := fun v hv => by
              have hiv_Wy : ρ i v ∈ ({u : V | ρ y u = u} : Set V) := by
                change ρ y (ρ i v) = ρ i v
                have hmem : i⁻¹ * y * i ∈ Subgroup.zpowers y := by
                  have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hiMy) y).mp (Subgroup.mem_zpowers y); simpa using h
                have hfix : ∀ w ∈ Subgroup.zpowers y, ρ w v = v := by
                  rintro w ⟨n, rfl⟩
                  induction n using Int.induction_on with
                  | zero => simp
                  | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hv, ih]
                  | pred n ih =>
                    have hyinv : ρ y⁻¹ v = v := by
                      have h := congrArg (ρ y⁻¹) hv
                      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
                    dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
                have h2 := congrArg (ρ i) (hfix _ hmem)
                rw [← LinearEquiv.mul_apply, ← map_mul, show i * (i⁻¹ * y * i) = y * i by group,
                  map_mul, LinearEquiv.mul_apply] at h2; exact h2
              have h1 := hi_cent_CK_Wy ka hkaK (hyZ ka hkaK).symm (ρ i v) hiv_Wy
              calc ρ i (ρ ka v) = ρ (i * ka * i⁻¹) (ρ i v) := by simp [mul_assoc]
              _ = ρ ka (ρ i v) := h1
            obtain ⟨lam1, μ1, h1⟩ := hspan58 ⟨ρ ka w5, hK_stab_Wy ka hkaK w5 hw5_Wy⟩
            obtain ⟨μ2, lam2, h2⟩ := hspan58 ⟨ρ ka w8, hK_stab_Wy ka hkaK w8 hw8_Wy⟩
            have hμ1 : μ1 = 0 := by
              have hc : ρ i (ρ ka w5) = (5 : ZMod 13) • ρ ka w5 := by rw [hi_comm_ka w5 hw5_Wy, hw5_i, map_smul]
              change ρ ka w5 = lam1 • w5 + μ1 • w8 at h1
              rw [h1, map_add, map_smul, map_smul, hw5_i, hw8_i, smul_add, smul_smul, smul_smul,
                smul_smul, smul_smul, mul_comm (5 : ZMod 13) lam1] at hc
              have h3 : ((8 - 5 : ZMod 13) * μ1) • w8 = 0 := by
                have hs := sub_eq_zero.mpr hc
                have hsimp : (lam1 * 5) • w5 + (μ1 * 8) • w8 - ((lam1 * 5) • w5 + (5 * μ1) • w8) =
                    ((8 - 5 : ZMod 13) * μ1) • w8 := by rw [sub_mul, sub_smul, mul_comm μ1 8]; abel
                rwa [hsimp] at hs
              have hnz : (8 : ZMod 13) - 5 ≠ 0 := by decide
              exact (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw8_ne)).resolve_left hnz
            have hμ2 : μ2 = 0 := by
              have hc : ρ i (ρ ka w8) = (8 : ZMod 13) • ρ ka w8 := by rw [hi_comm_ka w8 hw8_Wy, hw8_i, map_smul]
              change ρ ka w8 = μ2 • w5 + lam2 • w8 at h2
              rw [h2, map_add, map_smul, map_smul, hw5_i, hw8_i, smul_add, smul_smul, smul_smul,
                smul_smul, smul_smul, mul_comm (8 : ZMod 13) lam2] at hc
              have h3 : ((5 - 8 : ZMod 13) * μ2) • w5 = 0 := by
                have hs := sub_eq_zero.mpr hc
                have hsimp : (μ2 * 5) • w5 + (lam2 * 8) • w8 - ((8 * μ2) • w5 + (lam2 * 8) • w8) =
                    ((5 - 8 : ZMod 13) * μ2) • w5 := by rw [sub_mul, sub_smul, mul_comm μ2 5]; abel
                rwa [hsimp] at hs
              have hnz : (5 : ZMod 13) - 8 ≠ 0 := by decide
              exact (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw5_ne)).resolve_left hnz
            have hw5_ka : ρ ka w5 = lam1 • w5 := by change ρ ka w5 = lam1 • w5 + μ1 • w8 at h1; rw [h1, hμ1, zero_smul, add_zero]
            have hw8_ka : ρ ka w8 = lam2 • w8 := by change ρ ka w8 = μ2 • w5 + lam2 • w8 at h2; rw [h2, hμ2, zero_smul, zero_add]
            obtain ⟨s, hs⟩ := hK ⟨ka, hkaK⟩
            have hka_pow : ka ^ (3 ^ s) = 1 := congrArg Subtype.val hs
            have hpow_smul : ∀ (v : V) (lam : ZMod 13), ρ ka v = lam • v → ∀ n : ℕ, ρ (ka ^ n) v = lam ^ n • v := by
              intro v lam hlam n; induction n with
              | zero => simp
              | succ n ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hlam, map_smul, ih, smul_smul, ← pow_succ']
            have hlam1_pow : lam1 ^ (3 ^ s) = 1 := by
              have h := hpow_smul w5 lam1 hw5_ka (3 ^ s)
              rw [hka_pow, map_one, linearEquiv_one_apply] at h
              have hd : (lam1 ^ (3 ^ s) - 1) • w5 = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw5_ne)
            have hlam2_pow : lam2 ^ (3 ^ s) = 1 := by
              have h := hpow_smul w8 lam2 hw8_ka (3 ^ s)
              rw [hka_pow, map_one, linearEquiv_one_apply] at h
              have hd : (lam2 ^ (3 ^ s) - 1) • w8 = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw8_ne)
            exact ⟨lam1, lam2, hzmod3_pow lam1 s hlam1_pow, hzmod3_pow lam2 s hlam2_pow, hw5_ka, hw8_ka⟩
          have hcontra_dec : ∀ a b : ZMod 13, a ^ 3 = 1 → b ^ 3 = 1 →
              ¬ ((5 * a = 5 ∧ 8 * b = 5) ∨ (5 * a = 8 ∧ 8 * b = 8)) := by decide
          rcases hi_a02 with h2 | h6
          · let ka := aH ^ 2 * i⁻¹
            have hkaK : ka ∈ K := (mk'_eq_one_iff K _).mp (by
              change π (aH ^ 2 * i⁻¹) = 1; rw [map_mul, map_inv, map_pow, haH_map, h2, mul_inv_cancel])
            have ha2_eq : aH ^ 2 = ka * i := by dsimp [ka]; group
            obtain ⟨lam1, lam2, hlam1, hlam2, hka5, hka8⟩ := hka_diag ka hkaK
            have ha2_w5 : ρ (aH ^ 2) w5 = (5 * lam1) • w5 := by
              rw [ha2_eq, map_mul, LinearEquiv.mul_apply, hw5_i, map_smul, hka5, smul_smul]
            have ha2_w8 : ρ (aH ^ 2) w8 = (8 * lam2) • w8 := by
              rw [ha2_eq, map_mul, LinearEquiv.mul_apply, hw8_i, map_smul, hka8, smul_smul]
            apply hcontra_dec lam1 lam2 hlam1 hlam2
            rcases hscalar_aH2 with hs5 | hs8
            · left; constructor
              · have h := (hs5 w5 hw5_Wy).symm.trans ha2_w5
                have hd : (5 * lam1 - 5) • w5 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw5_ne)
              · have h := (hs5 w8 hw8_Wy).symm.trans ha2_w8
                have hd : (8 * lam2 - 5) • w8 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw8_ne)
            · right; constructor
              · have h := (hs8 w5 hw5_Wy).symm.trans ha2_w5
                have hd : (5 * lam1 - 8) • w5 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw5_ne)
              · have h := (hs8 w8 hw8_Wy).symm.trans ha2_w8
                have hd : (8 * lam2 - 8) • w8 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw8_ne)
          · let ka := aH ^ 2 * i
            have hkaK : ka ∈ K := (mk'_eq_one_iff K _).mp (by
              change π (aH ^ 2 * i) = 1; rw [map_mul, map_pow, haH_map, h6, mul_inv_cancel])
            have ha2_eq : aH ^ 2 = ka * i⁻¹ := by dsimp [ka]; group
            obtain ⟨lam1, lam2, hlam1, hlam2, hka5, hka8⟩ := hka_diag ka hkaK
            have hiinv : i⁻¹ = z * i := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
              _ = z * i := by rw [sq, ← mul_assoc i⁻¹ i i, inv_mul_cancel, one_mul, hz_cent i]
            have hiinv_w5 : ρ i⁻¹ w5 = (8 : ZMod 13) • w5 := by
              rw [hiinv, map_mul, LinearEquiv.mul_apply, hw5_i, hρz, ← neg_smul]; rfl
            have hiinv_w8 : ρ i⁻¹ w8 = (5 : ZMod 13) • w8 := by
              rw [hiinv, map_mul, LinearEquiv.mul_apply, hw8_i, hρz, ← neg_smul]; rfl
            have ha2_w5 : ρ (aH ^ 2) w5 = (8 * lam1) • w5 := by
              rw [ha2_eq, map_mul, LinearEquiv.mul_apply, hiinv_w5, map_smul, hka5, smul_smul]
            have ha2_w8 : ρ (aH ^ 2) w8 = (5 * lam2) • w8 := by
              rw [ha2_eq, map_mul, LinearEquiv.mul_apply, hiinv_w8, map_smul, hka8, smul_smul]
            apply hcontra_dec lam2 lam1 hlam2 hlam1
            rcases hscalar_aH2 with hs5 | hs8
            · left; constructor
              · have h := (hs5 w8 hw8_Wy).symm.trans ha2_w8
                have hd : (5 * lam2 - 5) • w8 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw8_ne)
              · have h := (hs5 w5 hw5_Wy).symm.trans ha2_w5
                have hd : (8 * lam1 - 5) • w5 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw5_ne)
            · right; constructor
              · have h := (hs8 w8 hw8_Wy).symm.trans ha2_w8
                have hd : (5 * lam2 - 8) • w8 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw8_ne)
              · have h := (hs8 w5 hw5_Wy).symm.trans ha2_w5
                have hd : (8 * lam1 - 8) • w5 = 0 := by rw [sub_smul, ← h, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hw5_ne)
        ·
          rcases (hQ16_cosets (π i)).resolve_left hi_in with hi_c0
          rcases Subgroup.mem_zpowers_iff.mp hi_c0 with ⟨r0, hr0⟩
          have hi_eq : π i = b0 * a0 ^ r0 := by calc π i = b0 * (b0⁻¹ * π i) := by group
            _ = b0 * a0 ^ r0 := by rw [← hr0]
          have hi_sq_bar : (π i) ^ 2 = zbar := (hout_ord4 (π i) hi_in).2
          have hC_i_bar : ∀ q : H ⧸ K, q * π i * q⁻¹ = π i → q ∈ Subgroup.zpowers (π i) := by
            intro q hqi
            have hbm : ∀ m : ℤ, b0⁻¹ * a0 ^ m * b0 = (a0 ^ m)⁻¹ := fun m => by
              have h1 : b0 * (a0 ^ m)⁻¹ * b0⁻¹ = a0 ^ m := by
                rw [conj_inv b0, conj_zpow b0, hb0a0, inv_zpow, inv_inv]
              calc b0⁻¹ * a0 ^ m * b0 = b0⁻¹ * (b0 * (a0 ^ m)⁻¹ * b0⁻¹) * b0 := by rw [h1]
              _ = (a0 ^ m)⁻¹ := by group
            have hstep_a0 : ∀ m : ℤ, a0 ^ m * π i * (a0 ^ m)⁻¹ = π i → a0 ^ m ∈ Subgroup.zpowers (π i) := fun m hm => by
              have hconj : a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹ = b0 * a0 ^ (r0 - 2 * m) := by
                calc a0 ^ m * (b0 * a0 ^ r0) * (a0 ^ m)⁻¹
                    = b0 * (b0⁻¹ * a0 ^ m * b0) * a0 ^ r0 * (a0 ^ m)⁻¹ := by group
                _ = b0 * (a0 ^ m)⁻¹ * a0 ^ r0 * (a0 ^ m)⁻¹ := by rw [hbm m]
                _ = b0 * a0 ^ (r0 - 2 * m) := by
                      rw [mul_assoc b0, mul_assoc b0, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 2; omega
              rw [hi_eq, hconj] at hm
              have ha2m : a0 ^ (2 * m) = 1 := by
                have h1 : a0 ^ (r0 - 2 * m) = a0 ^ r0 := mul_left_cancel hm
                have h2 := congrArg (fun w => a0 ^ r0 * w⁻¹) h1
                rw [mul_inv_cancel, ← zpow_neg, ← zpow_add] at h2
                have : r0 + -(r0 - 2 * m) = 2 * m := by omega
                rwa [this] at h2
              have hm4 : (4 : ℤ) ∣ m := by
                have h8 : (8 : ℤ) ∣ 2 * m := by
                  have h8' : (orderOf a0 : ℤ) ∣ 2 * m := orderOf_dvd_iff_zpow_eq_one.mpr ha2m
                  rwa [ha0_ord] at h8'
                omega
              rcases hm4 with ⟨t, rfl⟩
              have hq_eq : a0 ^ (4 * t) = zbar ^ t := by rw [show 4 * t = (4 : ℕ) * t by rfl, zpow_mul, zpow_natCast, ha04]
              rw [hq_eq, ← hi_sq_bar, ← zpow_natCast, ← zpow_mul]; exact ⟨2 * t, rfl⟩
            rcases hQ16_cosets q with hq_in | hq_out
            · rcases Subgroup.mem_zpowers_iff.mp hq_in with ⟨m, rfl⟩
              exact hstep_a0 m hqi
            · have hdiff_in : q * (π i)⁻¹ ∈ Subgroup.zpowers a0 := by
                rcases Subgroup.mem_zpowers_iff.mp hq_out with ⟨m, hm⟩
                have hq_eq : q = b0 * a0 ^ m := by calc q = b0 * (b0⁻¹ * q) := by group
                  _ = b0 * a0 ^ m := by rw [← hm]
                rw [hq_eq, hi_eq]
                have h1 : b0 * a0 ^ m * (b0 * a0 ^ r0)⁻¹ = b0 * a0 ^ (m - r0) * b0⁻¹ := by
                  rw [mul_inv_rev, ← mul_assoc, mul_assoc b0, ← zpow_sub]
                rw [h1, conj_zpow b0, hb0a0, inv_zpow, ← zpow_neg]; exact ⟨-(m - r0), rfl⟩
              rcases Subgroup.mem_zpowers_iff.mp hdiff_in with ⟨m, hm⟩
              have hdiff_comm : a0 ^ m * π i * (a0 ^ m)⁻¹ = π i := by
                rw [hm]; calc q * (π i)⁻¹ * π i * (q * (π i)⁻¹)⁻¹ = q * π i * q⁻¹ := by group
                _ = π i := hqi
              have hmem := mul_mem (hm ▸ hstep_a0 m hdiff_comm) (Subgroup.mem_zpowers (π i))
              simpa using hmem
          have hCi : ∀ x : H, x * i * x⁻¹ = i → π x ∈ Subgroup.zpowers (π i) := fun x hxi =>
            hC_i_bar (π x) (by have h := congrArg π hxi; simpa [map_mul, map_inv] using h)
          have hNi : ∀ x : H, x * i * x⁻¹ = i⁻¹ → π x * (π j)⁻¹ ∈ Subgroup.zpowers (π i) := fun x hxi_inv => by
            have hfix : (x * j⁻¹) * i * (x * j⁻¹)⁻¹ = i := by
              have hjinv : j⁻¹ * i * j = i⁻¹ := by
                have h1 : j * i⁻¹ * j⁻¹ = i := by rw [conj_inv j, hjij, inv_inv]
                calc j⁻¹ * i * j = j⁻¹ * (j * i⁻¹ * j⁻¹) * j := by rw [h1]
                _ = i⁻¹ := by group
              calc x * j⁻¹ * i * (x * j⁻¹)⁻¹ = x * (j⁻¹ * i * j) * x⁻¹ := by group
              _ = x * i⁻¹ * x⁻¹ := by rw [hjinv]
              _ = (x * i * x⁻¹)⁻¹ := map_inv (MulAut.conj x) i
              _ = i := by rw [hxi_inv, inv_inv]
            simpa [map_mul, map_inv] using hCi (x * j⁻¹) hfix
          exact hkill_from_Ni hCi hNi
      · dsimp only [K] at h16; omega
    ·
      have hN := hnorm_ord4_Q8_SL23 h16 i j hi4 hj4 hi2 hj2 hjij
      exact hkill_from_Ni hN.1 hN.2
  · -- ========================================================================
    push Not at hCaseI
    obtain ⟨y_ex, v_ex, hy_exK, hy_ex3, hv_ex0, hyv_ex⟩ := hex_yK
    have hK_ne_bot : K ≠ ⊥ := fun hbot => by
      have : y_ex = 1 := Subgroup.mem_bot.mp (hbot ▸ hy_exK)
      rw [this, orderOf_one] at hy_ex3; omega
    have hΩ_ne_bot : Ω ≠ ⊥ := by
      have hZ_ne : Subgroup.center K ≠ ⊥ := by
        have := inf_center_ne_bot_of_isPGroup hK (N := ⊤) (by
          intro htop_bot; apply hK_ne_bot; rw [Subgroup.eq_bot_iff_forall]
          intro x hx; have h1 : (⟨x, hx⟩ : K) ∈ (⊥ : Subgroup K) := htop_bot ▸ Subgroup.mem_top (⟨x, hx⟩ : K); exact congrArg Subtype.val (Subgroup.mem_bot.mp h1))
        simpa using this
      obtain ⟨z0, hz0_Z, hz0_ne1⟩ := exists_ne_one_of_ne_bot hZ_ne
      obtain ⟨s, hs⟩ := hK z0
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hs) with ⟨e, _, he⟩
      have he_pos : 1 ≤ e := by
        by_contra h0; push Not at h0; have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he; exact hz0_ne1 (orderOf_eq_one_iff.mp he)
      let z3 : K := z0 ^ (3 ^ (e - 1))
      have hz3_ord : orderOf z3 = 3 := by
        dsimp [z3]
        rw [orderOf_pow_of_dvd (by positivity) (by rw [he]; exact Nat.pow_dvd_pow 3 (by omega)), he,
          show 3 ^ e = 3 ^ (e - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel he_pos],
          Nat.mul_div_cancel_left 3 (by positivity)]
      have hz3_Ω : z3.1 ∈ Ω :=
        ⟨z3.2, fun k hk => congrArg Subtype.val (Subgroup.mem_center_iff.mp (pow_mem hz0_Z _) ⟨k, hk⟩).symm,
         by have h := pow_orderOf_eq_one z3; rw [hz3_ord] at h; exact congrArg Subtype.val h⟩
      intro hbot
      have : z3.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ hz3_Ω)
      have : z3 = 1 := Subtype.ext this
      rw [this, orderOf_one] at hz3_ord; omega
    have hΩ_card3 : Fintype.card Ω = 3 := by
      have hΩ_pg : IsPGroup 3 Ω := fun x => ⟨1, Subtype.ext (by change x.1 ^ 3 = 1; exact x.2.2.2)⟩
      obtain ⟨e, he⟩ := hΩ_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at he
      have he_ge1 : 1 ≤ e := by
        by_contra h0; push Not at h0; have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        have hsub : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hΩ_ne_bot ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
          congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Ω) 1))
      have he_le1 : e ≤ 1 := by
        by_contra hge2; push Not at hge2
        have hgt3 : 3 < Fintype.card Ω := by
          rw [he]; calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ < 3 ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
        let : CommGroup Ω := { (inferInstance : Group Ω) with mul_comm := hΩ_comm }
        let Eig : (Ω →* (ZMod 13)ˣ) → Submodule (ZMod 13) V := fun χ =>
          { carrier := {v : V | ∀ a : Ω, ρ a.1 v = (χ a : ZMod 13) • v}
            zero_mem' := fun a => by simp
            add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
            smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm] }
        have hspan : (⨆ χ : Ω →* (ZMod 13)ˣ, Eig χ) = ⊤ :=
          (simultaneous_eigenspace_decomp_elem3 (Ω := Ω) (V := V)
            (fun x => Subtype.ext x.2.2.2) (ρ.comp Ω.subtype)).1
        have hex_χ : ∃ χ : Ω →* (ZMod 13)ˣ, Eig χ ≠ ⊥ := by
          by_contra hall; push Not at hall
          have hbot : (⊤ : Submodule (ZMod 13) V) = ⊥ := by
            rw [← hspan]; simp only [hall, iSup_bot]
          have : v_ex ∈ (⊥ : Submodule (ZMod 13) V) := hbot ▸ Submodule.mem_top
          exact hv_ex0 ((Submodule.mem_bot (ZMod 13)).mp this)
        obtain ⟨χ, hχ_ne⟩ := hex_χ
        have hχ_ker_ne : χ.ker ≠ ⊥ := by
          intro hker_bot
          have hinj : Function.Injective χ := (MonoidHom.ker_eq_bot_iff χ).mp hker_bot
          let R3 : Finset (ZMod 13)ˣ := Finset.univ.filter (fun u : (ZMod 13)ˣ => u ^ 3 = 1)
          have hR3_card : R3.card = 3 := by decide
          have himg : ∀ x : Ω, χ x ∈ R3 := fun x =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_pow, show x ^ 3 = 1 from Subtype.ext x.2.2.2, map_one]⟩
          have hle3 : Fintype.card Ω ≤ 3 := by
            rw [← hR3_card]
            calc Fintype.card Ω = (Finset.univ : Finset Ω).card := rfl
            _ = (Finset.univ.image χ).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ R3.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact himg x)
          omega
        obtain ⟨x0, hx0_ker, hx0_ne1⟩ := exists_ne_one_of_ne_bot hχ_ker_ne
        have hv_in_Eig : ∃ v : V, v ≠ 0 ∧ v ∈ Eig χ := by
          by_contra hall; push Not at hall
          exact hχ_ne ((Submodule.eq_bot_iff _).mpr fun v hv => by by_contra hv0; exact hall v hv0 hv)
        obtain ⟨v, hv0, hvEig⟩ := hv_in_Eig
        have hfix_v : ρ x0.1 v = v := by
          have h := hvEig x0
          rw [show χ x0 = 1 from hx0_ker, Units.val_one, one_smul] at h; exact h
        exact hCaseI x0.1 x0.2 (fun h => hx0_ne1 (Subtype.ext h)) v hv0 hfix_v
      have he1 : e = 1 := by omega
      rw [he, he1, pow_one]
    obtain ⟨z3, hz3_Ω, hz3_ne1⟩ := exists_ne_one_of_ne_bot hΩ_ne_bot
    have hz3K : z3 ∈ K := hz3_Ω.1
    have hz3Z : ∀ k ∈ K, z3 * k = k * z3 := hz3_Ω.2.1
    have hz3C : ∀ k ∈ K, Commute z3 k := hz3Z
    have hz3_pow : z3 ^ 3 = 1 := hz3_Ω.2.2
    have hz3_ord : orderOf z3 = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hz3_pow) with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hz3_ne1
      · exact h3
    have hΩ_eq : Ω = Subgroup.zpowers z3 := by
      have hle : Subgroup.zpowers z3 ≤ Ω := Subgroup.zpowers_le.mpr hz3_Ω
      exact (Subgroup.eq_of_le_of_card_ge hle (by
        rw [Nat.card_eq_fintype_card, hΩ_card3, Nat.card_zpowers, hz3_ord])).symm
    have hCV_z3 : ∀ v : V, v ≠ 0 → ρ z3 v ≠ v := hCaseI z3 hz3_Ω hz3_ne1
    have hK_not_cyc : ¬ ∃ g0 : K, Subgroup.zpowers g0 = ⊤ := by
      rintro ⟨g0, hg0_top⟩
      obtain ⟨r, hr⟩ := hK.exists_card_eq
      rw [Nat.card_eq_fintype_card] at hr
      have hg0_ord : orderOf g0 = 3 ^ r := by
        rw [← Nat.card_zpowers, hg0_top, Subgroup.card_top, Nat.card_eq_fintype_card, hr]
      have hr_ge1 : 1 ≤ r := by
        by_contra h0; push Not at h0; have hr0 : r = 0 := by omega
        rw [hr0, pow_zero] at hr
        have hsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hz3_ne1 (congrArg Subtype.val (Subsingleton.elim (⟨z3, hz3K⟩ : K) 1))
      have hpow3_sub : ∀ a : K, a ^ 3 = 1 → a ∈ Subgroup.zpowers (g0 ^ (3 ^ (r - 1))) := by
        intro a ha3
        rcases Subgroup.mem_zpowers_iff.mp (hg0_top ▸ Subgroup.mem_top a) with ⟨m, rfl⟩
        have h3m : g0 ^ (3 * m) = 1 := by rw [mul_comm, zpow_mul, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]; exact ha3
        have hd : ((3 ^ r : ℕ) : ℤ) ∣ 3 * m := by
          have h := orderOf_dvd_iff_zpow_eq_one.mpr h3m; rwa [hg0_ord] at h
        have hd' : ((3 ^ (r - 1) : ℕ) : ℤ) ∣ m := by
          have hpow : ((3 ^ r : ℕ) : ℤ) = 3 * ((3 ^ (r - 1) : ℕ) : ℤ) := by
            push_cast; rw [← pow_succ', Nat.sub_add_cancel hr_ge1]
          rw [hpow] at hd; exact (Int.mul_dvd_mul_iff_left (by omega : (3 : ℤ) ≠ 0)).mp hd
        rcases hd' with ⟨q, rfl⟩
        exact ⟨q, by dsimp only; rw [← zpow_natCast, ← zpow_mul]⟩
      let w0 : K := g0 ^ (3 ^ (r - 1))
      have hw0_ord : orderOf w0 = 3 := by
        dsimp [w0]
        rw [orderOf_pow_of_dvd (by positivity) (by rw [hg0_ord]; exact Nat.pow_dvd_pow 3 (by omega)), hg0_ord,
          show 3 ^ r = 3 ^ (r - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hr_ge1],
          Nat.mul_div_cancel_left 3 (by positivity)]
      have hz3_mem_w0 : (⟨z3, hz3K⟩ : K) ∈ Subgroup.zpowers w0 := hpow3_sub ⟨z3, hz3K⟩ (Subtype.ext hz3_pow)
      have hz3_eq_w0 : Subgroup.zpowers (⟨z3, hz3K⟩ : K) = Subgroup.zpowers w0 :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz3_mem_w0)
          (by rw [Nat.card_zpowers, Nat.card_zpowers]; change orderOf w0 ≤ orderOf (⟨z3, hz3K⟩ : K); rw [hw0_ord, Subgroup.orderOf_mk, hz3_ord])
      have hy_ex_mem : (⟨y_ex, hy_exK⟩ : K) ∈ Subgroup.zpowers (⟨z3, hz3K⟩ : K) :=
        hz3_eq_w0.symm ▸ hpow3_sub ⟨y_ex, hy_exK⟩ (Subtype.ext (by rw [← hy_ex3]; exact pow_orderOf_eq_one y_ex))
      rcases Subgroup.mem_zpowers_iff.mp hy_ex_mem with ⟨m, hm⟩
      have hy_Ω : y_ex ∈ Ω := by rw [hΩ_eq]; exact ⟨m, congrArg Subtype.val hm⟩
      exact hCaseI y_ex hy_Ω (fun h => by rw [h, orderOf_one] at hy_ex3; omega) v_ex hv_ex0 hyv_ex
    obtain ⟨A, hA_norm, _, hA_comm, E, hEA, hE_card, hE_exp⟩ :=
      (noncyclic_abelian_normal_of_odd_pgroup (p := 3) (by decide) hK (1 : MulAut K) (fun _ => rfl)).resolve_left hK_not_cyc
    let ΩA : Subgroup K :=
      { carrier := {a : K | a ∈ A ∧ a ^ 3 = 1}
        one_mem' := ⟨A.one_mem, one_pow 3⟩
        mul_mem' := fun {a b} ⟨haA, ha3⟩ ⟨hbA, hb3⟩ =>
          ⟨A.mul_mem haA hbA, by rw [(show Commute a b from hA_comm a haA b hbA).mul_pow 3, ha3, hb3, one_mul]⟩
        inv_mem' := fun {a} ⟨haA, ha3⟩ => ⟨A.inv_mem haA, by rw [inv_pow, ha3, inv_one]⟩ }
    have hΩA_norm : ΩA.Normal :=
      { conj_mem := fun a ⟨haA, ha3⟩ g => ⟨hA_norm.conj_mem a haA g, by rw [← conj_pow, ha3, mul_one, mul_inv_cancel]⟩ }
    have hE_le_ΩA : E ≤ ΩA := fun x hx => ⟨hEA hx, hE_exp x hx⟩
    have hΩA_ge9 : 9 ≤ Fintype.card ΩA := by
      have h := Subgroup.card_le_of_le hE_le_ΩA
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE_card] at h; omega
    let z3K : K := ⟨z3, hz3K⟩
    let Z3K : Subgroup K := Subgroup.zpowers z3K
    have hZ3K_norm : Z3K.Normal :=
      { conj_mem := fun a ⟨m, hm⟩ g => ⟨m, by
          dsimp only; rw [← hm]; apply Subtype.ext
          have hcomm : Commute z3 g.1 := hz3Z g.1 g.2
          have hcm := hcomm.zpow_left m
          change z3 ^ m = g.1 * z3 ^ m * g.1⁻¹
          rw [← hcm.eq]; group⟩ }
    have hZ3K_card : Fintype.card Z3K = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk, hz3_ord]
    let πZ := QuotientGroup.mk' Z3K
    let ΩAbar : Subgroup (K ⧸ Z3K) := ΩA.map πZ
    have hΩAbar_norm : ΩAbar.Normal :=
      { conj_mem := fun q ⟨a, ha, hq⟩ g => by
          obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective Z3K g
          exact ⟨k * a * k⁻¹, hΩA_norm.conj_mem a ha k, by rw [← hq]; change πZ (k * a * k⁻¹) = πZ k * πZ a * (πZ k)⁻¹; rw [map_mul, map_mul, map_inv]⟩ }
    have hΩAbar_ne : ΩAbar ≠ ⊥ := by
      intro hbot
      have hle : ΩA ≤ Z3K := fun a ha => (mk'_eq_one_iff Z3K a).mp (Subgroup.mem_bot.mp (hbot ▸ ⟨a, ha, rfl⟩))
      have hc := Subgroup.card_le_of_le hle
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hZ3K_card] at hc; omega
    have hinf_ne := inf_center_ne_bot_of_isPGroup (hK.to_quotient Z3K) (N := ΩAbar) hΩAbar_ne
    obtain ⟨y0bar, ⟨⟨y0K, hy0K_ΩA, hy0bar_eq⟩, hy0bar_Z⟩, hy0bar_ne1⟩ := exists_ne_one_of_ne_bot hinf_ne
    let y0 : H := y0K.1
    have hy0K : y0 ∈ K := y0K.2
    have hy0_pow : y0 ^ 3 = 1 := congrArg Subtype.val hy0K_ΩA.2
    have hy0_not_Z3 : y0K ∉ Z3K := fun h => hy0bar_ne1 (by rw [← hy0bar_eq]; exact (mk'_eq_one_iff Z3K y0K).mpr h)
    have hy0_ne1 : y0 ≠ 1 := fun h => hy0_not_Z3 (by rw [show y0K = 1 from Subtype.ext h]; exact one_mem _)
    have hy0_ord : orderOf y0 = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hy0_pow) with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hy0_ne1
      · exact h3
    have hy0_comm_mod : ∀ k ∈ K, k * y0 * k⁻¹ * y0⁻¹ ∈ Subgroup.zpowers z3 := by
      intro k hkK
      have hc := (Subgroup.mem_center_iff.mp hy0bar_Z (πZ ⟨k, hkK⟩)).symm
      rw [← hy0bar_eq] at hc
      have h1 : πZ (⟨k, hkK⟩ * y0K * ⟨k, hkK⟩⁻¹ * y0K⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hc]; group
      rcases Subgroup.mem_zpowers_iff.mp ((mk'_eq_one_iff Z3K _).mp h1) with ⟨m, hm⟩
      exact ⟨m, congrArg Subtype.val hm⟩
    have hy0_not_Z : ¬ (∀ k ∈ K, y0 * k = k * y0) := by
      intro hZ
      have hy0_Ω : y0 ∈ Ω := ⟨hy0K, hZ, hy0_pow⟩
      rw [hΩ_eq] at hy0_Ω
      rcases Subgroup.mem_zpowers_iff.mp hy0_Ω with ⟨m, hm⟩
      exact hy0_not_Z3 ⟨m, Subtype.ext hm⟩
    -- Build surjective commutator homomorphism `φ0 : K →* ⟨z3⟩`, `k ↦ k * y0 * k⁻¹ * y0⁻¹`:
    let φ0 : K →* Subgroup.zpowers z3 :=
      { toFun := fun k => ⟨k.1 * y0 * k.1⁻¹ * y0⁻¹, hy0_comm_mod k.1 k.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun k1 k2 => Subtype.ext (by
          have hmem2 := hy0_comm_mod k2.1 k2.2
          have hcomm12 : k1.1 * (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) = (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) * k1.1 := by
            rcases Subgroup.mem_zpowers_iff.mp hmem2 with ⟨m, hm⟩
            rw [← hm]; exact ((hz3C k1.1 k1.2).zpow_left m).symm.eq
          have hcomm_ab : (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) * (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) =
              (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) * (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) := by
            rcases Subgroup.mem_zpowers_iff.mp hmem2 with ⟨m, hm⟩
            rcases Subgroup.mem_zpowers_iff.mp (hy0_comm_mod k1.1 k1.2) with ⟨n, hn⟩
            rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
          change (k1.1 * k2.1) * y0 * (k1.1 * k2.1)⁻¹ * y0⁻¹ =
            (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) * (k2.1 * y0 * k2.1⁻¹ * y0⁻¹)
          rw [← hcomm_ab]
          calc (k1.1 * k2.1) * y0 * (k1.1 * k2.1)⁻¹ * y0⁻¹
              = k1.1 * (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) * k1.1⁻¹ * (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) := by group
          _ = (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) * k1.1 * k1.1⁻¹ * (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) := by rw [hcomm12]
          _ = (k2.1 * y0 * k2.1⁻¹ * y0⁻¹) * (k1.1 * y0 * k1.1⁻¹ * y0⁻¹) := by group) }
    have hφ0_surj : Function.Surjective φ0 := by
      have hne_bot : φ0.range ≠ ⊥ := by
        intro hbot; apply hy0_not_Z; intro k hkK
        have h1 : (φ0 ⟨k, hkK⟩ : Subgroup.zpowers z3) = 1 :=
          Subgroup.mem_bot.mp (hbot ▸ ⟨⟨k, hkK⟩, rfl⟩)
        have h2 : k * y0 * k⁻¹ * y0⁻¹ = 1 := congrArg Subtype.val h1
        calc y0 * k = (k * y0 * k⁻¹ * y0⁻¹)⁻¹ * k * y0 := by group
        _ = k * y0 := by rw [h2, inv_one, one_mul]
      have hcard_z3 : Nat.card (Subgroup.zpowers z3) = 3 := by rw [Nat.card_zpowers, hz3_ord]
      have hd := Subgroup.card_subgroup_dvd_card φ0.range
      rw [hcard_z3] at hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
      · exfalso; apply hne_bot; rw [Subgroup.eq_bot_iff_forall]
        have hsub : Subsingleton φ0.range := Finite.card_le_one_iff_subsingleton.mp (by omega)
        intro x hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : φ0.range) 1)
      · have htop : φ0.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h3, hcard_z3])
        intro w
        have hw : w ∈ φ0.range := by rw [htop]; exact Subgroup.mem_top w
        exact hw
    obtain ⟨x0K, hx0_eq⟩ := hφ0_surj ⟨z3, Subgroup.mem_zpowers z3⟩
    let x0 : H := x0K.1
    have hx0K : x0 ∈ K := x0K.2
    have hx0_y0 : x0 * y0 * x0⁻¹ = z3 * y0 := by
      have h := congrArg Subtype.val hx0_eq
      change x0 * y0 * x0⁻¹ * y0⁻¹ = z3 at h
      calc x0 * y0 * x0⁻¹ = (x0 * y0 * x0⁻¹ * y0⁻¹) * y0 := by group
      _ = z3 * y0 := by rw [h]
    let W0 : Submodule (ZMod 13) V :=
      { carrier := {v : V | ρ y0 v = v}
        add_mem' := fun {u1 u2} h1 h2 => by change ρ y0 (u1 + u2) = u1 + u2; rw [map_add, h1, h2]
        zero_mem' := map_zero (ρ y0)
        smul_mem' := fun r {u1} h1 => by change ρ y0 (r • u1) = r • u1; rw [map_smul, h1] }
    let E3_z := LinearMap.ker ((ρ z3).toLinearMap - (3 : ZMod 13) • LinearMap.id)
    let E9_z := LinearMap.ker ((ρ z3).toLinearMap - (9 : ZMod 13) • LinearMap.id)
    have hz3_3 : ∀ v : V, ρ z3 (ρ z3 (ρ z3 v)) = v := fun v => by
      rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul,
        show z3 * z3 * z3 = z3 ^ 3 by rw [pow_succ, sq], hz3_pow, map_one]; rfl
    have hy0_3 : ∀ v : V, ρ y0 (ρ y0 (ρ y0 v)) = v := fun v => by
      rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul,
        show y0 * y0 * y0 = y0 ^ 3 by rw [pow_succ, sq], hy0_pow, map_one]; rfl
    obtain ⟨hz_sup, hz_inf1, hz_inf39, hz_dim⟩ := three_eigenspace_decomp_ZMod13 (ρ z3) hz3_3
    have hE1z_bot : LinearMap.ker ((ρ z3).toLinearMap - LinearMap.id) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
      by_contra hv0; exact hCV_z3 v hv0 hv
    have hE39_top : E3_z ⊔ E9_z = ⊤ := by rw [hE1z_bot, bot_sup_eq] at hz_sup; exact hz_sup
    have hdim_z3 : Module.finrank (ZMod 13) E3_z + Module.finrank (ZMod 13) E9_z = Module.finrank (ZMod 13) V := by
      rw [hE1z_bot, finrank_bot, zero_add] at hz_dim; exact hz_dim
    have hcyclic_Eμ : ∀ (μ : ZMod 13) (hμ : μ = 3 ∨ μ = 9) (kx : H) (hkxK : kx ∈ K)
        (s : ℕ) (hs : s = 1 ∨ s = 2) (hkx_y0 : kx * y0 * kx⁻¹ = z3 ^ s * y0),
        let Eμ := LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id)
        Module.finrank (ZMod 13) Eμ = 3 * Module.finrank (ZMod 13) (Eμ ⊓ W0 : Submodule (ZMod 13) V) ∧
        Eμ ≤ W0 ⊔ W0.map (ρ kx).toLinearMap ⊔ W0.map (ρ (kx ^ 2)).toLinearMap := by
      intro μ hμ kx hkxK s hs hkx_y0 Eμ
      have hkx_stab : ∀ v ∈ Eμ, ρ kx v ∈ Eμ := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
        change ρ z3 v = μ • v at hv; change ρ z3 (ρ kx v) = μ • ρ kx v
        rw [← LinearEquiv.mul_apply, ← map_mul, hz3Z kx hkxK, map_mul, LinearEquiv.mul_apply, hv, map_smul]
      have hkxinv_stab : ∀ v ∈ Eμ, ρ kx⁻¹ v ∈ Eμ := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
        change ρ z3 v = μ • v at hv; change ρ z3 (ρ kx⁻¹ v) = μ • ρ kx⁻¹ v
        rw [← LinearEquiv.mul_apply, ← map_mul, hz3Z kx⁻¹ (K.inv_mem hkxK), map_mul, LinearEquiv.mul_apply, hv, map_smul]
      have hy0_stab : ∀ v ∈ Eμ, ρ y0 v ∈ Eμ := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
        change ρ z3 v = μ • v at hv; change ρ z3 (ρ y0 v) = μ • ρ y0 v
        rw [← LinearEquiv.mul_apply, ← map_mul, hz3Z y0 hy0K, map_mul, LinearEquiv.mul_apply, hv, map_smul]
      have hy0_kx : y0 * kx = (z3 ^ s)⁻¹ * kx * y0 := by
        have h1 : kx⁻¹ * (z3 ^ s * y0) * kx = y0 := by rw [← hkx_y0]; group
        have hc : Commute (z3 ^ s) kx⁻¹ := (hz3C kx⁻¹ (K.inv_mem hkxK)).pow_left s
        have h2 : kx⁻¹ * y0 * kx = (z3 ^ s)⁻¹ * y0 := by
          calc kx⁻¹ * y0 * kx = (z3 ^ s)⁻¹ * ((z3 ^ s * kx⁻¹) * y0 * kx) := by group
          _ = (z3 ^ s)⁻¹ * ((kx⁻¹ * z3 ^ s) * y0 * kx) := by rw [hc.eq]
          _ = (z3 ^ s)⁻¹ * (kx⁻¹ * (z3 ^ s * y0) * kx) := by group
          _ = (z3 ^ s)⁻¹ * y0 := by rw [h1]
        have hc2 : Commute (z3 ^ s)⁻¹ kx := ((hz3C kx hkxK).pow_left s).inv_left
        calc y0 * kx = kx * (kx⁻¹ * y0 * kx) := by group
        _ = kx * ((z3 ^ s)⁻¹ * y0) := by rw [h2]
        _ = (z3 ^ s)⁻¹ * kx * y0 := by rw [← mul_assoc, ← hc2.eq, mul_assoc]
      let α : ZMod 13 := (μ ^ s)⁻¹
      have h3i : (3 : ZMod 13)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide)
      have h9i : (9 : ZMod 13)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
      have hα_val : α = 3 ∨ α = 9 := by
        dsimp [α]
        rcases hμ with rfl | rfl <;> rcases hs with rfl | rfl
        · right; rw [pow_one]; exact h3i
        · left; rw [show (3 : ZMod 13) ^ 2 = 9 by decide]; exact h9i
        · left; rw [pow_one]; exact h9i
        · right; rw [show (9 : ZMod 13) ^ 2 = 3 by decide]; exact h3i
      have hz3_pow_s_inv : ∀ v ∈ Eμ, ρ (z3 ^ s)⁻¹ v = α • v := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
        change ρ z3 v = μ • v at hv
        have hz3s : ρ (z3 ^ s) v = μ ^ s • v := by
          rcases hs with rfl | rfl
          · simp [hv]
          · rw [sq, map_mul, LinearEquiv.mul_apply, hv, map_smul, hv, smul_smul, sq]
        have h1 := congrArg (ρ (z3 ^ s)⁻¹) hz3s
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h1
        have h2 := congrArg (fun u : V => α • u) h1
        rw [smul_smul] at h2
        have hμne : μ ^ s ≠ 0 := by rcases hμ with rfl | rfl <;> rcases hs with rfl | rfl <;> decide
        rw [inv_mul_cancel₀ hμne, one_smul] at h2; exact h2.symm
      let U1 : Submodule (ZMod 13) V := Eμ ⊓ W0
      let U3 : Submodule (ZMod 13) V := Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - (3 : ZMod 13) • LinearMap.id)
      let U9 : Submodule (ZMod 13) V := Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - (9 : ZMod 13) • LinearMap.id)
      have hkx_shift : ∀ (lam : ZMod 13) (v : V), v ∈ Eμ → ρ y0 v = lam • v → ρ y0 (ρ kx v) = (α * lam) • ρ kx v := by
        intro lam v hvE hlam
        calc ρ y0 (ρ kx v) = ρ (y0 * kx) v := by simp
        _ = ρ ((z3 ^ s)⁻¹ * kx * y0) v := by rw [hy0_kx]
        _ = ρ (z3 ^ s)⁻¹ (ρ kx (ρ y0 v)) := by simp [mul_assoc]
        _ = ρ (z3 ^ s)⁻¹ (lam • ρ kx v) := by rw [hlam, map_smul]
        _ = lam • ρ (z3 ^ s)⁻¹ (ρ kx v) := map_smul _ _ _
        _ = (α * lam) • ρ kx v := by rw [hz3_pow_s_inv _ (hkx_stab v hvE), smul_smul, mul_comm]
      have hkxinv_shift : ∀ (lam : ZMod 13) (v : V), v ∈ Eμ → ρ y0 v = lam • v → ρ y0 (ρ kx⁻¹ v) = (α⁻¹ * lam) • ρ kx⁻¹ v := by
        intro lam v hvE hlam
        have h := hkx_shift (α⁻¹ * lam) (ρ kx⁻¹ v) (hkxinv_stab v hvE)
        have h1 : ρ y0 (ρ kx⁻¹ v) = (α⁻¹ * lam) • ρ kx⁻¹ v := by
          have hykx : y0 * kx⁻¹ = kx⁻¹ * z3 ^ s * y0 := by
            have h' := congrArg (fun g => kx⁻¹ * g * kx⁻¹) hy0_kx
            have hc : Commute (z3 ^ s) kx⁻¹ := (hz3C kx⁻¹ (K.inv_mem hkxK)).pow_left s
            have h2 : kx⁻¹ * y0 = kx⁻¹ * (z3 ^ s)⁻¹ * kx * y0 * kx⁻¹ := by simpa [mul_assoc] using h'
            calc y0 * kx⁻¹ = kx⁻¹ * (kx * y0 * kx⁻¹) := by group
            _ = kx⁻¹ * (z3 ^ s * y0) := by rw [hkx_y0]
            _ = kx⁻¹ * z3 ^ s * y0 := by group
          have hz3s_v : ρ (z3 ^ s) v = μ ^ s • v := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hvE
            change ρ z3 v = μ • v at hvE
            rcases hs with rfl | rfl
            · simp [hvE]
            · rw [sq, map_mul, LinearEquiv.mul_apply, hvE, map_smul, hvE, smul_smul, sq]
          have hαinv : α⁻¹ = μ ^ s := inv_inv _
          rw [hαinv]
          calc ρ y0 (ρ kx⁻¹ v) = ρ (y0 * kx⁻¹) v := by simp
          _ = ρ (kx⁻¹ * z3 ^ s * y0) v := by rw [hykx]
          _ = ρ kx⁻¹ (ρ (z3 ^ s) (ρ y0 v)) := by simp [mul_assoc]
          _ = ρ kx⁻¹ (lam • ρ (z3 ^ s) v) := by rw [hlam, map_smul]
          _ = (μ ^ s * lam) • ρ kx⁻¹ v := by rw [hz3s_v, map_smul, map_smul, smul_smul, mul_comm]
        exact h1
      have hdim_eq : Module.finrank (ZMod 13) U1 = Module.finrank (ZMod 13) U3 ∧
          Module.finrank (ZMod 13) U1 = Module.finrank (ZMod 13) U9 := by
        have hmk : ∀ (l1 l2 : ZMod 13) (hαl : α * l1 = l2),
            Module.finrank (ZMod 13) (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - l1 • LinearMap.id) : Submodule (ZMod 13) V) =
            Module.finrank (ZMod 13) (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - l2 • LinearMap.id) : Submodule (ZMod 13) V) := by
          intro l1 l2 hαl
          have hα_ne : α ≠ 0 := by rcases hα_val with h | h <;> rw [h] <;> decide
          have hαinvl : α⁻¹ * l2 = l1 := by rw [← hαl, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
          let e : (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - l1 • LinearMap.id) : Submodule (ZMod 13) V) ≃ₗ[ZMod 13]
                  (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - l2 • LinearMap.id) : Submodule (ZMod 13) V) :=
            { toFun := fun u => ⟨ρ kx u.1, hkx_stab u.1 u.2.1, by
                change ρ kx u.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - l2 • LinearMap.id)
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
                have hu : u.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - l1 • LinearMap.id) := u.2.2
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu
                rw [← hαl]; exact hkx_shift l1 u.1 u.2.1 hu⟩
              invFun := fun u => ⟨ρ kx⁻¹ u.1, hkxinv_stab u.1 u.2.1, by
                change ρ kx⁻¹ u.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - l1 • LinearMap.id)
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
                have hu : u.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - l2 • LinearMap.id) := u.2.2
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu
                rw [← hαinvl]; exact hkxinv_shift l2 u.1 u.2.1 hu⟩
              left_inv := fun u => Subtype.ext (by simp)
              right_inv := fun u => Subtype.ext (by simp)
              map_add' := fun u1 u2 => Subtype.ext (map_add (ρ kx) u1.1 u2.1)
              map_smul' := fun r u => Subtype.ext (map_smul (ρ kx) r u.1) }
          exact e.finrank_eq
        have hU1_eq : U1 = Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - (1 : ZMod 13) • LinearMap.id) := by
          ext v; simp [U1, W0, LinearMap.mem_ker, sub_eq_zero]
        rw [hU1_eq]
        rcases hα_val with hα3 | hα9
        · have h13 := hmk 1 3 (by rw [hα3]; decide)
          have h39 := hmk 3 9 (by rw [hα3]; decide)
          exact ⟨h13, h13.trans h39⟩
        · have h19 := hmk 1 9 (by rw [hα9]; decide)
          have h93 := hmk 9 3 (by rw [hα9]; decide)
          exact ⟨h19.trans h93, h19⟩
      let y0E : Eμ ≃ₗ[ZMod 13] Eμ :=
        { toFun := fun u => ⟨ρ y0 u.1, hy0_stab u.1 u.2⟩
          invFun := fun u => ⟨ρ (y0 ^ 2) u.1, by rw [sq, map_mul, LinearEquiv.mul_apply]; exact hy0_stab _ (hy0_stab u.1 u.2)⟩
          left_inv := fun u => Subtype.ext (by
            change ρ (y0 ^ 2) (ρ y0 u.1) = u.1; rw [sq, map_mul, LinearEquiv.mul_apply, hy0_3])
          right_inv := fun u => Subtype.ext (by
            change ρ y0 (ρ (y0 ^ 2) u.1) = u.1; rw [sq, map_mul, LinearEquiv.mul_apply, hy0_3])
          map_add' := fun u1 u2 => Subtype.ext (map_add (ρ y0) u1.1 u2.1)
          map_smul' := fun r u => Subtype.ext (map_smul (ρ y0) r u.1) }
      have hy0E3 : ∀ u : Eμ, y0E (y0E (y0E u)) = u := fun u => Subtype.ext (hy0_3 u.1)
      obtain ⟨hE_sup, _, _, hE_dim⟩ := three_eigenspace_decomp_ZMod13 y0E hy0E3
      have hdim_lift : ∀ (lam : ZMod 13),
          Module.finrank (ZMod 13) (LinearMap.ker (y0E.toLinearMap - lam • LinearMap.id)) =
          Module.finrank (ZMod 13) (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - lam • LinearMap.id) : Submodule (ZMod 13) V) := by
        intro lam
        let e : LinearMap.ker (y0E.toLinearMap - lam • LinearMap.id) ≃ₗ[ZMod 13]
                (Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - lam • LinearMap.id) : Submodule (ZMod 13) V) :=
          { toFun := fun u => ⟨u.1.1, u.1.2, by
              have hu : u.1 ∈ LinearMap.ker (y0E.toLinearMap - lam • LinearMap.id) := u.2
              change u.1.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - lam • LinearMap.id)
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
              exact congrArg Subtype.val hu⟩
            invFun := fun u => ⟨⟨u.1, u.2.1⟩, by
              have hu : u.1 ∈ LinearMap.ker ((ρ y0).toLinearMap - lam • LinearMap.id) := u.2.2
              change (⟨u.1, u.2.1⟩ : Eμ) ∈ LinearMap.ker (y0E.toLinearMap - lam • LinearMap.id)
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
              exact Subtype.ext hu⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      have h1_eq : LinearMap.ker (y0E.toLinearMap - LinearMap.id) = LinearMap.ker (y0E.toLinearMap - (1 : ZMod 13) • LinearMap.id) := by
        simp
      have hU1_eq : U1 = Eμ ⊓ LinearMap.ker ((ρ y0).toLinearMap - (1 : ZMod 13) • LinearMap.id) := by
        ext v; simp [U1, W0, LinearMap.mem_ker, sub_eq_zero]
      rw [h1_eq, hdim_lift 1, hdim_lift 3, hdim_lift 9, ← hU1_eq] at hE_dim
      constructor
      · dsimp only [U1, U3, U9] at hdim_eq hE_dim; omega
      ·
        intro v hvE
        have hv_mem : (⟨v, hvE⟩ : Eμ) ∈ LinearMap.ker (y0E.toLinearMap - LinearMap.id) ⊔
            (LinearMap.ker (y0E.toLinearMap - (3 : ZMod 13) • LinearMap.id) ⊔
             LinearMap.ker (y0E.toLinearMap - (9 : ZMod 13) • LinearMap.id)) := hE_sup ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hv_mem with ⟨u1, hu1, u39, hu39, hsum1⟩
        rcases Submodule.mem_sup.mp hu39 with ⟨u3, hu3, u9, hu9, hsum39⟩
        have hv_eq : v = u1.1 + u3.1 + u9.1 := by
          have h := congrArg Subtype.val hsum1
          rw [← hsum39] at h; simpa [add_assoc] using h.symm
        have hu1_W0 : u1.1 ∈ W0 := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu1
          exact congrArg Subtype.val hu1
        have hu3_y0 : ρ y0 u3.1 = (3 : ZMod 13) • u3.1 := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu3
          exact congrArg Subtype.val hu3
        have hu9_y0 : ρ y0 u9.1 = (9 : ZMod 13) • u9.1 := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu9
          exact congrArg Subtype.val hu9
        have h_in_span : ∀ (u : Eμ) (lam : ZMod 13), ρ y0 u.1 = lam • u.1 → (lam = 3 ∨ lam = 9) →
            u.1 ∈ W0 ⊔ W0.map (ρ kx).toLinearMap ⊔ W0.map (ρ (kx ^ 2)).toLinearMap := by
          intro u lam hlam hlam39
          have h1 := hkxinv_shift lam u.1 u.2 hlam
          have h2 := hkxinv_shift (α⁻¹ * lam) (ρ kx⁻¹ u.1) (hkxinv_stab u.1 u.2) h1
          by_cases heq1 : α⁻¹ * lam = 1
          · rw [heq1, one_smul] at h1
            have hmem : u.1 ∈ W0.map (ρ kx).toLinearMap :=
              ⟨ρ kx⁻¹ u.1, h1, by simp⟩
            exact Submodule.mem_sup_left (Submodule.mem_sup_right hmem)
          · have heq2 : α⁻¹ * (α⁻¹ * lam) = 1 := by
              rcases hα_val with hα | hα <;> rcases hlam39 with rfl | rfl <;> rw [hα] at heq1 ⊢
              · rw [h3i] at heq1; exact absurd (by decide) heq1
              · rw [h3i]; decide
              · rw [h9i]; decide
              · rw [h9i] at heq1; exact absurd (by decide) heq1
            rw [heq2, one_smul] at h2
            have hmem : u.1 ∈ W0.map (ρ (kx ^ 2)).toLinearMap :=
              ⟨ρ kx⁻¹ (ρ kx⁻¹ u.1), h2, by
                change ρ (kx ^ 2) (ρ kx⁻¹ (ρ kx⁻¹ u.1)) = u.1
                rw [sq, map_mul, LinearEquiv.mul_apply]; simp⟩
            exact Submodule.mem_sup_right hmem
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hu1_W0))
          (h_in_span u3 3 hu3_y0 (Or.inl rfl))) (h_in_span u9 9 hu9_y0 (Or.inr rfl))
    have hE3_dim : Module.finrank (ZMod 13) E3_z = 3 * Module.finrank (ZMod 13) (E3_z ⊓ W0 : Submodule (ZMod 13) V) :=
      (hcyclic_Eμ 3 (Or.inl rfl) x0 hx0K 1 (Or.inl rfl) (by simpa using hx0_y0)).1
    have hE9_dim : Module.finrank (ZMod 13) E9_z = 3 * Module.finrank (ZMod 13) (E9_z ⊓ W0 : Submodule (ZMod 13) V) :=
      (hcyclic_Eμ 9 (Or.inr rfl) x0 hx0K 1 (Or.inl rfl) (by simpa using hx0_y0)).1
    have hW0_split : (E3_z ⊓ W0) ⊔ (E9_z ⊓ W0) = W0 := by
      apply le_antisymm (sup_le inf_le_right inf_le_right)
      intro v hvW0
      have hv_top : v ∈ E3_z ⊔ E9_z := hE39_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_top with ⟨v3, hv3, v9, hv9, rfl⟩
      have hy0_stab_E : ∀ (μ : ZMod 13) (u : V), u ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) →
          ρ y0 u ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) := fun μ u hu => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
        change ρ z3 u = μ • u at hu; change ρ z3 (ρ y0 u) = μ • ρ y0 u
        rw [← LinearEquiv.mul_apply, ← map_mul, hz3Z y0 hy0K, map_mul, LinearEquiv.mul_apply, hu, map_smul]
      change ρ y0 (v3 + v9) = v3 + v9 at hvW0
      rw [map_add] at hvW0
      have hdiff : ρ y0 v3 - v3 = v9 - ρ y0 v9 := by
        calc ρ y0 v3 - v3 = (ρ y0 v3 + ρ y0 v9) - v3 - ρ y0 v9 := by abel
        _ = (v3 + v9) - v3 - ρ y0 v9 := by rw [hvW0]
        _ = v9 - ρ y0 v9 := by abel
      have hinf0 : ρ y0 v3 - v3 ∈ E3_z ⊓ E9_z :=
        ⟨E3_z.sub_mem (hy0_stab_E 3 v3 hv3) hv3, hdiff.symm ▸ E9_z.sub_mem hv9 (hy0_stab_E 9 v9 hv9)⟩
      rw [hz_inf39, Submodule.mem_bot] at hinf0
      exact Submodule.add_mem_sup ⟨hv3, sub_eq_zero.mp hinf0⟩ ⟨hv9, (sub_eq_zero.mp (hdiff.symm.trans hinf0)).symm⟩
    have hW0_dim_add : Module.finrank (ZMod 13) (E3_z ⊓ W0 : Submodule (ZMod 13) V) +
        Module.finrank (ZMod 13) (E9_z ⊓ W0 : Submodule (ZMod 13) V) = Module.finrank (ZMod 13) W0 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (E3_z ⊓ W0) (E9_z ⊓ W0)
      have hinf : (E3_z ⊓ W0) ⊓ (E9_z ⊓ W0) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v ⟨⟨h3, _⟩, ⟨h9, _⟩⟩
        exact (Submodule.mem_bot (ZMod 13)).mp (hz_inf39 ▸ ⟨h3, h9⟩)
      rw [hW0_split, hinf, finrank_bot, add_zero] at h; exact h.symm
    have hdim_V_3W0 : Module.finrank (ZMod 13) V = 3 * Module.finrank (ZMod 13) W0 := by omega
    have hdim_V_pos : 1 ≤ Module.finrank (ZMod 13) V := finrank_pos_of_nontrivial (p := 13) ⟨v_ex, hv_ex0⟩
    have hv_y0 : ∃ v : V, v ≠ 0 ∧ ρ y0 v = v := by
      by_contra hall; push Not at hall
      have hW0_bot : W0 = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => by by_contra hv0; exact hall v hv0 hv
      have h0 : Module.finrank (ZMod 13) W0 = 0 := by rw [hW0_bot, finrank_bot]
      omega
    obtain ⟨hdim_W0, hCK_comm_W0, i, j, c, u, hiM0, hjM0, hi4, hj4, hi2, hj2, hjij,
      hcK, hc_y0, hi_c, hj_c, hc_act, huK, hu_y0, hi_u, hj_u, hu3_W0, _,
      ⟨w5, hw5_W0, hw5_ne, hw5_i, hw5_u⟩⟩ := hmbar_apply y0 hy0K hy0_ord hv_y0
    have hdim_V6 : Module.finrank (ZMod 13) V = 6 := by
      have hW0_2 : Module.finrank (ZMod 13) W0 = 2 := hdim_W0
      omega
    by_cases h16 : Fintype.card (H ⧸ K) = 16
    · rcases hType with ⟨h8, _⟩ | ⟨hcard16, a0, b0, ha0_ord, ha04, hb02, hb0a0, hb0_not, hQ16_cosets⟩ | ⟨h24, _⟩
      · dsimp only [K] at h16; omega
      · obtain ⟨S2⟩ := Sylow.nonempty (p := 2) (G := H)
        have hS2_card : Fintype.card S2 = 16 := by
          obtain ⟨kK, hkK⟩ := hK.exists_card_eq
          have hH_card : Nat.card H = 16 * 3 ^ kK := by
            have hm := Subgroup.card_mul_index K
            rw [Subgroup.index_eq_card, hkK, Nat.card_eq_fintype_card, hcard16, mul_comm] at hm
            exact hm.symm
          rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, hH_card,
            show (16 : ℕ) = 2 ^ 4 by norm_num,
            Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by
              intro hd; exact (by decide : ¬ (2 ∣ 3)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)),
            add_zero]
        let πS : S2 →* H ⧸ K := π.comp S2.toSubgroup.subtype
        have hπS_inj : Function.Injective πS := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro x hx
          have hxK : x.1 ∈ K := (mk'_eq_one_iff K x.1).mp hx
          obtain ⟨e2, he2⟩ := S2.isPGroup' x
          obtain ⟨e3, he3⟩ := hK ⟨x.1, hxK⟩
          have h1 := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_left e2 |>.pow_right e3)
            (orderOf_dvd_of_pow_eq_one he2)
            (orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using congrArg Subtype.val he3)))
          exact orderOf_eq_one_iff.mp h1
        have hπS_bij : Function.Bijective πS :=
          (Fintype.bijective_iff_injective_and_card πS).mpr ⟨hπS_inj, by rw [hS2_card, hcard16]⟩
        obtain ⟨aS, haS⟩ := hπS_bij.2 a0
        obtain ⟨bS, hbS⟩ := hπS_bij.2 b0
        let aH : H := aS.1
        let bH : H := bS.1
        have haS_ord : orderOf aS = 8 := by
          have hd1 : orderOf a0 ∣ orderOf aS := haS ▸ orderOf_map_dvd πS aS
          have hd2 : orderOf aS ∣ orderOf a0 := orderOf_dvd_of_pow_eq_one
            (hπS_inj (by rw [map_pow, map_one, haS, pow_orderOf_eq_one]))
          exact (Nat.dvd_antisymm hd2 hd1).trans ha0_ord
        have haH4 : aH ^ 4 = z := by
          have hsq : (aH ^ 4) ^ 2 = 1 := by
            have h8 : aS ^ 8 = 1 := haS_ord ▸ pow_orderOf_eq_one aS
            exact congrArg Subtype.val (show (aS ^ 4) ^ 2 = 1 by rw [← pow_mul]; exact h8)
          have hne1 : aH ^ 4 ≠ 1 := fun h1 => by
            have hd := orderOf_dvd_of_pow_eq_one (show aS ^ 4 = 1 from Subtype.ext h1)
            rw [haS_ord] at hd; exact absurd hd (by decide)
          exact (huniq (aH ^ 4) hsq).resolve_left hne1
        have hbS_aS : bS * aS * bS⁻¹ = aS⁻¹ := hπS_inj (by
          rw [map_mul, map_mul, map_inv, map_inv, haS, hbS]; exact hb0a0)
        have hbH_aH : bH * aH * bH⁻¹ = aH⁻¹ := congrArg Subtype.val hbS_aS
        have hbH_aH2 : bH * aH ^ 2 * bH⁻¹ = (aH ^ 2)⁻¹ := by
          rw [sq, show bH * (aH * aH) * bH⁻¹ = (bH * aH * bH⁻¹) * (bH * aH * bH⁻¹) by group,
            hbH_aH, ← mul_inv_rev]
        have haH2_sq : ∀ v : V, ρ (aH ^ 2) (ρ (aH ^ 2) v) = -v := fun v => by
          rw [← LinearEquiv.mul_apply, ← map_mul, ← pow_add, show 2 + 2 = 4 by rfl, haH4, hρz]
        have hbH_anti : ∀ v : V, ρ bH (ρ (aH ^ 2) v) = -(ρ (aH ^ 2) (ρ bH v)) := fun v => by
          have hrel : bH * aH ^ 2 = z * aH ^ 2 * bH := by
            have hinv : (aH ^ 2)⁻¹ = z * aH ^ 2 := by
              calc (aH ^ 2)⁻¹ = (aH ^ 2)⁻¹ * aH ^ 4 * z := by rw [haH4, mul_assoc, ← sq, hz2, mul_one]
              _ = aH ^ 2 * z := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
              _ = z * aH ^ 2 := hz_cent (aH ^ 2)
            calc bH * aH ^ 2 = (bH * aH ^ 2 * bH⁻¹) * bH := by group
            _ = (aH ^ 2)⁻¹ * bH := by rw [hbH_aH2]
            _ = z * aH ^ 2 * bH := by rw [hinv]
          rw [← LinearEquiv.mul_apply, ← map_mul, hrel, map_mul, map_mul,
            LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz]
        have hhalf := half_dim_eigenspace_of_anti_comm (ρ (aH ^ 2)) (ρ bH) haH2_sq hbH_anti
        let E5a := LinearMap.ker ((ρ (aH ^ 2)).toLinearMap - (5 : ZMod 13) • LinearMap.id)
        have haH_E5 : ∀ v ∈ E5a, ρ aH v ∈ E5a := fun v hv => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
          change ρ (aH ^ 2) v = (5 : ZMod 13) • v at hv
          change ρ (aH ^ 2) (ρ aH v) = (5 : ZMod 13) • ρ aH v
          calc ρ (aH ^ 2) (ρ aH v) = ρ (aH ^ 2 * aH) v := by simp
          _ = ρ (aH * aH ^ 2) v := by rw [sq]; group
          _ = ρ aH (ρ (aH ^ 2) v) := by simp
          _ = (5 : ZMod 13) • ρ aH v := by rw [hv, map_smul]
        have haHinv_E5 : ∀ v ∈ E5a, ρ aH⁻¹ v ∈ E5a := fun v hv => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
          change ρ (aH ^ 2) v = (5 : ZMod 13) • v at hv
          change ρ (aH ^ 2) (ρ aH⁻¹ v) = (5 : ZMod 13) • ρ aH⁻¹ v
          calc ρ (aH ^ 2) (ρ aH⁻¹ v) = ρ (aH ^ 2 * aH⁻¹) v := by simp
          _ = ρ (aH⁻¹ * aH ^ 2) v := by rw [sq]; group
          _ = ρ aH⁻¹ (ρ (aH ^ 2) v) := by simp
          _ = (5 : ZMod 13) • ρ aH⁻¹ v := by rw [hv, map_smul]
        let fA_E5 : E5a ≃ₗ[ZMod 13] E5a :=
          { toFun := fun u => ⟨ρ aH u.1, haH_E5 u.1 u.2⟩
            invFun := fun u => ⟨ρ aH⁻¹ u.1, haHinv_E5 u.1 u.2⟩
            left_inv := fun u => Subtype.ext (by simp)
            right_inv := fun u => Subtype.ext (by simp)
            map_add' := fun u1 u2 => Subtype.ext (map_add (ρ aH) u1.1 u2.1)
            map_smul' := fun r u => Subtype.ext (map_smul (ρ aH) r u.1) }
        have heven := even_finrank_of_sq_eq_5_ZMod13 fA_E5 fun u => Subtype.ext (by
          have hu := u.2
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu
          change ρ aH (ρ aH u.1) = (5 : ZMod 13) • u.1
          rw [← LinearEquiv.mul_apply, ← map_mul, ← sq]; exact hu)
        rcases heven with ⟨r, hr⟩
        change 2 * Module.finrank (ZMod 13) E5a = Module.finrank (ZMod 13) V at hhalf
        omega
      · dsimp only [K] at h16; omega
    ·
      -- Shared helper for `kx ∈ K \ C_K(y0)`:
      -- 1. `W0 ⊔ kx(W0) ⊔ kx^2(W0) = ⊤`;
      -- 2. `∃ t ∈ {1, 2}, kx * y0^t * kx⁻¹ = z3 * y0^t`;
      -- 3. `∀ k ∈ K, ∃ g0 ∈ K, g0 * y0 = y0 * g0 ∧ ∃ r : ℕ, k = g0 * kx^r`.
      have hkx_outside : ∀ (kx : H), kx ∈ K → kx * y0 ≠ y0 * kx →
          (W0 ⊔ W0.map (ρ kx).toLinearMap ⊔ W0.map (ρ (kx ^ 2)).toLinearMap = ⊤) ∧
          (∃ t : ℕ, (t = 1 ∨ t = 2) ∧ kx * y0 ^ t * kx⁻¹ = z3 * y0 ^ t) ∧
          (∀ k ∈ K, ∃ g0 ∈ K, g0 * y0 = y0 * g0 ∧ ∃ r : ℕ, k = g0 * kx ^ r) := by
        intro kx hkxK hkx_nc
        have hmem := hy0_comm_mod kx hkxK
        have hne1 : kx * y0 * kx⁻¹ * y0⁻¹ ≠ 1 := fun h1 => hkx_nc (by
          calc kx * y0 = (kx * y0 * kx⁻¹ * y0⁻¹) * y0 * kx := by group
          _ = y0 * kx := by rw [h1, one_mul])
        have hs_ex : ∃ s : ℕ, (s = 1 ∨ s = 2) ∧ kx * y0 * kx⁻¹ = z3 ^ s * y0 := by
          rcases mem_zpowers_of_orderOf_three hz3_ord hmem with h1 | h2 | h3
          · exact absurd h1 hne1
          · exact ⟨1, Or.inl rfl, by rw [pow_one, ← h2]; group⟩
          · exact ⟨2, Or.inr rfl, by rw [← h3]; group⟩
        obtain ⟨s, hs, hkx_y0⟩ := hs_ex
        have hE3_le := (hcyclic_Eμ 3 (Or.inl rfl) kx hkxK s hs hkx_y0).2
        have hE9_le := (hcyclic_Eμ 9 (Or.inr rfl) kx hkxK s hs hkx_y0).2
        have htop : W0 ⊔ W0.map (ρ kx).toLinearMap ⊔ W0.map (ρ (kx ^ 2)).toLinearMap = ⊤ :=
          eq_top_iff.mpr (hE39_top ▸ sup_le hE3_le hE9_le)
        have ht_ex : ∃ t : ℕ, (t = 1 ∨ t = 2) ∧ kx * y0 ^ t * kx⁻¹ = z3 * y0 ^ t := by
          rcases hs with rfl | rfl
          · exact ⟨1, Or.inl rfl, by simpa using hkx_y0⟩
          · refine ⟨2, Or.inr rfl, ?_⟩
            rw [sq, show kx * (y0 * y0) * kx⁻¹ = (kx * y0 * kx⁻¹) * (kx * y0 * kx⁻¹) by group, hkx_y0]
            have hc : Commute (z3 ^ 2) y0 := (hz3C y0 hy0K).pow_left 2
            calc z3 ^ 2 * y0 * (z3 ^ 2 * y0) = z3 ^ 2 * (y0 * z3 ^ 2) * y0 := by group
            _ = z3 ^ 2 * (z3 ^ 2 * y0) * y0 := by rw [← hc.eq]
            _ = z3 ^ 4 * (y0 * y0) := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
            _ = z3 * (y0 * y0) := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hz3_pow, one_mul, pow_one]
        have hcos : ∀ k ∈ K, ∃ g0 ∈ K, g0 * y0 = y0 * g0 ∧ ∃ r : ℕ, k = g0 * kx ^ r := by
          intro k hkK
          have hφkx_ne1 : φ0 ⟨kx, hkxK⟩ ≠ 1 := fun h1 => hne1 (congrArg Subtype.val h1)
          have hφkx_ord : orderOf (φ0 ⟨kx, hkxK⟩) = 3 := by
            have hd : orderOf (φ0 ⟨kx, hkxK⟩) ∣ 3 := by
              have hcard_z3 : Nat.card (Subgroup.zpowers z3) = 3 := by rw [Nat.card_zpowers, hz3_ord]
              exact hcard_z3 ▸ orderOf_dvd_natCard _
            rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
            · exact absurd (orderOf_eq_one_iff.mp h1) hφkx_ne1
            · exact h3
          have hgen : Subgroup.zpowers (φ0 ⟨kx, hkxK⟩) = ⊤ :=
            Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hφkx_ord, Nat.card_zpowers, hz3_ord])
          rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (φ0 ⟨k, hkK⟩)) with ⟨m, hm⟩
          have hpow : (φ0 ⟨kx, hkxK⟩) ^ m = (φ0 ⟨kx, hkxK⟩) ^ (m % 3).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
            have hdiv := Int.mul_ediv_add_emod m 3
            conv_lhs => rw [← hdiv, zpow_add, zpow_mul, show (φ0 ⟨kx, hkxK⟩) ^ (3 : ℤ) = 1 by
              rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, ← hφkx_ord, pow_orderOf_eq_one], one_zpow, one_mul]
          rw [hpow] at hm
          let r := (m % 3).toNat
          let g0 := k * (kx ^ r)⁻¹
          have hg0K : g0 ∈ K := K.mul_mem hkK (K.inv_mem (pow_mem hkxK r))
          have hg0_ker : φ0 ⟨g0, hg0K⟩ = 1 := by
            have hsub : (⟨g0, hg0K⟩ : K) = ⟨k, hkK⟩ * (⟨kx, hkxK⟩ ^ r)⁻¹ := Subtype.ext rfl
            rw [hsub, map_mul, map_inv, map_pow, ← hm, mul_inv_cancel]
          have hg0_y0 : g0 * y0 = y0 * g0 := by
            have h := congrArg Subtype.val hg0_ker
            change g0 * y0 * g0⁻¹ * y0⁻¹ = 1 at h
            calc g0 * y0 = (g0 * y0 * g0⁻¹ * y0⁻¹) * y0 * g0 := by group
            _ = y0 * g0 := by rw [h, one_mul]
          exact ⟨g0, hg0K, hg0_y0, r, by dsimp [g0]; group⟩
        exact ⟨htop, ht_ex, hcos⟩
      have hd3_eq_one : ∀ (d kx : H) (k : ℕ), d ∈ K → kx ∈ K → kx * y0 ≠ y0 * kx →
          (∀ v : V, ρ y0 v = v → ρ (d ^ 3) v = v) →
          Nat.Coprime k 3 →
          (kx * d ^ 3 * kx⁻¹ = (d ^ 3) ^ k ∨ kx * (d ^ 3)⁻¹ * kx⁻¹ = (d ^ 3) ^ k) →
          d ^ 3 = 1 := by
        intro d kx k hdK hkxK hkx_nc hd3_W0 hcop hconj
        have htop := (hkx_outside kx hkxK hkx_nc).1
        obtain ⟨s_d, hs_d⟩ := hK ⟨d ^ 3, pow_mem hdK 3⟩
        have hd3_pow : (d ^ 3) ^ (3 ^ s_d) = 1 := congrArg Subtype.val hs_d
        -- Find `m` with `(k * m) % (3 ^ s_d) = 1 % (3 ^ s_d)`:
        obtain ⟨m, hm⟩ : ∃ m : ℕ, ((d ^ 3) ^ k) ^ m = d ^ 3 := by
          have : NeZero (3 ^ s_d) := ⟨by positivity⟩
          have hu : IsUnit (k : ZMod (3 ^ s_d)) :=
            (ZMod.isUnit_iff_coprime k (3 ^ s_d)).mpr (hcop.pow_right s_d)
          let m := ((k : ZMod (3 ^ s_d))⁻¹).val
          have hkm : (k * m) % (3 ^ s_d) = 1 % (3 ^ s_d) := by
            have hmul : (k : ZMod (3 ^ s_d)) * ((k : ZMod (3 ^ s_d))⁻¹) = 1 := by
              rcases hu with ⟨u0, hu0⟩; rw [← hu0]; simp
            have hv := congrArg ZMod.val hmul
            have h1v : (1 : ZMod (3 ^ s_d)).val = 1 % 3 ^ s_d := by rw [← Nat.cast_one, ZMod.val_natCast]
            rw [ZMod.val_mul, ZMod.val_natCast, h1v] at hv
            simpa [m, Nat.mul_mod] using hv
          refine ⟨m, ?_⟩
          rw [← pow_mul]
          have hdiv1 := (Nat.div_add_mod (k * m) (3 ^ s_d)).symm
          have hdiv2 := (Nat.div_add_mod 1 (3 ^ s_d)).symm
          rw [hdiv1, pow_add, pow_mul, hd3_pow, one_pow, one_mul, hkm]
          conv_rhs => rw [← pow_one (d ^ 3), hdiv2, pow_add, pow_mul, hd3_pow, one_pow, one_mul]
        have hstab_fix : ∀ v : V, ρ (d ^ 3) v = v → ρ (d ^ 3) (ρ kx v) = ρ kx v := fun v hv => by
          have hv_inv : ρ (d ^ 3)⁻¹ v = v := by
            have h := congrArg (ρ (d ^ 3)⁻¹) hv
            rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
          have hpow_k : ρ ((d ^ 3) ^ k) (ρ kx v) = ρ kx v := by
            rcases hconj with hc | hc
            · rw [← hc]; calc ρ (kx * d ^ 3 * kx⁻¹) (ρ kx v) = ρ kx (ρ (d ^ 3) v) := by simp [mul_assoc]
              _ = ρ kx v := by rw [hv]
            · rw [← hc]; calc ρ (kx * (d ^ 3)⁻¹ * kx⁻¹) (ρ kx v) = ρ kx (ρ (d ^ 3)⁻¹ v) := by simp [mul_assoc]
              _ = ρ kx v := by rw [hv_inv]
          have hiter : ∀ n : ℕ, ρ (((d ^ 3) ^ k) ^ n) (ρ kx v) = ρ kx v := fun n => by
            induction n with
            | zero => simp
            | succ n ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hpow_k, ih]
          rw [← hm]; exact hiter m
        let FixD : Submodule (ZMod 13) V := LinearMap.ker ((ρ (d ^ 3)).toLinearMap - LinearMap.id)
        have hW0_le : W0 ≤ FixD := fun v hv => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact hd3_W0 v hv
        have hkxW0_le : W0.map (ρ kx).toLinearMap ≤ FixD := by
          rintro _ ⟨v, hv, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
          exact hstab_fix v (hd3_W0 v hv)
        have hkx2W0_le : W0.map (ρ (kx ^ 2)).toLinearMap ≤ FixD := by
          rintro _ ⟨v, hv, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
          change ρ (d ^ 3) (ρ (kx ^ 2) v) = ρ (kx ^ 2) v
          rw [sq, map_mul, LinearEquiv.mul_apply]
          exact hstab_fix (ρ kx v) (hstab_fix v (hd3_W0 v hv))
        have hFix_top : FixD = ⊤ := eq_top_iff.mpr (htop ▸ sup_le (sup_le hW0_le hkxW0_le) hkx2W0_le)
        apply hfaith; ext v
        have hv : v ∈ FixD := hFix_top ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
        simpa using hv
      have hw_in_Ω : ∀ (w kx : H), w ∈ K → w ^ 3 = 1 → w * y0 = y0 * w →
          kx ∈ K → kx * y0 ≠ y0 * kx → kx * w * kx⁻¹ = w → w ∈ Subgroup.zpowers z3 := by
        intro w kx hwK hw3 hw_y0 hkxK hkx_nc hkx_w
        have htop := (hkx_outside kx hkxK hkx_nc).1
        have hcos := (hkx_outside kx hkxK hkx_nc).2.2
        have hkx_comm_w : kx * w = w * kx := by calc kx * w = (kx * w * kx⁻¹) * kx := by group
          _ = w * kx := by rw [hkx_w]
        have hK0_comm_w : ∀ g0 ∈ K, g0 * y0 = y0 * g0 → g0 * w = w * g0 := by
          intro g0 hg0K hg0_y0
          have hon_W0 : ∀ g ∈ K, g * y0 = y0 * g → ∀ v ∈ W0, ρ (g * w) v = ρ (w * g) v :=
            fun g hgK hgy v hv => hCK_comm_W0 g hgK w hwK hgy hw_y0 v hv
          have hnorm_K0 : ∀ g ∈ K, g * y0 = y0 * g →
              (kx⁻¹ * g * kx ∈ K ∧ (kx⁻¹ * g * kx) * y0 = y0 * (kx⁻¹ * g * kx)) := fun g hgK hgy => by
            have hgkx : kx⁻¹ * g * kx ∈ K := by
              have h := (Op_normal 3).conj_mem g hgK kx⁻¹; rwa [inv_inv] at h
            refine ⟨hgkx, ?_⟩
            have hker : φ0 ⟨g, hgK⟩ = 1 := Subtype.ext (by
              change g * y0 * g⁻¹ * y0⁻¹ = 1; rw [hgy]; group)
            have hker' : φ0 ⟨kx⁻¹ * g * kx, hgkx⟩ = 1 := by
              have hsub : (⟨kx⁻¹ * g * kx, hgkx⟩ : K) =
                  ⟨kx, hkxK⟩⁻¹ * ⟨g, hgK⟩ * ⟨kx, hkxK⟩ := Subtype.ext rfl
              rw [hsub, map_mul, map_mul, map_inv, hker, mul_one, inv_mul_cancel]
            have h := congrArg Subtype.val hker'
            change (kx⁻¹ * g * kx) * y0 * (kx⁻¹ * g * kx)⁻¹ * y0⁻¹ = 1 at h
            calc (kx⁻¹ * g * kx) * y0 = ((kx⁻¹ * g * kx) * y0 * (kx⁻¹ * g * kx)⁻¹ * y0⁻¹) * y0 * (kx⁻¹ * g * kx) := by group
            _ = y0 * (kx⁻¹ * g * kx) := by rw [h, one_mul]
          let EqSub : Submodule (ZMod 13) V := LinearMap.ker ((ρ (g0 * w)).toLinearMap - (ρ (w * g0)).toLinearMap)
          have hW0_le : W0 ≤ EqSub := fun v hv => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact hon_W0 g0 hg0K hg0_y0 v hv
          have hkxW0_le : W0.map (ρ kx).toLinearMap ≤ EqSub := by
            rintro _ ⟨v, hv, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
            obtain ⟨hg1K, hg1_y0⟩ := hnorm_K0 g0 hg0K hg0_y0
            let g1 := kx⁻¹ * g0 * kx
            have h1 : g0 * w * kx = kx * (g1 * w) := by dsimp [g1]; rw [mul_assoc g0 w kx, ← hkx_comm_w]; group
            have h2 : w * g0 * kx = kx * (w * g1) := by
              calc w * g0 * kx = w * (kx * g1) := by dsimp [g1]; group
              _ = kx * (w * g1) := by rw [← mul_assoc w kx g1, ← hkx_comm_w, mul_assoc]
            change ρ (g0 * w) (ρ kx v) = ρ (w * g0) (ρ kx v)
            rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul, h1, h2,
              map_mul ρ kx (g1 * w), map_mul ρ kx (w * g1), LinearEquiv.mul_apply, LinearEquiv.mul_apply, hon_W0 g1 hg1K hg1_y0 v hv]
          have hkx2W0_le : W0.map (ρ (kx ^ 2)).toLinearMap ≤ EqSub := by
            rintro _ ⟨v, hv, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
            obtain ⟨hg1K, hg1_y0⟩ := hnorm_K0 g0 hg0K hg0_y0
            obtain ⟨hg2K, hg2_y0⟩ := hnorm_K0 _ hg1K hg1_y0
            let g2 := kx⁻¹ * (kx⁻¹ * g0 * kx) * kx
            have hkx2_comm_w : kx ^ 2 * w = w * kx ^ 2 := by
              rw [sq]; calc kx * kx * w = kx * (w * kx) := by rw [mul_assoc, hkx_comm_w]
              _ = w * (kx * kx) := by rw [← mul_assoc, hkx_comm_w, mul_assoc]
            have h1 : g0 * w * kx ^ 2 = kx ^ 2 * (g2 * w) := by
              dsimp [g2]; rw [mul_assoc g0 w (kx ^ 2), ← hkx2_comm_w, sq]; group
            have h2 : w * g0 * kx ^ 2 = kx ^ 2 * (w * g2) := by
              dsimp [g2]
              calc w * g0 * kx ^ 2 = w * (kx ^ 2 * g2) := by dsimp [g2]; rw [sq]; group
              _ = kx ^ 2 * (w * g2) := by rw [← mul_assoc w (kx ^ 2) g2, ← hkx2_comm_w, mul_assoc]
            change ρ (g0 * w) (ρ (kx ^ 2) v) = ρ (w * g0) (ρ (kx ^ 2) v)
            rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul, h1, h2,
              map_mul ρ (kx ^ 2) (g2 * w), map_mul ρ (kx ^ 2) (w * g2), LinearEquiv.mul_apply, LinearEquiv.mul_apply, hon_W0 g2 hg2K hg2_y0 v hv]
          have hEq_top : EqSub = ⊤ := eq_top_iff.mpr (htop ▸ sup_le (sup_le hW0_le hkxW0_le) hkx2W0_le)
          apply hfaith; ext v
          have hv : v ∈ EqSub := hEq_top ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv; exact hv
        have hw_Ω : w ∈ Ω := by
          refine ⟨hwK, fun k hkK => ?_, hw3⟩
          obtain ⟨g0, hg0K, hg0_y0, r, rfl⟩ := hcos k hkK
          have h1 := hK0_comm_w g0 hg0K hg0_y0
          have h2 : Commute w (kx ^ r) := (Commute.symm hkx_comm_w).pow_right r
          calc w * (g0 * kx ^ r) = (g0 * w) * kx ^ r := by rw [← mul_assoc, ← h1]
          _ = g0 * (kx ^ r * w) := by rw [mul_assoc, h2.eq]
          _ = g0 * kx ^ r * w := by group
        rwa [← hΩ_eq]
      -- Also note `w8 := ρ j w5 ∈ W0` (`w8 ≠ 0`, `ρ i w8 = 8 • w8`):
      let w8 : V := ρ j w5
      have hw8_W0 : ρ y0 w8 = w8 := by
        have hmem : j⁻¹ * y0 * j ∈ Subgroup.zpowers y0 := by
          have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hjM0) y0).mp (Subgroup.mem_zpowers y0); simpa using h
        have hfix : ∀ w ∈ Subgroup.zpowers y0, ρ w w5 = w5 := by
          rintro w ⟨n, rfl⟩
          induction n using Int.induction_on with
          | zero => simp
          | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hw5_W0, ih]
          | pred n ih =>
            have hyinv : ρ y0⁻¹ w5 = w5 := by
              have h := congrArg (ρ y0⁻¹) hw5_W0
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
            dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
        have h2 := congrArg (ρ j) (hfix _ hmem)
        rw [← LinearEquiv.mul_apply, ← map_mul, show j * (j⁻¹ * y0 * j) = y0 * j by group,
          map_mul, LinearEquiv.mul_apply] at h2; exact h2
      have hw8_ne : w8 ≠ 0 := fun h0 => hw5_ne ((ρ j).injective (h0.trans (map_zero (ρ j)).symm))
      have hw8_i : ρ i w8 = (8 : ZMod 13) • w8 := by
        have hij_eq : i * j = j * z * i := by
          have hiinv : i⁻¹ = z * i := by
            calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
            _ = z * i := by rw [sq, ← mul_assoc i⁻¹ i i, inv_mul_cancel, one_mul, hz_cent i]
          have hji' : j⁻¹ * i * j = i⁻¹ := by
            have h1 : j * i⁻¹ * j⁻¹ = i := by rw [conj_inv j, hjij, inv_inv]
            calc j⁻¹ * i * j = j⁻¹ * (j * i⁻¹ * j⁻¹) * j := by rw [h1]
            _ = i⁻¹ := by group
          calc i * j = j * (j⁻¹ * i * j) := by group
          _ = j * (z * i) := by rw [hji', hiinv]
          _ = j * z * i := by group
        dsimp [w8]
        calc ρ i (ρ j w5) = ρ (i * j) w5 := by simp
        _ = ρ (j * z * i) w5 := by rw [hij_eq]
        _ = ρ j (ρ z (ρ i w5)) := by simp [mul_assoc]
        _ = ρ j (-((5 : ZMod 13) • w5)) := by rw [hw5_i, hρz]
        _ = (8 : ZMod 13) • ρ j w5 := by rw [← neg_smul, map_smul]; rfl
      by_cases hQ_cent_z3 : i * z3 * i⁻¹ = z3 ∧ j * z3 * j⁻¹ = z3
      ·
        have hz3_scalar : (∀ v : V, ρ z3 v = (3 : ZMod 13) • v) ∨ (∀ v : V, ρ z3 v = (9 : ZMod 13) • v) := by
          have hw5_split : w5 ∈ (E3_z ⊓ W0) ⊔ (E9_z ⊓ W0) := hW0_split.symm ▸ hw5_W0
          rcases Submodule.mem_sup.mp hw5_split with ⟨v3, ⟨hv3_E, hv3_W0⟩, v9, ⟨hv9_E, hv9_W0⟩, hsum5⟩
          have hi_stab_E : ∀ (μ : ZMod 13) (v : V), v ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) →
              ρ i v ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) := fun μ v hv => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
            change ρ z3 v = μ • v at hv; change ρ z3 (ρ i v) = μ • ρ i v
            have hcomm : z3 * i = i * z3 := by calc z3 * i = (i * z3 * i⁻¹) * i := by rw [hQ_cent_z3.1]
              _ = i * z3 := by group
            rw [← LinearEquiv.mul_apply, ← map_mul, hcomm, map_mul, LinearEquiv.mul_apply, hv, map_smul]
          have hj_stab_E : ∀ (μ : ZMod 13) (v : V), v ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) →
              ρ j v ∈ LinearMap.ker ((ρ z3).toLinearMap - μ • LinearMap.id) := fun μ v hv => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
            change ρ z3 v = μ • v at hv; change ρ z3 (ρ j v) = μ • ρ j v
            have hcomm : z3 * j = j * z3 := by calc z3 * j = (j * z3 * j⁻¹) * j := by rw [hQ_cent_z3.2]
              _ = j * z3 := by group
            rw [← LinearEquiv.mul_apply, ← map_mul, hcomm, map_mul, LinearEquiv.mul_apply, hv, map_smul]
          have hv3_5 : ρ i v3 = (5 : ZMod 13) • v3 := by
            have h1 : ρ i (v3 + v9) = (5 : ZMod 13) • (v3 + v9) := by rw [hsum5, hw5_i]
            rw [map_add, smul_add] at h1
            have hdiff : ρ i v3 - (5 : ZMod 13) • v3 = (5 : ZMod 13) • v9 - ρ i v9 := by
              calc ρ i v3 - (5 : ZMod 13) • v3 = (ρ i v3 + ρ i v9) - (5 : ZMod 13) • v3 - ρ i v9 := by abel
              _ = ((5 : ZMod 13) • v3 + (5 : ZMod 13) • v9) - (5 : ZMod 13) • v3 - ρ i v9 := by rw [h1]
              _ = (5 : ZMod 13) • v9 - ρ i v9 := by abel
            have hinf0 : ρ i v3 - (5 : ZMod 13) • v3 ∈ E3_z ⊓ E9_z :=
              ⟨E3_z.sub_mem (hi_stab_E 3 v3 hv3_E) (E3_z.smul_mem 5 hv3_E),
               hdiff.symm ▸ E9_z.sub_mem (E9_z.smul_mem 5 hv9_E) (hi_stab_E 9 v9 hv9_E)⟩
            rw [hz_inf39, Submodule.mem_bot] at hinf0; exact sub_eq_zero.mp hinf0
          have hv9_5 : ρ i v9 = (5 : ZMod 13) • v9 := by
            have h1 : ρ i (v3 + v9) = (5 : ZMod 13) • (v3 + v9) := by rw [hsum5, hw5_i]
            rw [map_add, smul_add, hv3_5] at h1
            exact add_left_cancel h1
          have hv3_or_v9 : v3 = 0 ∨ v9 = 0 := by
            by_contra hboth; push Not at hboth
            let f3 : Fin 3 → W0 := ![⟨v3, hv3_W0⟩, ⟨v9, hv9_W0⟩, ⟨w8, hw8_W0⟩]
            have hlin : LinearIndependent (ZMod 13) f3 := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              have hsum : g 0 • v3 + g 1 • v9 + g 2 • w8 = 0 := by
                have h := congrArg Subtype.val hg
                simpa [Fin.sum_univ_three, f3] using h
              have hi_sum := congrArg (ρ i) hsum
              rw [map_add, map_add, map_smul, map_smul, map_smul, hv3_5, hv9_5, hw8_i, map_zero,
                smul_smul, smul_smul, smul_smul] at hi_sum
              have h3g2 : ((8 - 5 : ZMod 13) * g 2) • w8 = 0 := by
                have hsub : (g 0 * 5) • v3 + (g 1 * 5) • v9 + (g 2 * 8) • w8 -
                    (5 : ZMod 13) • (g 0 • v3 + g 1 • v9 + g 2 • w8) = 0 := by
                  rw [hi_sum, hsum, smul_zero, sub_zero]
                rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                  mul_comm (5 : ZMod 13) (g 0), mul_comm (5 : ZMod 13) (g 1)] at hsub
                have hsimp : (g 0 * 5) • v3 + (g 1 * 5) • v9 + (g 2 * 8) • w8 -
                    ((g 0 * 5) • v3 + (g 1 * 5) • v9 + (5 * g 2) • w8) =
                    ((8 - 5 : ZMod 13) * g 2) • w8 := by rw [sub_mul, sub_smul, mul_comm (g 2) 8]; abel
                rwa [hsimp] at hsub
              have hg2 : g 2 = 0 :=
                (mul_eq_zero.mp ((smul_eq_zero.mp h3g2).resolve_right hw8_ne)).resolve_left (by decide)
              rw [hg2, zero_smul, add_zero] at hsum
              have hinf : g 0 • v3 ∈ E3_z ⊓ E9_z :=
                ⟨E3_z.smul_mem _ hv3_E, by
                  have : g 0 • v3 = -(g 1 • v9) := eq_neg_of_add_eq_zero_left hsum
                  rw [this]; exact E9_z.neg_mem (E9_z.smul_mem _ hv9_E)⟩
              rw [hz_inf39, Submodule.mem_bot] at hinf
              have hg0 : g 0 = 0 := (smul_eq_zero.mp hinf).resolve_right hboth.1
              rw [hg0, zero_smul, zero_add] at hsum
              have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hboth.2
              intro k; fin_cases k; exact hg0; exact hg1; exact hg2
            have hle := hlin.fintype_card_le_finrank
            rw [Fintype.card_fin] at hle
            have h2 : Module.finrank (ZMod 13) W0 = 2 := hdim_W0
            omega
          rcases hv3_or_v9 with rfl | rfl
          · right
            rw [zero_add] at hsum5; subst hsum5
            have hlin2 : LinearIndependent (ZMod 13)
                (fun b : Bool => if b then (⟨v9, hv9_E, hv9_W0⟩ : (E9_z ⊓ W0 : Submodule (ZMod 13) V))
                  else ⟨w8, hj_stab_E 9 v9 hv9_E, hw8_W0⟩) := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              have hsum : g true • v9 + g false • w8 = 0 := by simpa [Fintype.sum_bool] using congrArg Subtype.val hg
              have hi_sum := congrArg (ρ i) hsum
              rw [map_add, map_smul, map_smul, hv9_5, hw8_i, map_zero, smul_smul, smul_smul] at hi_sum
              have h3 : ((8 - 5 : ZMod 13) * g false) • w8 = 0 := by
                have hsub : (g true * 5) • v9 + (g false * 8) • w8 - (5 : ZMod 13) • (g true • v9 + g false • w8) = 0 := by
                  rw [hi_sum, hsum, smul_zero, sub_zero]
                rw [smul_add, smul_smul, smul_smul, mul_comm (5 : ZMod 13) (g true)] at hsub
                have hsimp : (g true * 5) • v9 + (g false * 8) • w8 - ((g true * 5) • v9 + (5 * g false) • w8) =
                    ((8 - 5 : ZMod 13) * g false) • w8 := by rw [sub_mul, sub_smul, mul_comm (g false) 8]; abel
                rwa [hsimp] at hsub
              have hgf : g false = 0 :=
                (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw8_ne)).resolve_left (by decide)
              rw [hgf, zero_smul, add_zero] at hsum
              have hgt : g true = 0 := (smul_eq_zero.mp hsum).resolve_right hw5_ne
              intro b; cases b; exact hgf; exact hgt
            have hge2 : 2 ≤ Module.finrank (ZMod 13) (E9_z ⊓ W0 : Submodule (ZMod 13) V) := by
              have h := hlin2.fintype_card_le_finrank; rwa [Fintype.card_bool] at h
            have hE9_top : E9_z = ⊤ := Submodule.eq_top_of_finrank_eq (by
              have h2 : Module.finrank (ZMod 13) W0 = 2 := hdim_W0; omega)
            intro v
            have hv : v ∈ E9_z := hE9_top ▸ Submodule.mem_top
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
            exact hv
          · left
            rw [add_zero] at hsum5; subst hsum5
            have hlin2 : LinearIndependent (ZMod 13)
                (fun b : Bool => if b then (⟨v3, hv3_E, hv3_W0⟩ : (E3_z ⊓ W0 : Submodule (ZMod 13) V))
                  else ⟨w8, hj_stab_E 3 v3 hv3_E, hw8_W0⟩) := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              have hsum : g true • v3 + g false • w8 = 0 := by simpa [Fintype.sum_bool] using congrArg Subtype.val hg
              have hi_sum := congrArg (ρ i) hsum
              rw [map_add, map_smul, map_smul, hv3_5, hw8_i, map_zero, smul_smul, smul_smul] at hi_sum
              have h3 : ((8 - 5 : ZMod 13) * g false) • w8 = 0 := by
                have hsub : (g true * 5) • v3 + (g false * 8) • w8 - (5 : ZMod 13) • (g true • v3 + g false • w8) = 0 := by
                  rw [hi_sum, hsum, smul_zero, sub_zero]
                rw [smul_add, smul_smul, smul_smul, mul_comm (5 : ZMod 13) (g true)] at hsub
                have hsimp : (g true * 5) • v3 + (g false * 8) • w8 - ((g true * 5) • v3 + (5 * g false) • w8) =
                    ((8 - 5 : ZMod 13) * g false) • w8 := by rw [sub_mul, sub_smul, mul_comm (g false) 8]; abel
                rwa [hsimp] at hsub
              have hgf : g false = 0 :=
                (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw8_ne)).resolve_left (by decide)
              rw [hgf, zero_smul, add_zero] at hsum
              have hgt : g true = 0 := (smul_eq_zero.mp hsum).resolve_right hw5_ne
              intro b; cases b; exact hgf; exact hgt
            have hge2 : 2 ≤ Module.finrank (ZMod 13) (E3_z ⊓ W0 : Submodule (ZMod 13) V) := by
              have h := hlin2.fintype_card_le_finrank; rwa [Fintype.card_bool] at h
            have hE3_top : E3_z = ⊤ := Submodule.eq_top_of_finrank_eq (by
              have h2 : Module.finrank (ZMod 13) W0 = 2 := hdim_W0; omega)
            intro v
            have hv : v ∈ E3_z := hE3_top ▸ Submodule.mem_top
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
            exact hv
        obtain ⟨lamz, hlamz_val, hρz3⟩ : ∃ lamz : ZMod 13, (lamz = 3 ∨ lamz = 9) ∧ ∀ v : V, ρ z3 v = lamz • v := by
          rcases hz3_scalar with h3 | h9
          · exact ⟨3, Or.inl rfl, h3⟩
          · exact ⟨9, Or.inr rfl, h9⟩
        have hz3_ZH : ∀ g : H, g * z3 * g⁻¹ = z3 := fun g => hfaith (by
          ext v; change ρ (g * z3 * g⁻¹) v = ρ z3 v
          simp only [map_mul, LinearEquiv.mul_apply, hρz3, map_smul]; simp)
        have hcomm_i_z3u : Commute i (z3 * u) := by
          rw [commute_iff_eq]
          calc i * (z3 * u) = (i * z3 * i⁻¹) * (i * u * i⁻¹) * i := by group
          _ = z3 * u * i := by rw [hz3_ZH i, hi_u]
        have hz3u_K : z3 * u ∈ K := K.mul_mem hz3K huK
        have hu_w8 : (ρ u w5 = (3 : ZMod 13) • w5 → ρ u w8 = (9 : ZMod 13) • w8) ∧
            (ρ u w5 = (9 : ZMod 13) • w5 → ρ u w8 = (3 : ZMod 13) • w8) := by
          have huj : u * j = j * u⁻¹ := by
            have hju' : j⁻¹ * u * j = u⁻¹ := by
              have h2 : j * u⁻¹ * j⁻¹ = u := by rw [conj_inv j, hj_u, inv_inv]
              calc j⁻¹ * u * j = j⁻¹ * (j * u⁻¹ * j⁻¹) * j := by rw [h2]
              _ = u⁻¹ := by group
            calc u * j = j * (j⁻¹ * u * j) := by group
            _ = j * u⁻¹ := by rw [hju']
          constructor
          · intro hu3
            have huinv : ρ u⁻¹ w5 = (9 : ZMod 13) • w5 := by
              have h2 := congrArg (ρ u⁻¹) hu3
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h2
              have h3 := congrArg (fun v : V => (9 : ZMod 13) • v) h2
              simp only [smul_smul] at h3; have : (9 : ZMod 13) * 3 = 1 := by decide
              rw [this, one_smul] at h3; exact h3.symm
            dsimp [w8]; calc ρ u (ρ j w5) = ρ (u * j) w5 := by simp
            _ = ρ (j * u⁻¹) w5 := by rw [huj]
            _ = ρ j (ρ u⁻¹ w5) := by simp
            _ = (9 : ZMod 13) • ρ j w5 := by rw [huinv, map_smul]
          · intro hu9
            have huinv : ρ u⁻¹ w5 = (3 : ZMod 13) • w5 := by
              have h2 := congrArg (ρ u⁻¹) hu9
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h2
              have h3 := congrArg (fun v : V => (3 : ZMod 13) • v) h2
              simp only [smul_smul] at h3; have : (3 : ZMod 13) * 9 = 1 := by decide
              rw [this, one_smul] at h3; exact h3.symm
            dsimp [w8]; calc ρ u (ρ j w5) = ρ (u * j) w5 := by simp
            _ = ρ (j * u⁻¹) w5 := by rw [huj]
            _ = ρ j (ρ u⁻¹ w5) := by simp
            _ = (3 : ZMod 13) • ρ j w5 := by rw [huinv, map_smul]
        have hz3u_ne1 : z3 * u ≠ 1 := by
          intro h1
          have h5 := congrArg (fun g => ρ g w5) h1
          have h8 := congrArg (fun g => ρ g w8) h1
          rw [map_mul, LinearEquiv.mul_apply, hρz3, map_one, linearEquiv_one_apply] at h5 h8
          rcases hw5_u with hu3 | hu9
          · have hw8 := hu_w8.1 hu3; rw [hu3, smul_smul] at h5; rw [hw8, smul_smul] at h8
            have h5eq : lamz * 3 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h5, sub_self])).resolve_right hw5_ne)
            have h8eq : lamz * 9 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h8, sub_self])).resolve_right hw8_ne)
            rcases hlamz_val with rfl | rfl <;> revert h5eq h8eq <;> decide
          · have hw8 := hu_w8.2 hu9; rw [hu9, smul_smul] at h5; rw [hw8, smul_smul] at h8
            have h5eq : lamz * 9 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h5, sub_self])).resolve_right hw5_ne)
            have h8eq : lamz * 3 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h8, sub_self])).resolve_right hw8_ne)
            rcases hlamz_val with rfl | rfl <;> revert h5eq h8eq <;> decide
        obtain ⟨s_zu, hs_zu⟩ := hK ⟨z3 * u, hz3u_K⟩
        obtain ⟨x, k, hk_mod, hxi, hxzu⟩ := exists_conj_mod12_of_SR hSR hcomm_i_z3u hi4 hz3u_ne1
          ⟨s_zu, congrArg Subtype.val hs_zu⟩
        have hN := hnorm_ord4_Q8_SL23 h16 i j hi4 hj4 hi2 hj2 hjij
        have hz3u_pow : ∀ n : ℕ, (z3 * u) ^ n = z3 ^ n * u ^ n := fun n => (hz3C u huK).mul_pow n
        rcases hk_mod with hk5 | hk7 | hk11
        · have hxi1 : x * i * x⁻¹ = i := by rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 1 by omega, pow_one]
          rcases Subgroup.mem_zpowers_iff.mp (hN.1 x hxi1) with ⟨m, hm⟩
          let kx := x * (i ^ m)⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by change π (x * (_ ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
          have hx_eq : x = kx * i ^ m := by dsimp [kx]; group
          have hkx_zu : kx * (z3 * u) * kx⁻¹ = (z3 * u) ^ k := by
            rw [← hxzu, hx_eq]
            have hc := hcomm_i_z3u.zpow_left m
            symm
            calc kx * i ^ m * (z3 * u) * (kx * i ^ m)⁻¹ = kx * (i ^ m * (z3 * u) * (i ^ m)⁻¹) * kx⁻¹ := by group
            _ = kx * (z3 * u) * kx⁻¹ := by rw [hc.eq]; group
          have hkx_odd : Odd (orderOf kx) := by
            obtain ⟨t, ht⟩ := hK ⟨kx, hkxK⟩
            rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
              (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)) with ⟨e, _, he⟩
            rw [he]; exact Odd.pow (by decide : Odd 3)
          exact odd_order_not_conj_pow_mod3 hkx_odd hz3u_ne1 ⟨s_zu, congrArg Subtype.val hs_zu⟩ (by omega) hkx_zu
        ·
          have hxi_inv : x * i * x⁻¹ = i⁻¹ := by
            rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 3 by omega]
            calc i ^ 3 = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
            _ = i⁻¹ := by rw [← hi4, pow_orderOf_eq_one, one_mul]
          rcases Subgroup.mem_zpowers_iff.mp (hN.2 x hxi_inv) with ⟨m, hm⟩
          let kx := x * (i ^ m * j)⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
            change π (x * (i ^ m * j)⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
          have hx_eq : x = kx * i ^ m * j := by dsimp [kx]; group
          have hkx_uinv : kx * u⁻¹ * kx⁻¹ = u ^ k := by
            have h1 : z3 * (kx * u⁻¹ * kx⁻¹) = z3 ^ k * u ^ k := by
              rw [← hz3u_pow k, ← hxzu, hx_eq]
              have him_u : i ^ m * u⁻¹ * (i ^ m)⁻¹ = u⁻¹ := by
                have hc : Commute i u⁻¹ := by rw [commute_iff_eq]; calc i * u⁻¹ = (i * u * i⁻¹)⁻¹ * i := by group
                  _ = u⁻¹ * i := by rw [hi_u]
                calc i ^ m * u⁻¹ * (i ^ m)⁻¹ = u⁻¹ * i ^ m * (i ^ m)⁻¹ := by rw [(hc.zpow_left m).eq]
                _ = u⁻¹ := by group
              calc z3 * (kx * u⁻¹ * kx⁻¹) = (z3 * kx) * u⁻¹ * kx⁻¹ := by group
              _ = kx * z3 * u⁻¹ * kx⁻¹ := by rw [hz3Z kx hkxK]
              _ = kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * u⁻¹ * (i ^ m)⁻¹) * kx⁻¹ := by
                    rw [hz3_ZH (i ^ m * j), him_u]
              _ = kx * i ^ m * j * (z3 * u) * (kx * i ^ m * j)⁻¹ := by
                    have : j * u * j⁻¹ = u⁻¹ := hj_u
                    calc kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * u⁻¹ * (i ^ m)⁻¹) * kx⁻¹
                        = kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * (j * u * j⁻¹) * (i ^ m)⁻¹) * kx⁻¹ := by rw [this]
                    _ = kx * i ^ m * j * (z3 * u) * (kx * i ^ m * j)⁻¹ := by group
            have hz3k : z3 ^ k = z3 := by
              rw [← pow_mod_orderOf z3 k, hz3_ord, show k % 3 = 1 by omega, pow_one]
            rw [hz3k] at h1; exact mul_left_cancel h1
          have hu_ne1 : u ≠ 1 := fun h1 => by
            have h := congrArg (fun g => ρ g w5) h1; rw [map_one, linearEquiv_one_apply] at h
            rcases hw5_u with h3 | h9
            · rw [h3] at h; have h2 : ((3 - 1 : ZMod 13)) • w5 = 0 := by rw [sub_smul, one_smul, h, sub_self]
              exact hw5_ne ((smul_eq_zero.mp h2).resolve_left (by decide))
            · rw [h9] at h; have h8 : ((9 - 1 : ZMod 13)) • w5 = 0 := by rw [sub_smul, one_smul, h, sub_self]
              exact hw5_ne ((smul_eq_zero.mp h8).resolve_left (by decide))
          obtain ⟨su, hsu⟩ := hK ⟨u, huK⟩
          have hu_pow : u ^ (3 ^ su) = 1 := congrArg Subtype.val hsu
          have hsu_ge1 : 1 ≤ su := by
            by_contra h0; push Not at h0; have : su = 0 := by omega
            rw [this, pow_zero, pow_one] at hu_pow; exact hu_ne1 hu_pow
          let k' := 3 ^ su - k % 3 ^ su
          have hkx_u : kx * u * kx⁻¹ = u ^ k' := by
            have hinv := congrArg Inv.inv hkx_uinv
            rw [← conj_inv kx, inv_inv] at hinv
            rw [hinv]
            have hmod : u ^ k = u ^ (k % 3 ^ su) := by
              have hdiv := (Nat.div_add_mod k (3 ^ su)).symm
              conv_lhs => rw [hdiv, pow_add, pow_mul, hu_pow, one_pow, one_mul]
            rw [hmod]
            have hle : k % 3 ^ su ≤ 3 ^ su := (Nat.mod_lt k (by positivity)).le
            calc (u ^ (k % 3 ^ su))⁻¹ = (u ^ (k % 3 ^ su))⁻¹ * u ^ (3 ^ su) := by rw [hu_pow, mul_one]
            _ = u ^ k' := by
              have hadd : 3 ^ su = k % 3 ^ su + k' := (Nat.add_sub_of_le hle).symm
              nth_rw 2 [hadd]; rw [pow_add]; group
          have hk'_mod3 : k' % 3 = 2 := by
            have h3dvd : 3 ∣ 3 ^ su := dvd_pow_self 3 (by omega)
            have hlt : k % 3 ^ su < 3 ^ su := Nat.mod_lt k (by positivity)
            have hk_mod3 : (k % 3 ^ su) % 3 = 1 := by rw [Nat.mod_mod_of_dvd k h3dvd]; omega
            rcases h3dvd with ⟨q, hq⟩
            omega
          have hkx_odd : Odd (orderOf kx) := by
            obtain ⟨t, ht⟩ := hK ⟨kx, hkxK⟩
            rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
              (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)) with ⟨e, _, he⟩
            rw [he]; exact Odd.pow (by decide : Odd 3)
          exact odd_order_not_conj_pow_mod3 hkx_odd hu_ne1 ⟨su, hu_pow⟩ hk'_mod3 hkx_u
        ·
          have hxi_inv : x * i * x⁻¹ = i⁻¹ := by
            rw [hxi, ← pow_mod_orderOf i k, hi4, show k % 4 = 3 by omega]
            calc i ^ 3 = i ^ 4 * i⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
            _ = i⁻¹ := by rw [← hi4, pow_orderOf_eq_one, one_mul]
          rcases Subgroup.mem_zpowers_iff.mp (hN.2 x hxi_inv) with ⟨m, hm⟩
          let kx := x * (i ^ m * j)⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
            change π (x * (i ^ m * j)⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
          have hx_eq : x = kx * i ^ m * j := by dsimp [kx]; group
          have hkx_uinv : kx * u⁻¹ * kx⁻¹ = z3 * u ^ k := by
            have h1 : z3 * (kx * u⁻¹ * kx⁻¹) = z3 ^ k * u ^ k := by
              rw [← hz3u_pow k, ← hxzu, hx_eq]
              have him_u : i ^ m * u⁻¹ * (i ^ m)⁻¹ = u⁻¹ := by
                have hc : Commute i u⁻¹ := by rw [commute_iff_eq]; calc i * u⁻¹ = (i * u * i⁻¹)⁻¹ * i := by group
                  _ = u⁻¹ * i := by rw [hi_u]
                calc i ^ m * u⁻¹ * (i ^ m)⁻¹ = u⁻¹ * i ^ m * (i ^ m)⁻¹ := by rw [(hc.zpow_left m).eq]
                _ = u⁻¹ := by group
              calc z3 * (kx * u⁻¹ * kx⁻¹) = (z3 * kx) * u⁻¹ * kx⁻¹ := by group
              _ = kx * z3 * u⁻¹ * kx⁻¹ := by rw [hz3Z kx hkxK]
              _ = kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * u⁻¹ * (i ^ m)⁻¹) * kx⁻¹ := by
                    rw [hz3_ZH (i ^ m * j), him_u]
              _ = kx * i ^ m * j * (z3 * u) * (kx * i ^ m * j)⁻¹ := by
                    calc kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * u⁻¹ * (i ^ m)⁻¹) * kx⁻¹
                        = kx * (i ^ m * j * z3 * (i ^ m * j)⁻¹) * (i ^ m * (j * u * j⁻¹) * (i ^ m)⁻¹) * kx⁻¹ := by rw [hj_u]
                    _ = kx * i ^ m * j * (z3 * u) * (kx * i ^ m * j)⁻¹ := by group
            have hz3k : z3 ^ k = z3 ^ 2 := by rw [← pow_mod_orderOf z3 k, hz3_ord, show k % 3 = 2 by omega]
            rw [hz3k] at h1
            calc kx * u⁻¹ * kx⁻¹ = z3⁻¹ * (z3 * (kx * u⁻¹ * kx⁻¹)) := by group
            _ = z3⁻¹ * (z3 ^ 2 * u ^ k) := by rw [h1]
            _ = z3 * u ^ k := by rw [sq]; group
          by_cases hkx0 : kx * y0 = y0 * kx
          ·
            have hkxinv_W0 : ρ kx⁻¹ w5 ∈ W0 := by
              change ρ y0 (ρ kx⁻¹ w5) = ρ kx⁻¹ w5
              have hc : y0 * kx⁻¹ = kx⁻¹ * y0 := by calc y0 * kx⁻¹ = kx⁻¹ * (kx * y0) * kx⁻¹ := by group
                _ = kx⁻¹ * (y0 * kx) * kx⁻¹ := by rw [hkx0]
                _ = kx⁻¹ * y0 := by group
              rw [← LinearEquiv.mul_apply, ← map_mul, hc, map_mul, LinearEquiv.mul_apply, hw5_W0]
            have hlhs : ρ (kx * u⁻¹ * kx⁻¹) w5 = ρ u⁻¹ w5 := by
              have hc := hCK_comm_W0 kx hkxK u⁻¹ (K.inv_mem huK) hkx0 hu_y0.inv_left (ρ kx⁻¹ w5) hkxinv_W0
              calc ρ (kx * u⁻¹ * kx⁻¹) w5 = ρ (kx * u⁻¹) (ρ kx⁻¹ w5) := by simp [mul_assoc]
              _ = ρ (u⁻¹ * kx) (ρ kx⁻¹ w5) := hc
              _ = ρ u⁻¹ w5 := by simp
            have huk_w5 : ρ (u ^ k) w5 = ρ u⁻¹ w5 := by
              have hu_stab : ∀ (a : H), a ∈ K → a * y0 = y0 * a → ∀ v : V, ρ y0 v = v → ρ y0 (ρ a v) = ρ a v :=
                fun a _ hay v hv => by rw [← LinearEquiv.mul_apply, ← map_mul, ← hay, map_mul, LinearEquiv.mul_apply, hv]
              have hdiv := (Nat.div_add_mod k 3).symm
              have hu2_W0 : ρ (u ^ 2) w5 ∈ W0 := hu_stab (u ^ 2) (pow_mem huK 2) (hu_y0.pow_left 2).eq w5 hw5_W0
              have hiter3 : ∀ t : ℕ, ρ ((u ^ 3) ^ t) (ρ (u ^ 2) w5) = ρ (u ^ 2) w5 := fun t => by
                induction t with
                | zero => simp
                | succ t ih => rw [pow_succ, map_mul, LinearEquiv.mul_apply, hu3_W0 _ hu2_W0, ih]
              rw [hdiv, pow_add, pow_mul, map_mul, LinearEquiv.mul_apply, show k % 3 = 2 by omega, hiter3 (k / 3)]
              have h3 := hu3_W0 (ρ u⁻¹ w5) (hu_stab u⁻¹ (K.inv_mem huK) hu_y0.inv_left.eq w5 hw5_W0)
              calc ρ (u ^ 2) w5 = ρ (u ^ 3 * u⁻¹) w5 := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
              _ = ρ (u ^ 3) (ρ u⁻¹ w5) := by simp
              _ = ρ u⁻¹ w5 := h3
            have heq : ρ u⁻¹ w5 = lamz • ρ u⁻¹ w5 := by
              calc ρ u⁻¹ w5 = ρ (kx * u⁻¹ * kx⁻¹) w5 := hlhs.symm
              _ = ρ (z3 * u ^ k) w5 := by rw [hkx_uinv]
              _ = lamz • ρ u⁻¹ w5 := by rw [map_mul, LinearEquiv.mul_apply, hρz3, huk_w5]
            have hdiff : (lamz - 1) • ρ u⁻¹ w5 = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
            have hlamne : lamz - 1 ≠ 0 := by rcases hlamz_val with rfl | rfl <;> decide
            have huinv0 : ρ u⁻¹ w5 = 0 := (smul_eq_zero.mp hdiff).resolve_left hlamne
            exact hw5_ne ((ρ u⁻¹).injective (huinv0.trans (map_zero (ρ u⁻¹)).symm))
          ·
            have hcube : kx * (u ^ 3)⁻¹ * kx⁻¹ = (u ^ 3) ^ k := by
              have h3 := congrArg (fun g => g ^ 3) hkx_uinv
              rw [← conj_pow kx, inv_pow, (hz3C (u ^ k) (pow_mem huK k)).mul_pow 3,
                hz3_pow, one_mul, ← pow_mul, mul_comm k 3, pow_mul] at h3
              exact h3
            have hu3_one : u ^ 3 = 1 :=
              hd3_eq_one u kx k huK hkxK hkx0 hu3_W0 (by
                rw [Nat.coprime_comm]
                exact Nat.coprime_of_dvd' (fun p hp hp3 hpk => by
                  have hp_eq : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one
                  subst hp_eq; omega)) (Or.inr hcube)
            have huk_eq : u ^ k = u⁻¹ := by
              have hdiv := (Nat.div_add_mod k 3).symm
              rw [hdiv, pow_add, pow_mul, hu3_one, one_pow, one_mul, show k % 3 = 2 by omega]
              calc u ^ 2 = u ^ 3 * u⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
              _ = u⁻¹ := by rw [hu3_one, one_mul]
            rw [huk_eq] at hkx_uinv
            have hkx_u : kx * u * kx⁻¹ = z3⁻¹ * u := by
              have hinv : kx * u * kx⁻¹ = u * z3⁻¹ := by
                calc kx * u * kx⁻¹ = (kx * u⁻¹ * kx⁻¹)⁻¹ := by rw [← conj_inv kx, inv_inv]
                _ = (z3 * u⁻¹)⁻¹ := congrArg Inv.inv hkx_uinv
                _ = u * z3⁻¹ := by rw [mul_inv_rev, inv_inv]
              rw [hinv]; exact (hz3C u huK).inv_left.symm.eq
            obtain ⟨t, ht_val, hkx_y0t⟩ := (hkx_outside kx hkxK hkx0).2.1
            let w := u * y0 ^ t
            have hwK : w ∈ K := K.mul_mem huK (pow_mem hy0K t)
            have hw3 : w ^ 3 = 1 := by
              dsimp [w]; rw [(hu_y0.pow_right t).mul_pow 3, hu3_one, one_mul, ← pow_mul, mul_comm t 3, pow_mul, hy0_pow, one_pow]
            have hw_y0 : w * y0 = y0 * w := by
              dsimp [w]; calc u * y0 ^ t * y0 = u * (y0 * y0 ^ t) := by rw [mul_assoc, ← pow_succ, ← pow_succ']
              _ = y0 * (u * y0 ^ t) := by rw [← mul_assoc, hu_y0.eq, mul_assoc]
            have hkx_w : kx * w * kx⁻¹ = w := by
              dsimp [w]
              calc kx * (u * y0 ^ t) * kx⁻¹ = (kx * u * kx⁻¹) * (kx * y0 ^ t * kx⁻¹) := by group
              _ = (z3⁻¹ * u) * (z3 * y0 ^ t) := by rw [hkx_u, hkx_y0t]
              _ = u * (z3⁻¹ * z3) * y0 ^ t := by rw [(hz3C u huK).inv_left.eq]; group
              _ = u * y0 ^ t := by group
            have hw_z3 : w ∈ Subgroup.zpowers z3 := hw_in_Ω w kx hwK hw3 hw_y0 hkxK hkx0 hkx_w
            have hw_scalar : ∃ μ : ZMod 13, ∀ v : V, ρ w v = μ • v := by
              rcases mem_zpowers_of_orderOf_three hz3_ord hw_z3 with h1 | h2 | h3
              · exact ⟨1, fun v => by rw [h1, map_one, linearEquiv_one_apply, one_smul]⟩
              · exact ⟨lamz, fun v => by rw [h2, hρz3]⟩
              · exact ⟨lamz * lamz, fun v => by rw [h3, sq, map_mul, LinearEquiv.mul_apply, hρz3, hρz3, smul_smul]⟩
            obtain ⟨μ, hμ_w⟩ := hw_scalar
            have hy0t_fix : ∀ v : V, ρ y0 v = v → ρ (y0 ^ t) v = v := fun v hv => by
              rcases ht_val with rfl | rfl
              · simpa using hv
              · rw [sq, map_mul, LinearEquiv.mul_apply, hv, hv]
            have hw_w5 : ρ w w5 = ρ u w5 := by dsimp [w]; rw [map_mul, LinearEquiv.mul_apply, hy0t_fix w5 hw5_W0]
            have hw_w8 : ρ w w8 = ρ u w8 := by dsimp [w]; rw [map_mul, LinearEquiv.mul_apply, hy0t_fix w8 hw8_W0]
            rcases hw5_u with hu3 | hu9
            · have h8 := hu_w8.1 hu3
              have e5 : μ = 3 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hμ_w w5, hw_w5, hu3, sub_self])).resolve_right hw5_ne)
              have e8 : μ = 9 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hμ_w w8, hw_w8, h8, sub_self])).resolve_right hw8_ne)
              rw [e5] at e8; exact absurd e8 (by decide)
            · have h8 := hu_w8.2 hu9
              have e5 : μ = 9 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hμ_w w5, hw_w5, hu9, sub_self])).resolve_right hw5_ne)
              have e8 : μ = 3 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hμ_w w8, hw_w8, h8, sub_self])).resolve_right hw8_ne)
              rw [e5] at e8; exact absurd e8 (by decide)
      ·
        have hconj_z3_pm : ∀ g : H, g * z3 * g⁻¹ = z3 ∨ g * z3 * g⁻¹ = z3⁻¹ := fun g => by
          have hmem : g * z3 * g⁻¹ ∈ Subgroup.zpowers z3 := hΩ_eq ▸ hΩ_norm.conj_mem z3 hz3_Ω g
          have hne1 : g * z3 * g⁻¹ ≠ 1 := fun h => hz3_ne1 (by calc z3 = g⁻¹ * (g * z3 * g⁻¹) * g := by group
            _ = 1 := by rw [h]; group)
          rcases mem_zpowers_of_orderOf_three hz3_ord hmem with h1 | hfix | hsq
          · exact absurd h1 hne1
          · exact Or.inl hfix
          · right; rw [hsq]; calc z3 ^ 2 = z3 ^ 3 * z3⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
            _ = z3⁻¹ := by rw [hz3_pow, one_mul]
        have hnot24 : ¬ (Fintype.card (H ⧸ K) = 24) := by
          intro h24
          rcases hType with ⟨h8, _⟩ | ⟨h16', _⟩ | ⟨hcard24, Q, i0, j0, c0, hQ_norm, hQ_card,
              hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hj0_not, hQ_cosets, hc0_ord, hc0i0, hc0j0⟩
          · dsimp only [K] at h24; omega
          · dsimp only [K] at h24; omega
          · let sgn : H →* Multiplicative (ZMod 2) :=
              { toFun := fun g => if g * z3 * g⁻¹ = z3 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
                map_one' := by simp
                map_mul' := fun g1 g2 => by
                  have hne_inv : z3⁻¹ ≠ z3 := fun h => by
                    have h2 : z3 ^ 2 = 1 := by rw [sq]; calc z3 * z3 = z3 * z3⁻¹ := congrArg (z3 * ·) h.symm
                      _ = 1 := mul_inv_cancel z3
                    have hd := orderOf_dvd_of_pow_eq_one h2; rw [hz3_ord] at hd; exact absurd hd (by decide)
                  rcases hconj_z3_pm g1 with h1 | h1 <;> rcases hconj_z3_pm g2 with h2 | h2
                  · have h12 : (g1 * g2) * z3 * (g1 * g2)⁻¹ = z3 := by
                      calc (g1 * g2) * z3 * (g1 * g2)⁻¹ = g1 * (g2 * z3 * g2⁻¹) * g1⁻¹ := by group
                      _ = z3 := by rw [h2, h1]
                    rw [h12, h1, h2]; simp
                  · have h12 : (g1 * g2) * z3 * (g1 * g2)⁻¹ = z3⁻¹ := by
                      calc (g1 * g2) * z3 * (g1 * g2)⁻¹ = g1 * (g2 * z3 * g2⁻¹) * g1⁻¹ := by group
                      _ = (g1 * z3 * g1⁻¹)⁻¹ := by rw [h2]; exact map_inv (MulAut.conj g1) z3
                      _ = z3⁻¹ := by rw [h1]
                    rw [h12, h1, h2]; simp [hne_inv]
                  · have h12 : (g1 * g2) * z3 * (g1 * g2)⁻¹ = z3⁻¹ := by
                      calc (g1 * g2) * z3 * (g1 * g2)⁻¹ = g1 * (g2 * z3 * g2⁻¹) * g1⁻¹ := by group
                      _ = z3⁻¹ := by rw [h2, h1]
                    rw [h12, h1, h2]; simp [hne_inv]
                  · have h12 : (g1 * g2) * z3 * (g1 * g2)⁻¹ = z3 := by
                      calc (g1 * g2) * z3 * (g1 * g2)⁻¹ = g1 * (g2 * z3 * g2⁻¹) * g1⁻¹ := by group
                      _ = (g1 * z3 * g1⁻¹)⁻¹ := by rw [h2]; exact map_inv (MulAut.conj g1) z3
                      _ = z3 := by rw [h1, inv_inv]
                    rw [h12, h1, h2]; simp only [↓reduceIte, hne_inv]
                    apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]; decide }
            let sgnBar : (H ⧸ K) →* Multiplicative (ZMod 2) :=
              QuotientGroup.lift K sgn fun k hk => by
                dsimp [sgn]
                have hfix : k * z3 * k⁻¹ = z3 := by rw [← hz3Z k hk]; group
                simp [hfix]
            have hsgn_i0_j0 : sgnBar i0 = sgnBar j0 := by
              have h := congrArg sgnBar hc0i0
              rw [map_mul, map_mul, map_inv, mul_comm (sgnBar c0), mul_assoc, mul_inv_cancel, mul_one] at h; exact h
            have hsgn_j0_ij : sgnBar j0 = sgnBar i0 * sgnBar j0 := by
              have h := congrArg sgnBar hc0j0
              rw [map_mul, map_mul, map_inv, map_mul, mul_comm (sgnBar c0), mul_assoc, mul_inv_cancel, mul_one] at h; exact h
            have hsgn_i0 : sgnBar i0 = 1 := by
              have h := mul_right_cancel (by simpa [one_mul] using hsgn_j0_ij.symm : sgnBar i0 * sgnBar j0 = 1 * sgnBar j0)
              exact h
            have hsgn_j0 : sgnBar j0 = 1 := hsgn_i0_j0.symm.trans hsgn_i0
            have hsgn_Q : ∀ q ∈ Q, sgnBar q = 1 := by
              intro q hqQ
              rcases hQ_cosets q hqQ with h | h
              · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩; rw [map_zpow, hsgn_i0, one_zpow]
              · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
                have hq_eq : q = j0 * i0 ^ m := by calc q = j0 * (j0⁻¹ * q) := by group
                  _ = j0 * i0 ^ m := by rw [← hm]
                rw [hq_eq, map_mul, map_zpow, hsgn_j0, hsgn_i0, one_zpow, mul_one]
            have hidx_Q : Fintype.card ((H ⧸ K) ⧸ Q) = 3 := by
              have h := Subgroup.card_mul_index Q
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hQ_card, hcard24, Subgroup.index_eq_card] at h
              rw [← Nat.card_eq_fintype_card]; dsimp only [K] at h ⊢; omega
            have h2_in_Q : ∀ x : H, orderOf x = 4 → π x ∈ Q := fun x hx4 => by
              have h3 : (QuotientGroup.mk' Q (π x)) ^ 3 = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp (by have hd := orderOf_dvd_card (x := QuotientGroup.mk' Q (π x)); rwa [hidx_Q] at hd)
              have h4 : (QuotientGroup.mk' Q (π x)) ^ 4 = 1 := by rw [← map_pow, ← map_pow, ← hx4, pow_orderOf_eq_one, map_one, map_one]
              exact (mk'_eq_one_iff Q _).mp (by
                calc QuotientGroup.mk' Q (π x) = (QuotientGroup.mk' Q (π x)) ^ 4 * ((QuotientGroup.mk' Q (π x)) ^ 3)⁻¹ := by group
                _ = 1 := by rw [h4, h3]; group)
            have hi_fix : i * z3 * i⁻¹ = z3 := by
              have h1 : sgn i = 1 := hsgn_Q (π i) (h2_in_Q i hi4)
              dsimp [sgn] at h1; split_ifs at h1 with hf; exact hf
              exfalso; exact absurd h1 (by decide)
            have hj_fix : j * z3 * j⁻¹ = z3 := by
              have h1 : sgn j = 1 := hsgn_Q (π j) (h2_in_Q j hj4)
              dsimp [sgn] at h1; split_ifs at h1 with hf; exact hf
              exfalso; exact absurd h1 (by decide)
            exact hQ_cent_z3 ⟨hi_fix, hj_fix⟩
        have hex_i'j' : ∃ (i' j' : H), orderOf i' = 4 ∧ orderOf j' = 4 ∧ i' ^ 2 = z ∧ j' ^ 2 = z ∧
            j' * i' * j'⁻¹ = i'⁻¹ ∧ i' * c * i'⁻¹ = c ∧ j' * c * j'⁻¹ = c ∧
            i' * z3 * i'⁻¹ = z3 ∧ j' * z3 * j'⁻¹ = z3⁻¹ ∧
            j' ∈ Subgroup.normalizer (Subgroup.zpowers y0) := by
          have hij_inv : i * j * i⁻¹ = j⁻¹ := by
            have hiinv : i⁻¹ = z * i := by
              calc i⁻¹ = i⁻¹ * i ^ 2 * z := by rw [hi2, mul_assoc, ← sq, hz2, mul_one]
              _ = z * i := by rw [sq, ← mul_assoc i⁻¹ i i, inv_mul_cancel, one_mul, hz_cent i]
            have hjinv : j⁻¹ = z * j := by
              calc j⁻¹ = j⁻¹ * j ^ 2 * z := by rw [hj2, mul_assoc, ← sq, hz2, mul_one]
              _ = z * j := by rw [sq, ← mul_assoc j⁻¹ j j, inv_mul_cancel, one_mul, hz_cent j]
            have hji_eq : j * i = z * i * j := by
              calc j * i = (j * i * j⁻¹) * j := by group
              _ = i⁻¹ * j := by rw [hjij]
              _ = z * i * j := by rw [hiinv]
            calc i * j * i⁻¹ = i * j * (z * i) := by rw [hiinv]
            _ = i * (z * (j * i)) := by rw [mul_assoc i j (z * i), ← mul_assoc j z i, hz_cent j, mul_assoc z j i]
            _ = i * (z * (z * i * j)) := by rw [hji_eq]
            _ = i * (z ^ 2 * i * j) := by rw [sq]; group
            _ = i ^ 2 * j := by rw [hz2, one_mul, sq]; group
            _ = z * j := by rw [hi2]
            _ = j⁻¹ := hjinv.symm
          rcases hconj_z3_pm i with hi_f | hi_inv <;> rcases hconj_z3_pm j with hj_f | hj_inv
          · exact absurd ⟨hi_f, hj_f⟩ hQ_cent_z3
          · exact ⟨i, j, hi4, hj4, hi2, hj2, hjij, hi_c, hj_c, hi_f, hj_inv, hjM0⟩
          · exact ⟨j, i, hj4, hi4, hj2, hi2, hij_inv, hj_c, hi_c, hj_f, hi_inv, hiM0⟩
          · have hij_sq : (i * j) ^ 2 = z := by
              rw [sq]; calc i * j * (i * j) = i * (j * i * j⁻¹) * j ^ 2 := by group
              _ = i * i⁻¹ * z := by rw [hjij, hj2]
              _ = z := by group
            have hij4 : orderOf (i * j) = 4 := by
              have hd4 := orderOf_dvd_of_pow_eq_one (show (i * j) ^ 4 = 1 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hij_sq, hz2])
              have hle4 := Nat.le_of_dvd (by omega) hd4; have hpos := orderOf_pos (i * j)
              by_contra hne4
              have hd2 : orderOf (i * j) ∣ 2 := by
                rcases (show orderOf (i * j) = 1 ∨ orderOf (i * j) = 2 ∨ orderOf (i * j) = 3 by omega) with h1 | h2 | h3
                · rw [h1]; exact one_dvd 2
                · rw [h2]
                · rw [h3] at hd4; exact absurd hd4 (by decide)
              exact hz_ne1 (hij_sq ▸ orderOf_dvd_iff_pow_eq_one.mp hd2)
            refine ⟨i * j, i, hij4, hi4, hij_sq, hi2, ?_, ?_, hi_c, ?_, hi_inv, hiM0⟩
            · calc i * (i * j) * i⁻¹ = i * (i * j * i⁻¹) := by group
              _ = i * j⁻¹ := by rw [hij_inv]
              _ = i * (j * z) := by
                    congr 1; calc j⁻¹ = j⁻¹ * j ^ 2 * z := by rw [hj2, mul_assoc, ← sq, hz2, mul_one]
                    _ = j * z := by rw [sq]; group
              _ = (i * j)⁻¹ * (i * j) ^ 2 * z := by rw [sq]; group
              _ = (i * j)⁻¹ := by rw [hij_sq, mul_assoc (i * j)⁻¹ z z, ← sq z, hz2, mul_one]
            · calc (i * j) * c * (i * j)⁻¹ = i * (j * c * j⁻¹) * i⁻¹ := by group
              _ = c := by rw [hj_c, hi_c]
            · calc (i * j) * z3 * (i * j)⁻¹ = i * (j * z3 * j⁻¹) * i⁻¹ := by group
              _ = (i * z3 * i⁻¹)⁻¹ := by rw [hj_inv]; exact map_inv (MulAut.conj i) z3
              _ = z3 := by rw [hi_inv, inv_inv]
        obtain ⟨i', j', hi'4, hj'4, hi'2, hj'2, hj'i', hi'_c, hj'_c, hi'_z3, hj'_z3, hj'M0⟩ := hex_i'j'
        have hcomm_i'_cz3 : Commute i' (c * z3) := by
          rw [commute_iff_eq]
          calc i' * (c * z3) = (i' * c * i'⁻¹) * (i' * z3 * i'⁻¹) * i' := by group
          _ = c * z3 * i' := by rw [hi'_c, hi'_z3]
        have hcz3_K : c * z3 ∈ K := K.mul_mem hcK hz3K
        have hcz3_ne1 : c * z3 ≠ 1 := by
          intro h1
          have hc_eq : c = z3⁻¹ := eq_inv_of_mul_eq_one_left h1
          have h2 : z3⁻¹ = z3 := by
            calc z3⁻¹ = c := hc_eq.symm
            _ = j' * c * j'⁻¹ := hj'_c.symm
            _ = (j' * z3 * j'⁻¹)⁻¹ := by rw [hc_eq]; exact map_inv (MulAut.conj j') z3
            _ = z3 := by rw [hj'_z3, inv_inv]
          have hsq : z3 ^ 2 = 1 := by rw [sq]; calc z3 * z3 = z3 * z3⁻¹ := by rw [h2]
            _ = 1 := mul_inv_cancel z3
          have hd := orderOf_dvd_of_pow_eq_one hsq; rw [hz3_ord] at hd; exact absurd hd (by decide)
        obtain ⟨s_cz, hs_cz⟩ := hK ⟨c * z3, hcz3_K⟩
        obtain ⟨x, k, hk_mod, hxi', hxcz⟩ := exists_conj_mod12_of_SR hSR hcomm_i'_cz3 hi'4 hcz3_ne1
          ⟨s_cz, congrArg Subtype.val hs_cz⟩
        have hN' := hnorm_ord4_Q8_SL23 h16 i' j' hi'4 hj'4 hi'2 hj'2 hj'i'
        have hcz3_pow : ∀ n : ℕ, (c * z3) ^ n = c ^ n * z3 ^ n := fun n => (hz3C c hcK).symm.mul_pow n
        rcases hk_mod with hk5 | hk7 | hk11
        · have hxi1 : x * i' * x⁻¹ = i' := by rw [hxi', ← pow_mod_orderOf i' k, hi'4, show k % 4 = 1 by omega, pow_one]
          rcases Subgroup.mem_zpowers_iff.mp (hN'.1 x hxi1) with ⟨m, hm⟩
          let kx := x * (i' ^ m)⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by change π (x * (_ ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
          have hx_eq : x = kx * i' ^ m := by dsimp [kx]; group
          have hkx_cz : kx * (c * z3) * kx⁻¹ = (c * z3) ^ k := by
            rw [← hxcz, hx_eq]
            have hc := hcomm_i'_cz3.zpow_left m
            symm
            calc kx * i' ^ m * (c * z3) * (kx * i' ^ m)⁻¹ = kx * (i' ^ m * (c * z3) * (i' ^ m)⁻¹) * kx⁻¹ := by group
            _ = kx * (c * z3) * kx⁻¹ := by rw [hc.eq]; group
          have hkx_odd : Odd (orderOf kx) := by
            obtain ⟨t, ht⟩ := hK ⟨kx, hkxK⟩
            rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
              (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)) with ⟨e, _, he⟩
            rw [he]; exact Odd.pow (by decide : Odd 3)
          exact odd_order_not_conj_pow_mod3 hkx_odd hcz3_ne1 ⟨s_cz, congrArg Subtype.val hs_cz⟩ (by omega) hkx_cz
        ·
          have hxi_inv : x * i' * x⁻¹ = i'⁻¹ := by
            rw [hxi', ← pow_mod_orderOf i' k, hi'4, show k % 4 = 3 by omega]
            calc i' ^ 3 = i' ^ 4 * i'⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
            _ = i'⁻¹ := by rw [← hi'4, pow_orderOf_eq_one, one_mul]
          rcases Subgroup.mem_zpowers_iff.mp (hN'.2 x hxi_inv) with ⟨m, hm⟩
          let kx := x * (i' ^ m * j')⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
            change π (x * (i' ^ m * j')⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
          have hx_eq : x = kx * i' ^ m * j' := by dsimp [kx]; group
          have hkx_c : kx * c * kx⁻¹ = c ^ k * z3⁻¹ := by
            have him_cz : i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹ = c * z3⁻¹ := by
              have hc : Commute i' (c * z3⁻¹) := by
                rw [commute_iff_eq]
                calc i' * (c * z3⁻¹) = (i' * c * i'⁻¹) * (i' * z3 * i'⁻¹)⁻¹ * i' := by group
                _ = c * z3⁻¹ * i' := by rw [hi'_c, hi'_z3]
              calc i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹ = (c * z3⁻¹) * i' ^ m * (i' ^ m)⁻¹ := by rw [(hc.zpow_left m).eq]
              _ = c * z3⁻¹ := by group
            have h1 : (kx * c * kx⁻¹) * z3⁻¹ = c ^ k * z3 ^ k := by
              rw [← hcz3_pow k, ← hxcz, hx_eq]
              have hkz3 : kx * z3⁻¹ * kx⁻¹ = z3⁻¹ := by rw [← (hz3C kx hkxK).inv_left.eq]; group
              calc (kx * c * kx⁻¹) * z3⁻¹ = (kx * c * kx⁻¹) * (kx * z3⁻¹ * kx⁻¹) := by rw [hkz3]
              _ = kx * (c * z3⁻¹) * kx⁻¹ := by group
              _ = kx * (i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹) * kx⁻¹ := by rw [him_cz]
              _ = kx * i' ^ m * j' * (c * z3) * (kx * i' ^ m * j')⁻¹ := by
                    calc kx * (i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹) * kx⁻¹
                        = kx * (i' ^ m * ((j' * c * j'⁻¹) * (j' * z3 * j'⁻¹)) * (i' ^ m)⁻¹) * kx⁻¹ := by rw [hj'_c, hj'_z3]
                    _ = kx * i' ^ m * j' * (c * z3) * (kx * i' ^ m * j')⁻¹ := by group
            have hz3k : z3 ^ k = z3 := by rw [← pow_mod_orderOf z3 k, hz3_ord, show k % 3 = 1 by omega, pow_one]
            rw [hz3k] at h1
            have hz32 : z3 * z3 = z3⁻¹ := by
              rw [← sq]; calc z3 ^ 2 = z3 ^ 3 * z3⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
              _ = z3⁻¹ := by rw [hz3_pow, one_mul]
            calc kx * c * kx⁻¹ = ((kx * c * kx⁻¹) * z3⁻¹) * z3 := by group
            _ = (c ^ k * z3) * z3 := by rw [h1]
            _ = c ^ k * z3⁻¹ := by rw [mul_assoc, hz32]
          by_cases hkx0 : kx * y0 = y0 * kx
          ·
            have hkxinv_W0 : ρ kx⁻¹ w5 ∈ W0 := by
              change ρ y0 (ρ kx⁻¹ w5) = ρ kx⁻¹ w5
              have hc : y0 * kx⁻¹ = kx⁻¹ * y0 := by calc y0 * kx⁻¹ = kx⁻¹ * (kx * y0) * kx⁻¹ := by group
                _ = kx⁻¹ * (y0 * kx) * kx⁻¹ := by rw [hkx0]
                _ = kx⁻¹ * y0 := by group
              rw [← LinearEquiv.mul_apply, ← map_mul, hc, map_mul, LinearEquiv.mul_apply, hw5_W0]
            have hlhs : ρ (kx * c * kx⁻¹) w5 = (3 : ZMod 13) • w5 := by
              have hc := hCK_comm_W0 kx hkxK c hcK hkx0 hc_y0 (ρ kx⁻¹ w5) hkxinv_W0
              calc ρ (kx * c * kx⁻¹) w5 = ρ (kx * c) (ρ kx⁻¹ w5) := by simp [mul_assoc]
              _ = ρ (c * kx) (ρ kx⁻¹ w5) := hc
              _ = ρ c w5 := by simp
              _ = (3 : ZMod 13) • w5 := hc_act w5 hw5_W0
            have hz3inv_W0 : ρ z3⁻¹ w5 ∈ W0 := by
              change ρ y0 (ρ z3⁻¹ w5) = ρ z3⁻¹ w5
              rw [← LinearEquiv.mul_apply, ← map_mul, ← (hz3C y0 hy0K).inv_left.eq, map_mul, LinearEquiv.mul_apply, hw5_W0]
            have hck_W0 : ∀ (n : ℕ) (v : V), ρ y0 v = v → ρ (c ^ n) v = (3 : ZMod 13) ^ n • v := fun n => by
              induction n with
              | zero => intro v _; simp
              | succ n ih => intro v hv; rw [pow_succ, map_mul, LinearEquiv.mul_apply, hc_act v hv, map_smul, ih v hv, smul_smul, ← pow_succ']
            have h3k : (3 : ZMod 13) ^ k = 3 := by
              have hdiv := (Nat.div_add_mod k 3).symm
              have h33 : (3 : ZMod 13) ^ 3 = 1 := by decide
              rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul, show k % 3 = 1 by omega, pow_one]
            have hrhs : ρ (c ^ k * z3⁻¹) w5 = (3 : ZMod 13) • ρ z3⁻¹ w5 := by
              rw [map_mul, LinearEquiv.mul_apply, hck_W0 k _ hz3inv_W0, h3k]
            have heq : (3 : ZMod 13) • w5 = (3 : ZMod 13) • ρ z3⁻¹ w5 := by rw [← hlhs, hkx_c, hrhs]
            have hw5_eq : ρ z3⁻¹ w5 = w5 := by
              have h := congrArg (fun v : V => (9 : ZMod 13) • v) heq.symm
              simp only [smul_smul] at h; have : (9 : ZMod 13) * 3 = 1 := by decide
              rwa [this, one_smul, one_smul] at h
            have hfix : ρ z3 w5 = w5 := by
              have h := congrArg (ρ z3) hw5_eq; rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h; exact h.symm
            exact hCV_z3 w5 hw5_ne hfix
          ·
            have hc3_W0 : ∀ v : V, ρ y0 v = v → ρ (c ^ 3) v = v := fun v hv => by
              have hc_stab : ∀ u : V, ρ y0 u = u → ρ y0 (ρ c u) = ρ c u := fun u hu => by
                rw [← LinearEquiv.mul_apply, ← map_mul, ← hc_y0.eq, map_mul, LinearEquiv.mul_apply, hu]
              rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one, map_mul, map_mul,
                LinearEquiv.mul_apply, LinearEquiv.mul_apply, hc_act v hv, map_smul, map_smul, hc_act v hv,
                map_smul, hc_act v hv, smul_smul, smul_smul]
              have : (3 : ZMod 13) * 3 * 3 = 1 := by decide
              rw [this, one_smul]
            have hcube : kx * c ^ 3 * kx⁻¹ = (c ^ 3) ^ k := by
              have h3 := congrArg (fun g => g ^ 3) hkx_c
              rw [← conj_pow kx, (hz3C (c ^ k) (pow_mem hcK k)).symm.inv_right.mul_pow 3,
                inv_pow, hz3_pow, inv_one, mul_one, ← pow_mul, mul_comm k 3, pow_mul] at h3
              exact h3
            have hc3_one : c ^ 3 = 1 :=
              hd3_eq_one c kx k hcK hkxK hkx0 hc3_W0 (by
                rw [Nat.coprime_comm]
                exact Nat.coprime_of_dvd' (fun p hp hp3 hpk => by
                  have hp_eq : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one
                  subst hp_eq; omega)) (Or.inl hcube)
            have hck_eq : c ^ k = c := by
              have hdiv := (Nat.div_add_mod k 3).symm
              rw [hdiv, pow_add, pow_mul, hc3_one, one_pow, one_mul, show k % 3 = 1 by omega, pow_one]
            rw [hck_eq] at hkx_c
            obtain ⟨t, ht_val, hkx_y0t⟩ := (hkx_outside kx hkxK hkx0).2.1
            let w' := c * y0 ^ t
            have hw'K : w' ∈ K := K.mul_mem hcK (pow_mem hy0K t)
            have hw'3 : w' ^ 3 = 1 := by
              dsimp [w']; rw [(hc_y0.pow_right t).mul_pow 3, hc3_one, one_mul, ← pow_mul, mul_comm t 3, pow_mul, hy0_pow, one_pow]
            have hw'_y0 : w' * y0 = y0 * w' := by
              dsimp [w']; calc c * y0 ^ t * y0 = c * (y0 * y0 ^ t) := by rw [mul_assoc, ← pow_succ, ← pow_succ']
              _ = y0 * (c * y0 ^ t) := by rw [← mul_assoc, hc_y0.eq, mul_assoc]
            have hkx_w' : kx * w' * kx⁻¹ = w' := by
              dsimp [w']
              calc kx * (c * y0 ^ t) * kx⁻¹ = (kx * c * kx⁻¹) * (kx * y0 ^ t * kx⁻¹) := by group
              _ = (c * z3⁻¹) * (z3 * y0 ^ t) := by rw [hkx_c, hkx_y0t]
              _ = c * y0 ^ t := by group
            have hw'_z3 : w' ∈ Subgroup.zpowers z3 := hw_in_Ω w' kx hw'K hw'3 hw'_y0 hkxK hkx0 hkx_w'
            have hw'_W0 : ∀ v : V, ρ y0 v = v → ρ w' v = (3 : ZMod 13) • v := fun v hv => by
              have hy0t_fix : ρ (y0 ^ t) v = v := by
                rcases ht_val with rfl | rfl
                · simpa using hv
                · rw [sq, map_mul, LinearEquiv.mul_apply, hv, hv]
              dsimp [w']; rw [map_mul, LinearEquiv.mul_apply, hy0t_fix, hc_act v hv]
            have hw'_ne1 : w' ≠ 1 := fun h1 => by
              have h := hw'_W0 w5 hw5_W0; rw [h1, map_one, linearEquiv_one_apply] at h
              have hd : ((3 - 1 : ZMod 13)) • w5 = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
              exact hw5_ne ((smul_eq_zero.mp hd).resolve_left (by decide))
            have hj'_inv_w' : j' * w' * j'⁻¹ = w'⁻¹ := by
              rcases mem_zpowers_of_orderOf_three hz3_ord hw'_z3 with h1 | h2 | h3
              · exact absurd h1 hw'_ne1
              · rw [h2]; exact hj'_z3
              · rw [h3, sq, show j' * (z3 * z3) * j'⁻¹ = (j' * z3 * j'⁻¹) * (j' * z3 * j'⁻¹) by group, hj'_z3, ← mul_inv_rev]
            have hj'inv_W0 : ρ j'⁻¹ w5 ∈ W0 := by
              change ρ y0 (ρ j'⁻¹ w5) = ρ j'⁻¹ w5
              have hmem : j' * y0 * j'⁻¹ ∈ Subgroup.zpowers y0 :=
                (Subgroup.mem_normalizer_iff.mp hj'M0 y0).mp (Subgroup.mem_zpowers y0)
              have hfix : ∀ u ∈ Subgroup.zpowers y0, ρ u w5 = w5 := by
                rintro u ⟨n, rfl⟩
                induction n using Int.induction_on with
                | zero => simp
                | succ n ih => dsimp only at *; rw [zpow_add, zpow_one, map_mul, LinearEquiv.mul_apply, hw5_W0, ih]
                | pred n ih =>
                  have hyinv : ρ y0⁻¹ w5 = w5 := by
                    have h := congrArg (ρ y0⁻¹) hw5_W0
                    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h; exact h.symm
                  dsimp only at *; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, LinearEquiv.mul_apply, hyinv, ih]
              have h2 := congrArg (ρ j'⁻¹) (hfix _ hmem)
              rw [← LinearEquiv.mul_apply, ← map_mul, show j'⁻¹ * (j' * y0 * j'⁻¹) = y0 * j'⁻¹ by group,
                map_mul, LinearEquiv.mul_apply] at h2; exact h2
            have hlhs : ρ (j' * w' * j'⁻¹) w5 = (3 : ZMod 13) • w5 := by
              calc ρ (j' * w' * j'⁻¹) w5 = ρ j' (ρ w' (ρ j'⁻¹ w5)) := by simp [mul_assoc]
              _ = ρ j' ((3 : ZMod 13) • ρ j'⁻¹ w5) := by rw [hw'_W0 _ hj'inv_W0]
              _ = (3 : ZMod 13) • w5 := by rw [map_smul]; simp
            have hrhs : ρ w'⁻¹ w5 = (9 : ZMod 13) • w5 := by
              have h := congrArg (ρ w'⁻¹) (hw'_W0 w5 hw5_W0)
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at h
              have h2 := congrArg (fun v : V => (9 : ZMod 13) • v) h
              simp only [smul_smul] at h2; have : (9 : ZMod 13) * 3 = 1 := by decide
              rw [this, one_smul] at h2; exact h2.symm
            have h39 : (3 : ZMod 13) • w5 = (9 : ZMod 13) • w5 := by rw [← hlhs, hj'_inv_w', hrhs]
            have h6 : (6 : ZMod 13) • w5 = 0 := by
              have : (9 : ZMod 13) • w5 - (3 : ZMod 13) • w5 = 0 := by rw [h39, sub_self]
              rwa [← sub_smul] at this
            exact hw5_ne (by
              calc w5 = ((11 : ZMod 13) * 6) • w5 := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
              _ = (11 : ZMod 13) • ((6 : ZMod 13) • w5) := mul_smul 11 6 _
              _ = 0 := by rw [h6, smul_zero])
        ·
          have hxi_inv : x * i' * x⁻¹ = i'⁻¹ := by
            rw [hxi', ← pow_mod_orderOf i' k, hi'4, show k % 4 = 3 by omega]
            calc i' ^ 3 = i' ^ 4 * i'⁻¹ := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]; group
            _ = i'⁻¹ := by rw [← hi'4, pow_orderOf_eq_one, one_mul]
          rcases Subgroup.mem_zpowers_iff.mp (hN'.2 x hxi_inv) with ⟨m, hm⟩
          let kx := x * (i' ^ m * j')⁻¹
          have hkxK : kx ∈ K := (mk'_eq_one_iff K _).mp (by
            change π (x * (i' ^ m * j')⁻¹) = 1; rw [map_mul, map_inv, map_mul, map_zpow, mul_inv_rev, ← mul_assoc, hm, mul_inv_cancel])
          have hx_eq : x = kx * i' ^ m * j' := by dsimp [kx]; group
          have hkx_c : kx * c * kx⁻¹ = c ^ k := by
            have him_cz : i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹ = c * z3⁻¹ := by
              have hc : Commute i' (c * z3⁻¹) := by
                rw [commute_iff_eq]
                calc i' * (c * z3⁻¹) = (i' * c * i'⁻¹) * (i' * z3 * i'⁻¹)⁻¹ * i' := by group
                _ = c * z3⁻¹ * i' := by rw [hi'_c, hi'_z3]
              calc i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹ = (c * z3⁻¹) * i' ^ m * (i' ^ m)⁻¹ := by rw [(hc.zpow_left m).eq]
              _ = c * z3⁻¹ := by group
            have h1 : (kx * c * kx⁻¹) * z3⁻¹ = c ^ k * z3 ^ k := by
              rw [← hcz3_pow k, ← hxcz, hx_eq]
              have hkz3 : kx * z3⁻¹ * kx⁻¹ = z3⁻¹ := by rw [← (hz3C kx hkxK).inv_left.eq]; group
              calc (kx * c * kx⁻¹) * z3⁻¹ = (kx * c * kx⁻¹) * (kx * z3⁻¹ * kx⁻¹) := by rw [hkz3]
              _ = kx * (c * z3⁻¹) * kx⁻¹ := by group
              _ = kx * (i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹) * kx⁻¹ := by rw [him_cz]
              _ = kx * i' ^ m * j' * (c * z3) * (kx * i' ^ m * j')⁻¹ := by
                    calc kx * (i' ^ m * (c * z3⁻¹) * (i' ^ m)⁻¹) * kx⁻¹
                        = kx * (i' ^ m * ((j' * c * j'⁻¹) * (j' * z3 * j'⁻¹)) * (i' ^ m)⁻¹) * kx⁻¹ := by rw [hj'_c, hj'_z3]
                    _ = kx * i' ^ m * j' * (c * z3) * (kx * i' ^ m * j')⁻¹ := by group
            have hz3k : z3 ^ k = z3⁻¹ := by
              rw [← pow_mod_orderOf z3 k, hz3_ord, show k % 3 = 2 by omega]
              calc z3 ^ 2 = z3 ^ 3 * z3⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
              _ = z3⁻¹ := by rw [hz3_pow, one_mul]
            rw [hz3k] at h1; exact mul_right_cancel h1
          have hc_ne1 : c ≠ 1 := fun h1 => by
            have h := hc_act w5 hw5_W0; rw [h1, map_one, linearEquiv_one_apply] at h
            have hd : ((3 - 1 : ZMod 13)) • w5 = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
            exact hw5_ne ((smul_eq_zero.mp hd).resolve_left (by decide))
          obtain ⟨sc, hsc⟩ := hK ⟨c, hcK⟩
          have hkx_odd : Odd (orderOf kx) := by
            obtain ⟨t, ht⟩ := hK ⟨kx, hkxK⟩
            rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
              (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ht)) with ⟨e, _, he⟩
            rw [he]; exact Odd.pow (by decide : Odd 3)
          exact odd_order_not_conj_pow_mod3 hkx_odd hc_ne1 ⟨sc, congrArg Subtype.val hsc⟩ (by omega) hkx_c

/-! ## Section 6: Combination of the Cases -/

/-- **Elimination theorem for solvable `{2, 3}`-groups**:
No finite solvable semi-rational `{2, 3}`-group `H` with unique involution `z` acts faithfully on a
finite `𝔽_13`-vector space `V` with `ρ z = -I_V`, `∃ y, orderOf y = 3 ∧ C_V(y) ≠ ⊥`, and satisfying
Order-39 Rigidity `(R1), (R2), (R3)`. -/
theorem no_faithful_solvable_23_action_with_order39_rigidity {H V : Type*}
    [Group H] [Fintype H] [Group.IsSolvable H]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hSR : IsSemiRational H)
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p = 2 ∨ p = 3)
    (ρ : H →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (hρz : ∀ v : V, ρ z v = -v)
    (hex_y : ∃ (y : H) (v : V), orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v)
    (hR39 : Order39RigidityHyp ρ) : False := by
  let K := Op H 3
  have : K.Normal := Op_normal 3
  have hK : IsPGroup 3 K := Op_isPGroup 3
  let Hbar := H ⧸ K
  let zbar : Hbar := QuotientGroup.mk' K z
  have hSR_bar : IsSemiRational Hbar := hSR.quotient K
  have h23_bar : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Hbar → p = 2 ∨ p = 3 := by
    intro p hp hpd
    have hd : Fintype.card Hbar ∣ Fintype.card H := by
      have hm := Subgroup.card_mul_index K
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
      exact ⟨Fintype.card K, by rw [mul_comm]; exact hm.symm⟩
    exact h23 p hp (dvd_trans hpd hd)
  have hO3_bot : Op Hbar 3 = ⊥ := Op_quotient_eq_bot 3
  have hzbar_ne1 : zbar ≠ 1 := by
    intro h1
    have hzK : z ∈ K := (mk'_eq_one_iff K z).mp h1
    obtain ⟨r, hr⟩ := hK ⟨z, hzK⟩
    have hz_ord : orderOf z = 2 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hz2) with h1' | h2
      · exact absurd (orderOf_eq_one_iff.mp h1') hz_ne1
      · exact h2
    have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right r)
      (hz_ord ▸ dvd_rfl) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
    rw [hz_ord] at h1'; omega
  have hzbar2 : zbar ^ 2 = 1 := by rw [← map_pow, hz2, map_one]
  have huniq_bar : ∀ x : Hbar, x ^ 2 = 1 → x = 1 ∨ x = zbar := by
    intro x hx2
    by_cases h1 : x = 1
    · exact Or.inl h1
    · right
      have hx_ord2 : orderOf x = 2 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hx2) with ha | hb
        · exact absurd (orderOf_eq_one_iff.mp ha) h1
        · exact hb
      obtain ⟨t, ht_map, ht_ord2⟩ := lift_two_element_exact K hK (e := 1) hx_ord2
      have ht2 : t ^ 2 = 1 := by rw [show (2 : ℕ) = 2 ^ 1 by rfl, ← ht_ord2]; exact pow_orderOf_eq_one t
      have ht_ne1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht_ord2; omega
      have htz : t = z := (huniq t ht2).resolve_left ht_ne1
      rw [← ht_map, htz]
  have h4_bar : ∃ q : Hbar, orderOf q = 4 := by
    obtain ⟨y, v, hy3, hv0, hyv⟩ := hex_y
    obtain ⟨⟨t, ht4, _, _⟩, _, _⟩ := hR39 y v hy3 hv0 hyv
    refine ⟨QuotientGroup.mk' K t, ?_⟩
    have hd : orderOf (QuotientGroup.mk' K t) ∣ 4 := by
      rw [← ht4]; exact orderOf_map_dvd (QuotientGroup.mk' K) t
    have hsq : (QuotientGroup.mk' K t) ^ 2 ≠ 1 := by
      intro h1; have hmem : t ^ 2 ∈ K := (mk'_eq_one_iff K _).mp (by rwa [map_pow])
      have ho2 : orderOf (t ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [ht4]; decide), ht4]
      obtain ⟨s, hs⟩ := hK ⟨t ^ 2, hmem⟩
      have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow_right s)
        (show orderOf _ ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hs))
      rw [ho2] at h1'; omega
    have hle4 := Nat.le_of_dvd (by omega) hd; have hpos := orderOf_pos (QuotientGroup.mk' K t)
    by_contra hne4
    have hd2 : orderOf (QuotientGroup.mk' K t) ∣ 2 := by
      rcases (show orderOf (QuotientGroup.mk' K t) = 1 ∨ orderOf (QuotientGroup.mk' K t) = 2 ∨
          orderOf (QuotientGroup.mk' K t) = 3 by omega) with h1 | h2 | h3
      · rw [h1]; exact one_dvd 2
      · rw [h2]
      · rw [h3] at hd; exact absurd hd (by decide)
    exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
  have hclass := quotient_mod_O3_classification hSR_bar h23_bar hO3_bot hzbar_ne1 hzbar2 huniq_bar h4_bar
  rcases hclass with hC4 | hQ8 | hQ16 | hSL23 | h2S4
  · exact kill_C4 hSR ρ hex_y hR39 hC4
  · exact kill_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hex_y hR39 (Or.inl hQ8)
  · exact kill_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hex_y hR39 (Or.inr (Or.inl hQ16))
  · exact kill_Q8_Q16_SL23 hSR ρ hfaith hz_ne1 hz2 huniq hρz hex_y hR39 (Or.inr (Or.inr hSL23))
  · exact kill_2S4 hSR ρ hfaith hz_ne1 hz2 huniq hρz hex_y hR39 h2S4

end GK2313Solvable
