import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Definitions, Quotients, and Semi-Rational Elements of Order 39

This module contains the definitions and the statement on elements of order `39` that are used to
exclude the Gruenberg-Kegel graph `(2 — 3 — 13)` and the N-prime graph `[x*]` for finite solvable
semi-rational groups:

1. Definitions of `IsSemiRationalElem`, `IsSemiRational`, `IsUniformlySemiRational`,
   `PrimeSpectrum`, `HasGKEdge`, `HasGKGraph_2_3_13`, `HasGKGraph_2_3_7`, `HasNPrimeArc`,
   `HasNPrimeGraph_xStar`, and quotient inheritance for `IsSemiRational` and `IsSolvable`.
2. The implication `HasNPrimeGraph_xStar G → HasGKGraph_2_3_13 G`.
3. `BSubgroup G x ≤ (ZMod (orderOf x))ˣ`, square membership `sq_mem_BSubgroup`,
   index-2 cardinality bound `card_units_le_two_mul_card_BSubgroup`, and the existence of an
   element of order `6` from any semi-rational element of order `13`.
4. **Elements of order 39 (`order39_rigidity`)**: in a finite
   group `G` with `¬ HasGKEdge G 2 13`, if `orderOf z = 39` and `IsSemiRationalElem G z`, then:
   - `Fintype.card (BSubgroup G z) = 12`,
   - `x = z ^ 3` (of order `13`) is rational in `G`,
   - there exists a `2`-element `t ∈ N_G(⟨z⟩)` of exact `orderOf t = 4` with `t * x * t⁻¹ = x ^ 5`,
   - there exists a `3`-element `u ∈ C_G(z ^ 13)` with `u * x * u⁻¹ = x ^ 3` (and `u` commutes
     with `t` if extracted from an order-12 multiplier, yielding an element `g ∈ N_G(⟨z⟩)` with
     `12 ∣ orderOf g` and `g * x * g⁻¹ = x ^ 2`).
-/

namespace GK2313Solvable

open scoped Classical
open Subgroup QuotientGroup

instance instNeZeroOrderOf {G : Type*} [Group G] [Fintype G] (x : G) : NeZero (orderOf x) :=
  ⟨(orderOf_pos x).ne'⟩

/-- An element `x` of a group `G` is semi-rational (with natural exponent witness `r`) if every
generator `x ^ k` (`gcd(k, orderOf x) = 1`) is conjugate in `G` to `x` or `x ^ r`. -/
def IsSemiRationalElem (G : Type*) [Group G] (x : G) : Prop :=
  ∃ r : ℕ, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ r) (x ^ k)

/-- Integer-exponent formulation of element semi-rationality (`x ^ (r : ℤ)`). -/
def IsSemiRationalElemInt (G : Type*) [Group G] (x : G) : Prop :=
  ∃ r : ℤ, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ r) (x ^ k)

lemma isSemiRationalElem_iff_int {G : Type*} [Group G] [Fintype G] (x : G) :
    IsSemiRationalElem G x ↔ IsSemiRationalElemInt G x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(r : ℤ), fun k hk => ?_⟩
    rw [zpow_natCast]
    exact hr k hk
  · rintro ⟨r, hr⟩
    have hpos : 0 < orderOf x := orderOf_pos x
    have hposZ : (0 : ℤ) < (orderOf x : ℤ) := Nat.cast_pos.mpr hpos
    let rn : ℕ := (r % (orderOf x : ℤ)).toNat
    have hrn : (rn : ℤ) = r % (orderOf x : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r hposZ.ne')
    have hpow : x ^ rn = x ^ r := by
      rw [← zpow_natCast, hrn, zpow_mod_orderOf]
    refine ⟨rn, fun k hk => ?_⟩
    rw [hpow]
    exact hr k hk

/-- A group `G` is semi-rational if every element of `G` is semi-rational. -/
def IsSemiRational (G : Type*) [Group G] : Prop :=
  ∀ x : G, IsSemiRationalElem G x

/-- A group `G` is uniformly semi-rational (USR) in the sense of del Río and Vergani. -/
def IsUniformlySemiRational (G : Type*) [Group G] : Prop :=
  ∃ m : ℤ, Int.gcd m (Monoid.exponent G) = 1 ∧
    ∀ x : G, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ m) (x ^ k)

/-- Unrestricted uniform semi-rationality (without the coprimality side-condition on `m`). -/
def IsUniformlySemiRationalUnrestricted (G : Type*) [Group G] : Prop :=
  ∃ m : ℤ, ∀ x : G, ∀ k : ℕ, Nat.Coprime k (orderOf x) →
    IsConj x (x ^ k) ∨ IsConj (x ^ m) (x ^ k)

lemma IsUniformlySemiRational.toUnrestricted {G : Type*} [Group G]
    (h : IsUniformlySemiRational G) : IsUniformlySemiRationalUnrestricted G := by
  rcases h with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

lemma IsUniformlySemiRationalUnrestricted.isSemiRational {G : Type*} [Group G] [Fintype G]
    (h : IsUniformlySemiRationalUnrestricted G) : IsSemiRational G := by
  rcases h with ⟨m, hm⟩
  intro x
  exact (isSemiRationalElem_iff_int x).mpr ⟨m, hm x⟩

lemma IsUniformlySemiRational.isSemiRational {G : Type*} [Group G] [Fintype G]
    (h : IsUniformlySemiRational G) : IsSemiRational G :=
  h.toUnrestricted.isSemiRational

lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩
  exact isConj_iff.mpr ⟨f c, by simp⟩

lemma exists_coprime_add_mul_of_dvd {d n k : ℕ} (hn : n ≠ 0)
    (hk : Nat.Coprime k d) : ∃ t : ℕ, Nat.Coprime (k + d * t) n := by
  let S : Finset ℕ := n.primeFactors.filter (fun p => ¬ (p ∣ k) ∧ ¬ (p ∣ d))
  let t : ℕ := ∏ p ∈ S, p
  refine ⟨t, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp_kdt : p ∣ k + d * t := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hp_n : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  by_cases hpd : p ∣ d
  · have hpk : p ∣ k := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd t)).mp hp_kdt
    exact hp.not_dvd_one (hk.gcd_eq_one ▸ Nat.dvd_gcd hpk hpd)
  · by_cases hpk : p ∣ k
    · have hpdt : p ∣ d * t := (Nat.dvd_add_right hpk).mp hp_kdt
      rcases hp.dvd_mul.mp hpdt with hpd' | hpt
      · exact hpd hpd'
      · rw [Prime.dvd_finsetProd_iff hp.prime] at hpt
        rcases hpt with ⟨q, hqS, hpq⟩
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
        subst hpeq
        exact (Finset.mem_filter.mp hqS).2.1 hpk
    · have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_n, hn⟩, hpk, hpd⟩
      have hpt : p ∣ t := Finset.dvd_prod_of_mem _ hpS
      have hp_k : p ∣ k := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpt d)).mp hp_kdt
      exact hpk hp_k

lemma IsSemiRational.of_surjective {G H : Type*} [Group G] [Group H] [Fintype G]
    (hG : IsSemiRational G) (f : G →* H) (hf : Function.Surjective f) :
    IsSemiRational H := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rcases hG x with ⟨r, hr⟩
  refine ⟨r, fun k hk => ?_⟩
  have hnx : orderOf x ≠ 0 := (orderOf_pos x).ne'
  obtain ⟨t, hcop⟩ := exists_coprime_add_mul_of_dvd hnx hk
  have hpow : (f x) ^ (k + orderOf (f x) * t) = (f x) ^ k := by
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  rcases hr (k + orderOf (f x) * t) hcop with h1 | h2
  · left
    have hm := isConj_map f h1
    rwa [map_pow, hpow] at hm
  · right
    have hm := isConj_map f h2
    rwa [map_pow, map_pow, hpow] at hm

lemma IsSemiRational.quotient {G : Type*} [Group G] [Fintype G]
    (hG : IsSemiRational G) (M : Subgroup G) [M.Normal] :
    IsSemiRational (G ⧸ M) :=
  hG.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)

lemma mk'_eq_one_iff {G : Type*} [Group G] (M : Subgroup G) [M.Normal] (x : G) :
    QuotientGroup.mk' M x = 1 ↔ x ∈ M := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- Prime spectrum `π(G)` of a finite group `G`. -/
def PrimeSpectrum (G : Type*) [Group G] [Fintype G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ p ∣ Fintype.card G}

lemma mem_primeSpectrum_iff_exists_orderOf {G : Type*} [Group G] [Fintype G] {p : ℕ} :
    p ∈ PrimeSpectrum G ↔ p.Prime ∧ ∃ g : G, orderOf g = p := by
  constructor
  · rintro ⟨hp, hdvd⟩
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨hp, exists_prime_orderOf_dvd_card p hdvd⟩
  · rintro ⟨hp, g, hg⟩
    exact ⟨hp, hg ▸ orderOf_dvd_card (x := g)⟩

/-- Undirected Gruenberg-Kegel edge between distinct primes `p` and `q`. -/
def HasGKEdge (G : Type*) [Group G] (p q : ℕ) : Prop :=
  p ≠ q ∧ ∃ g : G, orderOf g = p * q

lemma HasGKEdge.symm {G : Type*} [Group G] {p q : ℕ} (h : HasGKEdge G p q) :
    HasGKEdge G q p := by
  rcases h with ⟨hne, g, hg⟩
  exact ⟨hne.symm, g, by rw [mul_comm, hg]⟩

/-- Exact Gruenberg-Kegel graph `(2 — 3 — 13)` (`(s)` in Crispi et al. Table 2; `(x*)` in
Jindal-Maheshwary Figure 1). -/
def HasGKGraph_2_3_13 (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 13} ∧ HasGKEdge G 2 3 ∧ HasGKEdge G 3 13 ∧ ¬ HasGKEdge G 2 13

/-- Exact Gruenberg-Kegel graph `(2 — 3 — 7)`. -/
def HasGKGraph_2_3_7 (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 7} ∧ HasGKEdge G 2 3 ∧ HasGKEdge G 3 7 ∧ ¬ HasGKEdge G 2 7

/-- Directed N-prime graph arc `q → p`. -/
def HasNPrimeArc (G : Type*) [Group G] (q p : ℕ) : Prop :=
  q ≠ p ∧ ∃ x y : G, orderOf x = p ∧ orderOf y = q ∧ y ∈ Subgroup.normalizer (Subgroup.zpowers x)

/-- Exact N-prime graph `[x*]` (Jindal-Maheshwary Figure 2 `[x*]`). -/
def HasNPrimeGraph_xStar (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 13} ∧
  HasNPrimeArc G 2 3 ∧ HasNPrimeArc G 3 2 ∧
  HasNPrimeArc G 2 13 ∧ ¬ HasNPrimeArc G 13 2 ∧
  HasNPrimeArc G 3 13 ∧ HasNPrimeArc G 13 3

lemma mem_zpowers_of_orderOf_two {G : Type*} [Group G] {x z : G}
    (hx : orderOf x = 2) (hz : z ∈ Subgroup.zpowers x) : z = 1 ∨ z = x := by
  rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
  rw [← zpow_mod_orderOf, hx]
  push_cast
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left; rw [h0]; simp
  · right; rw [h1]; simp

lemma mem_zpowers_of_orderOf_three {G : Type*} [Group G] {x z : G}
    (hx : orderOf x = 3) (hz : z ∈ Subgroup.zpowers x) : z = 1 ∨ z = x ∨ z = x ^ 2 := by
  rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
  rw [← zpow_mod_orderOf, hx]
  push_cast
  have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by omega)
  have hge : 0 ≤ k % 3 := Int.emod_nonneg k (by omega)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left; rw [h0]; simp
  · right; left; rw [h1]; simp
  · right; right; rw [h2]; norm_cast

lemma hasGKGraph_2_3_13_of_hasNPrimeGraph_xStar {G : Type*} [Group G] [Fintype G]
    (h : HasNPrimeGraph_xStar G) : HasGKGraph_2_3_13 G := by
  rcases h with ⟨hspec, _, h32, _, hn13_2, _, h13_3⟩
  refine ⟨hspec, ?_, ?_, ?_⟩
  · rcases h32 with ⟨_, x, y, hx, hy, hnorm⟩
    have hconj_mem : y * x * y⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp hnorm x).mp (Subgroup.mem_zpowers x)
    have hne1 : y * x * y⁻¹ ≠ 1 := by
      intro h1
      have hx1 : x = 1 := by
        calc x = y⁻¹ * (y * x * y⁻¹) * y := by group
        _ = y⁻¹ * 1 * y := by rw [h1]
        _ = 1 := by group
      rw [hx1, orderOf_one] at hx
      omega
    have hyx : y * x * y⁻¹ = x :=
      (mem_zpowers_of_orderOf_two hx hconj_mem).resolve_left hne1
    have hcomm : Commute x y := by
      rw [commute_iff_eq]
      calc x * y = (y * x * y⁻¹) * y := by rw [hyx]
      _ = y * x := by group
    refine ⟨by omega, x * y, ?_⟩
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  · rcases h13_3 with ⟨_, x, y, hx, hy, hnorm⟩
    have hconj_mem : y * x * y⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp hnorm x).mp (Subgroup.mem_zpowers x)
    have hx_ne1 : x ≠ 1 := by intro h1; rw [h1, orderOf_one] at hx; omega
    have hconj_ne1 : y * x * y⁻¹ ≠ 1 := by
      intro h1
      apply hx_ne1
      calc x = y⁻¹ * (y * x * y⁻¹) * y := by group
      _ = y⁻¹ * 1 * y := by rw [h1]
      _ = 1 := by group
    have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
    have hy13 : y ^ 13 = 1 := hy ▸ pow_orderOf_eq_one y
    have hyx : y * x * y⁻¹ = x := by
      rcases mem_zpowers_of_orderOf_three hx hconj_mem with h1 | hsame | hsq
      · exact (hconj_ne1 h1).elim
      · exact hsame
      · have hstep2 : y ^ 2 * x * (y ^ 2)⁻¹ = x := by
          calc y ^ 2 * x * (y ^ 2)⁻¹ = y * (y * x * y⁻¹) * y⁻¹ := by simp only [sq]; group
          _ = y * (x * x) * y⁻¹ := by rw [hsq, sq]
          _ = (y * x * y⁻¹) * (y * x * y⁻¹) := by group
          _ = x ^ 2 * x ^ 2 := by rw [hsq]
          _ = x ^ 3 * x := by rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
          _ = x := by rw [hx3, one_mul]
        have heven : ∀ m : ℕ, y ^ (2 * m) * x * (y ^ (2 * m))⁻¹ = x := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            calc y ^ (2 * (m + 1)) * x * (y ^ (2 * (m + 1)))⁻¹
                = y ^ 2 * (y ^ (2 * m) * x * (y ^ (2 * m))⁻¹) * (y ^ 2)⁻¹ := by
                    rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; group
            _ = y ^ 2 * x * (y ^ 2)⁻¹ := by rw [ih]
            _ = x := hstep2
        have h13 : y ^ 13 * x * (y ^ 13)⁻¹ = y * x * y⁻¹ := by
          calc y ^ 13 * x * (y ^ 13)⁻¹ = y * (y ^ (2 * 6) * x * (y ^ (2 * 6))⁻¹) * y⁻¹ := by
                rw [show (13 : ℕ) = 1 + 2 * 6 by rfl, pow_add, pow_one]; group
          _ = y * x * y⁻¹ := by rw [heven 6]
        rw [hy13] at h13
        simpa using h13.symm
    have hcomm : Commute x y := by
      rw [commute_iff_eq]
      calc x * y = (y * x * y⁻¹) * y := by rw [hyx]
      _ = y * x := by group
    refine ⟨by omega, x * y, ?_⟩
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  · rintro ⟨_, g, hg⟩
    apply hn13_2
    let x : G := g ^ 13
    let y : G := g ^ 2
    have hx : orderOf x = 2 := by
      dsimp [x]; rw [orderOf_pow_of_dvd (by omega : 13 ≠ 0) (by rw [hg]; decide), hg]
    have hy : orderOf y = 13 := by
      dsimp [y]; rw [orderOf_pow_of_dvd (by omega : 2 ≠ 0) (by rw [hg]; decide), hg]
    have hcomm : Commute y x := (Commute.refl g).pow_pow 2 13
    refine ⟨by omega, x, y, hx, hy, ?_⟩
    rw [Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      dsimp only
      rw [(hcomm.zpow_right m).eq, mul_inv_cancel_right]
    · rintro ⟨m, hm⟩
      dsimp only at hm
      refine ⟨m, ?_⟩
      dsimp only
      calc x ^ m = y⁻¹ * (y ^ 1 * x ^ m) := by simp
      _ = y⁻¹ * ((x ^ m) * y⁻¹⁻¹) := by rw [pow_one, inv_inv, (hcomm.zpow_right m).eq]
      _ = y⁻¹ * (y * z * y⁻¹) * y := by rw [← hm]; group
      _ = z := by group

/-! ## Section 2: Multiplier Subgroup `BSubgroup` and Elements of Order 39 -/

lemma zmod_val_one_of_ne_one {n : ℕ} [NeZero n] (h : n ≠ 1) : (1 : ZMod n).val = 1 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

lemma orderOf_pow_eq_of_coprime {G : Type*} [Group G] (x : G) {k : ℕ}
    (hk : Nat.Coprime k (orderOf x)) : orderOf (x ^ k) = orderOf x := by
  apply Nat.dvd_antisymm (orderOf_pow_dvd k)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hk
  have hdvd : orderOf ((x ^ k) ^ m) ∣ orderOf (x ^ k) := orderOf_pow_dvd m
  rwa [hm] at hdvd

lemma isConj_pow {G : Type*} [Group G] {a b : G} (h : IsConj a b) (m : ℕ) :
    IsConj (a ^ m) (b ^ m) := by
  rcases isConj_iff.mp h with ⟨g, rfl⟩
  exact isConj_iff.mpr ⟨g, by simp⟩

lemma conj_pow_iterate {G : Type*} [Group G] {g x : G} {k : ℕ}
    (h : g * x * g⁻¹ = x ^ k) : ∀ m : ℕ, g ^ m * x * (g ^ m)⁻¹ = x ^ (k ^ m)
  | 0 => by simp
  | m + 1 => by
    calc g ^ (m + 1) * x * (g ^ (m + 1))⁻¹
        = g ^ m * (g * x * g⁻¹) * (g ^ m)⁻¹ := by rw [pow_succ, mul_inv_rev]; group
    _ = g ^ m * (x ^ k) * (g ^ m)⁻¹ := by rw [h]
    _ = (g ^ m * x * (g ^ m)⁻¹) ^ k := by simp
    _ = (x ^ (k ^ m)) ^ k := by rw [conj_pow_iterate h m]
    _ = x ^ (k ^ (m + 1)) := by rw [← pow_mul, pow_succ]

/-- The multiplier subgroup `B_G(x) ≤ (ZMod (orderOf x))ˣ`. -/
def BSubgroup (G : Type*) [Group G] (x : G) [NeZero (orderOf x)] :
    Subgroup (ZMod (orderOf x))ˣ where
  carrier := {u : (ZMod (orderOf x))ˣ | IsConj x (x ^ (u : ZMod (orderOf x)).val)}
  one_mem' := by
    change IsConj x (x ^ ((1 : ZMod (orderOf x)).val))
    by_cases h1 : orderOf x = 1
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1; subst hx1; simp
    · rw [zmod_val_one_of_ne_one h1, pow_one]
  mul_mem' := by
    intro u v hu hv
    change IsConj x (x ^ (((u * v : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val))
    have hval : (((u * v : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) =
        ((u : ZMod (orderOf x)).val * (v : ZMod (orderOf x)).val) % orderOf x := by
      rw [Units.val_mul, ZMod.val_mul]
    rw [hval, pow_mod_orderOf, pow_mul]
    exact hv.trans (isConj_pow hu (v : ZMod (orderOf x)).val)
  inv_mem' := by
    intro u hu
    change IsConj x (x ^ (((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val))
    have h1 := isConj_pow hu (((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val)
    rw [← pow_mul,
      ← pow_mod_orderOf x ((u : ZMod (orderOf x)).val * ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val)] at h1
    have hmul : ((u : ZMod (orderOf x)).val * ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
        orderOf x = ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val := by
      rw [← ZMod.val_mul, ← Units.val_mul, mul_inv_cancel]
    rw [hmul] at h1
    by_cases ho1 : orderOf x = 1
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1; subst hx1; simp
    · rw [Units.val_one, zmod_val_one_of_ne_one ho1, pow_one] at h1
      exact h1.symm

lemma mul_inv_mem_BSubgroup_of_not_mem {G : Type*} [Group G] (x : G) [NeZero (orderOf x)]
    (hsr : IsSemiRationalElem G x) {u v : (ZMod (orderOf x))ˣ}
    (hu : u ∉ BSubgroup G x) (hv : v ∉ BSubgroup G x) :
    v * u⁻¹ ∈ BSubgroup G x := by
  rcases hsr with ⟨r, hr⟩
  have hru : IsConj (x ^ r) (x ^ (u : ZMod (orderOf x)).val) :=
    (hr _ (ZMod.val_coe_unit_coprime u)).resolve_left hu
  have hrv : IsConj (x ^ r) (x ^ (v : ZMod (orderOf x)).val) :=
    (hr _ (ZMod.val_coe_unit_coprime v)).resolve_left hv
  have hpow := isConj_pow (hru.symm.trans hrv) (((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val)
  rw [← pow_mul, ← pow_mul, ← pow_mod_orderOf x ((u : ZMod (orderOf x)).val * _),
      ← pow_mod_orderOf x ((v : ZMod (orderOf x)).val * _)] at hpow
  have hmul1 : ((u : ZMod (orderOf x)).val * ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
      orderOf x = ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val := by
    rw [← ZMod.val_mul, ← Units.val_mul, mul_inv_cancel]
  have hmul2 : ((v : ZMod (orderOf x)).val * ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
      orderOf x = (((v * u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) := by
    rw [Units.val_mul, ZMod.val_mul]
  rw [hmul1, hmul2] at hpow
  by_cases ho1 : orderOf x = 1
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1; subst hx1; change IsConj (1 : G) _; simp
  · rw [Units.val_one, zmod_val_one_of_ne_one ho1, pow_one] at hpow
    exact hpow

lemma sq_mem_BSubgroup {G : Type*} [Group G] (x : G) [NeZero (orderOf x)]
    (hsr : IsSemiRationalElem G x) (u : (ZMod (orderOf x))ˣ) :
    u ^ 2 ∈ BSubgroup G x := by
  by_cases hu : u ∈ BSubgroup G x
  · rw [sq]; exact (BSubgroup G x).mul_mem hu hu
  · by_contra hu2
    have hmem := mul_inv_mem_BSubgroup_of_not_mem x hsr hu hu2
    have heq : u ^ 2 * u⁻¹ = u := by simp only [sq]; group
    rw [heq] at hmem
    exact hu hmem

lemma card_units_le_two_mul_card_BSubgroup {G : Type*} [Group G] (x : G) [NeZero (orderOf x)]
    (hsr : IsSemiRationalElem G x) :
    Fintype.card (ZMod (orderOf x))ˣ ≤ 2 * Fintype.card (BSubgroup G x) := by
  by_cases htop : ∀ u : (ZMod (orderOf x))ˣ, u ∈ BSubgroup G x
  · have heq : Fintype.card (BSubgroup G x) = Fintype.card (ZMod (orderOf x))ˣ := by
      refine Fintype.card_congr ⟨fun u => u.1, fun u => ⟨u, htop u⟩,
        fun u => by cases u; rfl, fun _ => rfl⟩
    omega
  · push Not at htop
    rcases htop with ⟨u0, hu0⟩
    let f : (ZMod (orderOf x))ˣ → Bool × BSubgroup G x := fun u =>
      if h : u ∈ BSubgroup G x then (true, ⟨u, h⟩)
      else (false, ⟨u * u0⁻¹, mul_inv_mem_BSubgroup_of_not_mem x hsr hu0 h⟩)
    have hinj : Function.Injective f := by
      intro u v huv
      dsimp [f] at huv
      split_ifs at huv with hu hv hv
      · exact congrArg Subtype.val (Prod.mk.inj huv).2
      · exfalso; exact Bool.noConfusion (Prod.mk.inj huv).1
      · exfalso; exact Bool.noConfusion (Prod.mk.inj huv).1
      · exact mul_right_cancel (congrArg Subtype.val (Prod.mk.inj huv).2)
    simpa [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_injective f hinj

/-- Any finite semi-rational group containing an element of order `13` has an element of order `6`
and conjugates every order-`13` element `x` to `x ^ 3` (since `3 = 4 ^ 2 (mod 13)`). -/
lemma order13_conj_pow3_of_semiRational {G : Type*} [Group G] [Fintype G]
    {x : G} (hx : orderOf x = 13) (hsr : IsSemiRationalElem G x) :
    IsConj x (x ^ 3) := by
  let u4 : (ZMod (orderOf x))ˣ := ZMod.unitOfCoprime 4 (by rw [hx]; decide)
  have hmem : u4 ^ 2 ∈ BSubgroup G x := sq_mem_BSubgroup x hsr u4
  have hval : (((u4 ^ 2 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) = 3 := by
    have h1 : (((u4 ^ 2 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) =
        ((u4 : ZMod (orderOf x)).val * (u4 : ZMod (orderOf x)).val) % orderOf x := by
      rw [sq, Units.val_mul, ZMod.val_mul]
    have hu4 : (u4 : ZMod (orderOf x)).val = 4 := by
      change (((4 : ℕ) : ZMod (orderOf x))).val = 4
      rw [ZMod.val_natCast, hx]
    rw [h1, hu4, hx]
  change IsConj x (x ^ _) at hmem
  rwa [hval] at hmem

lemma hasGKEdge_2_3_of_order13_semiRational {G : Type*} [Group G] [Fintype G]
    {x : G} (hx : orderOf x = 13) (hsr : IsSemiRationalElem G x) :
    HasGKEdge G 2 3 := by
  let u2 : (ZMod (orderOf x))ˣ := ZMod.unitOfCoprime 2 (by rw [hx]; decide)
  have hmem : u2 ^ 2 ∈ BSubgroup G x := sq_mem_BSubgroup x hsr u2
  have hval : (((u2 ^ 2 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) = 4 := by
    have h1 : (((u2 ^ 2 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) =
        ((u2 : ZMod (orderOf x)).val * (u2 : ZMod (orderOf x)).val) % orderOf x := by
      rw [sq, Units.val_mul, ZMod.val_mul]
    have hu2 : (u2 : ZMod (orderOf x)).val = 2 := by
      change (((2 : ℕ) : ZMod (orderOf x))).val = 2
      rw [ZMod.val_natCast, hx]
    rw [h1, hu2, hx]
  change IsConj x (x ^ _) at hmem
  rw [hval] at hmem
  rcases isConj_iff.mp hmem with ⟨g, hg⟩
  have hmod : 1 % 13 = 4 ^ orderOf g % 13 := by
    have hi := conj_pow_iterate hg (orderOf g)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hi
    have hm := pow_inj_mod.mp ((pow_one x).trans hi)
    rwa [hx] at hm
  have h2 : 2 ∣ orderOf g := by
    by_contra hodd
    have h6 : ∀ q : ℕ, 4 ^ (2 * q + 1) % 13 = 4 ∨ 4 ^ (2 * q + 1) % 13 = 10 ∨
        4 ^ (2 * q + 1) % 13 = 12 := by
      intro q
      induction q with
      | zero => decide
      | succ q ih =>
        have hstep : 4 ^ (2 * (q + 1) + 1) % 13 =
            ((4 ^ 2 % 13) * (4 ^ (2 * q + 1) % 13)) % 13 := by
          rw [show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega, pow_add]
          exact Nat.mul_mod (4 ^ 2) (4 ^ (2 * q + 1)) 13
        rw [hstep]; rcases ih with h | h | h <;> rw [h] <;> decide
    rw [show orderOf g = 2 * (orderOf g / 2) + 1 by omega] at hmod
    rcases h6 (orderOf g / 2) with h | h | h <;> omega
  have h3 : 3 ∣ orderOf g := by
    by_contra hnd3
    have hpow3 : ∀ q : ℕ, 4 ^ (3 * q) % 13 = 1 ∨ 4 ^ (3 * q) % 13 = 12 := by
      intro q
      induction q with
      | zero => decide
      | succ q ih =>
        have hstep : 4 ^ (3 * (q + 1)) % 13 =
            ((4 ^ 3 % 13) * (4 ^ (3 * q) % 13)) % 13 := by
          rw [show 3 * (q + 1) = 3 + 3 * q by omega, pow_add]
          exact Nat.mul_mod (4 ^ 3) (4 ^ (3 * q)) 13
        rw [hstep]; rcases ih with h | h <;> rw [h] <;> decide
    have hrem : orderOf g % 3 = 1 ∨ orderOf g % 3 = 2 := by omega
    rcases hrem with hr1 | hr2
    · rw [show orderOf g = 3 * (orderOf g / 3) + 1 by omega, pow_add, pow_one, Nat.mul_mod] at hmod
      rcases hpow3 (orderOf g / 3) with h | h <;> rw [h] at hmod <;> omega
    · rw [show orderOf g = 3 * (orderOf g / 3) + 2 by omega, pow_add, Nat.mul_mod] at hmod
      rcases hpow3 (orderOf g / 3) with h | h <;> rw [h] at hmod <;> omega
  have hdvd6 : 6 ∣ orderOf g :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
  exact ⟨by omega, g ^ (orderOf g / 6), orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd6⟩

lemma odd_orderOf_of_commute_order13 {G : Type*} [Group G] [Fintype G]
    (hno26 : ¬ HasGKEdge G 2 13) {x g : G} (hx : orderOf x = 13) (hcomm : Commute g x) :
    Odd (orderOf g) := by
  rw [Nat.odd_iff]
  by_contra heven
  have h2 : 2 ∣ orderOf g := by omega
  let s : G := g ^ (orderOf g / 2)
  have hs : orderOf s = 2 := orderOf_pow_orderOf_div (orderOf_pos g).ne' h2
  apply hno26
  refine ⟨by omega, s * x, ?_⟩
  rw [(hcomm.pow_left _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hs, hx]; decide), hs, hx]

lemma exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ∃ a k : ℕ, Nat.Coprime p k ∧ m = p ^ a * k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hd : p ∣ m
    · rcases hd with ⟨c, rfl⟩
      have hc_pos : 0 < c := by nlinarith [hp.two_le]
      have hc_lt : c < p * c := by nlinarith [hp.two_le]
      obtain ⟨a, k, hcop, hck⟩ := ih c hc_lt hc_pos
      refine ⟨a + 1, k, hcop, ?_⟩
      rw [hck, pow_succ']; ring
    · exact ⟨0, m, hp.coprime_iff_not_dvd.mpr hd, by simp⟩

lemma exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) : ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  obtain ⟨a, m, hcop, hm⟩ := exists_prime_pow_mul_coprime (by decide : Nat.Prime 2) n hn
  exact ⟨a, m, Nat.coprime_two_left.mp hcop, hm⟩

lemma zmod39_units_card : Fintype.card (ZMod 39)ˣ = 24 := by decide
lemma zmod13_units_card : Fintype.card (ZMod 13)ˣ = 12 := by decide

def unitsMap39To13 : (ZMod 39)ˣ →* (ZMod 13)ˣ :=
  Units.map (ZMod.castHom (by decide : 13 ∣ 39) (ZMod 13)).toMonoidHom

lemma unitsMap39To13_ker (u : (ZMod 39)ˣ) (h : unitsMap39To13 u = 1) :
    u = 1 ∨ (u : ZMod 39).val = 14 := by
  revert u h; decide

/-- **Semi-rational elements of order 39**:
In a finite group `G` with `¬ HasGKEdge G 2 13`, if `orderOf z = 39` and `IsSemiRationalElem G z`,
then:
1. `Fintype.card (BSubgroup G z) = 12`,
2. `x = z ^ 3` (of order `13`) is rational in `G`,
3. there exists a `2`-element `t ∈ N_G(⟨z⟩)` of exact `orderOf t = 4` with `t * x * t⁻¹ = x ^ 5`,
4. there exists a `3`-element `u ∈ C_G(z ^ 13)` (in fact `u ∈ N_G(⟨z⟩)`) with `u * x * u⁻¹ = x ^ 3`,
5. there exists `g ∈ N_G(⟨z⟩)` with `12 ∣ orderOf g` and `g * x * g⁻¹ = x ^ 2`. -/
lemma order39_rigidity {G : Type*} [Group G] [Fintype G]
    (hno26 : ¬ HasGKEdge G 2 13) {z : G} (hz : orderOf z = 39)
    (hsr : IsSemiRationalElem G z) :
    Fintype.card (BSubgroup G z) = 12 ∧
    (∀ k : ℕ, Nat.Coprime k 13 → IsConj (z ^ 3) ((z ^ 3) ^ k)) ∧
    (∃ t : G, (∃ a : ℕ, t ^ (2 ^ a) = 1) ∧ orderOf t = 4 ∧
      t ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧ t * (z ^ 3) * t⁻¹ = (z ^ 3) ^ 5) ∧
    (∃ u : G, (∃ b : ℕ, u ^ (3 ^ b) = 1) ∧ Commute u (z ^ 13) ∧
      u ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧ u * (z ^ 3) * u⁻¹ = (z ^ 3) ^ 3) ∧
    (∃ g : G, 12 ∣ orderOf g ∧ g ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧
      g * (z ^ 3) * g⁻¹ = (z ^ 3) ^ 2) := by
  let x : G := z ^ 3
  let y : G := z ^ 13
  have hx : orderOf x = 13 := by
    dsimp [x]; rw [orderOf_pow_of_dvd (by omega : 3 ≠ 0) (by rw [hz]; decide), hz]
  have hy : orderOf y = 3 := by
    dsimp [y]; rw [orderOf_pow_of_dvd (by omega : 13 ≠ 0) (by rw [hz]; decide), hz]
  have hz39 : z ^ 39 = 1 := hz ▸ pow_orderOf_eq_one z
  have hy3 : y ^ 3 = 1 := hy ▸ pow_orderOf_eq_one y
  have hno14 : ∀ u : (ZMod (orderOf z))ˣ, u ∈ BSubgroup G z → (u : ZMod (orderOf z)).val ≠ 14 := by
    intro u hu hval14
    change IsConj z (z ^ (u : ZMod (orderOf z)).val) at hu
    rw [hval14] at hu
    rcases isConj_iff.mp hu with ⟨g, hg⟩
    have hgx : g * x * g⁻¹ = x := by
      dsimp [x]
      calc g * z ^ 3 * g⁻¹ = (g * z * g⁻¹) ^ 3 := map_pow (MulAut.conj g) z 3
      _ = (z ^ 14) ^ 3 := by rw [hg]
      _ = z ^ 39 * z ^ 3 := by rw [← pow_mul, show (14 * 3 : ℕ) = 39 + 3 by rfl, pow_add]
      _ = z ^ 3 := by rw [hz39, one_mul]
    have hcomm_gx : Commute g x := by
      rw [commute_iff_eq]; calc g * x = (g * x * g⁻¹) * g := by group
      _ = x * g := by rw [hgx]
    have hodd_g : Odd (orderOf g) := odd_orderOf_of_commute_order13 hno26 hx hcomm_gx
    have hgy : g * y * g⁻¹ = y ^ 2 := by
      dsimp [y]
      calc g * z ^ 13 * g⁻¹ = (g * z * g⁻¹) ^ 13 := map_pow (MulAut.conj g) z 13
      _ = (z ^ 14) ^ 13 := by rw [hg]
      _ = (z ^ 39) ^ 4 * (z ^ 13) ^ 2 := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      _ = (z ^ 13) ^ 2 := by rw [hz39, one_pow, one_mul]
    have hgy2 : g ^ 2 * y * (g ^ 2)⁻¹ = y := by
      calc g ^ 2 * y * (g ^ 2)⁻¹ = y ^ (2 ^ 2) := conj_pow_iterate hgy 2
      _ = y ^ 3 * y := by rw [show (2 ^ 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
      _ = y := by rw [hy3, one_mul]
    have heven_y : ∀ q : ℕ, g ^ (2 * q) * y * (g ^ (2 * q))⁻¹ = y := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        calc g ^ (2 * (q + 1)) * y * (g ^ (2 * (q + 1)))⁻¹
            = g ^ 2 * (g ^ (2 * q) * y * (g ^ (2 * q))⁻¹) * (g ^ 2)⁻¹ := by
                rw [show 2 * (q + 1) = 2 + 2 * q by omega, pow_add]; group
        _ = g ^ 2 * y * (g ^ 2)⁻¹ := by rw [ih]
        _ = y := hgy2
    rcases hodd_g with ⟨q, hq⟩
    have h1 : y = y ^ 2 := by
      calc y = g ^ (orderOf g) * y * (g ^ (orderOf g))⁻¹ := by rw [pow_orderOf_eq_one]; simp
      _ = g * (g ^ (2 * q) * y * (g ^ (2 * q))⁻¹) * g⁻¹ := by
            rw [hq, show 2 * q + 1 = 1 + 2 * q by omega, pow_add, pow_one]; group
      _ = g * y * g⁻¹ := by rw [heven_y q]
      _ = y ^ 2 := hgy
    have hy1 : y = 1 := by
      calc y = y⁻¹ * y ^ 2 := by simp only [sq]; group
      _ = y⁻¹ * y := by rw [← h1]
      _ = 1 := inv_mul_cancel y
    rw [hy1, orderOf_one] at hy; omega
  let e39 : (ZMod (orderOf z))ˣ ≃* (ZMod 39)ˣ :=
    Units.mapEquiv (ZMod.ringEquivCongr hz).toMulEquiv
  let phi : BSubgroup G z →* (ZMod 13)ˣ :=
    unitsMap39To13.comp ((e39.toMonoidHom).comp (BSubgroup G z).subtype)
  have hphi_inj : Function.Injective phi := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro b hb
    rw [MonoidHom.mem_ker] at hb
    dsimp [phi] at hb
    rcases unitsMap39To13_ker (e39 b.1) hb with he1 | he14
    · exact Subtype.ext (e39.injective (he1.trans e39.map_one.symm))
    · exfalso
      have hval_eq : (b.1 : ZMod (orderOf z)).val = ((e39 b.1) : ZMod 39).val :=
        (ZMod.ringEquivCongr_val hz (b.1 : ZMod (orderOf z))).symm
      exact hno14 b.1 b.2 (hval_eq.trans he14)
  have hle12 : Fintype.card (BSubgroup G z) ≤ 12 :=
    (Fintype.card_le_of_injective phi hphi_inj).trans_eq zmod13_units_card
  have hge12 : 12 ≤ Fintype.card (BSubgroup G z) := by
    have h24 : Fintype.card (ZMod (orderOf z))ˣ = 24 := by
      rw [Fintype.card_congr e39.toEquiv, zmod39_units_card]
    have hbound := card_units_le_two_mul_card_BSubgroup z hsr
    omega
  have hcard12 : Fintype.card (BSubgroup G z) = 12 := by omega
  have hphi_bij : Function.Bijective phi :=
    (Fintype.bijective_iff_injective_and_card phi).mpr
      ⟨hphi_inj, hcard12.trans zmod13_units_card.symm⟩
  have hphi_val : ∀ b : BSubgroup G z,
      ((phi b : (ZMod 13)ˣ) : ZMod 13).val = (b.1 : ZMod (orderOf z)).val % 13 := by
    intro b
    have hcast : ∀ u : (ZMod 39)ˣ,
        ((unitsMap39To13 u : (ZMod 13)ˣ) : ZMod 13).val = (u : ZMod 39).val % 13 := by decide
    have hv : ((e39 b.1) : ZMod 39).val = (b.1 : ZMod (orderOf z)).val :=
      ZMod.ringEquivCongr_val hz (b.1 : ZMod (orderOf z))
    exact (hcast (e39 b.1)).trans (by rw [hv])
  -- Helper extracting `g ∈ N_G(⟨z⟩)` realizing `g * x * g⁻¹ = x ^ k` for any `k` coprime to `13`:
  have h_extract : ∀ (k : ℕ) (hk : Nat.Coprime k 13),
      ∃ g : G, g ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧ g * x * g⁻¹ = x ^ k := by
    intro k hk
    let uk : (ZMod 13)ˣ := ZMod.unitOfCoprime k hk
    obtain ⟨b, hb⟩ := hphi_bij.2 uk
    rcases isConj_iff.mp b.2 with ⟨g, hg⟩
    let kv : ℕ := (b.1 : ZMod (orderOf z)).val
    have hkv_mod13 : kv % 13 = k % 13 := by
      dsimp [kv]; rw [← hphi_val b, hb]
      change (((k : ℕ) : ZMod 13)).val = k % 13; rw [ZMod.val_natCast]
    have hgxk : g * x * g⁻¹ = x ^ k := by
      dsimp [x]
      calc g * z ^ 3 * g⁻¹ = (g * z * g⁻¹) ^ 3 := map_pow (MulAut.conj g) z 3
      _ = (z ^ kv) ^ 3 := by rw [hg]
      _ = (z ^ 3) ^ kv := by rw [← pow_mul, mul_comm, pow_mul]
      _ = x ^ (kv % orderOf x) := (pow_mod_orderOf x kv).symm
      _ = x ^ (k % orderOf x) := by rw [hx, hkv_mod13]
      _ = x ^ k := pow_mod_orderOf x k
    have hg_norm : g ∈ Subgroup.normalizer (Subgroup.zpowers z) := by
      refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers z : Set G)) ?_
      rintro w ⟨m, rfl⟩
      refine ⟨m * (kv : ℤ), ?_⟩
      dsimp only [kv]
      calc z ^ (m * ((b.1 : ZMod (orderOf z)).val : ℤ))
          = (z ^ ((b.1 : ZMod (orderOf z)).val : ℤ)) ^ m := by rw [mul_comm, zpow_mul]
        _ = (z ^ (b.1 : ZMod (orderOf z)).val) ^ m := by rw [zpow_natCast]
        _ = (g * z * g⁻¹) ^ m := by rw [← hg]
        _ = g * z ^ m * g⁻¹ := (map_zpow (MulAut.conj g) z m).symm
    exact ⟨g, hg_norm, hgxk⟩
  have hrat_x : ∀ k : ℕ, Nat.Coprime k 13 → IsConj x (x ^ k) := by
    intro k hk; obtain ⟨g, _, hgxk⟩ := h_extract k hk; exact isConj_iff.mpr ⟨g, hgxk⟩
  -- Extract order-4 2-element `t`:
  obtain ⟨g5, hg5_norm, hg5_x⟩ := h_extract 5 (by decide)
  obtain ⟨a, m, hodd_m, hog5⟩ := exists_two_pow_mul_odd (orderOf g5) (orderOf_pos g5)
  let t0 : G := g5 ^ m
  have ht0_2pow : t0 ^ (2 ^ a) = 1 := by
    dsimp [t0]; rw [← pow_mul, mul_comm m (2 ^ a), ← hog5, pow_orderOf_eq_one]
  have ht0_norm : t0 ∈ Subgroup.normalizer (Subgroup.zpowers z) := pow_mem hg5_norm m
  have ht0_x : t0 * x * t0⁻¹ = x ^ (5 ^ m) := conj_pow_iterate hg5_x m
  have h5odd : 5 ^ m % 13 = 5 ∨ 5 ^ m % 13 = 8 := by
    have h5pow : ∀ q : ℕ, 5 ^ (2 * q + 1) % 13 = 5 ∨ 5 ^ (2 * q + 1) % 13 = 8 := by
      intro q
      induction q with
      | zero => decide
      | succ q ih =>
        have hstep : 5 ^ (2 * (q + 1) + 1) % 13 =
            ((5 ^ 2 % 13) * (5 ^ (2 * q + 1) % 13)) % 13 := by
          rw [show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega, pow_add]
          exact Nat.mul_mod (5 ^ 2) (5 ^ (2 * q + 1)) 13
        rw [hstep]; rcases ih with h | h <;> rw [h] <;> decide
    rcases hodd_m with ⟨q, hq⟩; rw [hq]; exact h5pow q
  let t : G := if 5 ^ m % 13 = 5 then t0 else t0 ^ 3
  have ht_2pow : t ^ (2 ^ a) = 1 := by
    dsimp [t]; split_ifs
    · exact ht0_2pow
    · rw [← pow_mul, mul_comm 3 (2 ^ a), pow_mul, ht0_2pow, one_pow]
  have ht_norm : t ∈ Subgroup.normalizer (Subgroup.zpowers z) := by
    dsimp [t]; split_ifs; exact ht0_norm; exact pow_mem ht0_norm 3
  have ht_x5 : t * x * t⁻¹ = x ^ 5 := by
    dsimp [t]; split_ifs with h5
    · rw [ht0_x, ← pow_mod_orderOf x (5 ^ m), hx, h5]
    · have h8 : 5 ^ m % 13 = 8 := h5odd.resolve_left h5
      have ht0_8 : t0 * x * t0⁻¹ = x ^ 8 := by rw [ht0_x, ← pow_mod_orderOf x (5 ^ m), hx, h8]
      rw [conj_pow_iterate ht0_8 3, ← pow_mod_orderOf x (8 ^ 3), hx]; rfl
  have ht4_eq1 : t ^ 4 = 1 := by
    have ht4_x : t ^ 4 * x * (t ^ 4)⁻¹ = x := by
      rw [conj_pow_iterate ht_x5 4, ← pow_mod_orderOf x (5 ^ 4), hx]; exact pow_one x
    have hcomm_t4 : Commute (t ^ 4) x := by
      rw [commute_iff_eq]; calc t ^ 4 * x = (t ^ 4 * x * (t ^ 4)⁻¹) * t ^ 4 := by group
      _ = x * t ^ 4 := by rw [ht4_x]
    have hodd_t4 := odd_orderOf_of_commute_order13 hno26 hx hcomm_t4
    have hdvd_2a : orderOf (t ^ 4) ∣ 2 ^ a := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, mul_comm 4 (2 ^ a), pow_mul, ht_2pow, one_pow]
    have hcop : Nat.Coprime (orderOf (t ^ 4)) (2 ^ a) :=
      (Nat.coprime_two_right.mpr hodd_t4).pow_right a
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd_2a)
  have ht2_ne1 : t ^ 2 ≠ 1 := by
    intro ht2
    have hi2 := conj_pow_iterate ht_x5 2
    rw [ht2, one_mul, inv_one, mul_one] at hi2
    have hmod := pow_inj_mod.mp ((pow_one x).trans hi2)
    rw [hx] at hmod; omega
  have ht_ord4 : orderOf t = 4 := by
    have hd4 : orderOf t ∣ 4 := orderOf_dvd_of_pow_eq_one ht4_eq1
    have hle4 : orderOf t ≤ 4 := Nat.le_of_dvd (by omega) hd4
    have hpos : 0 < orderOf t := orderOf_pos t
    by_contra hne4
    have hd2 : orderOf t ∣ 2 := by
      rcases (show orderOf t = 1 ∨ orderOf t = 2 ∨ orderOf t = 3 by omega) with h1 | h2 | h3
      · rw [h1]; exact one_dvd 2
      · rw [h2]
      · rw [h3] at hd4; exact absurd hd4 (by decide)
    exact ht2_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
  -- Extract 3-element `u ∈ C_G(y) ∩ N_G(⟨z⟩)` with `u * x * u⁻¹ = x ^ 3`:
  obtain ⟨g3, hg3_norm, hg3_x⟩ := h_extract 3 (by decide)
  obtain ⟨b, k3, hcop3, hog3⟩ := exists_prime_pow_mul_coprime (by decide : Nat.Prime 3) (orderOf g3) (orderOf_pos g3)
  let u0 : G := g3 ^ k3
  have hu0_3pow : u0 ^ (3 ^ b) = 1 := by
    dsimp [u0]; rw [← pow_mul, mul_comm k3 (3 ^ b), ← hog3, pow_orderOf_eq_one]
  have hu0_norm : u0 ∈ Subgroup.normalizer (Subgroup.zpowers z) := pow_mem hg3_norm k3
  have hu0_x : u0 * x * u0⁻¹ = x ^ (3 ^ k3) := conj_pow_iterate hg3_x k3
  have h3k3 : 3 ^ k3 % 13 = 3 ∨ 3 ^ k3 % 13 = 9 := by
    have h3mod : ∀ r : ℕ, 3 ^ (3 * r) % 13 = 1 := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
        rw [show 3 * (r + 1) = 3 + 3 * r by omega, pow_add, Nat.mul_mod, ih]; decide
    have hnd3 : ¬ (3 ∣ k3) := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop3
    have hrem : k3 % 3 = 1 ∨ k3 % 3 = 2 := by omega
    rcases hrem with r1 | r2
    · left
      rw [show k3 = 3 * (k3 / 3) + 1 by omega, pow_add, pow_one, Nat.mul_mod, h3mod (k3 / 3)]
    · right
      rw [show k3 = 3 * (k3 / 3) + 2 by omega, pow_add, Nat.mul_mod, h3mod (k3 / 3)]; decide
  let u : G := if 3 ^ k3 % 13 = 3 then u0 else u0 ^ 2
  have hu_3pow : u ^ (3 ^ b) = 1 := by
    dsimp [u]; split_ifs
    · exact hu0_3pow
    · rw [← pow_mul, mul_comm 2 (3 ^ b), pow_mul, hu0_3pow, one_pow]
  have hu_norm : u ∈ Subgroup.normalizer (Subgroup.zpowers z) := by
    dsimp [u]; split_ifs; exact hu0_norm; exact pow_mem hu0_norm 2
  have hu_x3 : u * x * u⁻¹ = x ^ 3 := by
    dsimp [u]; split_ifs with h3
    · rw [hu0_x, ← pow_mod_orderOf x (3 ^ k3), hx, h3]
    · have h9 : 3 ^ k3 % 13 = 9 := h3k3.resolve_left h3
      have hu0_9 : u0 * x * u0⁻¹ = x ^ 9 := by rw [hu0_x, ← pow_mod_orderOf x (3 ^ k3), hx, h9]
      rw [conj_pow_iterate hu0_9 2, ← pow_mod_orderOf x (9 ^ 2), hx]; rfl
  have hu_comm_y : Commute u y := by
    have hu_z : u * z * u⁻¹ ∈ Subgroup.zpowers z :=
      (Subgroup.mem_normalizer_iff.mp hu_norm z).mp (Subgroup.mem_zpowers z)
    rcases Subgroup.mem_zpowers_iff.mp hu_z with ⟨m0, hm0⟩
    have hu_y_mem : u * y * u⁻¹ ∈ Subgroup.zpowers y := by
      refine ⟨m0, ?_⟩
      dsimp [y]
      calc (z ^ 13) ^ m0 = (z ^ m0) ^ 13 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = (u * z * u⁻¹) ^ 13 := by rw [hm0]
      _ = u * z ^ 13 * u⁻¹ := by simp
    have huy_ne1 : u * y * u⁻¹ ≠ 1 := by
      intro h1
      have hy1 : y = 1 := by
        calc y = u⁻¹ * (u * y * u⁻¹) * u := by group
        _ = 1 := by rw [h1]; group
      rw [hy1, orderOf_one] at hy; omega
    have huy : u * y * u⁻¹ = y := by
      rcases mem_zpowers_of_orderOf_three hy hu_y_mem with h1 | hsame | hsq
      · exact (huy_ne1 h1).elim
      · exact hsame
      · exfalso
        have hstep2 : u ^ 2 * y * (u ^ 2)⁻¹ = y := by
          calc u ^ 2 * y * (u ^ 2)⁻¹ = y ^ (2 ^ 2) := conj_pow_iterate hsq 2
          _ = y ^ 3 * y := by rw [show (2 ^ 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]
          _ = y := by rw [hy3, one_mul]
        have heven : ∀ q : ℕ, u ^ (2 * q) * y * (u ^ (2 * q))⁻¹ = y := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            calc u ^ (2 * (q + 1)) * y * (u ^ (2 * (q + 1)))⁻¹
                = u ^ 2 * (u ^ (2 * q) * y * (u ^ (2 * q))⁻¹) * (u ^ 2)⁻¹ := by
                    rw [show 2 * (q + 1) = 2 + 2 * q by omega, pow_add]; group
            _ = u ^ 2 * y * (u ^ 2)⁻¹ := by rw [ih]
            _ = y := hstep2
        have hodd_3b : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
        rcases hodd_3b with ⟨q, hq⟩
        have h1 : y = y ^ 2 := by
          calc y = u ^ (3 ^ b) * y * (u ^ (3 ^ b))⁻¹ := by rw [hu_3pow]; simp
          _ = u * (u ^ (2 * q) * y * (u ^ (2 * q))⁻¹) * u⁻¹ := by
                rw [hq, show 2 * q + 1 = 1 + 2 * q by omega, pow_add, pow_one]; group
          _ = u * y * u⁻¹ := by rw [heven q]
          _ = y ^ 2 := hsq
        have hy1 : y = 1 := by
          calc y = y⁻¹ * y ^ 2 := by simp only [sq]; group
          _ = y⁻¹ * y := by rw [← h1]
          _ = 1 := inv_mul_cancel y
        rw [hy1, orderOf_one] at hy; omega
    rw [commute_iff_eq]
    calc u * y = (u * y * u⁻¹) * u := by group
    _ = y * u := by rw [huy]
  -- Extract element `g ∈ N_G(⟨z⟩)` of order divisible by `12` with `g * x * g⁻¹ = x ^ 2`:
  obtain ⟨g2, hg2_norm, hg2_x⟩ := h_extract 2 (by decide)
  have h12_dvd : 12 ∣ orderOf g2 := by
    have hi := conj_pow_iterate hg2_x (orderOf g2)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hi
    have hmod : 1 % 13 = 2 ^ orderOf g2 % 13 := by
      have hm := pow_inj_mod.mp ((pow_one x).trans hi); rwa [hx] at hm
    have hpow12 : ∀ r : ℕ, 2 ^ (12 * r) % 13 = 1 := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
        rw [show 12 * (r + 1) = 12 + 12 * r by omega, pow_add, Nat.mul_mod, ih]; decide
    have hdiv : orderOf g2 % 12 = 0 := by
      have heq : orderOf g2 = 12 * (orderOf g2 / 12) + orderOf g2 % 12 := (Nat.div_add_mod _ 12).symm
      rw [heq, pow_add, Nat.mul_mod, hpow12 (orderOf g2 / 12)] at hmod
      have hlt : orderOf g2 % 12 < 12 := Nat.mod_lt _ (by omega)
      interval_cases h : orderOf g2 % 12 <;> norm_num [h] at hmod; rfl
    exact Nat.dvd_of_mod_eq_zero hdiv
  exact ⟨hcard12, hrat_x, ⟨t, ⟨a, ht_2pow⟩, ht_ord4, ht_norm, ht_x5⟩,
    ⟨u, ⟨b, hu_3pow⟩, hu_comm_y, hu_norm, hu_x3⟩, ⟨g2, h12_dvd, hg2_norm, hg2_x⟩⟩

end GK2313Solvable
