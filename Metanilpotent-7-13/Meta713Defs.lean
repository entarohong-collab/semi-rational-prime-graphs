import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

set_option maxHeartbeats 400000

/-!
# Definitions, Direct Products, and Graphs

This module contains the definitions needed for the Gruenberg-Kegel (prime) graphs `(y*)`, `(z*)` and
the N-prime graphs `[y*]`, `[z*]` of metanilpotent uniformly semi-rational (USR) groups from:
- A. Jindal and S. Maheshwary, *Prime and N-Prime graphs of solvable uniformly semi-rational
  groups*, arXiv:2607.18880v1 (2026), Theorem 4.1, Remark 4.2, Figure 1,
  Theorem 6.2, and Figure 2.

Contents:
1. Rational, semi-rational (natural and integer exponent), uniformly semi-rational (`USR`), and
   metanilpotent groups, together with quotient inheritance and direct-product closure theorems
   (`IsRational.prod_isUniformlySemiRational` and `IsMetanilpotent.prod`).
2. The multiplier subgroup `BSubgroup G x ≤ (ZMod (orderOf x))ˣ`, its index-`≤ 2` coset bound, the
   square-membership law `u ^ 2 ∈ BSubgroup G x`, and iterated conjugation `conj_pow_iterate`.
3. Both the undirected prime graphs `HasGKGraph_yStar` ($K_4$ on `{2, 3, 7, 13}`) and
   `HasGKGraph_zStar` ($K_5$ on `{2, 3, 5, 7, 13}`) and the directed N-prime graphs
   `HasNPrimeGraph_yStar_figure` (the 11 arcs drawn in Figure 2 for `[y*]`),
   `HasNPrimeGraph_yStar_complete` (12-arc complete bidirectional digraph $K_4^{\leftrightarrow}$
   corresponding to `(y*)`), and `HasNPrimeGraph_zStar` ($K_5^{\leftrightarrow}$
   on `{2, 3, 5, 7, 13}`).
-/

namespace Meta713SR

open scoped Classical
open Subgroup QuotientGroup

/-! ## Section 1: Rational, Semi-Rational, USR, and Metanilpotent Groups -/

/-- An element `x` of a group `G` is rational if every generator `x ^ k` (`gcd(k, orderOf x) = 1`)
is conjugate to `x` in `G`. -/
def IsRationalElem (G : Type*) [Group G] (x : G) : Prop :=
  ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k)

/-- A group `G` is rational if every element of `G` is rational. -/
def IsRational (G : Type*) [Group G] : Prop :=
  ∀ x : G, IsRationalElem G x

/-- An element `x` of a group `G` is semi-rational (with natural exponent witness `r`) if every
generator `x ^ k` (`gcd(k, orderOf x) = 1`) is conjugate in `G` to `x` or `x ^ r`. -/
def IsSemiRationalElem (G : Type*) [Group G] (x : G) : Prop :=
  ∃ r : ℕ, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ r) (x ^ k)

/-- Integer-exponent formulation of element semi-rationality (`x ^ (r : ℤ)`). -/
def IsSemiRationalElemInt (G : Type*) [Group G] (x : G) : Prop :=
  ∃ r : ℤ, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ r) (x ^ k)

/-- On any finite group `G`, natural-exponent and integer-exponent semi-rationality coincide. -/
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

lemma IsRational.isSemiRational {G : Type*} [Group G] (h : IsRational G) :
    IsSemiRational G :=
  fun x => ⟨1, fun k hk => Or.inl (h x k hk)⟩

/-- A group `G` is uniformly semi-rational (USR) if there exists
a single integer `m` coprime to `Monoid.exponent G` such that for every `x : G` and every `k : ℕ`
coprime to `orderOf x`, `x ^ k` is conjugate in `G` to `x` or `x ^ m`. -/
def IsUniformlySemiRational (G : Type*) [Group G] : Prop :=
  ∃ m : ℤ, Int.gcd m (Monoid.exponent G) = 1 ∧
    ∀ x : G, ∀ k : ℕ, Nat.Coprime k (orderOf x) → IsConj x (x ^ k) ∨ IsConj (x ^ m) (x ^ k)

/-- Unrestricted uniform semi-rationality (without the coprimality condition on `m`). -/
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

/-- Direct-product closure (Chahal-Maheshwary / Jindal-Maheshwary §4): if `R` is a finite rational
group and `S` is `m`-semi-rational for a natural multiplier `m` coprime to both `Monoid.exponent R`
and `Monoid.exponent S`, then `R × S` is `m`-uniformly semi-rational. -/
lemma IsRational.prod_isUniformlySemiRational {R S : Type*} [Group R] [Fintype R]
    [Group S] [Fintype S] (hR : IsRational R) (m : ℕ)
    (hmR : Nat.Coprime m (Monoid.exponent R)) (hmS : Nat.Coprime m (Monoid.exponent S))
    (hS : ∀ y : S, ∀ k : ℕ, Nat.Coprime k (orderOf y) →
      IsConj y (y ^ k) ∨ IsConj (y ^ m) (y ^ k)) :
    IsUniformlySemiRational (R × S) := by
  have hexp_dvd : Monoid.exponent (R × S) ∣ Monoid.exponent R * Monoid.exponent S := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro p
    apply Prod.ext
    · change p.1 ^ (Monoid.exponent R * Monoid.exponent S) = 1
      rw [pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    · change p.2 ^ (Monoid.exponent R * Monoid.exponent S) = 1
      rw [mul_comm, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
  have hcop_prod : Nat.Coprime m (Monoid.exponent (R × S)) :=
    (hmR.mul_right hmS).coprime_dvd_right hexp_dvd
  refine ⟨(m : ℤ), ?_, ?_⟩
  · change Nat.gcd m (Monoid.exponent (R × S)) = 1
    exact hcop_prod.gcd_eq_one
  · intro p k hk
    rw [zpow_natCast]
    have hkx : Nat.Coprime k (orderOf p.1) :=
      hk.coprime_dvd_right (by rw [Prod.orderOf]; exact Nat.dvd_lcm_left _ _)
    have hky : Nat.Coprime k (orderOf p.2) :=
      hk.coprime_dvd_right (by rw [Prod.orderOf]; exact Nat.dvd_lcm_right _ _)
    have hmx : Nat.Coprime m (orderOf p.1) :=
      hmR.coprime_dvd_right (Monoid.order_dvd_exponent p.1)
    rcases hS p.2 k hky with hy1 | hym
    · left
      rcases isConj_iff.mp (hR p.1 k hkx) with ⟨r, hr⟩
      rcases isConj_iff.mp hy1 with ⟨s, hs⟩
      exact isConj_iff.mpr ⟨(r, s), Prod.ext hr hs⟩
    · right
      have hx_mk : IsConj (p.1 ^ m) (p.1 ^ k) :=
        (hR p.1 m hmx).symm.trans (hR p.1 k hkx)
      rcases isConj_iff.mp hx_mk with ⟨r, hr⟩
      rcases isConj_iff.mp hym with ⟨s, hs⟩
      exact isConj_iff.mpr ⟨(r, s), Prod.ext hr hs⟩

/-- A group `G` is metanilpotent if it admits a normal nilpotent subgroup `N` with nilpotent
quotient `G ⧸ N`. -/
def IsMetanilpotent (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N)

/-- Group homomorphisms preserve `IsConj`. -/
lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩
  exact isConj_iff.mpr ⟨f c, by simp⟩

/-- Elementary coprime exponent lift: if `n ≠ 0` and `gcd(k, d) = 1`, there exists `t : ℕ` such
that `gcd(k + d * t, n) = 1`. -/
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

/-- Semi-rationality of finite groups is inherited by surjective homomorphic images. -/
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

/-- Semi-rationality of finite groups passes to quotient groups. -/
lemma IsSemiRational.quotient {G : Type*} [Group G] [Fintype G]
    (hG : IsSemiRational G) (M : Subgroup G) [M.Normal] :
    IsSemiRational (G ⧸ M) :=
  hG.of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)

lemma normal_map_of_surjective {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) [hN : N.Normal] (f : G →* H) (hf : Function.Surjective f) :
    (N.map f).Normal := by
  refine ⟨fun n hn y => ?_⟩
  rcases hn with ⟨x, hx, rfl⟩
  obtain ⟨g, rfl⟩ := hf y
  refine ⟨g * x * g⁻¹, hN.conj_mem x hx g, ?_⟩
  simp [mul_assoc]

lemma mk'_eq_one_iff {G : Type*} [Group G] (M : Subgroup G) [M.Normal] (x : G) :
    QuotientGroup.mk' M x = 1 ↔ x ∈ M := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- Metanilpotency is inherited by surjective homomorphic images. -/
lemma IsMetanilpotent.of_surjective {G H : Type*} [Group G] [Group H]
    (hG : IsMetanilpotent G) (f : G →* H) (hf : Function.Surjective f) :
    IsMetanilpotent H := by
  rcases hG with ⟨N, hN_norm, hN_nilp, hQ_nilp⟩
  have : N.Normal := hN_norm
  have : Group.IsNilpotent N := hN_nilp
  have : Group.IsNilpotent (G ⧸ N) := hQ_nilp
  let N' : Subgroup H := N.map f
  have hN'_norm : N'.Normal := normal_map_of_surjective N f hf
  let fN : N →* N' :=
    { toFun := fun x => ⟨f x.1, x.1, x.2, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hfN_surj : Function.Surjective fN := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hN'_nilp : Group.IsNilpotent N' := Group.nilpotent_of_surjective fN hfN_surj
  let q : G →* H ⧸ N' := (QuotientGroup.mk' N').comp f
  have hq_ker : ∀ x ∈ N, q x = 1 := by
    intro x hx
    change QuotientGroup.mk' N' (f x) = 1
    rw [mk'_eq_one_iff]
    exact ⟨x, hx, rfl⟩
  let qLift : G ⧸ N →* H ⧸ N' := QuotientGroup.lift N q hq_ker
  have hqLift_surj : Function.Surjective qLift := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N' z
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk' N x, rfl⟩
  have hQ'_nilp : Group.IsNilpotent (H ⧸ N') := Group.nilpotent_of_surjective qLift hqLift_surj
  exact ⟨N', hN'_norm, hN'_nilp, hQ'_nilp⟩

/-- Metanilpotency is preserved under finite direct products. -/
lemma IsMetanilpotent.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : IsMetanilpotent G₁) (h₂ : IsMetanilpotent G₂) :
    IsMetanilpotent (G₁ × G₂) := by
  rcases h₁ with ⟨N₁, hN₁_norm, hN₁_nilp, hQ₁_nilp⟩
  rcases h₂ with ⟨N₂, hN₂_norm, hN₂_nilp, hQ₂_nilp⟩
  have : N₁.Normal := hN₁_norm
  have : N₂.Normal := hN₂_norm
  have : Group.IsNilpotent N₁ := hN₁_nilp
  have : Group.IsNilpotent N₂ := hN₂_nilp
  have : Group.IsNilpotent (G₁ ⧸ N₁) := hQ₁_nilp
  have : Group.IsNilpotent (G₂ ⧸ N₂) := hQ₂_nilp
  let pi : G₁ × G₂ →* (G₁ ⧸ N₁) × (G₂ ⧸ N₂) :=
    { toFun := fun p => (QuotientGroup.mk' N₁ p.1, QuotientGroup.mk' N₂ p.2)
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hpi_surj : Function.Surjective pi := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective N₁ q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective N₂ q₂
    exact ⟨(g₁, g₂), rfl⟩
  let fKer : N₁ × N₂ →* pi.ker :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), by
        rw [MonoidHom.mem_ker]
        apply Prod.ext
        · exact (mk'_eq_one_iff N₁ p.1.1).mpr p.1.2
        · exact (mk'_eq_one_iff N₂ p.2.1).mpr p.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfKer_surj : Function.Surjective fKer := by
    intro z
    have hz := MonoidHom.mem_ker.mp z.2
    have hz1 : z.1.1 ∈ N₁ := (mk'_eq_one_iff N₁ z.1.1).mp (congrArg Prod.fst hz)
    have hz2 : z.1.2 ∈ N₂ := (mk'_eq_one_iff N₂ z.1.2).mp (congrArg Prod.snd hz)
    exact ⟨(⟨z.1.1, hz1⟩, ⟨z.1.2, hz2⟩), rfl⟩
  have hKer_nilp : Group.IsNilpotent pi.ker := Group.nilpotent_of_surjective fKer hfKer_surj
  let eQ : (G₁ × G₂) ⧸ pi.ker ≃* (G₁ ⧸ N₁) × (G₂ ⧸ N₂) :=
    QuotientGroup.quotientKerEquivOfSurjective pi hpi_surj
  have hQ_nilp : Group.IsNilpotent ((G₁ × G₂) ⧸ pi.ker) :=
    Group.nilpotent_of_surjective eQ.symm.toMonoidHom eQ.symm.surjective
  exact ⟨pi.ker, pi.normal_ker, hKer_nilp, hQ_nilp⟩

/-! ## Section 2: Multiplier Subgroup `BSubgroup` and Iterated Conjugation -/

instance instNeZeroOrderOf {G : Type*} [Group G] [Fintype G] (x : G) : NeZero (orderOf x) :=
  ⟨(orderOf_pos x).ne'⟩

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

/-- The subgroup `BSubgroup G x ≤ (ZMod (orderOf x))ˣ` of units `u` such that `x` is conjugate to
`x ^ (u : ZMod (orderOf x)).val`. -/
def BSubgroup (G : Type*) [Group G] (x : G) [NeZero (orderOf x)] :
    Subgroup (ZMod (orderOf x))ˣ where
  carrier := {u : (ZMod (orderOf x))ˣ | IsConj x (x ^ (u : ZMod (orderOf x)).val)}
  one_mem' := by
    change IsConj x (x ^ ((1 : ZMod (orderOf x)).val))
    by_cases h1 : orderOf x = 1
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
      subst hx1
      simp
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
      ← pow_mod_orderOf x ((u : ZMod (orderOf x)).val *
        ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val)] at h1
    have hmul : ((u : ZMod (orderOf x)).val *
        ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
        orderOf x = ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val := by
      rw [← ZMod.val_mul, ← Units.val_mul, mul_inv_cancel]
    rw [hmul] at h1
    by_cases ho1 : orderOf x = 1
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1
      subst hx1
      simp
    · rw [Units.val_one, zmod_val_one_of_ne_one ho1, pow_one] at h1
      exact h1.symm

lemma mul_inv_mem_BSubgroup_of_not_mem {G : Type*} [Group G] (x : G) [NeZero (orderOf x)]
    (hsr : IsSemiRationalElem G x) {u v : (ZMod (orderOf x))ˣ}
    (hu : u ∉ BSubgroup G x) (hv : v ∉ BSubgroup G x) :
    v * u⁻¹ ∈ BSubgroup G x := by
  rcases hsr with ⟨r, hr⟩
  have hcu : Nat.Coprime (u : ZMod (orderOf x)).val (orderOf x) := ZMod.val_coe_unit_coprime u
  have hcv : Nat.Coprime (v : ZMod (orderOf x)).val (orderOf x) := ZMod.val_coe_unit_coprime v
  have hru : IsConj (x ^ r) (x ^ (u : ZMod (orderOf x)).val) := (hr _ hcu).resolve_left hu
  have hrv : IsConj (x ^ r) (x ^ (v : ZMod (orderOf x)).val) := (hr _ hcv).resolve_left hv
  have huv : IsConj (x ^ (u : ZMod (orderOf x)).val) (x ^ (v : ZMod (orderOf x)).val) :=
    hru.symm.trans hrv
  have hpow := isConj_pow huv (((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val)
  rw [← pow_mul, ← pow_mul, ← pow_mod_orderOf x ((u : ZMod (orderOf x)).val * _),
      ← pow_mod_orderOf x ((v : ZMod (orderOf x)).val * _)] at hpow
  have hmul1 : ((u : ZMod (orderOf x)).val *
      ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
      orderOf x = ((1 : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val := by
    rw [← ZMod.val_mul, ← Units.val_mul, mul_inv_cancel]
  have hmul2 : ((v : ZMod (orderOf x)).val *
      ((u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) %
      orderOf x = (((v * u⁻¹ : (ZMod (orderOf x))ˣ) : ZMod (orderOf x)).val) := by
    rw [Units.val_mul, ZMod.val_mul]
  rw [hmul1, hmul2] at hpow
  by_cases ho1 : orderOf x = 1
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1
    subst hx1
    change IsConj (1 : G) _
    simp
  · rw [Units.val_one, zmod_val_one_of_ne_one ho1, pow_one] at hpow
    exact hpow

/-- Every square in `(ZMod (orderOf x))ˣ` lies in `BSubgroup G x` when `x` is semi-rational. -/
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

/-- Iterated conjugation formula: if `g * x * g⁻¹ = x ^ k`, then `g ^ m * x * (g ^ m)⁻¹ = x ^ (k ^ m)`. -/
lemma conj_pow_iterate {G : Type*} [Group G] {g x : G} {k : ℕ}
    (h : g * x * g⁻¹ = x ^ k) : ∀ m : ℕ, g ^ m * x * (g ^ m)⁻¹ = x ^ (k ^ m)
  | 0 => by simp
  | m + 1 => by
    calc g ^ (m + 1) * x * (g ^ (m + 1))⁻¹
        = g ^ m * (g * x * g⁻¹) * (g ^ m)⁻¹ := by
            rw [pow_succ, mul_inv_rev]; group
    _ = g ^ m * (x ^ k) * (g ^ m)⁻¹ := by rw [h]
    _ = (g ^ m * x * (g ^ m)⁻¹) ^ k := by
          clear h
          induction k with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ, pow_succ]
            calc g ^ m * (x ^ r * x) * (g ^ m)⁻¹
                = (g ^ m * x ^ r * (g ^ m)⁻¹) * (g ^ m * x * (g ^ m)⁻¹) := by group
            _ = (g ^ m * x * (g ^ m)⁻¹) ^ r * (g ^ m * x * (g ^ m)⁻¹) := by rw [ihr]
    _ = (x ^ (k ^ m)) ^ k := by rw [conj_pow_iterate h m]
    _ = x ^ (k ^ (m + 1)) := by rw [← pow_mul, pow_succ]

/-! ## Section 3: Prime Graphs `(y*)`, `(z*)` and N-Prime Graphs `[y*]`, `[z*]` -/

/-- The prime spectrum `π(G)` of a finite group `G`, consisting of all primes dividing `|G|`. -/
def PrimeSpectrum (G : Type*) [Group G] [Fintype G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ p ∣ Fintype.card G}

/-- Undirected Gruenberg-Kegel (prime graph) edge between distinct primes `p` and `q`:
`G` contains an element of order `p * q`. -/
def HasGKEdge (G : Type*) [Group G] (p q : ℕ) : Prop :=
  p ≠ q ∧ ∃ g : G, orderOf g = p * q

/-- Directed N-prime graph arc `q → p` (Pacifici-del Rio-Vergani 2026; Jindal-Maheshwary §1, §6):
distinct primes `q ≠ p` such that `G` has an element `x` of order `p` whose cyclic subgroup `⟨x⟩`
is normalized by an element `y` of order `q`. -/
def HasNPrimeArc (G : Type*) [Group G] (q p : ℕ) : Prop :=
  q ≠ p ∧ ∃ x y : G, orderOf x = p ∧ orderOf y = q ∧ y ∈ Subgroup.normalizer (Subgroup.zpowers x)

/-- Commuting elements of coprime prime orders `p ≠ q` yield both the undirected GK edge `p — q`
and the bidirectional N-prime arcs `q → p` and `p → q`. -/
lemma hasGKEdge_and_arcs_of_commute {G : Type*} [Group G] {p q : ℕ}
    (hne : p ≠ q) (hcop : Nat.Coprime p q) {x y : G}
    (hx : orderOf x = p) (hy : orderOf y = q) (hcomm : Commute x y) :
    HasGKEdge G p q ∧ HasNPrimeArc G q p ∧ HasNPrimeArc G p q := by
  have hnorm_of_comm : ∀ {a b : G}, Commute a b → b ∈ Subgroup.normalizer (Subgroup.zpowers a) := by
    intro a b hab
    rw [Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      dsimp only
      rw [(hab.symm.zpow_right m).eq, mul_inv_cancel_right]
    · rintro ⟨m, hm⟩
      dsimp only at hm
      refine ⟨m, ?_⟩
      dsimp only
      calc a ^ m = b⁻¹ * (b * a ^ m) := by group
      _ = b⁻¹ * (a ^ m * b) := by rw [(hab.symm.zpow_right m).eq]
      _ = b⁻¹ * ((b * z * b⁻¹) * b) := by rw [hm]
      _ = z := by group
  refine ⟨⟨hne, x * y, ?_⟩, ⟨hne.symm, x, y, hx, hy, hnorm_of_comm hcomm⟩,
    ⟨hne, y, x, hy, hx, hnorm_of_comm hcomm.symm⟩⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx, hy]), hx, hy]

/-- Undecided prime graph `(y*)` (Jindal-Maheshwary Theorem 4.1 & Figure 1): complete graph `K_4`
on vertex set `{2, 3, 7, 13}`. -/
def HasGKGraph_yStar (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 7, 13} ∧
  HasGKEdge G 2 3 ∧ HasGKEdge G 2 7 ∧ HasGKEdge G 2 13 ∧
  HasGKEdge G 3 7 ∧ HasGKEdge G 3 13 ∧ HasGKEdge G 7 13

/-- Undecided prime graph `(z*)` (Jindal-Maheshwary Theorem 4.1, Remark 4.2 & Figure 1):
complete graph `K_5` on vertex set `{2, 3, 5, 7, 13}`. -/
def HasGKGraph_zStar (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 5, 7, 13} ∧
  HasGKEdge G 2 3 ∧ HasGKEdge G 2 5 ∧ HasGKEdge G 2 7 ∧ HasGKEdge G 2 13 ∧
  HasGKEdge G 3 5 ∧ HasGKEdge G 3 7 ∧ HasGKEdge G 3 13 ∧
  HasGKEdge G 5 7 ∧ HasGKEdge G 5 13 ∧ HasGKEdge G 7 13

/-- The N-prime graph `[y*]` with the 11 arcs drawn in Figure 2 of Jindal and Maheshwary:
vertex set `{2, 3, 7, 13}` with `2 ⇄ 3`, `2 ⇄ 7`, `2 ⇄ 13`, `3 ⇄ 7`, `7 ⇄ 13`, `3 → 13`, and
missing arc `¬ (13 → 3)`. -/
def HasNPrimeGraph_yStar_figure (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 7, 13} ∧
  HasNPrimeArc G 2 3 ∧ HasNPrimeArc G 3 2 ∧
  HasNPrimeArc G 2 7 ∧ HasNPrimeArc G 7 2 ∧
  HasNPrimeArc G 2 13 ∧ HasNPrimeArc G 13 2 ∧
  HasNPrimeArc G 3 7 ∧ HasNPrimeArc G 7 3 ∧
  HasNPrimeArc G 7 13 ∧ HasNPrimeArc G 13 7 ∧
  HasNPrimeArc G 3 13 ∧ ¬ HasNPrimeArc G 13 3

/-- Complete 12-arc bidirectional N-prime graph `[y*]` on `{2, 3, 7, 13}` matching the text of
Jindal-Maheshwary Theorem 6.2 (the N-prime graph whose underlying prime graph is `(y*)`). -/
def HasNPrimeGraph_yStar_complete (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 7, 13} ∧
  HasNPrimeArc G 2 3 ∧ HasNPrimeArc G 3 2 ∧
  HasNPrimeArc G 2 7 ∧ HasNPrimeArc G 7 2 ∧
  HasNPrimeArc G 2 13 ∧ HasNPrimeArc G 13 2 ∧
  HasNPrimeArc G 3 7 ∧ HasNPrimeArc G 7 3 ∧
  HasNPrimeArc G 3 13 ∧ HasNPrimeArc G 13 3 ∧
  HasNPrimeArc G 7 13 ∧ HasNPrimeArc G 13 7

/-- Undecided N-prime graph `[z*]` (Jindal-Maheshwary Theorem 6.2 & Figure 2): complete 20-arc
bidirectional digraph on `{2, 3, 5, 7, 13}`. -/
def HasNPrimeGraph_zStar (G : Type*) [Group G] [Fintype G] : Prop :=
  PrimeSpectrum G = {2, 3, 5, 7, 13} ∧
  HasNPrimeArc G 2 3 ∧ HasNPrimeArc G 3 2 ∧
  HasNPrimeArc G 2 5 ∧ HasNPrimeArc G 5 2 ∧
  HasNPrimeArc G 2 7 ∧ HasNPrimeArc G 7 2 ∧
  HasNPrimeArc G 2 13 ∧ HasNPrimeArc G 13 2 ∧
  HasNPrimeArc G 3 5 ∧ HasNPrimeArc G 5 3 ∧
  HasNPrimeArc G 3 7 ∧ HasNPrimeArc G 7 3 ∧
  HasNPrimeArc G 3 13 ∧ HasNPrimeArc G 13 3 ∧
  HasNPrimeArc G 5 7 ∧ HasNPrimeArc G 7 5 ∧
  HasNPrimeArc G 5 13 ∧ HasNPrimeArc G 13 5 ∧
  HasNPrimeArc G 7 13 ∧ HasNPrimeArc G 13 7

end Meta713SR
