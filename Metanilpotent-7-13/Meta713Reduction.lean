import Meta713Defs

set_option maxHeartbeats 400000

/-!
# Nilpotent Quotient Reduction, Order-91 Square-Multiplier Descent, and Sylow-2 Action

This module contains the first step of the proof:
1. Every prime dividing a finite nilpotent semi-rational group belongs to `{2, 3}`
   (`prime_eq_two_or_three_of_nilpotent_semiRational`), together with the characteristic normal
   Sylow `p`-subgroups `nilpotentNormalSylow` and central exponent-`p` subgroups
   `centralExpPSubgroup` centralized by the entire nilpotent normal subgroup `N`.
2. In any finite nilpotent group `Q`, an element `y0` of order `3` is never conjugate to `y0 ^ 2`
   (`not_isConj_sq_of_orderOf_three_nilpotent`).
3. In any finite nilpotent semi-rational group `Q` possessing a central element `c3` of order `3`,
   every element `u` of the Sylow `2`-subgroup `Q2` is conjugate inside `Q2` to `u⁻¹`
   (`inv_conj_in_sylow2_of_central_order3`).
4. **Reduction (`reduction_to_q2_pow5_action`)**: if `G` is a finite metanilpotent
   semi-rational group with `7 ∣ Fintype.card G` and `13 ∣ Fintype.card G`, then there exist a
   finite `2`-group `H` (every element conjugate in `H` to its inverse) and a nontrivial finite
   commutative exponent-`13` group `E` with an action `Φ : H →* MulAut E` such that for every
   `w : E` with `w ≠ 1`, there exists `u : H` satisfying `Φ u w = w ^ 5`.
-/

namespace Meta713SR

open scoped Classical
open Subgroup QuotientGroup

/-! ## Section 1: Nilpotent Semi-Rational Spectrum and Normal Sylow Decomposition -/

/-- Extract the largest odd divisor and 2-power factorization of any positive natural number. -/
lemma exists_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : 2 ∣ n
    · rcases he with ⟨k, rfl⟩
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 2 * k := by omega
      obtain ⟨a, m, hm, hkm⟩ := ih k hk_lt hk_pos
      refine ⟨a + 1, m, hm, ?_⟩
      rw [hkm, pow_succ']
      ring
    · refine ⟨0, n, ?_, by simp⟩
      rw [Nat.odd_iff]
      omega

/-- Factor out the `p`-part of any positive integer: `m = p ^ a * k` with `Nat.Coprime p k`. -/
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
      rw [hck, pow_succ']
      ring
    · exact ⟨0, m, hp.coprime_iff_not_dvd.mpr hd, by simp⟩

/-- Every prime `p` dividing the order of a finite nilpotent semi-rational group `Q` satisfies
`p = 2 ∨ p = 3`. -/
lemma prime_eq_two_or_three_of_nilpotent_semiRational {Q : Type*} [Group Q] [Fintype Q]
    [Group.IsNilpotent Q] (hsr : IsSemiRational Q) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Fintype.card Q) : p = 2 ∨ p = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd_nat : p ∣ Nat.card Q := by rwa [Nat.card_eq_fintype_card]
  have hdvd_center : p ∣ Nat.card (Subgroup.center Q) :=
    Group.IsNilpotent.prime_dvd_card_center hdvd_nat
  obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) p hdvd_center
  have hcQ_ord : orderOf (c : Q) = p := by
    rw [← hc_ord]
    exact orderOf_injective (Subgroup.center Q).subtype Subtype.coe_injective c
  have hconj_central : ∀ a : Q, (∀ g : Q, g * a = a * g) → ∀ b : Q, IsConj a b → a = b := by
    intro a ha b hab
    rcases isConj_iff.mp hab with ⟨g, rfl⟩
    rw [ha g, mul_inv_cancel_right]
  have hc_comm : ∀ g : Q, g * (c : Q) = (c : Q) * g := fun g =>
    Subgroup.mem_center_iff.mp c.2 g
  have hpow_comm : ∀ (m : ℕ) (g : Q), g * ((c : Q) ^ m) = ((c : Q) ^ m) * g := by
    intro m g
    exact (Commute.pow_right (hc_comm g) m).eq
  rcases hsr (c : Q) with ⟨r, hr⟩
  by_contra hgt3
  have hp5 : 5 ≤ p := by
    have hgt1 : 2 ≤ p := hp.two_le
    by_cases hp4 : p = 4
    · subst hp4; exact absurd hp (by decide)
    · omega
  have h1 : Nat.Coprime 1 (orderOf (c : Q)) := Nat.coprime_one_left _
  have h2 : Nat.Coprime 2 (orderOf (c : Q)) := by
    rw [hcQ_ord]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (fun hd2 => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd2
      omega)
  have h3 : Nat.Coprime 3 (orderOf (c : Q)) := by
    rw [hcQ_ord]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (fun hd3 => by
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd3
      omega)
  have heq_pow : ∀ k ∈ ({1, 2, 3} : Finset ℕ), (c : Q) ^ k = (c : Q) ∨ (c : Q) ^ k = (c : Q) ^ r := by
    intro k hk
    have hck : Nat.Coprime k (orderOf (c : Q)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    rcases hr k hck with hj1 | hj2
    · left; exact (hconj_central (c : Q) hc_comm _ hj1).symm
    · right; exact (hconj_central ((c : Q) ^ r) (hpow_comm r) _ hj2).symm
  have h_c2 := heq_pow 2 (by simp)
  have h_c3 := heq_pow 3 (by simp)
  have hne12 : (c : Q) ^ 2 ≠ (c : Q) := by
    intro he
    have hm := pow_inj_mod.mp (he.trans (pow_one (c : Q)).symm)
    rw [hcQ_ord, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega
  have hne13 : (c : Q) ^ 3 ≠ (c : Q) := by
    intro he
    have hm := pow_inj_mod.mp (he.trans (pow_one (c : Q)).symm)
    rw [hcQ_ord, Nat.mod_eq_of_lt (by omega : 3 < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega
  have hne23 : (c : Q) ^ 2 ≠ (c : Q) ^ 3 := by
    intro he
    have hm := pow_inj_mod.mp he
    rw [hcQ_ord, Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : 3 < p)] at hm
    omega
  exact hne23 ((h_c2.resolve_left hne12).trans (h_c3.resolve_left hne13).symm)

/-- Characteristic normal Sylow `p`-subgroup of a normal nilpotent subgroup `N ⊴ G`. -/
noncomputable def nilpotentNormalSylow {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] : Subgroup G :=
  ((default : Sylow p N) : Subgroup N).map N.subtype

lemma mem_nilpotentNormalSylow_iff {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] (x : G) :
    x ∈ nilpotentNormalSylow N p ↔ x ∈ N ∧ ∃ k : ℕ, x ^ (p ^ k) = 1 := by
  let P : Sylow p N := default
  have hP_norm : (P : Subgroup N).Normal := inferInstance
  let hP_uniq : Unique (Sylow p N) := Sylow.unique_of_normal P hP_norm
  constructor
  · rintro ⟨y, hyP, rfl⟩
    refine ⟨y.2, ?_⟩
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨y, hyP⟩
    refine ⟨k, ?_⟩
    have hval := congrArg (fun z : P => (z : G)) hk
    simpa using hval
  · rintro ⟨hxN, k, hxk⟩
    let y : N := ⟨x, hxN⟩
    have hyk : y ^ (p ^ k) = 1 := Subtype.ext hxk
    have hpg : IsPGroup p (Subgroup.zpowers y) := by
      apply IsPGroup.of_card_dvd_pow (n := k)
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one hyk
    obtain ⟨Q, hleQ⟩ := hpg.exists_le_sylow
    have hQP : Q = P := hP_uniq.uniq Q
    subst hQP
    exact ⟨y, hleQ (Subgroup.mem_zpowers y), rfl⟩

instance nilpotentNormalSylow_normal {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [hN : N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] :
    (nilpotentNormalSylow N p).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [mem_nilpotentNormalSylow_iff] at hx ⊢
  rcases hx with ⟨hxN, k, hxk⟩
  refine ⟨hN.conj_mem x hxN g, k, ?_⟩
  calc (g * x * g⁻¹) ^ (p ^ k) = g * x ^ (p ^ k) * g⁻¹ :=
        (map_pow (MulAut.conj g) x (p ^ k)).symm
  _ = 1 := by rw [hxk]; group

lemma nilpotentNormalSylow_isPGroup {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (nilpotentNormalSylow N p) := by
  intro ⟨x, hx⟩
  rcases (mem_nilpotentNormalSylow_iff N p x).mp hx with ⟨_, k, hxk⟩
  exact ⟨k, Subtype.ext hxk⟩

lemma nilpotentNormalSylow_card {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] :
    Nat.card (nilpotentNormalSylow N p) = p ^ (Nat.card N).factorization p := by
  dsimp [nilpotentNormalSylow]
  rw [Subgroup.card_map_of_injective N.subtype_injective]
  exact (default : Sylow p N).card_eq_multiplicity

lemma nilpotentNormalSylow_le {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] (p : ℕ) [Fact p.Prime] :
    nilpotentNormalSylow N p ≤ N :=
  Subgroup.map_subtype_le _

/-- Two prime-power elements for distinct primes in a finite nilpotent group commute. -/
lemma nilpotent_commute_of_prime_pow_ne {Q : Type*} [Group Q] [Fintype Q] [Group.IsNilpotent Q]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {x y : Q} {a b : ℕ} (hx : x ^ (p ^ a) = 1) (hy : y ^ (q ^ b) = 1) :
    Commute x y := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let Sp : Subgroup Q := nilpotentNormalSylow (⊤ : Subgroup Q) p
  let Sq : Subgroup Q := nilpotentNormalSylow (⊤ : Subgroup Q) q
  have hxSp : x ∈ Sp :=
    (mem_nilpotentNormalSylow_iff (⊤ : Subgroup Q) p x).mpr ⟨Subgroup.mem_top x, a, hx⟩
  have hySq : y ∈ Sq :=
    (mem_nilpotentNormalSylow_iff (⊤ : Subgroup Q) q y).mpr ⟨Subgroup.mem_top y, b, hy⟩
  let c : Q := x * y * x⁻¹ * y⁻¹
  have hcSp : c ∈ Sp := by
    have hconj : y * x⁻¹ * y⁻¹ ∈ Sp :=
      (inferInstance : Sp.Normal).conj_mem x⁻¹ (Sp.inv_mem hxSp) y
    have heq : c = x * (y * x⁻¹ * y⁻¹) := by dsimp [c]; group
    rw [heq]
    exact Sp.mul_mem hxSp hconj
  have hcSq : c ∈ Sq := by
    have hconj : x * y * x⁻¹ ∈ Sq :=
      (inferInstance : Sq.Normal).conj_mem y hySq x
    exact Sq.mul_mem hconj (Sq.inv_mem hySq)
  rcases (mem_nilpotentNormalSylow_iff (⊤ : Subgroup Q) p c).mp hcSp with ⟨_, kp, hckp⟩
  rcases (mem_nilpotentNormalSylow_iff (⊤ : Subgroup Q) q c).mp hcSq with ⟨_, kq, hckq⟩
  have hcop : Nat.Coprime (p ^ kp) (q ^ kq) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow_left kp).pow_right kq
  have hc1 : c = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_of_pow_eq_one hckp) (orderOf_dvd_of_pow_eq_one hckq))
  rw [commute_iff_eq]
  calc x * y = c * (y * x) := by dsimp [c]; group
  _ = y * x := by rw [hc1, one_mul]

/-- In a finite nilpotent group, any element whose order is coprime to `p` commutes with every
`p`-power element. -/
lemma nilpotent_commute_of_coprime_prime_pow {Q : Type*} [Group Q] [Fintype Q] [Group.IsNilpotent Q]
    {p : ℕ} (hp : p.Prime) {y : Q} {b : ℕ} (hy : y ^ (p ^ b) = 1) :
    ∀ (n : ℕ) (x : Q), orderOf x = n → Nat.Coprime n p → Commute x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hxn hcop_np
    have hn_pos : 0 < n := hxn ▸ orderOf_pos x
    by_cases hn1 : n = 1
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp (hxn.trans hn1)
      rw [hx1]
      exact Commute.one_left y
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
      have hqp_ne : q ≠ p := by
        intro hqp
        subst hqp
        exact absurd hqn (hp.coprime_iff_not_dvd.mp hcop_np.symm)
      obtain ⟨a, k, hcop_qk, hnk⟩ := exists_prime_pow_mul_coprime hq n hn_pos
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have ha_eq0 : a = 0 := by omega
        rw [ha_eq0, pow_zero, one_mul] at hnk
        rw [hnk] at hqn
        exact absurd hqn (hq.coprime_iff_not_dvd.mp hcop_qk)
      have hcop_qak : Nat.Coprime (q ^ a) k := hcop_qk.pow_left a
      let e : ℤ := (k : ℤ) * (q ^ a).gcdB k
      let d : ℤ := ((q ^ a : ℕ) : ℤ) * (q ^ a).gcdA k
      let xq : Q := x ^ e
      let xk : Q := x ^ d
      have hx_eq : x = xq * xk := by
        have hbez : e + d = 1 := by
          dsimp only [e, d]
          have hg := Nat.gcd_eq_gcd_ab (q ^ a) k
          rw [hcop_qak.gcd_eq_one] at hg
          push_cast at hg ⊢
          linarith
        calc x = x ^ (1 : ℤ) := (zpow_one x).symm
        _ = x ^ (e + d) := by rw [hbez]
        _ = xq * xk := zpow_add x e d
      have hxq_pow : xq ^ (q ^ a) = 1 := by
        have hexp : e * ((q ^ a : ℕ) : ℤ) = (((q ^ a * k : ℕ) : ℤ)) * (q ^ a).gcdB k := by
          dsimp only [e]; push_cast; ring
        have hbase : x ^ (((q ^ a * k : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast, ← hnk, ← hxn, pow_orderOf_eq_one]
        dsimp only [xq]
        rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
      have hxk_pow : xk ^ k = 1 := by
        have hexp : d * (k : ℤ) = (((q ^ a * k : ℕ) : ℤ)) * (q ^ a).gcdA k := by
          dsimp only [d]; push_cast; ring
        have hbase : x ^ (((q ^ a * k : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast, ← hnk, ← hxn, pow_orderOf_eq_one]
        dsimp only [xk]
        rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0, mul_zero] at hnk
        omega
      have hqa_gt1 : 1 < q ^ a := by
        have hq2 : 1 < q := by have := hq.two_le; omega
        calc 1 = q ^ 0 := rfl
        _ < q ^ a := (Nat.pow_lt_pow_iff_right hq2).mpr (by omega)
      have hk_lt_n : k < n := by
        rw [hnk]
        nlinarith
      have hord_xk_dvd : orderOf xk ∣ k := orderOf_dvd_of_pow_eq_one hxk_pow
      have hord_xk_lt : orderOf xk < n := lt_of_le_of_lt (Nat.le_of_dvd hk_pos hord_xk_dvd) hk_lt_n
      have hcop_xk_p : Nat.Coprime (orderOf xk) p := by
        have hkp : Nat.Coprime k p := hcop_np.coprime_dvd_left ⟨q ^ a, by rw [hnk, mul_comm]⟩
        exact hkp.coprime_dvd_left hord_xk_dvd
      have hcomm_xq : Commute xq y := nilpotent_commute_of_prime_pow_ne hq hp hqp_ne hxq_pow hy
      have hcomm_xk : Commute xk y := ih (orderOf xk) hord_xk_lt xk rfl hcop_xk_p
      rw [hx_eq]
      exact hcomm_xq.mul_left hcomm_xk

/-! ## Section 2: Central Exponent-`p` Subgroups Centralized by `N` -/

/-- The central exponent-`p` subgroup `{w ∈ Z(W) | w ^ p = 1}` of any subgroup `W ≤ G`. -/
def centralExpPSubgroup (p : ℕ) {G : Type*} [Group G] (W : Subgroup G) : Subgroup G where
  carrier := {w : G | ∃ hw : w ∈ W, (⟨w, hw⟩ : W) ∈ Subgroup.center W ∧ w ^ p = 1}
  one_mem' := ⟨W.one_mem, (Subgroup.center W).one_mem, one_pow p⟩
  mul_mem' := by
    rintro a b ⟨haW, haC, hap⟩ ⟨hbW, hbC, hbp⟩
    refine ⟨W.mul_mem haW hbW, (Subgroup.center W).mul_mem haC hbC, ?_⟩
    have hcommW : (⟨a, haW⟩ : W) * ⟨b, hbW⟩ = ⟨b, hbW⟩ * ⟨a, haW⟩ :=
      (Subgroup.mem_center_iff.mp haC ⟨b, hbW⟩).symm
    have hcommG : Commute a b := congrArg Subtype.val hcommW
    rw [hcommG.mul_pow p, hap, hbp, one_mul]
  inv_mem' := by
    rintro a ⟨haW, haC, hap⟩
    refine ⟨W.inv_mem haW, (Subgroup.center W).inv_mem haC, ?_⟩
    rw [inv_pow, hap, inv_one]

lemma centralExpPSubgroup_props {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N]
    (p : ℕ) [hp_fact : Fact p.Prime] (hp_dvd_N : p ∣ Fintype.card N) :
    let W := nilpotentNormalSylow N p
    let E := centralExpPSubgroup p W
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
    (∀ w ∈ E, w ^ p = 1) ∧
    (∃ x0 ∈ E, orderOf x0 = p) ∧
    p ≤ Fintype.card E ∧
    (∀ g : G, ∀ w ∈ E, g * w * g⁻¹ ∈ E) ∧
    (∀ m ∈ N, ∀ w ∈ E, m * w = w * m) := by
  have hp : p.Prime := hp_fact.out
  let W : Subgroup G := nilpotentNormalSylow N p
  let E : Subgroup G := centralExpPSubgroup p W
  have hW_pg : IsPGroup p W := nilpotentNormalSylow_isPGroup N p
  have hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
    rintro a ⟨haW, haC, _⟩ b ⟨hbW, _, _⟩
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp haC ⟨b, hbW⟩).symm)
  have hexp : ∀ w ∈ E, w ^ p = 1 := by
    rintro w ⟨_, _, hwp⟩; exact hwp
  have hp_cardW : p ∣ Fintype.card W := by
    have hp_natN : p ∣ Nat.card N := by rwa [Nat.card_eq_fintype_card]
    have hfac : 1 ≤ (Nat.card N).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hp_natN
    rw [← Nat.card_eq_fintype_card, nilpotentNormalSylow_card N p]
    exact dvd_pow_self p (by omega)
  obtain ⟨x1_sub, hx1_sub⟩ := exists_prime_orderOf_dvd_card (G := W) p hp_cardW
  have hx1_ne1 : x1_sub ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx1_sub; exact absurd hx1_sub hp.ne_one.symm
  have : Nontrivial W := ⟨⟨x1_sub, 1, hx1_ne1⟩⟩
  have : Nontrivial (Subgroup.center W) := hW_pg.center_nontrivial
  obtain ⟨c, hc_ne1⟩ := exists_ne (1 : Subgroup.center W)
  have hcW_ne1 : (c.1 : W) ≠ 1 := fun h => hc_ne1 (Subtype.ext h)
  have hp_dvd_c : p ∣ orderOf (c.1 : W) := hW_pg.dvd_orderOf hcW_ne1
  let q_div : ℕ := orderOf (c.1 : W) / p
  let x0_sub : Subgroup.center W := c ^ q_div
  have hx0W_ord : orderOf (x0_sub.1 : W) = p := by
    change orderOf ((c.1 : W) ^ q_div) = p
    exact orderOf_pow_orderOf_div (orderOf_pos (c.1 : W)).ne' hp_dvd_c
  let x0 : G := (x0_sub.1 : G)
  have hx0_ord : orderOf x0 = p :=
    (orderOf_injective W.subtype Subtype.coe_injective x0_sub.1).trans hx0W_ord
  have hx0_mem : x0 ∈ E :=
    ⟨x0_sub.1.2, x0_sub.2, by rw [← hx0_ord]; exact pow_orderOf_eq_one x0⟩
  have hcard_ge : p ≤ Fintype.card E := by
    let x0E : E := ⟨x0, hx0_mem⟩
    have ho : orderOf x0E = p :=
      (orderOf_injective E.subtype Subtype.coe_injective x0E).symm.trans hx0_ord
    exact Nat.le_of_dvd Fintype.card_pos (by rw [← ho]; exact orderOf_dvd_card (x := x0E))
  have hnormG : ∀ g : G, ∀ w ∈ E, g * w * g⁻¹ ∈ E := by
    rintro g w ⟨hwW, hwC, hwp⟩
    have hgwW : g * w * g⁻¹ ∈ W := (inferInstance : W.Normal).conj_mem w hwW g
    refine ⟨hgwW, ?_, ?_⟩
    · rw [Subgroup.mem_center_iff]
      intro u
      have hu'W : g⁻¹ * (u : G) * g ∈ W := by
        have h := (inferInstance : W.Normal).conj_mem u.1 u.2 g⁻¹
        rwa [inv_inv] at h
      have hc' : (⟨g⁻¹ * (u : G) * g, hu'W⟩ : W) * ⟨w, hwW⟩ =
          ⟨w, hwW⟩ * ⟨g⁻¹ * (u : G) * g, hu'W⟩ :=
        Subgroup.mem_center_iff.mp hwC ⟨g⁻¹ * (u : G) * g, hu'W⟩
      have hcG : (g⁻¹ * (u : G) * g) * w = w * (g⁻¹ * (u : G) * g) :=
        congrArg Subtype.val hc'
      apply Subtype.ext
      change (u : G) * (g * w * g⁻¹) = (g * w * g⁻¹) * (u : G)
      calc (u : G) * (g * w * g⁻¹) = g * ((g⁻¹ * (u : G) * g) * w) * g⁻¹ := by group
      _ = g * (w * (g⁻¹ * (u : G) * g)) * g⁻¹ := by rw [hcG]
      _ = (g * w * g⁻¹) * (u : G) := by group
    · calc (g * w * g⁻¹) ^ p = g * w ^ p * g⁻¹ :=
            (map_pow (MulAut.conj g) w p).symm
      _ = 1 := by rw [hwp]; group
  have hN_cent : ∀ m ∈ N, ∀ w ∈ E, m * w = w * m := by
    intro m hm w hwE
    have hwW : w ∈ W := hwE.1
    have hwN : w ∈ N := nilpotentNormalSylow_le N p hwW
    let m_sub : N := ⟨m, hm⟩
    let w_sub : N := ⟨w, hwN⟩
    obtain ⟨a, k, hcop_pk, hord_m⟩ :=
      exists_prime_pow_mul_coprime hp (orderOf m_sub) (orderOf_pos m_sub)
    have hcop_pow : Nat.Coprime (p ^ a) k := hcop_pk.pow_left a
    let e : ℤ := (k : ℤ) * (p ^ a).gcdB k
    let d : ℤ := ((p ^ a : ℕ) : ℤ) * (p ^ a).gcdA k
    let mp : N := m_sub ^ e
    let mk : N := m_sub ^ d
    have hm_eq : m_sub = mp * mk := by
      have hbez : e + d = 1 := by
        dsimp only [e, d]
        have hg := Nat.gcd_eq_gcd_ab (p ^ a) k
        rw [hcop_pow.gcd_eq_one] at hg
        push_cast at hg ⊢
        linarith
      calc m_sub = m_sub ^ (1 : ℤ) := (zpow_one m_sub).symm
      _ = m_sub ^ (e + d) := by rw [hbez]
      _ = mp * mk := zpow_add m_sub e d
    have hmp_pow : (mp : G) ^ (p ^ a) = 1 := by
      have hsub : mp ^ (p ^ a) = 1 := by
        have hexp1 : e * ((p ^ a : ℕ) : ℤ) = (((p ^ a * k : ℕ) : ℤ)) * (p ^ a).gcdB k := by
          dsimp only [e]; push_cast; ring
        have hbase : m_sub ^ (((p ^ a * k : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast, ← hord_m, pow_orderOf_eq_one]
        dsimp only [mp]
        rw [← zpow_natCast, ← zpow_mul, hexp1, zpow_mul, hbase, one_zpow]
      exact congrArg Subtype.val hsub
    have hmp_mem : (mp : G) ∈ W :=
      (mem_nilpotentNormalSylow_iff N p (mp : G)).mpr ⟨mp.2, a, hmp_pow⟩
    have hcomm_mp_w : (mp : G) * w = w * (mp : G) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hwE.2.1 ⟨(mp : G), hmp_mem⟩)
    have hmk_pow : mk ^ k = 1 := by
      have hexp2 : d * (k : ℤ) = (((p ^ a * k : ℕ) : ℤ)) * (p ^ a).gcdA k := by
        dsimp only [d]; push_cast; ring
      have hbase : m_sub ^ (((p ^ a * k : ℕ) : ℤ)) = 1 := by
        rw [zpow_natCast, ← hord_m, pow_orderOf_eq_one]
      dsimp only [mk]
      rw [← zpow_natCast, ← zpow_mul, hexp2, zpow_mul, hbase, one_zpow]
    have hw_sub_p : w_sub ^ (p ^ 1) = 1 := by
      rw [pow_one]
      exact Subtype.ext (hexp w hwE)
    have hcop_mk_p : Nat.Coprime (orderOf mk) p :=
      hcop_pk.symm.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hmk_pow)
    have hcomm_mk_w : (mk : G) * w = w * (mk : G) :=
      congrArg Subtype.val
        (nilpotent_commute_of_coprime_prime_pow hp hw_sub_p (orderOf mk) mk rfl hcop_mk_p).eq
    have hmG_eq : m = (mp : G) * (mk : G) := congrArg Subtype.val hm_eq
    rw [hmG_eq, mul_assoc, hcomm_mk_w, ← mul_assoc, hcomm_mp_w, mul_assoc]
  exact ⟨hcomm, hexp, ⟨x0, hx0_mem, hx0_ord⟩, hcard_ge, hnormG, hN_cent⟩

/-! ## Section 3: Nilpotent Order-3 Non-Inversion and Sylow-2 Inverse Conjugacy -/

/-- In any finite nilpotent group `Q`, an element `y0` of order `3` is never conjugate to `y0 ^ 2`. -/
lemma not_isConj_sq_of_orderOf_three_nilpotent {Q : Type*} [Group Q] [Fintype Q]
    [Group.IsNilpotent Q] {y0 : Q} (hy0 : orderOf y0 = 3) :
    ¬ IsConj y0 (y0 ^ 2) := by
  intro hconj
  rcases isConj_iff.mp hconj with ⟨h, hh⟩
  obtain ⟨d, k, hcop3k, hord_h⟩ :=
    exists_prime_pow_mul_coprime (by decide : Nat.Prime 3) (orderOf h) (orderOf_pos h)
  have hcop_pow : Nat.Coprime (3 ^ d) k := hcop3k.pow_left d
  let e : ℤ := (k : ℤ) * (3 ^ d).gcdB k
  let f : ℤ := ((3 ^ d : ℕ) : ℤ) * (3 ^ d).gcdA k
  let h3 : Q := h ^ e
  let hk : Q := h ^ f
  have hh_eq : h = h3 * hk := by
    have hbez : e + f = 1 := by
      dsimp only [e, f]
      have hg := Nat.gcd_eq_gcd_ab (3 ^ d) k
      rw [hcop_pow.gcd_eq_one] at hg
      push_cast at hg ⊢
      linarith
    calc h = h ^ (1 : ℤ) := (zpow_one h).symm
    _ = h ^ (e + f) := by rw [hbez]
    _ = h3 * hk := zpow_add h e f
  have hh3_pow : h3 ^ (3 ^ d) = 1 := by
    have hexp : e * ((3 ^ d : ℕ) : ℤ) = (((3 ^ d * k : ℕ) : ℤ)) * (3 ^ d).gcdB k := by
      dsimp only [e]; push_cast; ring
    have hbase : h ^ (((3 ^ d * k : ℕ) : ℤ)) = 1 := by
      rw [zpow_natCast, ← hord_h, pow_orderOf_eq_one]
    dsimp only [h3]
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
  have hhk_pow : hk ^ k = 1 := by
    have hexp : f * (k : ℤ) = (((3 ^ d * k : ℕ) : ℤ)) * (3 ^ d).gcdA k := by
      dsimp only [f]; push_cast; ring
    have hbase : h ^ (((3 ^ d * k : ℕ) : ℤ)) = 1 := by
      rw [zpow_natCast, ← hord_h, pow_orderOf_eq_one]
    dsimp only [hk]
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
  have hy0_3 : y0 ^ (3 ^ 1) = 1 := by
    rw [pow_one, ← hy0]; exact pow_orderOf_eq_one y0
  have hcop_hk_3 : Nat.Coprime (orderOf hk) 3 :=
    hcop3k.symm.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hhk_pow)
  have hcomm_hk : Commute hk y0 :=
    nilpotent_commute_of_coprime_prime_pow (by decide : Nat.Prime 3) hy0_3 (orderOf hk) hk rfl hcop_hk_3
  have hh3_y0 : h3 * y0 * h3⁻¹ = y0 ^ 2 := by
    have hky : hk * y0 * hk⁻¹ = y0 := by rw [hcomm_hk.eq, mul_inv_cancel_right]
    calc h3 * y0 * h3⁻¹ = h3 * (hk * y0 * hk⁻¹) * h3⁻¹ := by rw [hky]
    _ = (h3 * hk) * y0 * (h3 * hk)⁻¹ := by group
    _ = h * y0 * h⁻¹ := by rw [← hh_eq]
    _ = y0 ^ 2 := hh
  have hi := conj_pow_iterate hh3_y0 (3 ^ d)
  rw [hh3_pow, one_mul, inv_one, mul_one] at hi
  have hmod : 1 % 3 = 2 ^ (3 ^ d) % 3 := by
    have hm := pow_inj_mod.mp ((pow_one y0).trans hi)
    rwa [hy0] at hm
  have h3pow_odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have h2odd_mod3 : ∀ q : ℕ, 2 ^ (2 * q + 1) % 3 = 2 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have hstep : 2 ^ (2 * (q + 1) + 1) % 3 = ((2 ^ 2 % 3) * (2 ^ (2 * q + 1) % 3)) % 3 := by
        rw [show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega, pow_add]
        exact Nat.mul_mod (2 ^ 2) (2 ^ (2 * q + 1)) 3
      rw [hstep, ih]; rfl
  have hsplit : 3 ^ d = 2 * (3 ^ d / 2) + 1 := by
    have ho := h3pow_odd d
    omega
  rw [hsplit, h2odd_mod3] at hmod
  omega

/-- Bezout 2-primary / odd-order decomposition inside a finite nilpotent group `Q`. -/
lemma split_two_odd_in_nilpotent {Q : Type*} [Group Q] [Fintype Q] [Group.IsNilpotent Q]
    (Q2 : Subgroup Q) (hQ2_pg : IsPGroup 2 Q2)
    (hQ2_all : ∀ x : Q, (∃ k : ℕ, x ^ (2 ^ k) = 1) → x ∈ Q2) (h : Q) :
    ∃ h2 ∈ Q2, ∃ h3 : Q, (∀ u ∈ Q2, Commute h3 u) ∧ h = h2 * h3 := by
  obtain ⟨a, m, hodd_m, hord⟩ := exists_two_pow_mul_odd (orderOf h) (orderOf_pos h)
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.coprime_two_left.mpr hodd_m).pow_left a
  let e : ℤ := (m : ℤ) * (2 ^ a).gcdB m
  let d : ℤ := ((2 ^ a : ℕ) : ℤ) * (2 ^ a).gcdA m
  let h2 : Q := h ^ e
  let h3 : Q := h ^ d
  have h_eq : h = h2 * h3 := by
    have hbez : e + d = 1 := by
      dsimp only [e, d]
      have hg := Nat.gcd_eq_gcd_ab (2 ^ a) m
      rw [hcop.gcd_eq_one] at hg
      push_cast at hg ⊢
      linarith
    calc h = h ^ (1 : ℤ) := (zpow_one h).symm
    _ = h ^ (e + d) := by rw [hbez]
    _ = h2 * h3 := zpow_add h e d
  have hh2_pow : h2 ^ (2 ^ a) = 1 := by
    have hexp : e * ((2 ^ a : ℕ) : ℤ) = (((2 ^ a * m : ℕ) : ℤ)) * (2 ^ a).gcdB m := by
      dsimp only [e]; push_cast; ring
    have hbase : h ^ (((2 ^ a * m : ℕ) : ℤ)) = 1 := by
      rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
    dsimp only [h2]
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
  have hh2_mem : h2 ∈ Q2 := hQ2_all h2 ⟨a, hh2_pow⟩
  have hh3_pow : h3 ^ m = 1 := by
    have hexp : d * (m : ℤ) = (((2 ^ a * m : ℕ) : ℤ)) * (2 ^ a).gcdA m := by
      dsimp only [d]; push_cast; ring
    have hbase : h ^ (((2 ^ a * m : ℕ) : ℤ)) = 1 := by
      rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
    dsimp only [h3]
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, hbase, one_zpow]
  have hdvd_m : orderOf h3 ∣ m := orderOf_dvd_of_pow_eq_one hh3_pow
  refine ⟨h2, hh2_mem, h3, fun u hu => ?_, h_eq⟩
  obtain ⟨k, huk⟩ := hQ2_pg ⟨u, hu⟩
  have hukG : u ^ (2 ^ k) = 1 := congrArg Subtype.val huk
  have hcop_h3_2 : Nat.Coprime (orderOf h3) 2 :=
    (Nat.coprime_two_right.mpr hodd_m).coprime_dvd_left hdvd_m
  exact nilpotent_commute_of_coprime_prime_pow (by decide : Nat.Prime 2) hukG (orderOf h3) h3 rfl hcop_h3_2

/-- In any finite nilpotent semi-rational group `Q` possessing a central element `c3` of order `3`,
every element `u` of the Sylow `2`-subgroup `Q2` is conjugate inside `Q2` to `u⁻¹`. -/
lemma inv_conj_in_sylow2_of_central_order3 {Q : Type*} [Group Q] [Fintype Q] [Group.IsNilpotent Q]
    (hsrQ : IsSemiRational Q)
    {c3 : Q} (hc3_ord : orderOf c3 = 3) (hc3_cent : c3 ∈ Subgroup.center Q)
    (Q2 : Subgroup Q) (hQ2_pg : IsPGroup 2 Q2)
    (hQ2_all : ∀ x : Q, (∃ k : ℕ, x ^ (2 ^ k) = 1) → x ∈ Q2)
    (u : Q2) : ∃ h2 : Q2, h2 * u * h2⁻¹ = u⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨m, hu_ord⟩ := (IsPGroup.iff_orderOf.mp hQ2_pg) u
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hu1 : u = 1 := orderOf_eq_one_iff.mp hu_ord
    subst hu1
    exact ⟨1, by simp⟩
  · have huG_ord : orderOf (u : Q) = 2 ^ m :=
      (orderOf_injective Q2.subtype Subtype.coe_injective u).trans hu_ord
    have huG_pow : (u : Q) ^ (2 ^ m) = 1 := huG_ord ▸ pow_orderOf_eq_one (u : Q)
    have hc3_pow3 : c3 ^ 3 = 1 := hc3_ord ▸ pow_orderOf_eq_one c3
    have hc3_comm : ∀ g : Q, g * c3 = c3 * g := fun g => Subgroup.mem_center_iff.mp hc3_cent g
    have hcomm_uc3 : Commute (u : Q) c3 := hc3_comm (u : Q)
    let g : Q := (u : Q) * c3
    have hg_ord : orderOf g = 2 ^ m * 3 := by
      dsimp [g]
      rw [hcomm_uc3.orderOf_mul_eq_mul_orderOf_of_coprime, huG_ord, hc3_ord]
      rw [huG_ord, hc3_ord]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by decide)).pow_left m
    rcases hsrQ g with ⟨r, hr⟩
    have hZcent : ∀ z ∈ Subgroup.zpowers c3, ∀ x : Q, x * z = z * x := by
      rintro z ⟨t, rfl⟩ x
      dsimp only
      exact (Commute.zpow_right (hc3_comm x) t).eq
    have hconj_2m : ∀ {a b : Q}, IsConj a b → a ^ (2 ^ m) ∈ Subgroup.zpowers c3 →
        a ^ (2 ^ m) = b ^ (2 ^ m) := by
      intro a b hab haZ
      rcases isConj_iff.mp hab with ⟨x, rfl⟩
      have hxp : (x * a * x⁻¹) ^ (2 ^ m) = x * (a ^ (2 ^ m)) * x⁻¹ :=
        (map_pow (MulAut.conj x) a (2 ^ m)).symm
      rw [hxp, hZcent _ haZ x, mul_inv_cancel_right]
    have hg_pow_2m : ∀ t : ℕ, (g ^ t) ^ (2 ^ m) = (c3 ^ (2 ^ m)) ^ t := by
      intro t
      dsimp [g]
      rw [← pow_mul, mul_comm t (2 ^ m), pow_mul, hcomm_uc3.mul_pow (2 ^ m), huG_pow, one_mul]
    let c3' : Q := c3 ^ (2 ^ m)
    have hc3'_ord : orderOf c3' = 3 := by
      dsimp [c3']
      refine (orderOf_pow_eq_of_coprime c3 ?_).trans hc3_ord
      rw [hc3_ord]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by decide)).pow_left m
    have hc3'_mem : ∀ t : ℕ, (g ^ t) ^ (2 ^ m) ∈ Subgroup.zpowers c3 := by
      intro t
      rw [hg_pow_2m t, ← pow_mul]
      exact Subgroup.npow_mem_zpowers c3 (2 ^ m * t)
    let k2 : ℕ := 3 * 2 ^ m - 1
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hk2_add1 : k2 + 1 = 3 * 2 ^ m := by dsimp [k2]; omega
    have hk2_cop : Nat.Coprime k2 (orderOf g) := by
      rw [hg_ord, mul_comm (2 ^ m) 3, ← hk2_add1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k2)
    have hr_mod3 : r % 3 = 2 := by
      rcases hr k2 hk2_cop with h1 | h2
      · exfalso
        have hg1_mem : g ^ (2 ^ m) ∈ Subgroup.zpowers c3 := by
          have h := hc3'_mem 1; rwa [pow_one] at h
        have heq := hconj_2m h1 hg1_mem
        rw [hg_pow_2m k2] at heq
        have hg1 : g ^ (2 ^ m) = c3' := by
          have h := hg_pow_2m 1; rwa [pow_one, pow_one] at h
        rw [hg1] at heq
        have hm3 := pow_inj_mod.mp (heq.symm.trans (pow_one c3').symm)
        rw [hc3'_ord] at hm3
        omega
      · have heq := hconj_2m h2 (hc3'_mem r)
        rw [hg_pow_2m r, hg_pow_2m k2] at heq
        have hm3 := pow_inj_mod.mp heq
        rw [hc3'_ord] at hm3
        omega
    let k1 : ℕ := 2 ^ (2 * m + 1) - 1
    have h2pow_mod3 : ∀ s : ℕ, 2 ^ (2 * s + 1) % 3 = 2 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        have hstep : 2 ^ (2 * (s + 1) + 1) % 3 = ((2 ^ 2 % 3) * (2 ^ (2 * s + 1) % 3)) % 3 := by
          rw [show 2 * (s + 1) + 1 = 2 + (2 * s + 1) by omega, pow_add]
          exact Nat.mul_mod (2 ^ 2) (2 ^ (2 * s + 1)) 3
        rw [hstep, ih]; rfl
    have h2pow_ge2 : 2 ≤ 2 ^ (2 * m + 1) := by
      rw [pow_succ']
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
      omega
    have hk1_add1 : k1 + 1 = 2 ^ (2 * m + 1) := by dsimp [k1]; omega
    have hk1_mod3 : k1 % 3 = 1 := by
      have hm := h2pow_mod3 m
      rw [← hk1_add1] at hm
      omega
    have hk1_cop : Nat.Coprime k1 (orderOf g) := by
      rw [hg_ord]
      refine Nat.Coprime.mul_right ?_ ?_
      · have hodd_k1 : Odd k1 := ⟨2 ^ (2 * m) - 1, by
          have hp1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
          have h2eq : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := pow_succ' 2 (2 * m)
          omega⟩
        exact (Nat.coprime_two_right.mpr hodd_k1).pow_right m
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
        omega
    have hnot_r : ¬ IsConj (g ^ r) (g ^ k1) := by
      intro hconj_rk1
      have heq := hconj_2m hconj_rk1 (hc3'_mem r)
      rw [hg_pow_2m r, hg_pow_2m k1] at heq
      have hm3 := pow_inj_mod.mp heq
      rw [hc3'_ord] at hm3
      omega
    have hconj_gk1 : IsConj g (g ^ k1) := (hr k1 hk1_cop).resolve_right hnot_r
    rcases isConj_iff.mp hconj_gk1 with ⟨h, hh⟩
    have hc3_k1 : c3 ^ k1 = c3 := by
      rw [← pow_mod_orderOf c3 k1, hc3_ord, hk1_mod3, pow_one]
    have hu_k1 : (u : Q) ^ k1 = (u : Q)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, hk1_add1, show 2 * m + 1 = m + (m + 1) by omega,
        pow_add, pow_mul, huG_pow, one_pow]
    have hgk1 : g ^ k1 = (u : Q)⁻¹ * c3 := by
      dsimp [g]
      rw [hcomm_uc3.mul_pow k1, hu_k1, hc3_k1]
    have hconj_g : h * g * h⁻¹ = (h * (u : Q) * h⁻¹) * c3 := by
      dsimp [g]
      calc h * ((u : Q) * c3) * h⁻¹ = (h * (u : Q) * h⁻¹) * (h * c3 * h⁻¹) := by group
      _ = (h * (u : Q) * h⁻¹) * c3 := by rw [hc3_comm h, mul_inv_cancel_right]
    rw [hconj_g, hgk1] at hh
    have hhu : h * (u : Q) * h⁻¹ = (u : Q)⁻¹ := mul_right_cancel hh
    obtain ⟨h2G, hh2_mem, h3G, hh3_comm, hh_split⟩ :=
      split_two_odd_in_nilpotent Q2 hQ2_pg hQ2_all h
    have hh2_u : h2G * (u : Q) * h2G⁻¹ = (u : Q)⁻¹ := by
      rw [hh_split] at hhu
      have hc3u : h3G * (u : Q) * h3G⁻¹ = (u : Q) := by
        rw [(hh3_comm u.1 u.2).eq, mul_inv_cancel_right]
      calc h2G * (u : Q) * h2G⁻¹ = h2G * (h3G * (u : Q) * h3G⁻¹) * h2G⁻¹ := by rw [hc3u]
      _ = (h2G * h3G) * (u : Q) * (h2G * h3G)⁻¹ := by group
      _ = (u : Q)⁻¹ := hhu
    exact ⟨⟨h2G, hh2_mem⟩, Subtype.ext hh2_u⟩

/-! ## Section 4: Commutative Carrier and Reduction -/

/-- Dedicated 1-field wrapper equipping a commutative subgroup `S ≤ G` with a diamond-free
`CommGroup` instance. -/
@[ext]
structure AbelianSubCarrier {G : Type*} [Group G] (S : Subgroup G) where
  val : S

def abelianSubCarrierEquiv {G : Type*} [Group G] (S : Subgroup G) :
    AbelianSubCarrier S ≃ S where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

noncomputable instance {G : Type*} [Group G] [Fintype G] (S : Subgroup G) :
    Fintype (AbelianSubCarrier S) :=
  Fintype.ofEquiv S (abelianSubCarrierEquiv S).symm

instance {G : Type*} [Group G] (S : Subgroup G)
    [h : Fact (∀ a ∈ S, ∀ b ∈ S, a * b = b * a)] : CommGroup (AbelianSubCarrier S) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := by apply AbelianSubCarrier.ext; exact mul_assoc x.val y.val z.val
  one_mul x := by apply AbelianSubCarrier.ext; exact one_mul x.val
  mul_one x := by apply AbelianSubCarrier.ext; exact mul_one x.val
  inv_mul_cancel x := by apply AbelianSubCarrier.ext; exact inv_mul_cancel x.val
  mul_comm x y := by
    apply AbelianSubCarrier.ext
    apply Subtype.ext
    exact h.out x.val.1 x.val.2 y.val.1 y.val.2

/-- **Reduction to an action of a `2`-group (`reduction_to_q2_pow5_action`)**:
If `G` is a finite metanilpotent semi-rational group with `7 ∣ Fintype.card G` and
`13 ∣ Fintype.card G`, then there exist a finite `2`-group `H` (every element conjugate in `H` to
its inverse) and a nontrivial finite commutative exponent-`13` group `E` with an action
`Φ : H →* MulAut E` such that for every `w : E` with `w ≠ 1`, some `u : H` satisfies
`Φ u w = w ^ 5`. -/
lemma reduction_to_q2_pow5_action.{u} {G : Type u} [Group G] [Fintype G]
    (hmeta : IsMetanilpotent G) (hsr : IsSemiRational G)
    (h7 : 7 ∣ Fintype.card G) (h13 : 13 ∣ Fintype.card G) :
    ∃ (H : Type u) (_ : Group H) (_ : Fintype H)
      (E : Type u) (_ : CommGroup E) (_ : Fintype E)
      (Φ : H →* MulAut E),
      IsPGroup 2 H ∧
      (∀ u : H, ∃ g : H, g * u * g⁻¹ = u⁻¹) ∧
      1 < Fintype.card E ∧
      (∀ w : E, w ^ 13 = 1) ∧
      (∀ w : E, w ≠ 1 → ∃ u : H, Φ u w = w ^ 5) := by
  rcases hmeta with ⟨N, hN_norm, hN_nilp, hQ_nilp⟩
  have : N.Normal := hN_norm
  have : Group.IsNilpotent N := hN_nilp
  have : Group.IsNilpotent (G ⧸ N) := hQ_nilp
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let Q : Type u := G ⧸ N
  let piQ : G →* Q := QuotientGroup.mk' N
  have hsrQ : IsSemiRational Q := hsr.quotient N
  have hcard_GN : Fintype.card G = Fintype.card Q * Fintype.card N := by
    have hm : Nat.card Q * Nat.card N = Nat.card G := N.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    exact hm.symm
  have hQ_primes : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → p = 2 ∨ p = 3 :=
    fun p hp hd => prime_eq_two_or_three_of_nilpotent_semiRational hsrQ hp hd
  have hnot_7_dvd_Q : ¬ (7 ∣ Fintype.card Q) := by
    intro h7Q; rcases hQ_primes 7 (by decide) h7Q with h | h <;> omega
  have hnot_13_dvd_Q : ¬ (13 ∣ Fintype.card Q) := by
    intro h13Q; rcases hQ_primes 13 (by decide) h13Q with h | h <;> omega
  have h7_dvd_N : 7 ∣ Fintype.card N :=
    ((by decide : Nat.Prime 7).dvd_mul.mp (hcard_GN ▸ h7)).resolve_left hnot_7_dvd_Q
  have h13_dvd_N : 13 ∣ Fintype.card N :=
    ((by decide : Nat.Prime 13).dvd_mul.mp (hcard_GN ▸ h13)).resolve_left hnot_13_dvd_Q
  -- Construct `E7` and `E13` inside `N`:
  let N7 : Subgroup G := nilpotentNormalSylow N 7
  let E7 : Subgroup G := centralExpPSubgroup 7 N7
  obtain ⟨_, hE7_exp7, ⟨x7, hx7_E7, hx7_ord⟩, _, _, hN_cent_E7⟩ :=
    centralExpPSubgroup_props N 7 h7_dvd_N
  have hx7_pow7 : x7 ^ 7 = 1 := hE7_exp7 x7 hx7_E7
  have hx7_memN : x7 ∈ N := nilpotentNormalSylow_le N 7 hx7_E7.1
  let N13 : Subgroup G := nilpotentNormalSylow N 13
  let E13 : Subgroup G := centralExpPSubgroup 13 N13
  obtain ⟨hE13_comm, hE13_exp13, ⟨w_star, hw_star_E13, hw_star_ord⟩, hE13_card13,
    hE13_normG, hN_cent_E13⟩ := centralExpPSubgroup_props N 13 h13_dvd_N
  -- Pointwise statement: for every `w ∈ E13` with `w ≠ 1`, there exist a 3-element `y` with
  -- `piQ y ≠ 1` (showing `3 ∣ Fintype.card Q`) and a 2-element `t : G` with `t * w * t⁻¹ = w ^ 5`.
  have h_pointwise : ∀ w ∈ E13, w ≠ 1 →
      (3 ∣ Fintype.card Q) ∧ ∃ t : G, (∃ e : ℕ, t ^ (2 ^ e) = 1) ∧ t * w * t⁻¹ = w ^ 5 := by
    intro w hw_E13 hw_ne1
    have hw_pow13 : w ^ 13 = 1 := hE13_exp13 w hw_E13
    have hw_ord : orderOf w = 13 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hw_pow13)).resolve_left
        (fun ho1 => hw_ne1 (orderOf_eq_one_iff.mp ho1))
    have hcomm_xw : Commute x7 w := hN_cent_E13 x7 hx7_memN w hw_E13
    let z91 : G := x7 * w
    have hz91_ord : orderOf z91 = 91 := by
      dsimp [z91]
      rw [hcomm_xw.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx7_ord, hw_ord]; decide),
        hx7_ord, hw_ord]
    let u79 : (ZMod (orderOf z91))ˣ := ZMod.unitOfCoprime 79 (by rw [hz91_ord]; decide)
    have hmem53 : u79 ^ 2 ∈ BSubgroup G z91 := sq_mem_BSubgroup z91 (hsr z91) u79
    have hval53 : (((u79 ^ 2 : (ZMod (orderOf z91))ˣ) : ZMod (orderOf z91)).val) = 53 := by
      have h1 : (((u79 ^ 2 : (ZMod (orderOf z91))ˣ) : ZMod (orderOf z91)).val) =
          ((u79 : ZMod (orderOf z91)).val * (u79 : ZMod (orderOf z91)).val) % orderOf z91 := by
        rw [sq, Units.val_mul, ZMod.val_mul]
      have hu79 : (u79 : ZMod (orderOf z91)).val = 79 := by
        change (((79 : ℕ) : ZMod (orderOf z91))).val = 79
        rw [ZMod.val_natCast, hz91_ord]
      rw [h1, hu79, hz91_ord]
    change IsConj z91 (z91 ^ _) at hmem53
    rw [hval53] at hmem53
    rcases isConj_iff.mp hmem53 with ⟨g, hg⟩
    -- CRT idempotent powers `z91 ^ 78 = x7` and `z91 ^ 14 = w`:
    have hz91_78 : z91 ^ 78 = x7 := by
      dsimp [z91]
      rw [hcomm_xw.mul_pow 78,
        show (78 : ℕ) = 7 * 11 + 1 by rfl, pow_add, pow_mul, hx7_pow7, one_pow, one_mul, pow_one,
        show (7 * 11 + 1 : ℕ) = 13 * 6 by rfl, pow_mul, hw_pow13, one_pow, mul_one]
    have hz91_14 : z91 ^ 14 = w := by
      dsimp [z91]
      rw [hcomm_xw.mul_pow 14,
        show (14 : ℕ) = 7 * 2 by rfl, pow_mul, hx7_pow7, one_pow, one_mul,
        show (7 * 2 : ℕ) = 13 + 1 by rfl, pow_add, hw_pow13, pow_one, one_mul]
    have hgx7 : g * x7 * g⁻¹ = x7 ^ 4 := by
      calc g * x7 * g⁻¹ = g * z91 ^ 78 * g⁻¹ := by rw [hz91_78]
      _ = (g * z91 * g⁻¹) ^ 78 := map_pow (MulAut.conj g) z91 78
      _ = (z91 ^ 53) ^ 78 := by rw [hg]
      _ = (z91 ^ 78) ^ 53 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = x7 ^ 53 := by rw [hz91_78]
      _ = (x7 ^ 7) ^ 7 * x7 ^ 4 := by rw [show (53 : ℕ) = 7 * 7 + 4 by rfl, pow_add, pow_mul]
      _ = x7 ^ 4 := by rw [hx7_pow7, one_pow, one_mul]
    have hgw : g * w * g⁻¹ = w := by
      calc g * w * g⁻¹ = g * z91 ^ 14 * g⁻¹ := by rw [hz91_14]
      _ = (g * z91 * g⁻¹) ^ 14 := map_pow (MulAut.conj g) z91 14
      _ = (z91 ^ 53) ^ 14 := by rw [hg]
      _ = (z91 ^ 14) ^ 53 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = w ^ 53 := by rw [hz91_14]
      _ = (w ^ 13) ^ 4 * w := by rw [show (53 : ℕ) = 13 * 4 + 1 by rfl, pow_add, pow_mul, pow_one]
      _ = w := by rw [hw_pow13, one_pow, one_mul]
    have hcomm_wg : Commute w g := by
      rw [commute_iff_eq]
      calc w * g = (g * w * g⁻¹) * g := by rw [hgw]
      _ = g * w := by group
    -- Extract the 3-primary power `y = g ^ m` (`orderOf g = 3 ^ a * m`, `Coprime 3 m`):
    obtain ⟨a, m, hcop3m, hog⟩ :=
      exists_prime_pow_mul_coprime (by decide : Nat.Prime 3) (orderOf g) (orderOf_pos g)
    let y : G := g ^ m
    have hy_3a : y ^ (3 ^ a) = 1 := by
      dsimp [y]; rw [← pow_mul, mul_comm m (3 ^ a), ← hog, pow_orderOf_eq_one]
    have hcomm_wy : Commute w y := hcomm_wg.pow_right m
    have hy_x7 : y * x7 * y⁻¹ = x7 ^ (4 ^ m) := conj_pow_iterate hgx7 m
    have hy_notN : y ∉ N := by
      intro hyN
      have hy_fix : y * x7 * y⁻¹ = x7 := by
        rw [hN_cent_E7 y hyN x7 hx7_E7, mul_inv_cancel_right]
      have heq_x7 : x7 ^ 1 = x7 ^ (4 ^ m) := (pow_one x7).trans (hy_fix.symm.trans hy_x7)
      have hmod7 : 1 % 7 = 4 ^ m % 7 := by
        have hm := pow_inj_mod.mp heq_x7
        rwa [hx7_ord] at hm
      have h4pow3 : ∀ q : ℕ, 4 ^ (3 * q) % 7 = 1 := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
          have hstep : 4 ^ (3 * (q + 1)) % 7 = ((4 ^ 3 % 7) * (4 ^ (3 * q) % 7)) % 7 := by
            rw [show 3 * (q + 1) = 3 + 3 * q by omega, pow_add]
            exact Nat.mul_mod (4 ^ 3) (4 ^ (3 * q)) 7
          rw [hstep, ih]; rfl
      have hnd3 : ¬ (3 ∣ m) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hcop3m
      have hrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hrem with hr1 | hr2
      · rw [show m = 3 * (m / 3) + 1 by omega, pow_add, pow_one, Nat.mul_mod, h4pow3] at hmod7
        omega
      · rw [show m = 3 * (m / 3) + 2 by omega, pow_add, Nat.mul_mod, h4pow3] at hmod7
        omega
    have hpi_y_ne1 : piQ y ≠ 1 := fun h1 => hy_notN ((mk'_eq_one_iff N y).mp h1)
    have hpi_y_3a : (piQ y) ^ (3 ^ a) = 1 := by rw [← map_pow, hy_3a, map_one]
    obtain ⟨b, _, hb_ord⟩ :=
      (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hpi_y_3a)
    have hb_ge1 : 1 ≤ b := by
      by_contra hb0
      have hb_eq0 : b = 0 := by omega
      rw [hb_eq0, pow_zero] at hb_ord
      exact hpi_y_ne1 (orderOf_eq_one_iff.mp hb_ord)
    have h3_dvd_Q : 3 ∣ Fintype.card Q := by
      have h3_dvd_b : 3 ∣ orderOf (piQ y) := by
        rw [hb_ord]
        exact dvd_pow_self 3 (by omega)
      exact dvd_trans h3_dvd_b (orderOf_dvd_card (x := piQ y))
    obtain ⟨c, _, hc_ord⟩ :=
      (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hy_3a)
    have hc_ge1 : 1 ≤ c := by
      by_contra hc0
      have hc_eq0 : c = 0 := by omega
      rw [hc_eq0, pow_zero] at hc_ord
      exact hpi_y_ne1 (by rw [orderOf_eq_one_iff.mp hc_ord, map_one])
    let ybar0 : Q := (piQ y) ^ (3 ^ (b - 1))
    have hybar0_ord : orderOf ybar0 = 3 := by
      dsimp [ybar0]
      have hd : 3 ^ (b - 1) ∣ orderOf (piQ y) :=
        ⟨3, by rw [hb_ord]; conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]⟩
      rw [orderOf_pow_of_dvd (pow_ne_zero _ (by omega)) hd, hb_ord,
        show 3 ^ b = 3 ^ (b - 1) * 3 by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ],
        Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
    have hybar0_3 : ybar0 ^ 3 = 1 := hybar0_ord ▸ pow_orderOf_eq_one ybar0
    -- Form `z = w * y` of order `13 * 3 ^ c` and apply `hsr z`:
    let z : G := w * y
    have hz_ord : orderOf z = 13 * 3 ^ c := by
      dsimp [z]
      rw [hcomm_wy.orderOf_mul_eq_mul_orderOf_of_coprime, hw_ord, hc_ord]
      rw [hw_ord, hc_ord]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr (by decide)).pow_right c
    have hpi_w : piQ w = 1 :=
      (mk'_eq_one_iff N w).mpr (nilpotentNormalSylow_le N 13 hw_E13.1)
    have hproj_z : ∀ k : ℕ, piQ ((z ^ k) ^ (13 * 3 ^ (b - 1))) = ybar0 ^ k := by
      intro k
      dsimp [z]
      rw [map_pow, map_pow, map_mul, hpi_w, one_mul, ← pow_mul, mul_comm k _, pow_mul,
        mul_comm 13 (3 ^ (b - 1)), pow_mul]
      change (ybar0 ^ 13) ^ k = ybar0 ^ k
      have hy13 : ybar0 ^ 13 = ybar0 := by
        rw [show (13 : ℕ) = 3 * 4 + 1 by rfl, pow_add, pow_mul, hybar0_3, one_pow, one_mul, pow_one]
      rw [hy13]
    have hconj_to_Q : ∀ k1 k2 : ℕ, IsConj (z ^ k1) (z ^ k2) → IsConj (ybar0 ^ k1) (ybar0 ^ k2) := by
      intro k1 k2 hcz
      have hp := isConj_map piQ (isConj_pow hcz (13 * 3 ^ (b - 1)))
      rwa [hproj_z k1, hproj_z k2] at hp
    have hno_1_2 : ∀ k1 k2 : ℕ, k1 % 3 = 1 → k2 % 3 = 2 → ¬ IsConj (z ^ k1) (z ^ k2) := by
      intro k1 k2 hk1 hk2 hcz
      have hQ := hconj_to_Q k1 k2 hcz
      rw [← pow_mod_orderOf ybar0 k1, ← pow_mod_orderOf ybar0 k2, hybar0_ord, hk1, hk2, pow_one] at hQ
      exact not_isConj_sq_of_orderOf_three_nilpotent hybar0_ord hQ
    rcases hsr z with ⟨r0, hr0⟩
    have hcop2 : Nat.Coprime 2 (orderOf z) := by
      rw [hz_ord]
      exact Nat.Coprime.mul_right (by decide)
        (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by decide)).pow_right c)
    have hr0_mod3 : r0 % 3 = 2 := by
      rcases hr0 2 hcop2 with h12 | hr2
      · exfalso
        have hz1 : IsConj (z ^ 1) (z ^ 2) := by rwa [pow_one]
        exact hno_1_2 1 2 rfl rfl hz1
      · have hQ := hconj_to_Q r0 2 hr2
        rw [← pow_mod_orderOf ybar0 r0, ← pow_mod_orderOf ybar0 2, hybar0_ord] at hQ
        have hrem : r0 % 3 = 0 ∨ r0 % 3 = 1 ∨ r0 % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · exfalso
          rw [h0, pow_zero] at hQ
          rcases isConj_iff.mp hQ with ⟨u, hu⟩
          have hy2_1 : ybar0 ^ 2 = 1 := by simpa using hu.symm
          have hd2 : orderOf ybar0 ∣ 2 := orderOf_dvd_of_pow_eq_one hy2_1
          rw [hybar0_ord] at hd2
          exact absurd hd2 (by decide)
        · exfalso
          rw [h1, pow_one] at hQ
          exact not_isConj_sq_of_orderOf_three_nilpotent hybar0_ord hQ
        · exact h2
    have hcop31 : Nat.Coprime 31 (orderOf z) := by
      rw [hz_ord]
      exact Nat.Coprime.mul_right (by decide)
        (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 31)).mpr (by decide)).pow_right c)
    have hnot_r0_31 : ¬ IsConj (z ^ r0) (z ^ 31) := by
      intro hcz
      exact hno_1_2 31 r0 rfl hr0_mod3 hcz.symm
    have hconj_z31 : IsConj z (z ^ 31) := (hr0 31 hcop31).resolve_right hnot_r0_31
    rcases isConj_iff.mp hconj_z31 with ⟨h, hh⟩
    -- Raise `h * z * h⁻¹ = z ^ 31` to `27 ^ c = (3 * 9) ^ c` to extract `h * w * h⁻¹ = w ^ 5`:
    have hw_27c : ∀ s : ℕ, w ^ (27 ^ s) = w := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ, pow_mul, ih,
          show (27 : ℕ) = 13 * 2 + 1 by rfl, pow_add, pow_mul, hw_pow13, one_pow, one_mul, pow_one]
    have hz_27c : z ^ (27 ^ c) = w := by
      dsimp [z]
      have hy_3c : y ^ (3 ^ c) = 1 := hc_ord ▸ pow_orderOf_eq_one y
      rw [hcomm_wy.mul_pow (27 ^ c), hw_27c c,
        show (27 : ℕ) = 3 * 9 by rfl, Nat.mul_pow 3 9 c, pow_mul, hy_3c, one_pow, mul_one]
    have hhw5 : h * w * h⁻¹ = w ^ 5 := by
      calc h * w * h⁻¹ = h * z ^ (27 ^ c) * h⁻¹ := by rw [hz_27c]
      _ = (h * z * h⁻¹) ^ (27 ^ c) := map_pow (MulAut.conj h) z (27 ^ c)
      _ = (z ^ 31) ^ (27 ^ c) := by rw [hh]
      _ = (z ^ (27 ^ c)) ^ 31 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = w ^ 31 := by rw [hz_27c]
      _ = (w ^ 13) ^ 2 * w ^ 5 := by rw [show (31 : ℕ) = 13 * 2 + 5 by rfl, pow_add, pow_mul]
      _ = w ^ 5 := by rw [hw_pow13, one_pow, one_mul]
    -- Extract a 2-element `t` from `h`:
    obtain ⟨e, m_odd, hodd_mo, hoh⟩ := exists_two_pow_mul_odd (orderOf h) (orderOf_pos h)
    let t0 : G := h ^ m_odd
    have ht0_2pow : t0 ^ (2 ^ e) = 1 := by
      dsimp [t0]; rw [← pow_mul, mul_comm m_odd (2 ^ e), ← hoh, pow_orderOf_eq_one]
    have ht0_w : t0 * w * t0⁻¹ = w ^ (5 ^ m_odd) := conj_pow_iterate hhw5 m_odd
    have h5odd : 5 ^ m_odd % 13 = 5 ∨ 5 ^ m_odd % 13 = 8 := by
      have h5pow : ∀ q : ℕ, 5 ^ (2 * q + 1) % 13 = 5 ∨ 5 ^ (2 * q + 1) % 13 = 8 := by
        intro q
        induction q with
        | zero => decide
        | succ q ih =>
          have hstep : 5 ^ (2 * (q + 1) + 1) % 13 =
              ((5 ^ 2 % 13) * (5 ^ (2 * q + 1) % 13)) % 13 := by
            rw [show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega, pow_add]
            exact Nat.mul_mod (5 ^ 2) (5 ^ (2 * q + 1)) 13
          rw [hstep]
          rcases ih with h5 | h8 <;> [rw [h5]; rw [h8]] <;> decide
      rcases hodd_mo with ⟨q, hq⟩
      rw [hq]
      exact h5pow q
    let t : G := if 5 ^ m_odd % 13 = 5 then t0 else t0 ^ 3
    have ht_2pow : t ^ (2 ^ e) = 1 := by
      dsimp [t]
      split_ifs
      · exact ht0_2pow
      · rw [← pow_mul, mul_comm 3 (2 ^ e), pow_mul, ht0_2pow, one_pow]
    have ht_w5 : t * w * t⁻¹ = w ^ 5 := by
      dsimp [t]
      split_ifs with h5
      · rw [ht0_w, ← pow_mod_orderOf w (5 ^ m_odd), hw_ord, h5]
      · have h8 : 5 ^ m_odd % 13 = 8 := h5odd.resolve_left h5
        have ht0_8 : t0 * w * t0⁻¹ = w ^ 8 := by
          rw [ht0_w, ← pow_mod_orderOf w (5 ^ m_odd), hw_ord, h8]
        rw [conj_pow_iterate ht0_8 3, ← pow_mod_orderOf w (8 ^ 3), hw_ord]
        rfl
    exact ⟨h3_dvd_Q, t, ⟨e, ht_2pow⟩, ht_w5⟩
  -- Deduce `3 ∣ Fintype.card Q` from `w_star`:
  have hw_star_ne1 : w_star ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hw_star_ord; omega
  have h3_dvd_Q : 3 ∣ Fintype.card Q := (h_pointwise w_star hw_star_E13 hw_star_ne1).1
  obtain ⟨c3_sub, hc3_sub_ord⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) 3
    (Group.IsNilpotent.prime_dvd_card_center (by rwa [Nat.card_eq_fintype_card]))
  let c3 : Q := c3_sub.1
  have hc3_cent : c3 ∈ Subgroup.center Q := c3_sub.2
  have hc3_ord : orderOf c3 = 3 :=
    (orderOf_injective (Subgroup.center Q).subtype Subtype.coe_injective c3_sub).trans hc3_sub_ord
  -- Package `H := nilpotentNormalSylow (⊤ : Subgroup Q) 2` and `E := AbelianSubCarrier E13`:
  let Q2 : Subgroup Q := nilpotentNormalSylow (⊤ : Subgroup Q) 2
  have hQ2_pg : IsPGroup 2 Q2 := nilpotentNormalSylow_isPGroup (⊤ : Subgroup Q) 2
  have hQ2_all : ∀ x : Q, (∃ k : ℕ, x ^ (2 ^ k) = 1) → x ∈ Q2 := fun x ⟨k, hxk⟩ =>
    (mem_nilpotentNormalSylow_iff (⊤ : Subgroup Q) 2 x).mpr ⟨Subgroup.mem_top x, k, hxk⟩
  have hQ2_inv : ∀ u : Q2, ∃ g : Q2, g * u * g⁻¹ = u⁻¹ :=
    inv_conj_in_sylow2_of_central_order3 hsrQ hc3_ord hc3_cent Q2 hQ2_pg hQ2_all
  have : Fact (∀ a ∈ E13, ∀ b ∈ E13, a * b = b * a) := ⟨hE13_comm⟩
  let E : Type u := AbelianSubCarrier E13
  have hval_pow : ∀ (w : E) (k : ℕ), w.val.1 ^ k = (w ^ k).val.1 := by
    intro w k
    induction k with
    | zero =>
      rw [pow_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      rfl
  let ΦG : G →* MulAut E :=
    { toFun := fun g =>
        { toFun := fun w => ⟨⟨g * w.val.1 * g⁻¹, hE13_normG g w.val.1 w.val.2⟩⟩
          invFun := fun w => ⟨⟨g⁻¹ * w.val.1 * g, by
            have hn := hE13_normG g⁻¹ w.val.1 w.val.2
            rwa [inv_inv] at hn⟩⟩
          left_inv := fun w => by apply AbelianSubCarrier.ext; apply Subtype.ext; dsimp; group
          right_inv := fun w => by apply AbelianSubCarrier.ext; apply Subtype.ext; dsimp; group
          map_mul' := fun a b => by
            apply AbelianSubCarrier.ext; apply Subtype.ext
            change g * (a.val.1 * b.val.1) * g⁻¹ = (g * a.val.1 * g⁻¹) * (g * b.val.1 * g⁻¹)
            group }
      map_one' := by
        apply MulEquiv.ext; intro w; apply AbelianSubCarrier.ext; apply Subtype.ext
        change (1 : G) * w.val.1 * (1 : G)⁻¹ = w.val.1
        group
      map_mul' := fun g1 g2 => by
        apply MulEquiv.ext; intro w; apply AbelianSubCarrier.ext; apply Subtype.ext
        change (g1 * g2) * w.val.1 * (g1 * g2)⁻¹ = g1 * (g2 * w.val.1 * g2⁻¹) * g1⁻¹
        group }
  have hΦG_ker : ∀ m ∈ N, ΦG m = 1 := by
    intro m hm
    apply MulEquiv.ext; intro w; apply AbelianSubCarrier.ext; apply Subtype.ext
    change m * w.val.1 * m⁻¹ = w.val.1
    rw [hN_cent_E13 m hm w.val.1 w.val.2, mul_inv_cancel_right]
  let ΦQ : Q →* MulAut E := QuotientGroup.lift N ΦG hΦG_ker
  let Φ : Q2 →* MulAut E := ΦQ.comp Q2.subtype
  have hcardE : 1 < Fintype.card E := by
    have heq : Fintype.card E = Fintype.card E13 := Fintype.card_congr (abelianSubCarrierEquiv E13)
    have h13 : 13 ≤ Fintype.card E13 := hE13_card13
    omega
  have hexpE : ∀ w : E, w ^ 13 = 1 := by
    intro w
    apply AbelianSubCarrier.ext; apply Subtype.ext
    change (w ^ 13).val.1 = 1
    rw [← hval_pow w 13]
    exact hE13_exp13 w.val.1 w.val.2
  have hpow5 : ∀ w : E, w ≠ 1 → ∃ u : Q2, Φ u w = w ^ 5 := by
    intro w hw_ne1
    have hwG_ne1 : w.val.1 ≠ 1 := by
      intro h1
      exact hw_ne1 (AbelianSubCarrier.ext (Subtype.ext h1))
    obtain ⟨_, t, ⟨e, ht_2pow⟩, ht_w5⟩ := h_pointwise w.val.1 w.val.2 hwG_ne1
    have hpi_t_mem : piQ t ∈ Q2 := hQ2_all (piQ t) ⟨e, by rw [← map_pow, ht_2pow, map_one]⟩
    refine ⟨⟨piQ t, hpi_t_mem⟩, ?_⟩
    apply AbelianSubCarrier.ext; apply Subtype.ext
    change t * w.val.1 * t⁻¹ = (w ^ 5).val.1
    rw [← hval_pow w 5]
    exact ht_w5
  exact ⟨Q2, inferInstance, inferInstance, E, inferInstance, inferInstance, Φ,
    hQ2_pg, hQ2_inv, hcardE, hexpE, hpow5⟩

end Meta713SR
