import GK2313Solvable.ElementaryGroups

set_option maxHeartbeats 800000

/-!
# Odd `p`-Group Structure, Unique-Involution `2`-Groups, and Solvable `{2, 3}`-Classifications

This module contains the results on finite `p`-groups and `{2, 3}`-groups:
1. **`noncyclic_abelian_normal_of_odd_pgroup`**: For an odd prime `p`, a finite `p`-group `P`,
   and an involution `σ : MulAut P` (`σ ^ 2 = 1`), either `P` is cyclic or `P` has a
   `σ`-invariant abelian normal subgroup `A ⊴ P` containing an elementary abelian subgroup of
   order `p ^ 2`.
2. **`cyclic_of_odd_prime_fpf`**: Every odd `p`-group acting fixed-point-freely on a nontrivial
   finite abelian `q`-group (`q ≠ p`) is cyclic.
3. **`unique_involution_2group_structure`**: Every finite `2`-group `T` with at most one
   element of order `2` either is cyclic or is generalized quaternion (`[T : A] = 2` with `A`
   cyclic and `b` inverting `A` with `b ^ 2 = z2`), and if `T` admits a nontrivial automorphism
   of order `3`, then `Fintype.card T = 8` (`T ≅ Q_8`).
4. **`no_order9_of_sr_23_cyclic_syl3`** and **`sr_23_frob_complement_with_order12`**:
   Description of solvable semi-rational `{2, 3}`-Frobenius complements.
5. **`quotient_mod_O3_classification`**: Any finite solvable semi-rational `{2, 3}`-group `H`
   with unique central involution `z2` and an element of order `4` satisfies
   `H ⧸ O_3(H) ∈ {C_4, Q_8, Q_16, SL_2(3), 2.S_4}`.
-/

namespace GK2313Solvable

open scoped Classical
open Subgroup QuotientGroup

/-! ## Section 1: Odd `p`-Groups and `σ`-Invariant Non-Cyclic Abelian Normal Subgroups -/

/-- Class-2 power formula: if `c = a * b * a⁻¹ * b⁻¹` commutes with both `a` and `b`, then
`(b * a) ^ n = b ^ n * a ^ n * c ^ (n * (n - 1) / 2)`. -/
lemma mul_pow_of_comm_central {G : Type*} [Group G] {a b : G}
    (ha : Commute (a * b * a⁻¹ * b⁻¹) a) (hb : Commute (a * b * a⁻¹ * b⁻¹) b) :
    ∀ n : ℕ, (b * a) ^ n = b ^ n * a ^ n * (a * b * a⁻¹ * b⁻¹) ^ (n * (n - 1) / 2) := by
  let c : G := a * b * a⁻¹ * b⁻¹
  have hba : a * b = b * a * c := by
    have h1 : a * b = c * (b * a) := by dsimp [c]; group
    rw [h1, (hb.mul_right ha).eq]
  have hanb : ∀ n : ℕ, a ^ n * b = b * a ^ n * c ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a ^ (n + 1) * b = a ^ n * (a * b) := by rw [pow_succ]; group
      _ = a ^ n * (b * a * c) := by rw [hba]
      _ = (a ^ n * b) * a * c := by group
      _ = (b * a ^ n * c ^ n) * a * c := by rw [ih]
      _ = b * a ^ n * (c ^ n * a) * c := by group
      _ = b * a ^ n * (a * c ^ n) * c := by rw [(ha.pow_left n).eq]
      _ = b * a ^ (n + 1) * c ^ (n + 1) := by rw [pow_succ, pow_succ]; group
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      rcases n with _ | k
      · simp
      · have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        simp only [Nat.add_sub_cancel]
        rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    calc (b * a) ^ (n + 1) = (b * a) ^ n * (b * a) := pow_succ _ n
    _ = (b ^ n * a ^ n * c ^ (n * (n - 1) / 2)) * (b * a) := by rw [ih]
    _ = b ^ n * a ^ n * (c ^ (n * (n - 1) / 2) * (b * a)) := by group
    _ = b ^ n * a ^ n * ((b * a) * c ^ (n * (n - 1) / 2)) := by
          rw [((hb.mul_right ha).pow_left _).eq]
    _ = b ^ n * (a ^ n * b) * a * c ^ (n * (n - 1) / 2) := by group
    _ = b ^ n * (b * a ^ n * c ^ n) * a * c ^ (n * (n - 1) / 2) := by rw [hanb n]
    _ = b ^ (n + 1) * a ^ n * (c ^ n * a) * c ^ (n * (n - 1) / 2) := by rw [pow_succ]; group
    _ = b ^ (n + 1) * a ^ n * (a * c ^ n) * c ^ (n * (n - 1) / 2) := by rw [(ha.pow_left n).eq]
    _ = b ^ (n + 1) * a ^ (n + 1) * c ^ (n * (n - 1) / 2 + n) := by
          rw [pow_succ, pow_add]; group
    _ = b ^ (n + 1) * a ^ (n + 1) * c ^ ((n + 1) * n / 2) := by rw [htri]

/-- For an odd prime `p`, if `c = [a, b]` commutes with `a, b` and `c ^ p = 1`, then
`(b * a) ^ p = b ^ p * a ^ p`. -/
lemma mul_pow_odd_prime_of_comm_central {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {a b : G}
    (ha : Commute (a * b * a⁻¹ * b⁻¹) a) (hb : Commute (a * b * a⁻¹ * b⁻¹) b)
    (hcp : (a * b * a⁻¹ * b⁻¹) ^ p = 1) :
    (b * a) ^ p = b ^ p * a ^ p := by
  rw [mul_pow_of_comm_central ha hb p]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rcases hodd with ⟨m, hm⟩
  have hdiv : p * (p - 1) / 2 = p * m := by
    have : p - 1 = 2 * m := by omega
    rw [this, show p * (2 * m) = 2 * (p * m) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, pow_mul, hcp, one_pow, mul_one]

/-- Every finite abelian `p`-group with `≤ p` elements of order dividing `p` is cyclic. -/
lemma cyclic_of_abelian_pgroup_card_omega1_le_p {A : Type*} [Group A] [Fintype A]
    {p : ℕ} [hp : Fact p.Prime] (hA_pg : IsPGroup p A) (hA_comm : ∀ a b : A, a * b = b * a)
    (hω : (Finset.univ.filter (fun a : A => a ^ p = 1)).card ≤ p) :
    ∃ g : A, Subgroup.zpowers g = ⊤ := by
  obtain ⟨g, _, hg_max⟩ := Finset.exists_max_image (Finset.univ : Finset A) orderOf Finset.univ_nonempty
  refine ⟨g, ?_⟩
  by_contra hne
  let S : Finset A := Finset.univ.filter (fun x : A => x ∉ Subgroup.zpowers g)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    apply hne; rw [eq_top_iff]; intro x _
    by_contra hx
    exact hemp ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S orderOf hS_ne
  have hx_not : x ∉ Subgroup.zpowers g := (Finset.mem_filter.mp hxS).2
  obtain ⟨s, hs⟩ := (IsPGroup.iff_orderOf.mp hA_pg) x
  obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp hA_pg) g
  have hs_le_r : s ≤ r := by
    have hle := hg_max x (Finset.mem_univ x)
    rw [hs, hr] at hle
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  have hs_pos : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    subst this; rw [pow_zero] at hs; exact hx_not (orderOf_eq_one_iff.mp hs ▸ Subgroup.one_mem _)
  have hxp_mem : x ^ p ∈ Subgroup.zpowers g := by
    by_contra hxp_not
    have hxpS : x ^ p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp_not⟩
    have hle := hx_min (x ^ p) hxpS
    have hord_xp : orderOf (x ^ p) = p ^ (s - 1) := by
      have hd : p ∣ orderOf x := ⟨p ^ (s - 1), by rw [hs]; conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']⟩
      rw [orderOf_pow_of_dvd hp.out.ne_zero hd, hs,
        show p ^ s = p * p ^ (s - 1) by conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ'],
        Nat.mul_div_cancel_left _ hp.out.pos]
    rw [hs, hord_xp] at hle
    have hlt : p ^ (s - 1) < p ^ s := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr (by omega)
    omega
  rcases Subgroup.mem_zpowers_iff.mp hxp_mem with ⟨kZ, hkZ⟩
  let k : ℕ := (kZ % (orderOf g : ℤ)).toNat
  have hgk : g ^ k = x ^ p := by
    have hposZ : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
    have hk_eq : (k : ℤ) = kZ % (orderOf g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg kZ hposZ.ne')
    calc g ^ k = g ^ (k : ℤ) := (zpow_natCast g k).symm
    _ = g ^ kZ := by rw [hk_eq, zpow_mod_orderOf]
    _ = x ^ p := hkZ
  have hp_dvd_k : p ∣ k := by
    have hg_pr : g ^ (k * p ^ (r - 1)) = 1 := by
      rw [pow_mul, hgk, ← pow_mul, show p * p ^ (r - 1) = p ^ r by
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']]
      have hd : orderOf x ∣ p ^ r := by rw [hs]; exact pow_dvd_pow p hs_le_r
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hd_pr : p ^ r ∣ k * p ^ (r - 1) := by
      rw [← hr]; exact orderOf_dvd_of_pow_eq_one hg_pr
    have hpr_eq : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [hpr_eq, mul_comm k (p ^ (r - 1))] at hd_pr
    exact (mul_dvd_mul_iff_left (pow_ne_zero (r - 1) hp.out.ne_zero)).mp
      (by rwa [mul_comm p (p ^ (r - 1))] at hd_pr)
  rcases hp_dvd_k with ⟨m, hm_k⟩
  let u : A := x * (g ^ m)⁻¹
  have hup : u ^ p = 1 := by
    dsimp [u]
    have hcomm : Commute x (g ^ m)⁻¹ := hA_comm _ _
    rw [hcomm.mul_pow p, inv_pow, ← pow_mul, mul_comm m p, ← hm_k, hgk, mul_inv_cancel]
  let z0 : A := g ^ (p ^ (r - 1))
  have hz0_ord : orderOf z0 = p := by
    dsimp [z0]
    have hd : p ^ (r - 1) ∣ orderOf g := ⟨p, by rw [hr]; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]⟩
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) hd, hr,
      show p ^ r = p ^ (r - 1) * p by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ],
      Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
  let W := Finset.univ.filter (fun a : A => a ^ p = 1)
  let Zfin := Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers z0)
  have hZ_sub_W : Zfin ⊆ W := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ a, ?_⟩
    rcases Subgroup.mem_zpowers_iff.mp ha.2 with ⟨t, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hz0_ord, pow_orderOf_eq_one, one_zpow]
  have hZ_card : Zfin.card = p := by
    rw [show Zfin.card = Fintype.card (Subgroup.zpowers z0) from (Fintype.card_subtype _).symm,
      ← Nat.card_eq_fintype_card, Nat.card_zpowers, hz0_ord]
  have hW_le : W.card ≤ p := hω
  have hZ_eq_W : Zfin = W := Finset.eq_of_subset_of_card_le hZ_sub_W (by omega)
  have huW : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hup⟩
  rw [← hZ_eq_W, Finset.mem_filter] at huW
  have hu_mem_g : u ∈ Subgroup.zpowers g :=
    (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g (p ^ (r - 1)))) huW.2
  have hx_eq : x = u * g ^ m := by dsimp [u]; group
  exact hx_not (hx_eq ▸ Subgroup.mul_mem _ hu_mem_g (Subgroup.npow_mem_zpowers g m))

/-- Every nontrivial normal subgroup of a finite `p`-group intersects the center nontrivially. -/
lemma inf_center_ne_bot_of_isPGroup {G : Type*} [Group G] [Fintype G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) {N : Subgroup G} [hN : N.Normal] (hN_ne : N ≠ ⊥) :
    N ⊓ Subgroup.center G ≠ ⊥ := by
  let _ : MulAction G N :=
    { smul := fun g n => ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
      one_smul := fun n => Subtype.ext (by change 1 * n.1 * 1⁻¹ = n.1; simp)
      mul_smul := fun g1 g2 n => Subtype.ext (by
        change (g1 * g2) * n.1 * (g1 * g2)⁻¹ = g1 * (g2 * n.1 * g2⁻¹) * g1⁻¹; group) }
  have hcong := hG.card_modEq_card_fixedPoints N
  have hN_pg : IsPGroup p N := hG.to_subgroup N
  obtain ⟨k, hk⟩ := hN_pg.exists_card_eq
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    subst this; rw [pow_zero] at hk
    apply hN_ne; rw [Subgroup.eq_bot_iff_forall]; intro x hx
    have hsub : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
  have hp_dvd_N : p ∣ Nat.card N := by rw [hk]; exact dvd_pow_self p (by omega)
  have hp_dvd_fix : p ∣ Nat.card (MulAction.fixedPoints G N) := by
    have hmod : Nat.card N % p = Nat.card (MulAction.fixedPoints G N) % p := hcong
    rw [Nat.mod_eq_zero_of_dvd hp_dvd_N] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod.symm
  have h1_mem : (1 : N) ∈ MulAction.fixedPoints G N := fun g =>
    Subtype.ext (by change g * 1 * g⁻¹ = 1; simp)
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints G N) :=
    @Nat.card_pos _ ⟨⟨1, h1_mem⟩⟩ _
  have hfix_gt1 : 1 < Nat.card (MulAction.fixedPoints G N) :=
    lt_of_lt_of_le hp.out.one_lt (Nat.le_of_dvd hfix_pos hp_dvd_fix)
  have hne_sub : ¬ Subsingleton (MulAction.fixedPoints G N) := fun h => by
    have := Finite.card_le_one_iff_subsingleton.mpr h; omega
  rw [not_subsingleton_iff_nontrivial] at hne_sub
  obtain ⟨⟨n, hn_fix⟩, hn_ne1⟩ := exists_ne (⟨1, h1_mem⟩ : MulAction.fixedPoints G N)
  intro hbot
  have hn_cent : n.1 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g * n.1 * g⁻¹ = n.1 := congrArg Subtype.val (hn_fix g)
    calc g * n.1 = (g * n.1 * g⁻¹) * g := by group
    _ = n.1 * g := by rw [hg]
  have hn_mem : n.1 ∈ N ⊓ Subgroup.center G := ⟨n.2, hn_cent⟩
  rw [hbot, Subgroup.mem_bot] at hn_mem
  exact hn_ne1 (Subtype.ext (Subtype.ext hn_mem))

/-- Odd-prime lifting lemma: for an odd prime `p`, `r ≥ 1`, and `u : ℕ`, if `u ^ p ≡ 1 [MOD p ^ r]`,
then `u ≡ 1 [MOD p ^ (r - 1)]`. -/
lemma mod_pow_pred_of_pow_prime_modEq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (r u : ℕ), 1 ≤ r → u ^ p ≡ 1 [MOD p ^ r] → u ≡ 1 [MOD p ^ (r - 1)] := by
  intro r u hr hup
  have hodd : 3 ≤ p := by have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [Nat.sub_self, pow_zero]; exact Nat.modEq_one
  ·
    have hu_modp : u ≡ 1 [MOD p] := by
      have h1 : u ^ p ≡ 1 [MOD p] := hup.of_dvd (dvd_pow_self p (by omega))
      have hferm : (u : ZMod p) ^ p = (u : ZMod p) := ZMod.pow_card (u : ZMod p)
      have hZ : (u : ZMod p) ^ p = (1 : ZMod p) := by
        rw [← Nat.cast_pow, ← Nat.cast_one]
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
      rw [hferm, ← Nat.cast_one] at hZ
      exact (ZMod.natCast_eq_natCast_iff u 1 p).mp hZ
    suffices hstep : ∀ s : ℕ, 1 ≤ s → s ≤ r - 1 → u ≡ 1 [MOD p ^ s] by
      exact hstep (r - 1) (by omega) le_rfl
    intro s hs1 hsle
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0; simpa using hu_modp
      · have ih' : u ≡ 1 [MOD p ^ s] := ih (by omega) (by omega)
        -- Write `u = 1 + t * p ^ s` (after reducing `u` mod `p ^ r` or directly `u ≥ 1`):
        have hu_pos : 1 ≤ u := by
          by_contra h0; have hu0 : u = 0 := by omega
          subst hu0; rw [zero_pow hp.ne_zero] at hup
          have hdiv : p ^ r ∣ 1 := by
            have := Nat.ModEq.symm hup
            rw [Nat.modEq_zero_iff_dvd] at this; exact this
          have hgt1 : 1 < p ^ r := (Nat.one_lt_pow_iff (by omega)).mpr hp.one_lt
          exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
        have hdvd_ps : p ^ s ∣ u - 1 := (Nat.modEq_iff_dvd' hu_pos).mp ih'.symm
        rcases hdvd_ps with ⟨t, ht⟩
        have hu_eq : u = 1 + t * p ^ s := by rw [mul_comm, ← ht]; omega
        -- Expand `(1 + t * p ^ s) ^ p` modulo `p ^ (s + 2)`:
        have hbinom : (1 + t * p ^ s) ^ p ≡ 1 + p * (t * p ^ s) [MOD p ^ (s + 2)] := by
          rw [add_comm 1 (t * p ^ s), add_pow]
          simp only [Nat.cast_id]
          have hsum_split : ∑ k ∈ Finset.range (p + 1), (t * p ^ s) ^ k * 1 ^ (p - k) * p.choose k =
              1 + p * (t * p ^ s) + ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ≤ k),
                (t * p ^ s) ^ k * p.choose k := by
            have h01 : Finset.range (p + 1) = insert 0 (insert 1 ((Finset.range (p + 1)).filter (fun k => 2 ≤ k))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
            conv_lhs => rw [h01]
            rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_filter]; omega),
              Finset.sum_insert (by simp only [Finset.mem_filter]; omega)]
            simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
            ring
          rw [hsum_split]
          suffices hdvd_tail : p ^ (s + 2) ∣
              ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ≤ k), (t * p ^ s) ^ k * p.choose k by
            simpa [add_zero] using
              Nat.ModEq.add_left (1 + p * (t * p ^ s)) (Nat.modEq_zero_iff_dvd.mpr hdvd_tail)
          refine Finset.dvd_sum fun k hk => ?_
          have hk_ge2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
          have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          by_cases hk2 : k = 2
          · subst hk2
            have hp_c2 : p ∣ p.choose 2 := by
              have hch : p.choose 2 = p * (p - 1) / 2 := Nat.choose_two_right p
              rcases hp.odd_of_ne_two hp2 with ⟨m, hm⟩
              rw [hch, show p - 1 = 2 * m by omega, show p * (2 * m) = 2 * (p * m) by ring,
                Nat.mul_div_cancel_left _ (by omega)]
              exact ⟨m, rfl⟩
            have hps2 : p ^ (s + 1) ∣ (t * p ^ s) ^ 2 := by
              rw [mul_pow, ← pow_mul]
              exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : s + 1 ≤ s * 2)) _
            have hmul := mul_dvd_mul hps2 hp_c2
            rwa [← pow_succ] at hmul
          · have hk3 : 3 ≤ k := by omega
            have hs1' : 1 ≤ s := by omega
            have hps3 : p ^ (s + 2) ∣ (t * p ^ s) ^ k := by
              rw [mul_pow, ← pow_mul]
              exact dvd_mul_of_dvd_right (pow_dvd_pow p (by nlinarith : s + 2 ≤ s * k)) _
            exact dvd_mul_of_dvd_left hps3 _
        have hup_s2 : (1 + t * p ^ s) ^ p ≡ 1 [MOD p ^ (s + 2)] := by
          rw [← hu_eq]; exact hup.of_dvd (pow_dvd_pow p (by omega : s + 2 ≤ r))
        have hdiff : 1 + p * (t * p ^ s) ≡ 1 [MOD p ^ (s + 2)] := hbinom.symm.trans hup_s2
        have hdvd_t : p ^ (s + 2) ∣ p * (t * p ^ s) := by
          have h0 : 1 + p * (t * p ^ s) ≡ 1 + 0 [MOD p ^ (s + 2)] := by simpa using hdiff
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h0)
        have hp_dvd_t : p ∣ t := by
          have h1 : p ^ (s + 2) = p ^ (s + 1) * p := pow_succ p (s + 1)
          have h2 : p * (t * p ^ s) = p ^ (s + 1) * t := by rw [pow_succ']; ring
          rw [h1, h2] at hdvd_t
          exact (mul_dvd_mul_iff_left (pow_ne_zero (s + 1) hp.ne_zero)).mp hdvd_t
        rcases hp_dvd_t with ⟨t', rfl⟩
        rw [hu_eq, show p * t' * p ^ s = t' * p ^ (s + 1) by rw [pow_succ']; ring]
        exact Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr ⟨t', by ring⟩)

/-- **Odd `p`-Group `σ`-Invariant Non-Cyclic Abelian Normal Subgroup Theorem**:
Let `p` be an odd prime, `P` a finite `p`-group, and `σ : MulAut P` an involution (`σ^2 = 1`).
Then EITHER `P` is cyclic (`∃ g : P, zpowers g = ⊤`), OR `P` has a `σ`-invariant abelian normal
subgroup `A ⊴ P` containing an elementary abelian subgroup `E ≤ A` of cardinality `p ^ 2`. -/
lemma noncyclic_abelian_normal_of_odd_pgroup {P : Type*} [Group P] [Fintype P]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p P)
    (σ : MulAut P) (hσ2 : ∀ x : P, σ (σ x) = x) :
    (∃ g : P, Subgroup.zpowers g = ⊤) ∨
    (∃ A : Subgroup P, A.Normal ∧ (∀ a ∈ A, σ a ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∃ E : Subgroup P, E ≤ A ∧ Fintype.card E = p ^ 2 ∧ ∀ x ∈ E, x ^ p = 1) := by
  let S : Finset (Subgroup P) := Finset.univ.filter (fun A : Subgroup P =>
    A.Normal ∧ (∀ a ∈ A, σ a ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a))
  have hbot_S : (⊥ : Subgroup P) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, inferInstance,
      fun a ha => by rw [Subgroup.mem_bot.mp ha, map_one]; exact Subgroup.one_mem _,
      fun a ha b hb => by rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩
  obtain ⟨A, hAS, hA_max⟩ := Finset.exists_max_image S (fun A => Fintype.card A) ⟨⊥, hbot_S⟩
  rcases (Finset.mem_filter.mp hAS).2 with ⟨hA_norm, hA_inv, hA_comm⟩
  have : A.Normal := hA_norm
  have hextract_E : ∀ (B : Subgroup P), (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      p < (Finset.univ.filter (fun a : B => a ^ p = 1)).card →
      ∃ E : Subgroup P, E ≤ B ∧ Fintype.card E = p ^ 2 ∧ ∀ x ∈ E, x ^ p = 1 := by
    intro B hB_comm hgt
    let W : Subgroup B :=
      { carrier := {a : B | a ^ p = 1}
        one_mem' := one_pow p
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ p = 1
          rw [(show Commute a b from Subtype.ext (hB_comm a.1 a.2 b.1 b.2)).mul_pow p, ha, hb, one_mul]
        inv_mem' := fun {a} ha => by change a⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] }
    have hW_card : Fintype.card W = (Finset.univ.filter (fun a : B => a ^ p = 1)).card := by
      rw [← Fintype.card_subtype (fun a : B => a ^ p = 1)]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    have hW_gt1 : 1 < Fintype.card W := by have := hp.out.one_lt; omega
    have hW_nontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hW_gt1
    obtain ⟨a1, ha1_ne1⟩ := exists_ne (1 : W)
    have ha1_ord : orderOf (a1.1 : B) = p :=
      ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one a1.2)).resolve_left
        (fun h1 => ha1_ne1 (Subtype.ext (orderOf_eq_one_iff.mp h1)))
    have ha1_card : Fintype.card (Subgroup.zpowers a1.1) = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, ha1_ord]
    have hex_a2 : ∃ a2 : W, a2.1 ∉ Subgroup.zpowers a1.1 := by
      by_contra hall; push Not at hall
      have hle : W ≤ Subgroup.zpowers a1.1 := fun x hx => hall ⟨x, hx⟩
      have hc : Fintype.card W ≤ Fintype.card (Subgroup.zpowers a1.1) := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_le_of_le hle
      omega
    rcases hex_a2 with ⟨a2, ha2_not⟩
    have ha2_ne1 : a2.1 ≠ 1 := fun h1 => ha2_not (h1 ▸ Subgroup.one_mem _)
    have ha2_ord : orderOf (a2.1 : B) = p :=
      ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one a2.2)).resolve_left
        (fun h1 => ha2_ne1 (orderOf_eq_one_iff.mp h1))
    let E_B : Subgroup B := Subgroup.zpowers a1.1 ⊔ Subgroup.zpowers a2.1
    have hdisj : Subgroup.zpowers a1.1 ⊓ Subgroup.zpowers a2.1 = ⊥ := by
      have hle : Subgroup.zpowers a1.1 ⊓ Subgroup.zpowers a2.1 ≤ Subgroup.zpowers a2.1 := inf_le_right
      have hdvd : Nat.card ↥(Subgroup.zpowers a1.1 ⊓ Subgroup.zpowers a2.1 : Subgroup B) ∣ p := by
        have h1 := Subgroup.card_dvd_of_le hle
        rwa [Nat.card_zpowers, ha2_ord] at h1
      rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp_eq
      · rw [Subgroup.eq_bot_iff_forall]; intro x hx
        have hsub : Subsingleton ↥(Subgroup.zpowers a1.1 ⊓ Subgroup.zpowers a2.1 : Subgroup B) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : _) 1)
      · exfalso
        have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, ha2_ord]; omega)
        exact ha2_not ((heq ▸ Subgroup.mem_zpowers a2.1).1)
    have hnorm1 : (Subgroup.zpowers a1.1).Normal :=
      ⟨fun x hx g => by
        have hgx : g * x = x * g := Subtype.ext (hB_comm g.1 g.2 x.1 x.2)
        have : g * x * g⁻¹ = x := by rw [hgx]; group
        rwa [this]⟩
    have : (Subgroup.zpowers a1.1).Normal := hnorm1
    have hE_B_card : Fintype.card E_B = p ^ 2 := by
      have hm := card_sup_mul_card_inf_of_normal (Subgroup.zpowers a1.1) (Subgroup.zpowers a2.1)
      have hbot_card : Nat.card (⊥ : Subgroup B) = 1 := by simp
      rw [hdisj, hbot_card, mul_one, Nat.card_zpowers, Nat.card_zpowers, ha1_ord, ha2_ord,
        ← sq, Nat.card_eq_fintype_card] at hm
      exact hm
    have hE_B_exp : ∀ x ∈ E_B, x ^ p = 1 := by
      intro x hx
      have hle : E_B ≤ W := sup_le (Subgroup.zpowers_le.mpr a1.2) (Subgroup.zpowers_le.mpr a2.2)
      exact hle hx
    refine ⟨E_B.map B.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
    · rw [← Nat.card_eq_fintype_card, Subgroup.card_map_of_injective B.subtype_injective,
        Nat.card_eq_fintype_card, hE_B_card]
    · rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val (hE_B_exp x hx)
  by_cases hω_gt : p < (Finset.univ.filter (fun a : A => a ^ p = 1)).card
  · exact Or.inr ⟨A, hA_norm, hA_inv, hA_comm, hextract_E A hA_comm hω_gt⟩
  ·
    obtain ⟨g, hg_top⟩ := cyclic_of_abelian_pgroup_card_omega1_le_p (hP.to_subgroup A)
      (fun a b => Subtype.ext (hA_comm a.1 a.2 b.1 b.2)) (Nat.le_of_not_lt (by convert hω_gt))
    by_cases hA_top : A = ⊤
    · left
      refine ⟨g.1, ?_⟩
      rw [eq_top_iff]; intro x _
      have hxA : (⟨x, by rw [hA_top]; trivial⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
      rcases Subgroup.mem_zpowers_iff.mp hxA with ⟨t, ht⟩
      exact ⟨t, congrArg Subtype.val ht⟩
    ·
      let C : Subgroup P := Subgroup.centralizer (A : Set P)
      have hA_le_C : A ≤ C := fun a ha b hb => (hA_comm a ha b hb).symm
      have hC_norm : C.Normal := by
        refine ⟨fun x hx y => ?_⟩
        rw [Subgroup.mem_centralizer_iff] at hx ⊢
        intro a ha
        have ha' : y⁻¹ * a * y ∈ A := by have h := hA_norm.conj_mem a ha y⁻¹; rwa [inv_inv] at h
        calc a * (y * x * y⁻¹) = y * ((y⁻¹ * a * y) * x) * y⁻¹ := by group
        _ = y * (x * (y⁻¹ * a * y)) * y⁻¹ := by rw [hx _ ha']
        _ = (y * x * y⁻¹) * a := by group
      have hC_inv : ∀ x ∈ C, σ x ∈ C := by
        intro x hx
        rw [Subgroup.mem_centralizer_iff] at hx ⊢
        intro a ha
        have ha' : σ a ∈ A := hA_inv a ha
        have hc := congrArg σ (hx (σ a) ha')
        simpa [map_mul, hσ2 a] using hc
      have hC_eq_A : C = A := by
        by_contra hC_ne
        let Cbar : Subgroup (P ⧸ A) := C.map (QuotientGroup.mk' A)
        have hCbar_norm : Cbar.Normal := by
          refine ⟨fun y hy z => ?_⟩
          rcases hy with ⟨x, hx, rfl⟩
          obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective A z
          exact ⟨w * x * w⁻¹, hC_norm.conj_mem x hx w, by simp [mul_assoc]⟩
        have hCbar_ne : Cbar ≠ ⊥ := by
          intro hbot; apply hC_ne; apply le_antisymm _ hA_le_C
          intro x hxC
          have hmem : QuotientGroup.mk' A x ∈ Cbar := ⟨x, hxC, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          exact (mk'_eq_one_iff A x).mp hmem
        have : Cbar.Normal := hCbar_norm
        let ZC : Subgroup (P ⧸ A) := Cbar ⊓ Subgroup.center (P ⧸ A)
        have hZC_ne : ZC ≠ ⊥ := inf_center_ne_bot_of_isPGroup (hP.to_quotient A) hCbar_ne
        let σbar_hom : P ⧸ A →* P ⧸ A :=
          QuotientGroup.lift A ((QuotientGroup.mk' A).comp σ.toMonoidHom)
            (fun a ha => (mk'_eq_one_iff A (σ a)).mpr (hA_inv a ha))
        have hσbar2 : ∀ q : P ⧸ A, σbar_hom (σbar_hom q) = q := by
          intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A q
          change QuotientGroup.mk' A (σ (σ x)) = QuotientGroup.mk' A x; rw [hσ2 x]
        have hZC_inv : ∀ y ∈ ZC, σbar_hom y ∈ ZC := by
          rintro y ⟨hyC, hyZ⟩
          constructor
          · rcases hyC with ⟨x, hxC, rfl⟩; exact ⟨σ x, hC_inv x hxC, rfl⟩
          · change y ∈ Subgroup.center (P ⧸ A) at hyZ
            change σbar_hom y ∈ Subgroup.center (P ⧸ A)
            rw [Subgroup.mem_center_iff] at hyZ ⊢
            intro z
            have h1 := congrArg σbar_hom (hyZ (σbar_hom z))
            simpa [map_mul, hσbar2 z] using h1
        -- Pick an element `u ∈ ZC` of exact order `p`:
        have hZC_pg : IsPGroup p ZC := (hP.to_quotient A).to_subgroup ZC
        obtain ⟨k, hk⟩ := hZC_pg.exists_card_eq
        have hk_pos : 1 ≤ k := by
          by_contra h0; have : k = 0 := by omega
          subst this; rw [pow_zero] at hk; apply hZC_ne; rw [Subgroup.eq_bot_iff_forall]; intro y hy
          have hsub : Subsingleton ZC := Finite.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : ZC) 1)
        obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card (G := ZC) p
          (by rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self p (by omega))
        have hu_ordQ : orderOf (u : P ⧸ A) = p :=
          (orderOf_injective ZC.subtype Subtype.coe_injective u).trans hu_ord
        have hu_p : (u : P ⧸ A) ^ p = 1 := hu_ordQ ▸ pow_orderOf_eq_one (u : P ⧸ A)
        let ybar : P ⧸ A := if (u : P ⧸ A) * σbar_hom u.1 = 1 then u.1 else u.1 * σbar_hom u.1
        have hybar_ZC : ybar ∈ ZC := by
          dsimp [ybar]; split_ifs
          · exact u.2
          · exact ZC.mul_mem u.2 (hZC_inv u.1 u.2)
        have hybar_ne1 : ybar ≠ 1 := by
          dsimp [ybar]; split_ifs with heq1
          · intro h1; rw [h1, orderOf_one] at hu_ordQ; exact hp.out.ne_one hu_ordQ.symm
          · exact heq1
        have hybar_inv : σbar_hom ybar = ybar ∨ σbar_hom ybar = ybar⁻¹ := by
          dsimp [ybar]; split_ifs with heq1
          · right
            exact eq_inv_of_mul_eq_one_right heq1
          · left
            rw [map_mul, hσbar2 u.1]
            exact Subgroup.mem_center_iff.mp u.2.2 (σbar_hom u.1)
        let A' : Subgroup P := (Subgroup.zpowers ybar).comap (QuotientGroup.mk' A)
        have hA_lt_A' : A < A' := by
          refine lt_of_le_of_ne (fun a ha => by
            change QuotientGroup.mk' A a ∈ Subgroup.zpowers ybar
            rw [(mk'_eq_one_iff A a).mpr ha]; exact Subgroup.one_mem _) ?_
          intro heq
          obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective A ybar
          have hxA' : x ∈ A' := by change QuotientGroup.mk' A x ∈ Subgroup.zpowers ybar; rw [hx]; exact Subgroup.mem_zpowers _
          rw [← heq] at hxA'
          exact hybar_ne1 (hx ▸ (mk'_eq_one_iff A x).mpr hxA')
        have hA'_norm : A'.Normal := by
          have hz_norm : (Subgroup.zpowers ybar).Normal := by
            refine ⟨fun w hw z => ?_⟩
            rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩
            have hc : Commute z ybar := Subgroup.mem_center_iff.mp hybar_ZC.2 z
            rw [(hc.zpow_right t).eq, mul_inv_cancel_right]
            exact Subgroup.zpow_mem_zpowers ybar t
          exact hz_norm.comap (QuotientGroup.mk' A)
        have hA'_inv : ∀ x ∈ A', σ x ∈ A' := by
          intro x hx
          change QuotientGroup.mk' A (σ x) ∈ Subgroup.zpowers ybar
          change QuotientGroup.mk' A x ∈ Subgroup.zpowers ybar at hx
          rcases Subgroup.mem_zpowers_iff.mp hx with ⟨t, ht⟩
          have hσx : QuotientGroup.mk' A (σ x) = σbar_hom (QuotientGroup.mk' A x) := rfl
          rw [hσx, ← ht, map_zpow]
          rcases hybar_inv with h1 | h2
          · rw [h1]; exact Subgroup.zpow_mem_zpowers ybar t
          · rw [h2, inv_zpow, ← zpow_neg]; exact Subgroup.zpow_mem_zpowers ybar (-t)
        have hA'_comm : ∀ a ∈ A', ∀ b ∈ A', a * b = b * a := by
          obtain ⟨y0, hy0⟩ := QuotientGroup.mk'_surjective A ybar
          have hy0_C : y0 ∈ C := by
            rcases hybar_ZC.1 with ⟨c, hcC, hcy⟩
            have hdiff : c⁻¹ * y0 ∈ A := by rw [← mk'_eq_one_iff A, map_mul, map_inv, hcy, hy0, inv_mul_cancel]
            rw [show y0 = c * (c⁻¹ * y0) by group]; exact C.mul_mem hcC (hA_le_C hdiff)
          intro a ha b hb
          rcases Subgroup.mem_zpowers_iff.mp ha with ⟨t1, ht1⟩
          rcases Subgroup.mem_zpowers_iff.mp hb with ⟨t2, ht2⟩
          have ha_diff : y0 ^ (-t1) * a ∈ A := by
            rw [← mk'_eq_one_iff A, map_mul, map_zpow, hy0, ← ht1, zpow_neg, inv_mul_cancel]
          have hb_diff : y0 ^ (-t2) * b ∈ A := by
            rw [← mk'_eq_one_iff A, map_mul, map_zpow, hy0, ← ht2, zpow_neg, inv_mul_cancel]
          let a0 := y0 ^ (-t1) * a
          let b0 := y0 ^ (-t2) * b
          have ha_eq : a = y0 ^ t1 * a0 := by dsimp [a0]; group
          have hb_eq : b = y0 ^ t2 * b0 := by dsimp [b0]; group
          have hc1 : Commute y0 a0 := (Subgroup.mem_centralizer_iff.mp hy0_C a0 ha_diff).symm
          have hc2 : Commute y0 b0 := (Subgroup.mem_centralizer_iff.mp hy0_C b0 hb_diff).symm
          have hc3 : Commute a0 b0 := hA_comm a0 ha_diff b0 hb_diff
          rw [ha_eq, hb_eq]
          have h_y : Commute (y0 ^ t1) (y0 ^ t2) := (Commute.refl y0).zpow_zpow t1 t2
          calc y0 ^ t1 * a0 * (y0 ^ t2 * b0) = y0 ^ t1 * (a0 * y0 ^ t2) * b0 := by group
          _ = y0 ^ t1 * (y0 ^ t2 * a0) * b0 := by rw [(hc1.zpow_left t2).symm.eq]
          _ = (y0 ^ t1 * y0 ^ t2) * (a0 * b0) := by group
          _ = (y0 ^ t2 * y0 ^ t1) * (b0 * a0) := by rw [h_y.eq, hc3.eq]
          _ = y0 ^ t2 * (y0 ^ t1 * b0) * a0 := by group
          _ = y0 ^ t2 * (b0 * y0 ^ t1) * a0 := by rw [(hc2.zpow_left t1).eq]
          _ = y0 ^ t2 * b0 * (y0 ^ t1 * a0) := by group
        have hA'_S : A' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'_norm, hA'_inv, hA'_comm⟩
        have hmax := hA_max A' hA'_S
        have hlt_card : Fintype.card A < Fintype.card A' := by
          have h1 : Nat.card A ≤ Nat.card A' := Subgroup.card_le_of_le hA_lt_A'.le
          have h2 : Nat.card A ≠ Nat.card A' := fun hc => hA_lt_A'.ne (Subgroup.eq_of_le_of_card_ge hA_lt_A'.le hc.ge)
          simpa [Nat.card_eq_fintype_card] using (show Nat.card A < Nat.card A' by omega)
        omega
      obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp (hP.to_subgroup A)) g
      have hgG_ord : orderOf (g : P) = p ^ r :=
        (orderOf_injective A.subtype Subtype.coe_injective g).trans hr
      have hr_pos : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        subst this; rw [pow_zero] at hr
        have hA_bot : A = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]; intro x hx
          have hxA : (⟨x, hx⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
          rcases Subgroup.mem_zpowers_iff.mp hxA with ⟨t, ht⟩
          have hg1 : g = 1 := orderOf_eq_one_iff.mp hr
          rw [hg1, one_zpow] at ht
          exact congrArg Subtype.val ht.symm
        have hC_top : C = ⊤ := by
          rw [eq_top_iff]; intro x _; rw [Subgroup.mem_centralizer_iff]
          intro a ha; rw [hA_bot] at ha; rw [Subgroup.mem_bot.mp ha]; simp
        exact hA_top (hC_eq_A.symm.trans hC_top)
      have hconj_g : ∀ x : P, ∃ u : ℕ, x * g.1 * x⁻¹ = g.1 ^ u := by
        intro x
        have hmem : x * g.1 * x⁻¹ ∈ A := hA_norm.conj_mem g.1 g.2 x
        have hmem' : (⟨x * g.1 * x⁻¹, hmem⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
        rcases Subgroup.mem_zpowers_iff.mp hmem' with ⟨t, ht⟩
        have hposZ : (0 : ℤ) < (orderOf (g : P) : ℤ) := Nat.cast_pos.mpr (orderOf_pos _)
        let u : ℕ := (t % (orderOf (g : P) : ℤ)).toNat
        refine ⟨u, ?_⟩
        have huZ : (u : ℤ) = t % (orderOf (g : P) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hposZ.ne')
        have hval : g.1 ^ t = x * g.1 * x⁻¹ := by simpa using congrArg Subtype.val ht
        rw [← hval, ← zpow_natCast, huZ, zpow_mod_orderOf]
      -- Pick any `b0 ∈ P \ A` with `b0 ^ p ∈ A` (from an element of order `p` in `P ⧸ A ≠ ⊥`):
      have hPA_ne1 : Fintype.card (P ⧸ A) ≠ 1 := by
        intro h1; apply hA_top; rw [eq_top_iff]; intro x _
        have hsub : Subsingleton (P ⧸ A) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact (mk'_eq_one_iff A x).mp (Subsingleton.elim _ _)
      obtain ⟨kp, hkp⟩ := (hP.to_quotient A).exists_card_eq
      have hkp_pos : 1 ≤ kp := by
        by_contra h0; have : kp = 0 := by omega
        subst this; rw [Nat.card_eq_fintype_card, pow_zero] at hkp; omega
      obtain ⟨bbar, hbbar_ord⟩ := exists_prime_orderOf_dvd_card (G := P ⧸ A) p
        (by rw [← Nat.card_eq_fintype_card, hkp]; exact dvd_pow_self p (by omega))
      obtain ⟨b, hb_mk⟩ := QuotientGroup.mk'_surjective A bbar
      have hb_notA : b ∉ A := by
        intro hbA; have : bbar = 1 := hb_mk ▸ (mk'_eq_one_iff A b).mpr hbA
        rw [this, orderOf_one] at hbbar_ord; exact hp.out.ne_one hbbar_ord.symm
      have hbp_memA : b ^ p ∈ A := by
        rw [← mk'_eq_one_iff A, map_pow, hb_mk, ← hbbar_ord, pow_orderOf_eq_one]
      obtain ⟨u, hbu⟩ := hconj_g b
      have hup_mod : u ^ p ≡ 1 [MOD p ^ r] := by
        have hbp_comm : b ^ p * g.1 * (b ^ p)⁻¹ = g.1 := by
          rw [hA_comm (b ^ p) hbp_memA g.1 g.2]; group
        have hit := conj_pow_iterate hbu p
        rw [hbp_comm] at hit
        have hm := pow_inj_mod.mp ((pow_one g.1).trans hit)
        rw [hgG_ord] at hm
        exact hm.symm
      have hu_mod : u ≡ 1 [MOD p ^ (r - 1)] := mod_pow_pred_of_pow_prime_modEq_one hp.out hp2 r u hr_pos hup_mod
      -- Note `u ≢ 1 [MOD p ^ r]` since `b ∉ A = C_P(A)`:
      have hu_not_modr : ¬ (u ≡ 1 [MOD p ^ r]) := by
        intro hmr
        have hbg : b * g.1 * b⁻¹ = g.1 := by
          rw [hbu, ← pow_mod_orderOf g.1 u, hgG_ord, hmr, ← hgG_ord, pow_mod_orderOf g.1 1, pow_one]
        have hbC : b ∈ C := by
          rw [Subgroup.mem_centralizer_iff]; intro a ha
          have haA : (⟨a, ha⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
          rcases Subgroup.mem_zpowers_iff.mp haA with ⟨t, ht⟩
          have ha_eq : a = g.1 ^ t := (congrArg Subtype.val ht).symm
          rw [ha_eq]
          have hcomm_bg : Commute b g.1 := by
            rw [commute_iff_eq]; calc b * g.1 = (b * g.1 * b⁻¹) * b := by group
            _ = g.1 * b := by rw [hbg]
          exact (hcomm_bg.zpow_right t).symm.eq
        exact hb_notA (hC_eq_A ▸ hbC)
      have hr_ge2 : 2 ≤ r := by
        by_contra hlt2
        have hr1 : r = 1 := by omega
        subst hr1; rw [pow_one] at hu_not_modr
        have h1 : u ^ p ≡ 1 [MOD p] := by simpa using hup_mod
        have hZ : (u : ZMod p) ^ p = (1 : ZMod p) := by
          rw [← Nat.cast_pow, ← Nat.cast_one]
          exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
        rw [ZMod.pow_card, ← Nat.cast_one] at hZ
        exact hu_not_modr ((ZMod.natCast_eq_natCast_iff u 1 p).mp hZ)
      let z0 : P := g.1 ^ (p ^ (r - 1))
      have hz0_ord : orderOf z0 = p := by
        dsimp [z0]
        have hd : p ^ (r - 1) ∣ orderOf g.1 := ⟨p, by rw [hgG_ord]; conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]⟩
        rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) hd, hgG_ord,
          show p ^ r = p ^ (r - 1) * p by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ],
          Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
      have hz0_A : z0 ∈ A := A.pow_mem g.2 _
      have hz0_p : z0 ^ p = 1 := hz0_ord ▸ pow_orderOf_eq_one z0
      have hz0_cent : ∀ x : P, Commute x z0 := by
        intro x
        obtain ⟨ux, hux⟩ := hconj_g x
        have hux_modp : ux ≡ 1 [MOD p] := by
          obtain ⟨sx, hsx⟩ := (IsPGroup.iff_orderOf.mp hP) x
          have hx_pow : x ^ (p ^ sx) = 1 := hsx ▸ pow_orderOf_eq_one x
          have hit := conj_pow_iterate hux (p ^ sx)
          rw [hx_pow, one_mul, inv_one, mul_one] at hit
          have hm : 1 ≡ ux ^ (p ^ sx) [MOD p ^ r] := by
            have h0 := pow_inj_mod.mp ((pow_one g.1).trans hit)
            rw [hgG_ord] at h0; exact h0
          have hm_p : ux ^ (p ^ sx) ≡ 1 [MOD p] := hm.symm.of_dvd (dvd_pow_self p (by omega))
          have hZ : (ux : ZMod p) ^ (p ^ sx) = (1 : ZMod p) := by
            rw [← Nat.cast_pow, ← Nat.cast_one]
            exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm_p
          have hpow_ps : ∀ k : ℕ, (ux : ZMod p) ^ (p ^ k) = (ux : ZMod p) := by
            intro k; induction k with
            | zero => simp
            | succ k ihk => rw [pow_succ, pow_mul, ihk, ZMod.pow_card]
          rw [hpow_ps sx, ← Nat.cast_one] at hZ
          exact (ZMod.natCast_eq_natCast_iff ux 1 p).mp hZ
        have hxz0 : x * z0 * x⁻¹ = z0 := by
          dsimp [z0]
          calc x * g.1 ^ (p ^ (r - 1)) * x⁻¹ = (x * g.1 * x⁻¹) ^ (p ^ (r - 1)) := by simp
          _ = (g.1 ^ ux) ^ (p ^ (r - 1)) := by rw [hux]
          _ = (g.1 ^ (p ^ (r - 1))) ^ ux := by rw [← pow_mul, mul_comm, pow_mul]
          _ = z0 ^ (ux % orderOf z0) := (pow_mod_orderOf z0 ux).symm
          _ = z0 ^ (1 % p) := by rw [hz0_ord]; exact congrArg (z0 ^ ·) hux_modp
          _ = z0 := by rw [Nat.mod_eq_of_lt hp.out.one_lt, pow_one]
        rw [commute_iff_eq]
        calc x * z0 = (x * z0 * x⁻¹) * x := by group
        _ = z0 * x := by rw [hxz0]
      let L : Subgroup P :=
        { carrier := {x : P | x * g.1 * x⁻¹ * g.1⁻¹ ∈ Subgroup.zpowers z0}
          one_mem' := by simp
          mul_mem' := by
            intro x y hx hy
            change (x * y) * g.1 * (x * y)⁻¹ * g.1⁻¹ ∈ Subgroup.zpowers z0
            have hy_eq : y * g.1 * y⁻¹ = (y * g.1 * y⁻¹ * g.1⁻¹) * g.1 := by group
            have hx_comm : x * (y * g.1 * y⁻¹ * g.1⁻¹) * x⁻¹ = y * g.1 * y⁻¹ * g.1⁻¹ := by
              rcases Subgroup.mem_zpowers_iff.mp hy with ⟨t, ht⟩
              rw [← ht]
              have hc : Commute x z0 := hz0_cent x
              rw [(hc.zpow_right t).eq, mul_inv_cancel_right]
            have hdecomp : (x * y) * g.1 * (x * y)⁻¹ * g.1⁻¹ =
                (y * g.1 * y⁻¹ * g.1⁻¹) * (x * g.1 * x⁻¹ * g.1⁻¹) := by
              rw [← hx_comm]; group
            rw [hdecomp]
            exact Subgroup.mul_mem _ hy hx
          inv_mem' := by
            intro x hx
            change x⁻¹ * g.1 * x⁻¹⁻¹ * g.1⁻¹ ∈ Subgroup.zpowers z0
            have hinv_eq : x⁻¹ * g.1 * x * g.1⁻¹ = (x⁻¹ * (x * g.1 * x⁻¹ * g.1⁻¹) * x)⁻¹ := by group
            have hx_comm : x⁻¹ * (x * g.1 * x⁻¹ * g.1⁻¹) * x = x * g.1 * x⁻¹ * g.1⁻¹ := by
              rcases Subgroup.mem_zpowers_iff.mp hx with ⟨t, ht⟩
              rw [← ht]
              have hc : Commute x⁻¹ z0 := (hz0_cent x).inv_left
              rw [(hc.zpow_right t).eq]; group
            rw [inv_inv, hinv_eq, hx_comm]
            exact Subgroup.inv_mem _ hx }
      have hL_pres : ∀ τ : MulAut P, (∀ a ∈ A, τ a ∈ A) → ∀ x ∈ L, τ x ∈ L := by
        intro τ hτA x hx
        have hτg_mem : (⟨τ g.1, hτA g.1 g.2⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
        rcases Subgroup.mem_zpowers_iff.mp hτg_mem with ⟨t, ht⟩
        have hτg : g.1 ^ t = τ g.1 := congrArg Subtype.val ht
        have hτz0 : τ z0 ∈ Subgroup.zpowers z0 := by
          have hmem : (⟨τ z0, hτA z0 hz0_A⟩ : A) ∈ Subgroup.zpowers g := by rw [hg_top]; trivial
          have hord_eq : (τ z0) ^ p = 1 := by rw [← map_pow, hz0_p, map_one]
          have hZ_sub : Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) ⊆
              Finset.univ.filter (fun a : A => a ^ p = 1) := by
            intro a ha; rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Subgroup.mem_zpowers_iff.mp ha.2 with ⟨k, rfl⟩
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
            have : (⟨z0, hz0_A⟩ : A) ^ p = 1 := Subtype.ext hz0_p
            rw [this, one_zpow]
          have hZc : (Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A))).card = p := by
            rw [show _ = Fintype.card (Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) from (Fintype.card_subtype _).symm,
              ← Nat.card_eq_fintype_card, Nat.card_zpowers,
              show orderOf (⟨z0, hz0_A⟩ : A) = p from
                (orderOf_injective A.subtype Subtype.coe_injective ⟨z0, hz0_A⟩).symm.trans hz0_ord]
          have heq := Finset.eq_of_subset_of_card_le hZ_sub (by omega)
          have hmemW : (⟨τ z0, hτA z0 hz0_A⟩ : A) ∈ Finset.univ.filter (fun a : A => a ^ p = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hord_eq⟩
          rw [← heq, Finset.mem_filter] at hmemW
          rcases Subgroup.mem_zpowers_iff.mp hmemW.2 with ⟨k, hk⟩
          exact ⟨k, congrArg Subtype.val hk⟩
        have hcomm_gt : τ x * (g.1 ^ t) * (τ x)⁻¹ * (g.1 ^ t)⁻¹ ∈ Subgroup.zpowers z0 := by
          rw [hτg]
          have heq : τ x * τ g.1 * (τ x)⁻¹ * (τ g.1)⁻¹ = τ (x * g.1 * x⁻¹ * g.1⁻¹) := by
            simp [map_mul, map_inv]
          rw [heq]
          rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, hk⟩
          rw [← hk, map_zpow]
          exact Subgroup.zpow_mem _ hτz0 k
        obtain ⟨v, hv⟩ := hconj_g (τ x)
        have ht_cop : Nat.Coprime (Int.natAbs t) p := by
          have ho : orderOf (g.1 ^ t) = p ^ r := by
            rw [hτg]
            exact (orderOf_injective τ.toMonoidHom τ.injective g.1).trans hgG_ord
          by_contra hnot
          have hp_t : p ∣ Int.natAbs t := by
            by_contra hnd; exact hnot ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hnd).symm
          have hp_tZ : (p : ℤ) ∣ t := Int.natCast_dvd.mpr hp_t
          rcases hp_tZ with ⟨t', rfl⟩
          have hpow_pr1 : (g.1 ^ ((p : ℤ) * t')) ^ (p ^ (r - 1)) = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm ((p : ℤ) * t'), ← mul_assoc,
              show ((p ^ (r - 1) : ℕ) : ℤ) * (p : ℤ) = ((p ^ r : ℕ) : ℤ) by
                push_cast; rw [← pow_succ]; congr 1; omega,
              zpow_mul, zpow_natCast, ← hgG_ord, pow_orderOf_eq_one, one_zpow]
          have hdvd := orderOf_dvd_of_pow_eq_one hpow_pr1
          rw [ho] at hdvd
          have hle := Nat.le_of_dvd (pow_pos hp.out.pos _) hdvd
          have hlt : p ^ (r - 1) < p ^ r := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr (by omega)
          omega
        have hgt_p : (τ x * g.1 ^ t * (τ x)⁻¹ * (g.1 ^ t)⁻¹) ^ p = 1 := by
          rcases Subgroup.mem_zpowers_iff.mp hcomm_gt with ⟨k, hk⟩
          rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz0_p, one_zpow]
        have hconj_gt : τ x * g.1 ^ t * (τ x)⁻¹ * (g.1 ^ t)⁻¹ = (τ x * g.1 * (τ x)⁻¹ * g.1⁻¹) ^ t := by
          have hcomm_ab : Commute (τ x * g.1 * (τ x)⁻¹) g.1 := by
            rw [hv]; exact (Commute.refl g.1).pow_left v
          rw [(hcomm_ab.inv_right).mul_zpow t, inv_zpow]
          congr 1
          simp
        rw [hconj_gt, ← zpow_natCast, ← zpow_mul, mul_comm t (p : ℤ), zpow_mul, zpow_natCast] at hgt_p
        let w : A := ⟨(τ x * g.1 * (τ x)⁻¹ * g.1⁻¹) ^ p, A.pow_mem (A.mul_mem (hA_norm.conj_mem g.1 g.2 (τ x)) (A.inv_mem g.2)) p⟩
        have hwt : w ^ t = 1 := Subtype.ext hgt_p
        have hw_abs : w ^ Int.natAbs t = 1 := by
          rcases Int.natAbs_eq t with ht1 | ht2
          · rw [← zpow_natCast, ← ht1]; exact hwt
          · have h1 : w ^ (-(Int.natAbs t : ℤ)) = 1 := by rwa [← ht2]
            rw [zpow_neg, inv_eq_one, zpow_natCast] at h1; exact h1
        obtain ⟨kw, hkw⟩ := (hP.to_subgroup A) w
        have hw1 : w = 1 := orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_coprimes (ht_cop.pow_right kw)
            (orderOf_dvd_of_pow_eq_one hw_abs) (orderOf_dvd_of_pow_eq_one hkw))
        have hZ_sub : Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) ⊆
            Finset.univ.filter (fun a : A => a ^ p = 1) := by
          intro a ha; rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Subgroup.mem_zpowers_iff.mp ha.2 with ⟨k, rfl⟩
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          have : (⟨z0, hz0_A⟩ : A) ^ p = 1 := Subtype.ext hz0_p
          rw [this, one_zpow]
        have hZc : (Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A))).card = p := by
          rw [show _ = Fintype.card (Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) from (Fintype.card_subtype _).symm,
            ← Nat.card_eq_fintype_card, Nat.card_zpowers,
            show orderOf (⟨z0, hz0_A⟩ : A) = p from
              (orderOf_injective A.subtype Subtype.coe_injective ⟨z0, hz0_A⟩).symm.trans hz0_ord]
        have heq := Finset.eq_of_subset_of_card_le hZ_sub (by omega)
        have hmemW : (⟨τ x * g.1 * (τ x)⁻¹ * g.1⁻¹, A.mul_mem (hA_norm.conj_mem g.1 g.2 (τ x)) (A.inv_mem g.2)⟩ : A) ∈
            Finset.univ.filter (fun a : A => a ^ p = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
        rw [← heq, Finset.mem_filter] at hmemW
        rcases Subgroup.mem_zpowers_iff.mp hmemW.2 with ⟨k, hk⟩
        exact ⟨k, congrArg Subtype.val hk⟩
      have hA_le_L : A ≤ L := fun a ha => by
        change a * g.1 * a⁻¹ * g.1⁻¹ ∈ Subgroup.zpowers z0
        rw [hA_comm a ha g.1 g.2]; group; exact Subgroup.one_mem _
      have hb_mem_L : b ∈ L := by
        change b * g.1 * b⁻¹ * g.1⁻¹ ∈ Subgroup.zpowers z0
        rw [hbu]
        have h1 : (1 : ℕ) % p ^ (r - 1) = 1 := Nat.mod_eq_of_lt ((Nat.one_lt_pow_iff (by omega)).mpr hp.out.one_lt)
        have h2 : u % p ^ (r - 1) = 1 := Eq.trans hu_mod h1
        have hu_ge1 : 1 ≤ u := by
          by_contra h0; have hu0 : u = 0 := by omega
          rw [hu0, Nat.zero_mod] at h2; omega
        obtain ⟨k, hk⟩ : p ^ (r - 1) ∣ u - 1 := (Nat.modEq_iff_dvd' hu_ge1).mp hu_mod.symm
        have hu_eq : u = 1 + p ^ (r - 1) * k := by omega
        rw [hu_eq, add_comm 1, pow_add, pow_one, mul_inv_cancel_right, pow_mul]
        exact Subgroup.npow_mem_zpowers z0 k
      have hL_norm : L.Normal := ⟨fun x hx w => hL_pres (MulAut.conj w) (fun a ha => hA_norm.conj_mem a ha w) x hx⟩
      have hL_inv : ∀ x ∈ L, σ x ∈ L := hL_pres σ hA_inv
      have hL_comm_z0 : ∀ x ∈ L, ∀ y ∈ L, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z0 := by
        have hL_modA : ∀ x ∈ L, ∃ j : ℕ, b ^ j * x⁻¹ ∈ A := by
          intro x hx
          let ψ : L →* Subgroup.zpowers z0 :=
            { toFun := fun x => ⟨x.1 * g.1 * x.1⁻¹ * g.1⁻¹, x.2⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun x y => Subtype.ext (by
                change (x.1 * y.1) * g.1 * (x.1 * y.1)⁻¹ * g.1⁻¹ =
                  (x.1 * g.1 * x.1⁻¹ * g.1⁻¹) * (y.1 * g.1 * y.1⁻¹ * g.1⁻¹)
                have hy_eq : y.1 * g.1 * y.1⁻¹ = (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) * g.1 := by group
                have hx_comm : x.1 * (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) * x.1⁻¹ = y.1 * g.1 * y.1⁻¹ * g.1⁻¹ := by
                  rcases Subgroup.mem_zpowers_iff.mp y.2 with ⟨t, ht⟩
                  rw [← ht, ((hz0_cent x.1).zpow_right t).eq, mul_inv_cancel_right]
                have hzz : Commute (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) (x.1 * g.1 * x.1⁻¹ * g.1⁻¹) := by
                  rcases Subgroup.mem_zpowers_iff.mp y.2 with ⟨t1, ht1⟩
                  rcases Subgroup.mem_zpowers_iff.mp x.2 with ⟨t2, ht2⟩
                  rw [← ht1, ← ht2]; exact (Commute.refl z0).zpow_zpow t1 t2
                calc (x.1 * y.1) * g.1 * (x.1 * y.1)⁻¹ * g.1⁻¹
                    = x.1 * ((y.1 * g.1 * y.1⁻¹ * g.1⁻¹) * g.1) * x.1⁻¹ * g.1⁻¹ := by rw [← hy_eq]; group
                _ = (x.1 * (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) * x.1⁻¹) * (x.1 * g.1 * x.1⁻¹ * g.1⁻¹) := by group
                _ = (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) * (x.1 * g.1 * x.1⁻¹ * g.1⁻¹) := by rw [hx_comm]
                _ = (x.1 * g.1 * x.1⁻¹ * g.1⁻¹) * (y.1 * g.1 * y.1⁻¹ * g.1⁻¹) := hzz.eq) }
          have hψb_ne1 : ψ ⟨b, hb_mem_L⟩ ≠ 1 := by
            intro h1
            have hbg : b * g.1 * b⁻¹ = g.1 := by
              have hv := congrArg Subtype.val h1
              change b * g.1 * b⁻¹ * g.1⁻¹ = 1 at hv
              exact eq_of_mul_inv_eq_one hv
            have hbC : b ∈ C := by
              rw [Subgroup.mem_centralizer_iff]; intro a ha
              rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨a, ha⟩ : A) ∈ _) with ⟨t, ht⟩
              have ha_eq : a = g.1 ^ t := by simpa using (congrArg Subtype.val ht).symm
              rw [ha_eq]
              have hc : Commute b g.1 := by rw [commute_iff_eq]; calc b * g.1 = (b * g.1 * b⁻¹) * b := by group
                _ = g.1 * b := by rw [hbg]
              exact (hc.zpow_right t).symm.eq
            exact hb_notA (hC_eq_A ▸ hbC)
          have hψ_surj : Subgroup.zpowers (ψ ⟨b, hb_mem_L⟩) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            have hord : orderOf (ψ ⟨b, hb_mem_L⟩) = p := by
              have hp1 : (ψ ⟨b, hb_mem_L⟩) ^ p = 1 := by
                rcases Subgroup.mem_zpowers_iff.mp hb_mem_L with ⟨t, ht⟩
                apply Subtype.ext; change (b * g.1 * b⁻¹ * g.1⁻¹) ^ p = 1
                rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz0_p, one_zpow]
              exact ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
                (fun h1 => hψb_ne1 (orderOf_eq_one_iff.mp h1))
            have hGcard : Nat.card (Subgroup.zpowers z0) = p := by rw [Nat.card_zpowers, hz0_ord]
            rw [Nat.card_zpowers, hord, hGcard]
          have hmem_z : ψ ⟨x, hx⟩ ∈ Subgroup.zpowers (ψ ⟨b, hb_mem_L⟩) := by rw [hψ_surj]; trivial
          rcases Subgroup.mem_zpowers_iff.mp hmem_z with ⟨jZ, hjZ⟩
          let j : ℕ := (jZ % (p : ℤ)).toNat
          have hj_eq : (ψ ⟨b, hb_mem_L⟩) ^ j = ψ ⟨x, hx⟩ := by
            have hjZ' : (j : ℤ) = jZ % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg jZ (Nat.cast_pos.mpr hp.out.pos).ne')
            have hord : orderOf (ψ ⟨b, hb_mem_L⟩) = p := by
              have hp1 : (ψ ⟨b, hb_mem_L⟩) ^ p = 1 := by
                rcases Subgroup.mem_zpowers_iff.mp hb_mem_L with ⟨t, ht⟩
                apply Subtype.ext; change (b * g.1 * b⁻¹ * g.1⁻¹) ^ p = 1
                rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz0_p, one_zpow]
              exact ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
                (fun h1 => hψb_ne1 (orderOf_eq_one_iff.mp h1))
            have hordZ : (p : ℤ) = (orderOf (ψ ⟨b, hb_mem_L⟩) : ℤ) := congrArg Nat.cast hord.symm
            calc (ψ ⟨b, hb_mem_L⟩) ^ j = (ψ ⟨b, hb_mem_L⟩) ^ (j : ℤ) := (zpow_natCast _ _).symm
            _ = (ψ ⟨b, hb_mem_L⟩) ^ jZ := by rw [hjZ', hordZ, zpow_mod_orderOf]
            _ = ψ ⟨x, hx⟩ := hjZ
          refine ⟨j, ?_⟩
          have hψ_diff : ψ (⟨b, hb_mem_L⟩ ^ j * ⟨x, hx⟩⁻¹) = 1 := by
            rw [map_mul, map_pow, map_inv, hj_eq, mul_inv_cancel]
          have hcg : (b ^ j * x⁻¹) * g.1 * (b ^ j * x⁻¹)⁻¹ = g.1 :=
            eq_of_mul_inv_eq_one (congrArg Subtype.val hψ_diff)
          have hmemC : b ^ j * x⁻¹ ∈ C := by
            rw [Subgroup.mem_centralizer_iff]; intro a ha
            rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨a, ha⟩ : A) ∈ _) with ⟨t, ht⟩
            have ha_eq : a = g.1 ^ t := by simpa using (congrArg Subtype.val ht).symm
            rw [ha_eq]
            have hc : Commute (b ^ j * x⁻¹) g.1 := by
              rw [commute_iff_eq]; calc (b ^ j * x⁻¹) * g.1 = ((b ^ j * x⁻¹) * g.1 * (b ^ j * x⁻¹)⁻¹) * (b ^ j * x⁻¹) := by group
              _ = g.1 * (b ^ j * x⁻¹) := by rw [hcg]
            exact (hc.zpow_right t).symm.eq
          exact hC_eq_A ▸ hmemC
        intro x hx y hy
        obtain ⟨jx, hjx⟩ := hL_modA x hx
        obtain ⟨jy, hjy⟩ := hL_modA y hy
        let ax := (b ^ jx * x⁻¹)⁻¹
        let ay := (b ^ jy * y⁻¹)⁻¹
        have haxA : ax ∈ A := A.inv_mem hjx
        have hayA : ay ∈ A := A.inv_mem hjy
        have hx_eq : x = ax * b ^ jx := by dsimp [ax]; group
        have hy_eq : y = ay * b ^ jy := by dsimp [ay]; group
        have hba_z0 : ∀ a ∈ A, b * a * b⁻¹ * a⁻¹ ∈ Subgroup.zpowers z0 := by
          intro a ha
          rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨a, ha⟩ : A) ∈ _) with ⟨t, ht⟩
          have ha_eq : a = g.1 ^ t := by simpa using (congrArg Subtype.val ht).symm
          rw [ha_eq]
          have hcb : Commute (b * g.1 * b⁻¹) g.1 := by rw [hbu]; exact (Commute.refl g.1).pow_left u
          have heq : b * g.1 ^ t * b⁻¹ * (g.1 ^ t)⁻¹ = (b * g.1 * b⁻¹ * g.1⁻¹) ^ t := by
            rw [(hcb.inv_right).mul_zpow t, inv_zpow]; congr 1
            simp
          rw [heq]; exact Subgroup.zpow_mem (Subgroup.zpowers z0) hb_mem_L t
        have hbj_a : ∀ (k : ℕ) (a : P), a ∈ A → b ^ k * a * (b ^ k)⁻¹ * a⁻¹ ∈ Subgroup.zpowers z0 := by
          intro k
          induction k with
          | zero => intro a _; simp
          | succ k ihk =>
            intro a ha
            have h1 := ihk a ha
            have h2 := hba_z0 (b ^ k * a * (b ^ k)⁻¹) (hA_norm.conj_mem a ha (b ^ k))
            have hid : b ^ (k + 1) * a * (b ^ (k + 1))⁻¹ * a⁻¹ =
                (b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ * (b ^ k * a * (b ^ k)⁻¹)⁻¹) *
                (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) := by rw [pow_succ']; group
            rw [hid]; exact Subgroup.mul_mem _ h2 h1
        have hz_norm : (Subgroup.zpowers z0).Normal := ⟨fun w hw g0 => by
          rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩
          rw [((hz0_cent g0).zpow_right t).eq, mul_inv_cancel_right]; exact Subgroup.zpow_mem_zpowers z0 t⟩
        have : (Subgroup.zpowers z0).Normal := hz_norm
        have hcomm_mod : ∀ u v : P, u * v * u⁻¹ * v⁻¹ ∈ Subgroup.zpowers z0 ↔
            QuotientGroup.mk' (Subgroup.zpowers z0) u * QuotientGroup.mk' (Subgroup.zpowers z0) v =
            QuotientGroup.mk' (Subgroup.zpowers z0) v * QuotientGroup.mk' (Subgroup.zpowers z0) u := by
          intro u v
          rw [← mk'_eq_one_iff (Subgroup.zpowers z0), map_mul, map_mul, map_mul, map_inv, map_inv]
          constructor
          · intro h
            let π := QuotientGroup.mk' (Subgroup.zpowers z0)
            calc π u * π v = (π u * π v * (π u)⁻¹ * (π v)⁻¹) * (π v * π u) := by group
            _ = π v * π u := by rw [h, one_mul]
          · intro h; rw [h]; group
        rw [hcomm_mod x y, hx_eq, hy_eq, map_mul, map_mul]
        have hc1 := (hcomm_mod ax ay).mp (by rw [hA_comm ax haxA ay hayA]; group; exact Subgroup.one_mem _)
        have hc2 := (hcomm_mod (b ^ jx) ay).mp (hbj_a jx ay hayA)
        have hc3 := (hcomm_mod (b ^ jy) ax).mp (hbj_a jy ax haxA)
        have hc4 : QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) * QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy) =
            QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy) * QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) := by
          rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm]
        calc _ = QuotientGroup.mk' (Subgroup.zpowers z0) ax *
              (QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) * QuotientGroup.mk' (Subgroup.zpowers z0) ay) *
              QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy) := by group
        _ = (QuotientGroup.mk' (Subgroup.zpowers z0) ax * QuotientGroup.mk' (Subgroup.zpowers z0) ay) *
              (QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) * QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy)) := by
              rw [hc2]; group
        _ = (QuotientGroup.mk' (Subgroup.zpowers z0) ay * QuotientGroup.mk' (Subgroup.zpowers z0) ax) *
              (QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy) * QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx)) := by
              rw [hc1, hc4]
        _ = QuotientGroup.mk' (Subgroup.zpowers z0) ay *
              (QuotientGroup.mk' (Subgroup.zpowers z0) ax * QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy)) *
              QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) := by group
        _ = QuotientGroup.mk' (Subgroup.zpowers z0) ay *
              (QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jy) * QuotientGroup.mk' (Subgroup.zpowers z0) ax) *
              QuotientGroup.mk' (Subgroup.zpowers z0) (b ^ jx) := by rw [← hc3]
        _ = _ := by group
      have hbp_comm_b : b * b ^ p * b⁻¹ = b ^ p := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨b ^ p, hbp_memA⟩ : A) ∈ _) with ⟨kZ, hkZ⟩
      let k : ℕ := (kZ % (p ^ r : ℤ)).toNat
      have hgk : g.1 ^ k = b ^ p := by
        have hposZ : (0 : ℤ) < (p ^ r : ℤ) := Nat.cast_pos.mpr (pow_pos hp.out.pos r)
        have hk_eq : (k : ℤ) = kZ % (p ^ r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg kZ hposZ.ne')
        have hordZ : ((p : ℤ) ^ r) = (orderOf g.1 : ℤ) := by rw [hgG_ord]; push_cast; rfl
        calc g.1 ^ k = g.1 ^ (k : ℤ) := (zpow_natCast _ _).symm
        _ = g.1 ^ kZ := by rw [hk_eq, hordZ, zpow_mod_orderOf]
        _ = b ^ p := by simpa using congrArg Subtype.val hkZ
      have hp_dvd_k : p ∣ k := by
        have hbuk : g.1 ^ (u * k) = g.1 ^ k := by
          calc g.1 ^ (u * k) = (g.1 ^ u) ^ k := pow_mul g.1 u k
          _ = (b * g.1 * b⁻¹) ^ k := by rw [hbu]
          _ = b * g.1 ^ k * b⁻¹ := by simp
          _ = b * b ^ p * b⁻¹ := by rw [hgk]
          _ = b ^ p := hbp_comm_b
          _ = g.1 ^ k := hgk.symm
        have hm : u * k ≡ k [MOD p ^ r] := by
          have h0 := pow_inj_mod.mp hbuk; rw [hgG_ord] at h0; exact h0
        have h1 : (1 : ℕ) % p ^ (r - 1) = 1 := Nat.mod_eq_of_lt ((Nat.one_lt_pow_iff (by omega)).mpr hp.out.one_lt)
        have hu_ge1 : 1 ≤ u := by
          have h2 := Eq.trans hu_mod h1
          by_contra h0; have hu0 : u = 0 := by omega
          rw [hu0, Nat.zero_mod] at h2; omega
        obtain ⟨q0, hq0⟩ : p ^ (r - 1) ∣ u - 1 := (Nat.modEq_iff_dvd' hu_ge1).mp hu_mod.symm
        have hnd_q0 : ¬ (p ∣ q0) := by
          intro hq
          rcases hq with ⟨q1, rfl⟩
          apply hu_not_modr
          have hmul_eq : p ^ (r - 1) * (p * q1) = p ^ r * q1 := by
            rw [← mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
          have hu_eq : u = 1 + p ^ r * q1 := by omega
          rw [hu_eq]; exact Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr ⟨q1, rfl⟩)
        have hdvd_pr : p ^ r ∣ (u - 1) * k := by
          have hsum : (u - 1) * k + k = u * k := by zify [hu_ge1]; ring
          have hm' : (u - 1) * k + k ≡ 0 + k [MOD p ^ r] := by simpa [hsum] using hm
          exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' k hm')
        rw [hq0, mul_assoc, show p ^ r = p ^ (r - 1) * p by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]] at hdvd_pr
        have hp_dvd_q0k : p ∣ q0 * k := (mul_dvd_mul_iff_left (pow_ne_zero (r - 1) hp.out.ne_zero)).mp hdvd_pr
        exact (hp.out.dvd_mul.mp hp_dvd_q0k).resolve_left hnd_q0
      rcases hp_dvd_k with ⟨m, hm_k⟩
      let c0 : P := b * (g.1 ^ m)⁻¹
      have hc0_L : c0 ∈ L := L.mul_mem hb_mem_L (hA_le_L (A.inv_mem (A.pow_mem g.2 m)))
      have hc0_notA : c0 ∉ A := by
        intro hc0A
        exact hb_notA (by rw [show b = c0 * g.1 ^ m by dsimp [c0]; group]; exact A.mul_mem hc0A (A.pow_mem g.2 m))
      have hc0_p : c0 ^ p = 1 := by
        dsimp [c0]
        have hcomm_mem : (g.1 ^ m)⁻¹ * b * (g.1 ^ m)⁻¹⁻¹ * b⁻¹ ∈ Subgroup.zpowers z0 :=
          hL_comm_z0 _ (hA_le_L (A.inv_mem (A.pow_mem g.2 m))) b hb_mem_L
        rcases Subgroup.mem_zpowers_iff.mp hcomm_mem with ⟨tc, htc⟩
        have hcc_p : ((g.1 ^ m)⁻¹ * b * (g.1 ^ m)⁻¹⁻¹ * b⁻¹) ^ p = 1 := by
          rw [← htc, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz0_p, one_zpow]
        have hca : Commute ((g.1 ^ m)⁻¹ * b * (g.1 ^ m)⁻¹⁻¹ * b⁻¹) (g.1 ^ m)⁻¹ := by
          rw [← htc]; exact ((hz0_cent _).zpow_right tc).symm
        have hcb : Commute ((g.1 ^ m)⁻¹ * b * (g.1 ^ m)⁻¹⁻¹ * b⁻¹) b := by
          rw [← htc]; exact ((hz0_cent _).zpow_right tc).symm
        rw [mul_pow_odd_prime_of_comm_central hp.out hp2 hca hcb hcc_p, inv_pow, ← pow_mul, mul_comm m p, ← hm_k, hgk, mul_inv_cancel]
      let Ω1L : Subgroup P :=
        { carrier := {x : P | x ∈ L ∧ x ^ p = 1}
          one_mem' := ⟨L.one_mem, one_pow p⟩
          mul_mem' := by
            rintro x y ⟨hxL, hxp⟩ ⟨hyL, hyp⟩
            refine ⟨L.mul_mem hxL hyL, ?_⟩
            rcases Subgroup.mem_zpowers_iff.mp (hL_comm_z0 y hyL x hxL) with ⟨t, ht⟩
            have hcp : (y * x * y⁻¹ * x⁻¹) ^ p = 1 := by
              rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz0_p, one_zpow]
            have hcy : Commute (y * x * y⁻¹ * x⁻¹) y := by rw [← ht]; exact ((hz0_cent _).zpow_right t).symm
            have hcx : Commute (y * x * y⁻¹ * x⁻¹) x := by rw [← ht]; exact ((hz0_cent _).zpow_right t).symm
            rw [mul_pow_odd_prime_of_comm_central hp.out hp2 hcy hcx hcp, hxp, hyp, mul_one]
          inv_mem' := by rintro x ⟨hxL, hxp⟩; exact ⟨L.inv_mem hxL, by rw [inv_pow, hxp, inv_one]⟩ }
      have hΩ_norm : Ω1L.Normal := ⟨fun x ⟨hxL, hxp⟩ w => ⟨hL_norm.conj_mem x hxL w, by
        calc (w * x * w⁻¹) ^ p = w * x ^ p * w⁻¹ := by simp
        _ = 1 := by rw [hxp]; group⟩⟩
      have hΩ_inv : ∀ x ∈ Ω1L, σ x ∈ Ω1L := fun x ⟨hxL, hxp⟩ => ⟨hL_inv x hxL, by rw [← map_pow, hxp, map_one]⟩
      have hΩ_comm : ∀ x ∈ Ω1L, ∀ y ∈ Ω1L, x * y = y * x := by
        have hmap_ker : ∀ x ∈ Ω1L, x ∈ A → x ∈ Subgroup.zpowers z0 := by
          intro x ⟨_, hxp⟩ hxA
          have hZ_sub : Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) ⊆
              Finset.univ.filter (fun a : A => a ^ p = 1) := by
            intro a ha; rw [Finset.mem_filter] at ha ⊢; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Subgroup.mem_zpowers_iff.mp ha.2 with ⟨k, rfl⟩
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
            have : (⟨z0, hz0_A⟩ : A) ^ p = 1 := Subtype.ext hz0_p
            rw [this, one_zpow]
          have hZc : (Finset.univ.filter (fun a : A => a ∈ Subgroup.zpowers (⟨z0, hz0_A⟩ : A))).card = p := by
            rw [show _ = Fintype.card (Subgroup.zpowers (⟨z0, hz0_A⟩ : A)) from (Fintype.card_subtype _).symm,
              ← Nat.card_eq_fintype_card, Nat.card_zpowers,
              show orderOf (⟨z0, hz0_A⟩ : A) = p from
                (orderOf_injective A.subtype Subtype.coe_injective ⟨z0, hz0_A⟩).symm.trans hz0_ord]
          have heq := Finset.eq_of_subset_of_card_le hZ_sub (by omega)
          have hmemW : (⟨x, hxA⟩ : A) ∈ Finset.univ.filter (fun a : A => a ^ p = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hxp⟩
          rw [← heq, Finset.mem_filter] at hmemW
          rcases Subgroup.mem_zpowers_iff.mp hmemW.2 with ⟨k, hk⟩
          exact ⟨k, congrArg Subtype.val hk⟩
        have hΩ_gen : ∀ x ∈ Ω1L, ∃ (j : ℕ) (z : P), z ∈ Subgroup.zpowers z0 ∧ x = c0 ^ j * z := by
          intro x hxΩ
          have hcg : ∀ u ∈ L, u * g.1 * u⁻¹ * g.1⁻¹ = 1 → u ∈ A := by
            intro u _ h1
            have hug : u * g.1 * u⁻¹ = g.1 := eq_of_mul_inv_eq_one h1
            have huC : u ∈ C := by
              rw [Subgroup.mem_centralizer_iff]; intro a ha
              rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨a, ha⟩ : A) ∈ _) with ⟨t, ht⟩
              have ha_eq : a = g.1 ^ t := by simpa using (congrArg Subtype.val ht).symm
              rw [ha_eq]
              have hc : Commute u g.1 := by rw [commute_iff_eq]; calc u * g.1 = (u * g.1 * u⁻¹) * u := by group
                _ = g.1 * u := by rw [hug]
              exact (hc.zpow_right t).symm.eq
            exact hC_eq_A ▸ huC
          let ψ : L →* Subgroup.zpowers z0 :=
            { toFun := fun u => ⟨u.1 * g.1 * u.1⁻¹ * g.1⁻¹, u.2⟩
              map_one' := Subtype.ext (by simp)
              map_mul' := fun u v => Subtype.ext (by
                change (u.1 * v.1) * g.1 * (u.1 * v.1)⁻¹ * g.1⁻¹ =
                  (u.1 * g.1 * u.1⁻¹ * g.1⁻¹) * (v.1 * g.1 * v.1⁻¹ * g.1⁻¹)
                have hv_eq : v.1 * g.1 * v.1⁻¹ = (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) * g.1 := by group
                have hu_comm : u.1 * (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) * u.1⁻¹ = v.1 * g.1 * v.1⁻¹ * g.1⁻¹ := by
                  rcases Subgroup.mem_zpowers_iff.mp v.2 with ⟨t, ht⟩
                  rw [← ht, ((hz0_cent u.1).zpow_right t).eq, mul_inv_cancel_right]
                have hzz : Commute (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) (u.1 * g.1 * u.1⁻¹ * g.1⁻¹) := by
                  rcases Subgroup.mem_zpowers_iff.mp v.2 with ⟨t1, ht1⟩
                  rcases Subgroup.mem_zpowers_iff.mp u.2 with ⟨t2, ht2⟩
                  rw [← ht1, ← ht2]; exact (Commute.refl z0).zpow_zpow t1 t2
                calc (u.1 * v.1) * g.1 * (u.1 * v.1)⁻¹ * g.1⁻¹
                    = u.1 * ((v.1 * g.1 * v.1⁻¹ * g.1⁻¹) * g.1) * u.1⁻¹ * g.1⁻¹ := by rw [← hv_eq]; group
                _ = (u.1 * (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) * u.1⁻¹) * (u.1 * g.1 * u.1⁻¹ * g.1⁻¹) := by group
                _ = (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) * (u.1 * g.1 * u.1⁻¹ * g.1⁻¹) := by rw [hu_comm]
                _ = (u.1 * g.1 * u.1⁻¹ * g.1⁻¹) * (v.1 * g.1 * v.1⁻¹ * g.1⁻¹) := hzz.eq) }
          have hψc0_ne1 : ψ ⟨c0, hc0_L⟩ ≠ 1 := fun h1 =>
            hc0_notA (hcg c0 hc0_L (congrArg Subtype.val h1))
          have hψc0_ord : orderOf (ψ ⟨c0, hc0_L⟩) = p := by
            have hp1 : (ψ ⟨c0, hc0_L⟩) ^ p = 1 := by
              rw [← map_pow]; apply Subtype.ext
              change c0 ^ p * g.1 * (c0 ^ p)⁻¹ * g.1⁻¹ = 1; rw [hc0_p]; simp
            exact ((Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
              (fun h1 => hψc0_ne1 (orderOf_eq_one_iff.mp h1))
          have hsurj : Subgroup.zpowers (ψ ⟨c0, hc0_L⟩) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            rw [Nat.card_zpowers, hψc0_ord, Nat.card_zpowers, hz0_ord]
          rcases Subgroup.mem_zpowers_iff.mp (by rw [hsurj]; trivial : ψ ⟨x, hxΩ.1⟩ ∈ _) with ⟨jZ, hjZ⟩
          let j : ℕ := (jZ % (p : ℤ)).toNat
          have hj_eq : (ψ ⟨c0, hc0_L⟩) ^ j = ψ ⟨x, hxΩ.1⟩ := by
            have hjZ' : (j : ℤ) = jZ % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg jZ (Nat.cast_pos.mpr hp.out.pos).ne')
            calc (ψ ⟨c0, hc0_L⟩) ^ j = (ψ ⟨c0, hc0_L⟩) ^ (j : ℤ) := (zpow_natCast _ _).symm
            _ = (ψ ⟨c0, hc0_L⟩) ^ jZ := by rw [hjZ', ← hψc0_ord, zpow_mod_orderOf]
            _ = ψ ⟨x, hxΩ.1⟩ := hjZ
          let z : P := (c0 ^ j)⁻¹ * x
          have hz_Ω : z ∈ Ω1L := Ω1L.mul_mem (Ω1L.inv_mem (Ω1L.pow_mem ⟨hc0_L, hc0_p⟩ j)) hxΩ
          have hz_A : z ∈ A := hcg z hz_Ω.1 (by
            have h1 : ψ (⟨c0, hc0_L⟩ ^ j)⁻¹ * ψ ⟨x, hxΩ.1⟩ = 1 := by
              rw [map_inv, map_pow, hj_eq, inv_mul_cancel]
            rw [← map_mul] at h1
            exact congrArg Subtype.val h1)
          exact ⟨j, z, hmap_ker z hz_Ω hz_A, by dsimp [z]; group⟩
        intro x hx y hy
        obtain ⟨jx, zx, hzx, rfl⟩ := hΩ_gen x hx
        obtain ⟨jy, zy, hzy, rfl⟩ := hΩ_gen y hy
        have hcz : ∀ w ∈ Subgroup.zpowers z0, ∀ u : P, u * w = w * u := by
          intro w hw u; rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩
          exact ((hz0_cent u).zpow_right t).eq
        calc c0 ^ jx * zx * (c0 ^ jy * zy)
            = c0 ^ jx * (zx * c0 ^ jy) * zy := by group
        _ = c0 ^ jx * (c0 ^ jy * zx) * zy := by rw [← hcz zx hzx (c0 ^ jy)]
        _ = (c0 ^ jx * c0 ^ jy) * (zx * zy) := by group
        _ = (c0 ^ jy * c0 ^ jx) * (zy * zx) := by rw [← pow_add, ← pow_add, add_comm jx jy, hcz zy hzy zx]
        _ = c0 ^ jy * (c0 ^ jx * zy) * zx := by group
        _ = c0 ^ jy * (zy * c0 ^ jx) * zx := by rw [hcz zy hzy (c0 ^ jx)]
        _ = c0 ^ jy * zy * (c0 ^ jx * zx) := by group
      have hΩ_card_gt_p : p < (Finset.univ.filter (fun a : Ω1L => a ^ p = 1)).card := by
        have hgt : p < Fintype.card Ω1L := by
          have hsub : Subgroup.zpowers (⟨z0, hA_le_L hz0_A, hz0_p⟩ : Ω1L) < ⊤ := by
            refine lt_of_le_of_ne le_top ?_
            intro htop
            have hc0_in : (⟨c0, hc0_L, hc0_p⟩ : Ω1L) ∈ Subgroup.zpowers (⟨z0, hA_le_L hz0_A, hz0_p⟩ : Ω1L) := by
              rw [htop]; trivial
            rcases Subgroup.mem_zpowers_iff.mp hc0_in with ⟨t, ht⟩
            have hc0_eq : c0 = z0 ^ t := by simpa using (congrArg Subtype.val ht).symm
            have hc0_A : c0 ∈ A := by rw [hc0_eq]; exact A.zpow_mem hz0_A t
            exact hc0_notA hc0_A
          have hcz : Nat.card (Subgroup.zpowers (⟨z0, hA_le_L hz0_A, hz0_p⟩ : Ω1L)) = p := by
            rw [Nat.card_zpowers]
            exact (orderOf_injective Ω1L.subtype Subtype.coe_injective _).symm.trans hz0_ord
          have hle : Nat.card (Subgroup.zpowers (⟨z0, hA_le_L hz0_A, hz0_p⟩ : Ω1L)) ≤ Nat.card Ω1L :=
            Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
          have hne : Nat.card (Subgroup.zpowers (⟨z0, hA_le_L hz0_A, hz0_p⟩ : Ω1L)) ≠ Nat.card Ω1L :=
            fun hc => hsub.ne (Subgroup.eq_top_of_card_eq _ hc)
          rw [hcz, Nat.card_eq_fintype_card] at hle hne
          omega
        have hall : Finset.univ.filter (fun a : Ω1L => a ^ p = 1) = Finset.univ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Subtype.ext a.2.2
        rw [hall, Finset.card_univ]; exact hgt
      exact Or.inr ⟨Ω1L, hΩ_norm, hΩ_inv, hΩ_comm, hextract_E Ω1L hΩ_comm hΩ_card_gt_p⟩

/-- Corollary: any odd `p`-group acting fixed-point-freely on a nontrivial finite abelian
`q`-group (`q` prime, `q ≠ p`) is cyclic. -/
lemma cyclic_of_odd_prime_fpf {P M : Type*} [Group P] [Fintype P] [CommGroup M] [Fintype M]
    {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime) (hne : p ≠ q)
    (hP : IsPGroup p P) (hM_exp : ∀ m : M, m ^ q = 1) (hM_nontriv : ∃ m : M, m ≠ 1)
    (φ : P →* MulAut M) (hfpf : ∀ a : P, a ≠ 1 → ∀ m : M, φ a m = m → m = 1) :
    ∃ g : P, Subgroup.zpowers g = ⊤ := by
  rcases noncyclic_abelian_normal_of_odd_pgroup hp2 hP 1 (fun _ => rfl) with hcyc | ⟨A, _, _, hA_comm, E, hE_le, hE_card, hE_exp⟩
  · exact hcyc
  · exfalso
    let commE : CommGroup E :=
      { (inferInstance : Group E) with
        mul_comm := fun a b => Subtype.ext (hA_comm a.1 (hE_le a.2) b.1 (hE_le b.2)) }
    rcases hM_nontriv with ⟨m0, hm0⟩
    have hm1 := @not_fpf_elemAbelian_sq E M commE _ _ _ p q hp.out hq hne hE_card
      (fun a => Subtype.ext (hE_exp a.1 a.2)) hM_exp (φ.comp E.subtype)
      (fun a ha m hm => hfpf a.1 (fun h1 => ha (Subtype.ext h1)) m hm) m0
    exact hm0 hm1

/-! ## Section 2: Unique-Involution Finite `2`-Groups and Order-3 Automorphisms -/

/-- Arithmetic classification of square roots of `1` modulo `2 ^ r` for `r ≥ 3`. -/
lemma sq_mod_pow2_cases {r u : ℕ} (hr : 3 ≤ r) (hu : u ^ 2 ≡ 1 [MOD 2 ^ r]) :
    u ≡ 1 [MOD 2 ^ r] ∨ u ≡ 2 ^ r - 1 [MOD 2 ^ r] ∨
    u ≡ 1 + 2 ^ (r - 1) [MOD 2 ^ r] ∨ u ≡ 2 ^ (r - 1) - 1 [MOD 2 ^ r] := by
  have hu_odd : u % 2 = 1 := by
    have h2 : u ^ 2 ≡ 1 [MOD 2] := hu.of_dvd (dvd_pow_self 2 (by omega))
    have h2' : (u ^ 2) % 2 = 1 := h2
    have hsq : u ^ 2 = u * u := sq u
    rw [hsq, Nat.mul_mod] at h2'
    have hmod := Nat.mod_lt u (by omega : 0 < 2)
    interval_cases (u % 2) <;> simp_all
  have hu_pos : 1 ≤ u := by omega
  have h2r_dvd : 2 ^ r ∣ (u - 1) * (u + 1) := by
    have hu2_pos : 1 ≤ u ^ 2 := by nlinarith
    have hsub : 2 ^ r ∣ u ^ 2 - 1 := (Nat.modEq_iff_dvd' hu2_pos).mp hu.symm
    have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by zify [hu_pos, hu2_pos]; ring
    rwa [← hfac]
  have hpow_ge4 : 4 ≤ 2 ^ (r - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hsplit : 2 ^ (r - 1) ∣ u - 1 ∨ 2 ^ (r - 1) ∣ u + 1 := by
    by_cases h4 : 4 ∣ u - 1
    · left
      have hnd4 : ¬ (4 ∣ u + 1) := by omega
      have h2_u1 : 2 ∣ u + 1 := by omega
      rcases h2_u1 with ⟨m, hm⟩
      have hm_odd : m % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ (r - 1)) m :=
        (Nat.Coprime.pow_left (r - 1) (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)))
      rw [hpow_r, hm, show (u - 1) * (2 * m) = 2 * ((u - 1) * m) by ring] at h2r_dvd
      have hd1 : 2 ^ (r - 1) ∣ (u - 1) * m := (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp h2r_dvd
      exact hcop.dvd_of_dvd_mul_right hd1
    · right
      have h2_u0 : 2 ∣ u - 1 := by omega
      rcases h2_u0 with ⟨m, hm⟩
      have hm_odd : m % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ (r - 1)) m :=
        (Nat.Coprime.pow_left (r - 1) (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)))
      rw [hpow_r, hm, mul_assoc] at h2r_dvd
      have hd1 : 2 ^ (r - 1) ∣ m * (u + 1) := (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp h2r_dvd
      exact hcop.dvd_of_dvd_mul_left hd1
  rcases hsplit with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have hu_eq : u = 1 + 2 ^ r * m := by
        have : 2 ^ (r - 1) * (m + m) = 2 ^ r * m := by rw [hpow_r]; ring
        omega
      rw [hu_eq]; exact Nat.ModEq.add_left 1 (Nat.modEq_zero_iff_dvd.mpr ⟨m, rfl⟩)
    · right; right; left
      have hu_eq : u = 1 + 2 ^ (r - 1) + 2 ^ r * m := by
        have : 2 ^ (r - 1) * (2 * m + 1) = 2 ^ (r - 1) + 2 ^ r * m := by rw [hpow_r]; ring
        omega
      rw [hu_eq]; exact Nat.ModEq.add_left (1 + 2 ^ (r - 1)) (Nat.modEq_zero_iff_dvd.mpr ⟨m, rfl⟩)
  · have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; omega
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, rfl⟩
    · right; left
      have hm_pos : 1 ≤ m := by omega
      have h1 : 2 ^ (r - 1) * k = 2 ^ r * m := by rw [hm, hpow_r]; ring
      have h2 : 2 ^ r * m = 2 ^ r + 2 ^ r * (m - 1) := by zify [hm_pos]; ring
      have hge : 1 ≤ 2 ^ r := by omega
      have hu_eq : u = (2 ^ r - 1) + 2 ^ r * (m - 1) := by omega
      rw [hu_eq]; exact Nat.ModEq.add_left (2 ^ r - 1) (Nat.modEq_zero_iff_dvd.mpr ⟨m - 1, rfl⟩)
    · right; right; right
      have hu_eq : u = (2 ^ (r - 1) - 1) + 2 ^ r * m := by
        have : 2 ^ (r - 1) * (2 * m + 1) = 2 ^ (r - 1) + 2 ^ r * m := by rw [hpow_r]; ring
        omega
      rw [hu_eq]; exact Nat.ModEq.add_left (2 ^ (r - 1) - 1) (Nat.modEq_zero_iff_dvd.mpr ⟨m, rfl⟩)

/-- Conjugation preserves `orderOf`. -/
lemma orderOf_conj_eq {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x

/-- **Classification of Unique-Involution Finite `2`-Groups**:
Every finite `2`-group `T` with a unique element `z` of order `2` is either cyclic or
generalized quaternion (`T = ⟨a⟩ ∪ b⟨a⟩` with `orderOf a = 2 ^ m ≥ 4`, `b ^ 2 = a ^ (2 ^ (m - 1)) = z`,
and `b * a * b⁻¹ = a⁻¹`). -/
theorem unique_involution_2group_structure {T : Type*} [Group T] [Fintype T]
    (hT : IsPGroup 2 T) {z : T} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : T, x ^ 2 = 1 → x = 1 ∨ x = z) :
    (∃ a : T, Subgroup.zpowers a = ⊤) ∨
    (∃ (a b : T) (m : ℕ), 2 ≤ m ∧ orderOf a = 2 ^ m ∧ Fintype.card T = 2 ^ (m + 1) ∧
      b ∉ Subgroup.zpowers a ∧ b ^ 2 = z ∧ a ^ (2 ^ (m - 1)) = z ∧ b * a * b⁻¹ = a⁻¹ ∧
      ∀ x : T, x ∈ Subgroup.zpowers a ∨ b⁻¹ * x ∈ Subgroup.zpowers a) := by
  have hz_cent : ∀ x : T, Commute x z := by
    intro x
    have hsq : (x * z * x⁻¹) ^ 2 = 1 := by
      calc (x * z * x⁻¹) ^ 2 = x * z ^ 2 * x⁻¹ := by simp
      _ = 1 := by rw [hz2]; group
    have hne : x * z * x⁻¹ ≠ 1 := fun h => hz_ne1 (by
      calc z = x⁻¹ * (x * z * x⁻¹) * x := by group
      _ = 1 := by rw [h]; group)
    have heq : x * z * x⁻¹ = z := (huniq _ hsq).resolve_left hne
    rw [commute_iff_eq]
    calc x * z = (x * z * x⁻¹) * x := by group
    _ = z * x := by rw [heq]
  -- Pick a maximal abelian normal subgroup `A ⊴ T`:
  let S : Finset (Subgroup T) := Finset.univ.filter (fun A : Subgroup T =>
    A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
  have hbot_S : (⊥ : Subgroup T) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, inferInstance,
      fun a ha b hb => by rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩
  obtain ⟨A, hAS, hA_max⟩ := Finset.exists_max_image S (fun A => Fintype.card A) ⟨⊥, hbot_S⟩
  rcases (Finset.mem_filter.mp hAS).2 with ⟨hA_norm, hA_comm⟩
  have : A.Normal := hA_norm
  have hω_A : (Finset.univ.filter (fun a : A => a ^ 2 = 1)).card ≤ 2 := by
    by_cases hzA : z ∈ A
    · have hsub : Finset.univ.filter (fun a : A => a ^ 2 = 1) ⊆ ({(1 : A), ⟨z, hzA⟩} : Finset A) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases huniq a.1 (congrArg Subtype.val ha) with h1 | h2
        · left; exact Subtype.ext h1
        · right; exact Subtype.ext h2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : Finset.univ.filter (fun a : A => a ^ 2 = 1) ⊆ ({(1 : A)} : Finset A) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_singleton]
        rcases huniq a.1 (congrArg Subtype.val ha) with h1 | h2
        · exact Subtype.ext h1
        · exact absurd (h2 ▸ a.2) hzA
      exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨g, hg_top⟩ := cyclic_of_abelian_pgroup_card_omega1_le_p (p := 2) (hT.to_subgroup A)
    (fun a b => Subtype.ext (hA_comm a.1 a.2 b.1 b.2)) (by convert hω_A)
  by_cases hA_top : A = ⊤
  · left
    refine ⟨g.1, ?_⟩
    rw [eq_top_iff]; intro x _
    rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨x, by rw [hA_top]; trivial⟩ : A) ∈ _) with ⟨t, ht⟩
    exact ⟨t, by simpa using congrArg Subtype.val ht⟩
  ·
    let C : Subgroup T := Subgroup.centralizer (A : Set T)
    have hA_le_C : A ≤ C := fun a ha b hb => (hA_comm a ha b hb).symm
    have hC_norm : C.Normal := by
      refine ⟨fun x hx y => ?_⟩
      rw [Subgroup.mem_centralizer_iff] at hx ⊢
      intro a ha
      have ha' : y⁻¹ * a * y ∈ A := by have h := hA_norm.conj_mem a ha y⁻¹; rwa [inv_inv] at h
      calc a * (y * x * y⁻¹) = y * ((y⁻¹ * a * y) * x) * y⁻¹ := by group
      _ = y * (x * (y⁻¹ * a * y)) * y⁻¹ := by rw [hx _ ha']
      _ = (y * x * y⁻¹) * a := by group
    have hC_eq_A : C = A := by
      by_contra hC_ne
      let Cbar : Subgroup (T ⧸ A) := C.map (QuotientGroup.mk' A)
      have hCbar_norm : Cbar.Normal := by
        refine ⟨fun y hy w => ?_⟩
        rcases hy with ⟨x, hx, rfl⟩
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective A w
        exact ⟨u * x * u⁻¹, hC_norm.conj_mem x hx u, by simp [mul_assoc]⟩
      have : Cbar.Normal := hCbar_norm
      have hCbar_ne : Cbar ≠ ⊥ := by
        intro hbot; apply hC_ne; apply le_antisymm _ hA_le_C
        intro x hxC
        have hmem : QuotientGroup.mk' A x ∈ Cbar := ⟨x, hxC, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact (mk'_eq_one_iff A x).mp hmem
      let ZC : Subgroup (T ⧸ A) := Cbar ⊓ Subgroup.center (T ⧸ A)
      have hZC_ne : ZC ≠ ⊥ := inf_center_ne_bot_of_isPGroup (hT.to_quotient A) hCbar_ne
      obtain ⟨k, hk⟩ := ((hT.to_quotient A).to_subgroup ZC).exists_card_eq
      have hk_pos : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; rw [pow_zero] at hk; apply hZC_ne; rw [Subgroup.eq_bot_iff_forall]; intro y hy
        have hsub : Subsingleton ZC := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : ZC) 1)
      obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card (G := ZC) 2
        (by rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self 2 (by omega))
      have hu_ne1 : (u : T ⧸ A) ≠ 1 := fun h1 => by
        have : u = 1 := Subtype.ext h1; rw [this, orderOf_one] at hu_ord; omega
      let A' : Subgroup T := (Subgroup.zpowers (u : T ⧸ A)).comap (QuotientGroup.mk' A)
      have hA_lt_A' : A < A' := by
        refine lt_of_le_of_ne (fun a ha => by
          change QuotientGroup.mk' A a ∈ Subgroup.zpowers (u : T ⧸ A)
          rw [(mk'_eq_one_iff A a).mpr ha]; exact Subgroup.one_mem _) ?_
        intro heq
        obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective A (u : T ⧸ A)
        have hxA' : x ∈ A' := by
          change QuotientGroup.mk' A x ∈ Subgroup.zpowers (u : T ⧸ A); rw [hx]; exact Subgroup.mem_zpowers _
        rw [← heq] at hxA'
        exact hu_ne1 (hx ▸ (mk'_eq_one_iff A x).mpr hxA')
      have hA'_norm : A'.Normal := by
        have hz_norm : (Subgroup.zpowers (u : T ⧸ A)).Normal := ⟨fun w hw q => by
          rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩
          have hc : Commute q (u : T ⧸ A) := Subgroup.mem_center_iff.mp u.2.2 q
          rw [(hc.zpow_right t).eq, mul_inv_cancel_right]; exact Subgroup.zpow_mem_zpowers _ t⟩
        exact hz_norm.comap (QuotientGroup.mk' A)
      have hA'_comm : ∀ a ∈ A', ∀ b ∈ A', a * b = b * a := by
        obtain ⟨y0, hy0⟩ := QuotientGroup.mk'_surjective A (u : T ⧸ A)
        have hy0_C : y0 ∈ C := by
          rcases u.2.1 with ⟨c, hcC, hcy⟩
          have hdiff : c⁻¹ * y0 ∈ A := by rw [← mk'_eq_one_iff A, map_mul, map_inv, hcy, hy0, inv_mul_cancel]
          rw [show y0 = c * (c⁻¹ * y0) by group]; exact C.mul_mem hcC (hA_le_C hdiff)
        intro a ha b hb
        rcases Subgroup.mem_zpowers_iff.mp ha with ⟨t1, ht1⟩
        rcases Subgroup.mem_zpowers_iff.mp hb with ⟨t2, ht2⟩
        have ha_diff : y0 ^ (-t1) * a ∈ A := by
          rw [← mk'_eq_one_iff A, map_mul, map_zpow, hy0, ← ht1, zpow_neg, inv_mul_cancel]
        have hb_diff : y0 ^ (-t2) * b ∈ A := by
          rw [← mk'_eq_one_iff A, map_mul, map_zpow, hy0, ← ht2, zpow_neg, inv_mul_cancel]
        let a0 := y0 ^ (-t1) * a
        let b0 := y0 ^ (-t2) * b
        have ha_eq : a = y0 ^ t1 * a0 := by dsimp [a0]; group
        have hb_eq : b = y0 ^ t2 * b0 := by dsimp [b0]; group
        have hc1 : Commute y0 a0 := (Subgroup.mem_centralizer_iff.mp hy0_C a0 ha_diff).symm
        have hc2 : Commute y0 b0 := (Subgroup.mem_centralizer_iff.mp hy0_C b0 hb_diff).symm
        have hc3 : Commute a0 b0 := hA_comm a0 ha_diff b0 hb_diff
        rw [ha_eq, hb_eq]
        have h_y : Commute (y0 ^ t1) (y0 ^ t2) := (Commute.refl y0).zpow_zpow t1 t2
        calc y0 ^ t1 * a0 * (y0 ^ t2 * b0) = y0 ^ t1 * (a0 * y0 ^ t2) * b0 := by group
        _ = y0 ^ t1 * (y0 ^ t2 * a0) * b0 := by rw [(hc1.zpow_left t2).symm.eq]
        _ = (y0 ^ t1 * y0 ^ t2) * (a0 * b0) := by group
        _ = (y0 ^ t2 * y0 ^ t1) * (b0 * a0) := by rw [h_y.eq, hc3.eq]
        _ = y0 ^ t2 * (y0 ^ t1 * b0) * a0 := by group
        _ = y0 ^ t2 * (b0 * y0 ^ t1) * a0 := by rw [(hc2.zpow_left t1).eq]
        _ = y0 ^ t2 * b0 * (y0 ^ t1 * a0) := by group
      have hA'_S : A' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ A', hA'_norm, hA'_comm⟩
      have hmax := hA_max A' hA'_S
      have hlt_card : Fintype.card A < Fintype.card A' := by
        have h1 : Nat.card A ≤ Nat.card A' := Subgroup.card_le_of_le hA_lt_A'.le
        have h2 : Nat.card A ≠ Nat.card A' := fun hc => hA_lt_A'.ne (Subgroup.eq_of_le_of_card_ge hA_lt_A'.le hc.ge)
        simpa [Nat.card_eq_fintype_card] using (show Nat.card A < Nat.card A' by omega)
      omega
    obtain ⟨r, hr⟩ := (IsPGroup.iff_orderOf.mp (hT.to_subgroup A)) g
    have hgG_ord : orderOf (g : T) = 2 ^ r :=
      (orderOf_injective A.subtype Subtype.coe_injective g).trans hr
    have hA_eq_zp : A = Subgroup.zpowers g.1 := by
      apply le_antisymm
      · intro x hx
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hg_top]; trivial : (⟨x, hx⟩ : A) ∈ _) with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg Subtype.val ht⟩
      · exact Subgroup.zpowers_le.mpr g.2
    have hA_card : Fintype.card A = 2 ^ r := by
      rw [hA_eq_zp, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hgG_ord]
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt2
      have hC_top : C = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [Subgroup.mem_centralizer_iff]; intro a ha
        have ha_sq : a ^ 2 = 1 := by
          have hd : orderOf a ∣ 2 ^ r := by
            rw [hA_eq_zp] at ha; rcases Subgroup.mem_zpowers_iff.mp ha with ⟨t, rfl⟩
            exact orderOf_dvd_of_pow_eq_one (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hgG_ord, pow_orderOf_eq_one, one_zpow])
          have hd2 : orderOf a ∣ 2 := dvd_trans hd (by
            have : r = 0 ∨ r = 1 := by omega
            rcases this with rfl | rfl <;> norm_num)
          exact orderOf_dvd_iff_pow_eq_one.mp hd2
        rcases huniq a ha_sq with rfl | rfl
        · simp
        · exact (hz_cent x).symm.eq
      exact hA_top (hC_eq_A.symm.trans hC_top)
    have hgz : g.1 ^ (2 ^ (r - 1)) = z := by
      have hsq : (g.1 ^ (2 ^ (r - 1))) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ, show r - 1 + 1 = r by omega, ← hgG_ord, pow_orderOf_eq_one]
      have hne : g.1 ^ (2 ^ (r - 1)) ≠ 1 := fun h1 => by
        have hd := orderOf_dvd_of_pow_eq_one h1
        rw [hgG_ord] at hd
        have hle := Nat.le_of_dvd (by positivity) hd
        have hlt : 2 ^ (r - 1) < 2 ^ r := (Nat.pow_lt_pow_iff_right (by omega)).mpr (by omega)
        omega
      exact (huniq _ hsq).resolve_left hne
    have hconj_g : ∀ x : T, ∃ u : ℕ, x * g.1 * x⁻¹ = g.1 ^ u := by
      intro x
      have hmem : x * g.1 * x⁻¹ ∈ Subgroup.zpowers g.1 := by
        have h0 : x * g.1 * x⁻¹ ∈ A := hA_norm.conj_mem g.1 g.2 x
        exact Set.ext_iff.mp (congrArg SetLike.coe hA_eq_zp) _ |>.mp h0
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
      let u : ℕ := (t % (orderOf g.1 : ℤ)).toNat
      have huZ : (u : ℤ) = t % (orderOf g.1 : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg t (Nat.cast_pos.mpr (orderOf_pos g.1)).ne')
      exact ⟨u, by rw [← ht, ← zpow_natCast, huZ, zpow_mod_orderOf]⟩
    have hinv_of_sq : ∀ x : T, x ∉ A → x ^ 2 ∈ A → x * g.1 * x⁻¹ = g.1⁻¹ := by
      intro x hx_notA hx2A
      obtain ⟨u, hxu⟩ := hconj_g x
      have hu2 : u ^ 2 ≡ 1 [MOD 2 ^ r] := by
        have hcomm : x ^ 2 * g.1 * (x ^ 2)⁻¹ = g.1 := by rw [hA_comm (x ^ 2) hx2A g.1 g.2]; group
        have hit := conj_pow_iterate hxu 2
        rw [hcomm] at hit
        have hm : 1 ≡ u ^ 2 [MOD 2 ^ r] := by
          have h0 := pow_inj_mod.mp ((pow_one g.1).trans hit); rw [hgG_ord] at h0; exact h0
        exact hm.symm
      have hu_not1 : ¬ (u ≡ 1 [MOD 2 ^ r]) := by
        intro h1
        have hxg : x * g.1 * x⁻¹ = g.1 := by
          rw [hxu, ← pow_mod_orderOf g.1 u, hgG_ord, h1, ← hgG_ord, pow_mod_orderOf g.1 1, pow_one]
        have hxC : x ∈ C := by
          rw [Subgroup.mem_centralizer_iff]; intro a ha
          rw [hA_eq_zp] at ha; rcases Subgroup.mem_zpowers_iff.mp ha with ⟨t, rfl⟩
          have hc : Commute x g.1 := by rw [commute_iff_eq]; calc x * g.1 = (x * g.1 * x⁻¹) * x := by group
            _ = g.1 * x := by rw [hxg]
          exact (hc.zpow_right t).symm.eq
        exact hx_notA (hC_eq_A ▸ hxC)
      have h_eq_inv_of_mod : u ≡ 2 ^ r - 1 [MOD 2 ^ r] → x * g.1 * x⁻¹ = g.1⁻¹ := by
        intro hmod
        have h4r : 4 ≤ 2 ^ r := by
          calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge2
        have h1 : g.1 ^ u * g.1 = 1 := by
          rw [← pow_succ, ← pow_mod_orderOf g.1 (u + 1), hgG_ord]
          have hadd : u + 1 ≡ 2 ^ r [MOD 2 ^ r] := by
            have h0 := hmod.add_right 1
            rwa [Nat.sub_add_cancel (by omega)] at h0
          change g.1 ^ ((u + 1) % 2 ^ r) = 1
          rw [hadd, Nat.mod_self, pow_zero]
        rw [hxu]; exact eq_inv_of_mul_eq_one_left h1
      by_cases hr2 : r = 2
      ·
        apply h_eq_inv_of_mod
        rw [hr2] at hu2 hu_not1 ⊢
        have hu_m : (u % 4) ^ 2 % 4 = 1 := by
          have : (u % 4) ^ 2 ≡ u ^ 2 [MOD 4] := (Nat.mod_modEq u 4).pow 2
          exact (this.trans hu2)
        have hlt := Nat.mod_lt u (by omega : 0 < 4)
        have hne1 : u % 4 ≠ 1 := fun h => hu_not1 h
        interval_cases h : u % 4 <;> simp_all [Nat.ModEq]
      · have hr3 : 3 ≤ r := by omega
        -- Write `x ^ 2 = g.1 ^ k` (`k : ℕ`):
        have hx2_zp : x ^ 2 ∈ Subgroup.zpowers g.1 := hA_eq_zp ▸ hx2A
        rcases Subgroup.mem_zpowers_iff.mp hx2_zp with ⟨kZ, hkZ⟩
        let k : ℕ := (kZ % (2 ^ r : ℤ)).toNat
        have hgk : g.1 ^ k = x ^ 2 := by
          have hk_eq : (k : ℤ) = kZ % (2 ^ r : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg kZ (by positivity))
          have hordZ : ((2 : ℤ) ^ r) = (orderOf g.1 : ℤ) := by rw [hgG_ord]; push_cast; rfl
          calc g.1 ^ k = g.1 ^ (k : ℤ) := (zpow_natCast _ _).symm
          _ = g.1 ^ kZ := by rw [hk_eq, hordZ, zpow_mod_orderOf]
          _ = x ^ 2 := hkZ
        have huk_mod : u * k ≡ k [MOD 2 ^ r] := by
          have hfx : g.1 ^ (u * k) = g.1 ^ k := by
            calc g.1 ^ (u * k) = (g.1 ^ u) ^ k := pow_mul g.1 u k
            _ = (x * g.1 * x⁻¹) ^ k := by rw [hxu]
            _ = x * g.1 ^ k * x⁻¹ := by simp
            _ = x * x ^ 2 * x⁻¹ := by rw [hgk]
            _ = x ^ 2 := by group
            _ = g.1 ^ k := hgk.symm
          have h0 := pow_inj_mod.mp hfx; rw [hgG_ord] at h0; exact h0
        have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
        rcases sq_mod_pow2_cases hr3 hu2 with h1 | h2 | h3 | h4
        · exact absurd h1 hu_not1
        · exact h_eq_inv_of_mod h2
        ·
          exfalso
          have h2_dvd_k : 2 ∣ k := by
            have hmul : (1 + 2 ^ (r - 1)) * k ≡ k [MOD 2 ^ r] := (h3.symm.mul_right k).trans huk_mod
            have h0 : 2 ^ (r - 1) * k + k ≡ 0 + k [MOD 2 ^ r] := by
              simpa [add_mul, one_mul, add_comm] using hmul
            have hd : 2 ^ r ∣ 2 ^ (r - 1) * k :=
              Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' k h0)
            rw [hpow_r, mul_comm 2 (2 ^ (r - 1))] at hd
            exact (mul_dvd_mul_iff_left (by positivity : 2 ^ (r - 1) ≠ 0)).mp hd
          rcases h2_dvd_k with ⟨m, hm_k⟩
          let w : T := x * (g.1 ^ m)⁻¹
          have hw_notA : w ∉ A := fun hwA => hx_notA (by
            rw [show x = w * g.1 ^ m by dsimp [w]; group]; exact A.mul_mem hwA (A.pow_mem g.2 m))
          have hw_sq : w ^ 2 = z ^ m := by
            have h_xg : x * g.1 * x⁻¹ = g.1 * z := by
              rw [hxu, ← pow_mod_orderOf g.1 u, hgG_ord, h3, ← hgG_ord, pow_mod_orderOf,
                pow_add, pow_one, hgz]
            have h_xgm : x * (g.1 ^ m)⁻¹ * x⁻¹ = (g.1 ^ m)⁻¹ * z ^ m := by
              have h1 : x * g.1 ^ m * x⁻¹ = g.1 ^ m * z ^ m := by
                calc x * g.1 ^ m * x⁻¹ = (x * g.1 * x⁻¹) ^ m := by simp
                _ = (g.1 * z) ^ m := by rw [h_xg]
                _ = g.1 ^ m * z ^ m := (hz_cent g.1).mul_pow m
              have h2 : (g.1 ^ m * z ^ m)⁻¹ = (g.1 ^ m)⁻¹ * (z ^ m)⁻¹ := by
                rw [mul_inv_rev]; exact ((hz_cent (g.1 ^ m)).pow_right m).inv_left.inv_right.symm.eq
              have hz_inv : (z ^ m)⁻¹ = z ^ m := by
                rw [← inv_pow, show z⁻¹ = z from inv_eq_of_mul_eq_one_right (by rwa [← sq])]
              calc x * (g.1 ^ m)⁻¹ * x⁻¹ = (x * g.1 ^ m * x⁻¹)⁻¹ := by group
              _ = (g.1 ^ m * z ^ m)⁻¹ := by rw [h1]
              _ = (g.1 ^ m)⁻¹ * z ^ m := by rw [h2, hz_inv]
            dsimp [w]
            calc (x * (g.1 ^ m)⁻¹) ^ 2 = (x * (g.1 ^ m)⁻¹ * x⁻¹) * x ^ 2 * (g.1 ^ m)⁻¹ := by rw [sq, sq]; group
            _ = ((g.1 ^ m)⁻¹ * z ^ m) * g.1 ^ (2 * m) * (g.1 ^ m)⁻¹ := by rw [h_xgm, ← hgk, hm_k]
            _ = (g.1 ^ m)⁻¹ * (g.1 ^ m * g.1 ^ m) * (g.1 ^ m)⁻¹ * z ^ m := by
                  rw [two_mul, pow_add]
                  have hc1 : Commute (z ^ m) (g.1 ^ m * g.1 ^ m) := ((hz_cent _).pow_right m).symm
                  have hc2 : Commute (z ^ m) (g.1 ^ m)⁻¹ := ((hz_cent _).pow_right m).symm
                  calc (g.1 ^ m)⁻¹ * z ^ m * (g.1 ^ m * g.1 ^ m) * (g.1 ^ m)⁻¹
                      = (g.1 ^ m)⁻¹ * (z ^ m * (g.1 ^ m * g.1 ^ m)) * (g.1 ^ m)⁻¹ := by group
                  _ = (g.1 ^ m)⁻¹ * ((g.1 ^ m * g.1 ^ m) * z ^ m) * (g.1 ^ m)⁻¹ := by rw [hc1.eq]
                  _ = (g.1 ^ m)⁻¹ * (g.1 ^ m * g.1 ^ m) * (z ^ m * (g.1 ^ m)⁻¹) := by group
                  _ = (g.1 ^ m)⁻¹ * (g.1 ^ m * g.1 ^ m) * ((g.1 ^ m)⁻¹ * z ^ m) := by rw [hc2.eq]
                  _ = _ := by group
            _ = z ^ m := by group
          rcases Nat.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
          · have hw1 : w ^ 2 = 1 := by rw [hw_sq, hm', ← two_mul, pow_mul, hz2, one_pow]
            rcases huniq w hw1 with hw1' | hwz
            · exact hw_notA (hw1'.symm ▸ A.one_mem)
            · exact hw_notA (hwz.symm ▸ hgz ▸ A.pow_mem g.2 _)
          ·
            let s : T := g.1 ^ (2 ^ (r - 2))
            have hs_sq : s ^ 2 = z := by
              dsimp [s]; rw [← pow_mul, ← pow_succ, show r - 2 + 1 = r - 1 by omega, hgz]
            have hxs : x * s * x⁻¹ = s := by
              dsimp [s]
              have h_xg : x * g.1 * x⁻¹ = g.1 * z := by
                rw [hxu, ← pow_mod_orderOf g.1 u, hgG_ord, h3, ← hgG_ord, pow_mod_orderOf,
                  pow_add, pow_one, hgz]
              have hz_ev : z ^ (2 ^ (r - 2)) = 1 := by
                have hd : 2 ∣ 2 ^ (r - 2) := dvd_pow_self 2 (by omega)
                rcases hd with ⟨t, ht⟩; rw [ht, pow_mul, hz2, one_pow]
              calc x * g.1 ^ (2 ^ (r - 2)) * x⁻¹ = (x * g.1 * x⁻¹) ^ (2 ^ (r - 2)) := by simp
              _ = (g.1 * z) ^ (2 ^ (r - 2)) := by rw [h_xg]
              _ = g.1 ^ (2 ^ (r - 2)) * z ^ (2 ^ (r - 2)) := (hz_cent g.1).mul_pow _
              _ = g.1 ^ (2 ^ (r - 2)) := by rw [hz_ev, mul_one]
            have hws_comm : Commute w s := by
              dsimp [w, s]
              have h1 : Commute x (g.1 ^ (2 ^ (r - 2))) := by
                rw [commute_iff_eq]; calc x * s = (x * s * x⁻¹) * x := by group
                _ = s * x := by rw [hxs]
              have h2 : Commute (g.1 ^ m)⁻¹ (g.1 ^ (2 ^ (r - 2))) :=
                (((Commute.refl g.1).pow_pow m (2 ^ (r - 2))).inv_left)
              exact h1.mul_left h2
            have hws_sq : (w * s) ^ 2 = 1 := by
              rw [hws_comm.mul_pow 2, hw_sq, hm', hs_sq, pow_succ, pow_mul, hz2, one_pow, one_mul, ← sq, hz2]
            have hws_notA : w * s ∉ A := fun hA => hw_notA (by
              rw [show w = (w * s) * s⁻¹ by group]; exact A.mul_mem hA (A.inv_mem (A.pow_mem g.2 _)))
            rcases huniq (w * s) hws_sq with h1 | h2
            · exact hws_notA (h1.symm ▸ A.one_mem)
            · exact hws_notA (h2.symm ▸ hgz ▸ A.pow_mem g.2 _)
        ·
          exfalso
          have hpow_ge4 : 4 ≤ 2 ^ (r - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow_k : 2 ^ (r - 1) ∣ k := by
            have hmul : (2 ^ (r - 1) - 1) * k ≡ k [MOD 2 ^ r] := (h4.symm.mul_right k).trans huk_mod
            have h0 : (2 ^ (r - 1) - 2) * k + k ≡ 0 + k [MOD 2 ^ r] := by
              have hge2 : 2 ≤ 2 ^ (r - 1) := by omega
              have hge1 : 1 ≤ 2 ^ (r - 1) := by omega
              have heq : (2 ^ (r - 1) - 2) * k + k = (2 ^ (r - 1) - 1) * k := by
                zify [hge2, hge1]; ring
              simpa [heq] using hmul
            have hd : 2 ^ r ∣ (2 ^ (r - 1) - 2) * k :=
              Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' k h0)
            have hfac : 2 ^ (r - 1) - 2 = 2 * (2 ^ (r - 2) - 1) := by
              have h2 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
                conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
              have hge1 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_pow _ _ (by omega)
              omega
            rw [hpow_r, hfac, mul_assoc] at hd
            have hd1 : 2 ^ (r - 1) ∣ (2 ^ (r - 2) - 1) * k :=
              (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp hd
            have hodd_f : (2 ^ (r - 2) - 1) % 2 = 1 := by
              have h2e : 2 ∣ 2 ^ (r - 2) := dvd_pow_self 2 (by omega)
              rcases h2e with ⟨q, hq⟩
              have hq_pos : 1 ≤ q := by
                have := Nat.one_le_pow (r - 2) 2 (by omega); omega
              omega
            have hcop : Nat.Coprime (2 ^ (r - 1)) (2 ^ (r - 2) - 1) :=
              Nat.Coprime.pow_left (r - 1) (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega))
            exact hcop.dvd_of_dvd_mul_left hd1
          have hx2_sq : (x ^ 2) ^ 2 = 1 := by
            rcases hpow_k with ⟨t, ht⟩
            rw [← hgk, ht, ← pow_mul, show 2 ^ (r - 1) * t * 2 = 2 ^ r * t by rw [hpow_r]; ring,
              pow_mul, ← hgG_ord, pow_orderOf_eq_one, one_pow]
          have hx2_eq_z : x ^ 2 = z := (huniq (x ^ 2) hx2_sq).resolve_left fun hx2_1 => by
            rcases huniq x hx2_1 with rfl | rfl
            · exact hx_notA A.one_mem
            · exact hx_notA (hgz ▸ A.pow_mem g.2 _)
          have hxg_sq : (x * g.1) ^ 2 = 1 := by
            have h1 : x * g.1 * x⁻¹ * g.1 = z := by
              rw [hxu, ← pow_succ, ← pow_mod_orderOf g.1 (u + 1), hgG_ord]
              have hadd : u + 1 ≡ 2 ^ (r - 1) [MOD 2 ^ r] := by
                have := h4.add_right 1; rwa [Nat.sub_add_cancel (by omega)] at this
              rw [hadd, ← hgG_ord, pow_mod_orderOf, hgz]
            calc (x * g.1) ^ 2 = (x * g.1 * x⁻¹) * x ^ 2 * g.1 := by rw [sq, sq]; group
            _ = (x * g.1 * x⁻¹) * z * g.1 := by rw [hx2_eq_z]
            _ = (x * g.1 * x⁻¹ * g.1) * z := by
                  have hzg := (hz_cent g.1).symm.eq
                  calc (x * g.1 * x⁻¹) * z * g.1 = (x * g.1 * x⁻¹) * (z * g.1) := by group
                  _ = (x * g.1 * x⁻¹) * (g.1 * z) := by rw [hzg]
                  _ = _ := by group
            _ = z * z := by rw [h1]
            _ = 1 := by rw [← sq, hz2]
          have hxg_notA : x * g.1 ∉ A := fun hA => hx_notA (by
            rw [show x = (x * g.1) * g.1⁻¹ by group]; exact A.mul_mem hA (A.inv_mem g.2))
          rcases huniq (x * g.1) hxg_sq with h1 | h2
          · exact hxg_notA (h1.symm ▸ A.one_mem)
          · exact hxg_notA (h2.symm ▸ hgz ▸ A.pow_mem g.2 _)
    have hall_sq_in_A : ∀ x : T, x ^ 2 ∈ A := by
      intro x
      by_contra hnot
      obtain ⟨s, hs⟩ := (IsPGroup.iff_orderOf.mp (hT.to_quotient A)) (QuotientGroup.mk' A x)
      have hs_ge2 : 2 ≤ s := by
        by_contra hlt2
        have hsq1 : (QuotientGroup.mk' A x) ^ 2 = 1 := by
          have hd : orderOf (QuotientGroup.mk' A x) ∣ 2 := by
            rw [hs]; have : s = 0 ∨ s = 1 := by omega
            rcases this with rfl | rfl <;> norm_num
          exact orderOf_dvd_iff_pow_eq_one.mp hd
        rw [← map_pow, mk'_eq_one_iff] at hsq1
        exact hnot hsq1
      let w : T := x ^ (2 ^ (s - 2))
      have hw2_notA : w ^ 2 ∉ A := by
        intro hmem; rw [← mk'_eq_one_iff A, map_pow] at hmem
        have h1 : (QuotientGroup.mk' A x) ^ (2 ^ (s - 1)) = 1 := by
          dsimp [w] at hmem; rwa [← pow_mul, ← pow_succ, show s - 2 + 1 = s - 1 by omega] at hmem
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [hs] at hd
        have hle := Nat.le_of_dvd (by positivity) hd
        have hlt : 2 ^ (s - 1) < 2 ^ s := (Nat.pow_lt_pow_iff_right (by omega)).mpr (by omega)
        omega
      have hw4_inA : (w ^ 2) ^ 2 ∈ A := by
        rw [← mk'_eq_one_iff A, ← pow_mul]
        dsimp [w]
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show s - 2 + 2 = s by omega]
        change (QuotientGroup.mk' A x) ^ (2 ^ s) = 1
        rw [← hs, pow_orderOf_eq_one]
      have hw2_inv : w ^ 2 * g.1 * (w ^ 2)⁻¹ = g.1⁻¹ := hinv_of_sq (w ^ 2) hw2_notA hw4_inA
      obtain ⟨v, hvw⟩ := hconj_g w
      have hv2_neg1 : v ^ 2 ≡ 2 ^ r - 1 [MOD 2 ^ r] := by
        have hit := conj_pow_iterate hvw 2
        rw [hw2_inv] at hit
        have hinv_eq : g.1⁻¹ = g.1 ^ (2 ^ r - 1) := by
          have h4r : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge2
          exact (eq_inv_of_mul_eq_one_right (by
            rw [← pow_succ', Nat.sub_add_cancel (by omega), ← hgG_ord, pow_orderOf_eq_one])).symm
        rw [hinv_eq] at hit
        have h0 := pow_inj_mod.mp hit.symm; rw [hgG_ord] at h0; exact h0
      have hv2_mod4 : v ^ 2 ≡ 3 [MOD 4] := by
        have h4_dvd : 4 ∣ 2 ^ r := by rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact pow_dvd_pow 2 hr_ge2
        have h1 : v ^ 2 ≡ 2 ^ r - 1 [MOD 4] := hv2_neg1.of_dvd h4_dvd
        have h2 : 2 ^ r - 1 ≡ 3 [MOD 4] := by
          rcases h4_dvd with ⟨q, hq⟩
          have hq_pos : 1 ≤ q := by
            have : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge2
            omega
          have : 2 ^ r - 1 = 3 + 4 * (q - 1) := by omega
          rw [this]; exact Nat.ModEq.add_left 3 (Nat.modEq_zero_iff_dvd.mpr ⟨q - 1, rfl⟩)
        exact h1.trans h2
      have hv_mod : (v % 4) ^ 2 % 4 = 3 := ((Nat.mod_modEq v 4).pow 2).trans hv2_mod4
      have hlt := Nat.mod_lt v (by omega : 0 < 4)
      interval_cases (v % 4) <;> simp at hv_mod
    obtain ⟨b, hb_notA⟩ : ∃ b : T, b ∉ A := by
      by_contra hall; push Not at hall
      exact hA_top (eq_top_iff.mpr fun x _ => hall x)
    have hba : b * g.1 * b⁻¹ = g.1⁻¹ := hinv_of_sq b hb_notA (hall_sq_in_A b)
    have hb2_z : b ^ 2 = z := by
      have hb2_A : b ^ 2 ∈ A := hall_sq_in_A b
      have hb2_fix : b * b ^ 2 * b⁻¹ = b ^ 2 := by group
      have hb2_inv : b * b ^ 2 * b⁻¹ = (b ^ 2)⁻¹ := by
        rw [hA_eq_zp] at hb2_A; rcases Subgroup.mem_zpowers_iff.mp hb2_A with ⟨t, ht⟩
        rw [← ht]
        calc b * g.1 ^ t * b⁻¹ = (b * g.1 * b⁻¹) ^ t := by simp
        _ = (g.1⁻¹) ^ t := by rw [hba]
        _ = (g.1 ^ t)⁻¹ := inv_zpow g.1 t
      have hsq : (b ^ 2) ^ 2 = 1 := by
        rw [sq]; conv_rhs => rw [← mul_inv_cancel (b ^ 2)]
        rw [← hb2_inv, hb2_fix]
      exact (huniq (b ^ 2) hsq).resolve_left fun hb2_1 => by
        rcases huniq b hb2_1 with hb1 | hbz
        · exact hb_notA (hb1.symm ▸ A.one_mem)
        · exact hb_notA (hbz.symm ▸ hgz ▸ A.pow_mem g.2 _)
    have hcosets : ∀ x : T, x ∈ Subgroup.zpowers g.1 ∨ b⁻¹ * x ∈ Subgroup.zpowers g.1 := by
      intro x
      by_cases hxA : x ∈ A
      · left; exact hA_eq_zp ▸ hxA
      · right
        rw [← hA_eq_zp, ← hC_eq_A, Subgroup.mem_centralizer_iff]
        have hxa : x * g.1 * x⁻¹ = g.1⁻¹ := hinv_of_sq x hxA (hall_sq_in_A x)
        have hbx_g : (b⁻¹ * x) * g.1 * (b⁻¹ * x)⁻¹ = g.1 := by
          have hb_inv_g : b⁻¹ * g.1⁻¹ * b = g.1 := by
            calc b⁻¹ * g.1⁻¹ * b = b⁻¹ * (b * g.1 * b⁻¹) * b := by rw [hba]
            _ = g.1 := by group
          calc (b⁻¹ * x) * g.1 * (b⁻¹ * x)⁻¹ = b⁻¹ * (x * g.1 * x⁻¹) * b := by group
          _ = b⁻¹ * g.1⁻¹ * b := by rw [hxa]
          _ = g.1 := hb_inv_g
        intro a ha
        rw [hA_eq_zp] at ha; rcases Subgroup.mem_zpowers_iff.mp ha with ⟨t, rfl⟩
        have hc : Commute (b⁻¹ * x) g.1 := by
          rw [commute_iff_eq]; calc (b⁻¹ * x) * g.1 = ((b⁻¹ * x) * g.1 * (b⁻¹ * x)⁻¹) * (b⁻¹ * x) := by group
          _ = g.1 * (b⁻¹ * x) := by rw [hbx_g]
        exact (hc.zpow_right t).symm.eq
    have hT_card : Fintype.card T = 2 ^ (r + 1) := by
      have hidx : A.index = 2 := by
        rw [Subgroup.index_eq_card]
        have hsub : (Finset.univ : Finset (T ⧸ A)) = {1, QuotientGroup.mk' A b} := by
          ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A q
          rcases hcosets x with hx | hbx
          · left; exact (mk'_eq_one_iff A x).mpr (hA_eq_zp.symm ▸ hx)
          · right
            have h1 : QuotientGroup.mk' A (b⁻¹ * x) = 1 := (mk'_eq_one_iff A _).mpr (hA_eq_zp.symm ▸ hbx)
            rw [map_mul, map_inv] at h1
            exact (eq_of_inv_mul_eq_one h1).symm
        have hne : (1 : T ⧸ A) ≠ QuotientGroup.mk' A b := fun h =>
          hb_notA ((mk'_eq_one_iff A b).mp h.symm)
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hsub, Finset.card_pair hne]
      have hlag := Subgroup.card_mul_index A
      rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hA_card, ← pow_succ] at hlag
      exact hlag.symm
    exact Or.inr ⟨g.1, b, r, hr_ge2, hgG_ord, hT_card, hA_eq_zp ▸ hb_notA, hb2_z, hgz, hba, hcosets⟩

/-- Any finite `2`-group `T` with unique involution `z` admitting a nontrivial automorphism `τ`
of order `3` has cardinality `8` (`T ≅ Q_8`). -/
theorem aut_order3_of_unique_involution_2group {T : Type*} [Group T] [Fintype T]
    (hT : IsPGroup 2 T) {z : T} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : T, x ^ 2 = 1 → x = 1 ∨ x = z)
    (τ : MulAut T) (hτ3 : ∀ x : T, τ (τ (τ x)) = x) (hτ_ne : ∃ x : T, τ x ≠ x) :
    ∃ (a b : T), orderOf a = 4 ∧ orderOf b = 4 ∧ Fintype.card T = 8 ∧
      a ^ 2 = z ∧ b ^ 2 = z ∧ b * a * b⁻¹ = a⁻¹ ∧ τ a ≠ a ∧
      b ∉ Subgroup.zpowers a ∧ ∀ x : T, x ∈ Subgroup.zpowers a ∨ b⁻¹ * x ∈ Subgroup.zpowers a := by
  have hfix_pow2_cyclic : ∀ (a : T) (m : ℕ), orderOf a = 2 ^ m → τ a ∈ Subgroup.zpowers a → τ a = a := by
    intro a m ha_ord hmem
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
    let u : ℕ := (t % (2 ^ m : ℤ)).toNat
    have hau : τ a = a ^ u := by
      have huZ : (u : ℤ) = t % (2 ^ m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by positivity))
      have hordZ : ((2 : ℤ) ^ m) = (orderOf a : ℤ) := by rw [ha_ord]; push_cast; rfl
      calc τ a = a ^ t := ht.symm
      _ = a ^ (u : ℤ) := by rw [huZ, hordZ, zpow_mod_orderOf]
      _ = a ^ u := zpow_natCast a u
    have hτ3a : τ (τ (τ a)) = a ^ (u ^ 3) := by
      calc τ (τ (τ a)) = τ (τ (a ^ u)) := by rw [hau]
      _ = τ ((τ a) ^ u) := by rw [map_pow]
      _ = τ (a ^ (u * u)) := by rw [hau, ← pow_mul]
      _ = (τ a) ^ (u * u) := by rw [map_pow]
      _ = a ^ (u * (u * u)) := by rw [hau, ← pow_mul]
      _ = a ^ (u ^ 3) := by congr 1; ring
    rw [hτ3 a] at hτ3a
    have hu3 : u ^ 3 ≡ 1 [MOD 2 ^ m] := by
      have h0 := pow_inj_mod.mp ((pow_one a).trans hτ3a); rw [ha_ord] at h0; exact h0.symm
    by_cases hm0 : m = 0
    · subst hm0; rw [pow_zero] at ha_ord; have ha1 := orderOf_eq_one_iff.mp ha_ord; rw [ha1, map_one]
    · have hu_odd : u % 2 = 1 := by
        have h2 : u ^ 3 ≡ 1 [MOD 2] := hu3.of_dvd (dvd_pow_self 2 (by omega))
        have hmul : (u % 2) ^ 3 % 2 = 1 := ((Nat.mod_modEq u 2).pow 3).trans h2
        have hlt := Nat.mod_lt u (by omega : 0 < 2)
        interval_cases h : u % 2
        · norm_num at hmul
        · rfl
      have hu_pos : 1 ≤ u := by omega
      have hu3_pos : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u (by omega)
      have hsub : 2 ^ m ∣ u ^ 3 - 1 := (Nat.modEq_iff_dvd' hu3_pos).mp hu3.symm
      have hfac : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by zify [hu_pos, hu3_pos]; ring
      rw [hfac] at hsub
      have hodd_q : (u ^ 2 + u + 1) % 2 = 1 := by
        have h2 : (u ^ 2 + u + 1) ≡ (u % 2) ^ 2 + (u % 2) + 1 [MOD 2] :=
          (((Nat.mod_modEq u 2).pow 2).add (Nat.mod_modEq u 2)).add_right 1 |>.symm
        rw [hu_odd] at h2; exact h2
      have hcop : Nat.Coprime (2 ^ m) (u ^ 2 + u + 1) :=
        Nat.Coprime.pow_left m (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega))
      have hd1 : 2 ^ m ∣ u - 1 := hcop.dvd_of_dvd_mul_right hsub
      have hu_mod1 : u ≡ 1 [MOD 2 ^ m] := ((Nat.modEq_iff_dvd' hu_pos).mpr hd1).symm
      rw [hau, ← pow_mod_orderOf a u, ha_ord, hu_mod1, ← ha_ord, pow_mod_orderOf a 1, pow_one]
  rcases unique_involution_2group_structure hT hz_ne1 hz2 huniq with ⟨a, ha_top⟩ |
      ⟨a, b, m, hm_ge2, ha_ord, hT_card, hb_not, hb2, haz, hba, hcosets⟩
  · exfalso
    obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hT) a
    have hτa : τ a = a := hfix_pow2_cyclic a m hm (by rw [ha_top]; trivial)
    rcases hτ_ne with ⟨x, hx⟩
    rcases Subgroup.mem_zpowers_iff.mp (by rw [ha_top]; trivial : x ∈ Subgroup.zpowers a) with ⟨t, rfl⟩
    exact hx (by rw [map_zpow, hτa])
  · have houtside_sq : ∀ x : T, x ∉ Subgroup.zpowers a → x ^ 2 = z := by
      intro x hx
      have hbx : b⁻¹ * x ∈ Subgroup.zpowers a := (hcosets x).resolve_left hx
      rcases Subgroup.mem_zpowers_iff.mp hbx with ⟨t, ht⟩
      have hx_eq : x = b * a ^ t := by rw [ht]; group
      rw [hx_eq]
      calc (b * a ^ t) ^ 2 = (b * a ^ t * b⁻¹) * b ^ 2 * a ^ t := by rw [sq, sq]; group
      _ = (a⁻¹) ^ t * z * a ^ t := by
            have hconj : b * a ^ t * b⁻¹ = (b * a * b⁻¹) ^ t := by simp
            rw [hconj, hba, hb2]
      _ = (a ^ t)⁻¹ * a ^ t * z := by
            rw [inv_zpow]
            have hz_c : z * a ^ t = a ^ t * z := by
              rw [← haz]; exact (((Commute.refl a).pow_left (2 ^ (m - 1))).zpow_right t).eq
            calc (a ^ t)⁻¹ * z * a ^ t = (a ^ t)⁻¹ * (z * a ^ t) := by group
            _ = (a ^ t)⁻¹ * (a ^ t * z) := by rw [hz_c]
            _ = _ := by group
      _ = z := by group
    have hτa_ne : τ a ≠ a := by
      intro hfix
      have hτb_not : τ b ∉ Subgroup.zpowers a := by
        intro hmem; rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        have hb_in : b = a ^ t := τ.injective (by rw [← ht, map_zpow, hfix])
        exact hb_not (hb_in ▸ Subgroup.zpow_mem_zpowers a t)
      rcases Subgroup.mem_zpowers_iff.mp ((hcosets (τ b)).resolve_left hτb_not) with ⟨t, ht⟩
      have hτb : τ b = b * a ^ t := by rw [ht]; group
      have hτ3b : τ (τ (τ b)) = b * a ^ (3 * t) := by
        calc τ (τ (τ b)) = τ (τ (b * a ^ t)) := by rw [hτb]
        _ = τ (τ b * a ^ t) := by rw [map_mul, map_zpow, hfix]
        _ = τ (b * a ^ t * a ^ t) := by rw [hτb]
        _ = τ b * a ^ t * a ^ t := by rw [map_mul, map_mul, map_zpow, hfix]
        _ = b * a ^ t * a ^ t * a ^ t := by rw [hτb]
        _ = b * a ^ (3 * t) := by rw [show (3 : ℤ) * t = t + t + t by ring, zpow_add, zpow_add]; group
      rw [hτ3 b] at hτ3b
      have hat3 : (a ^ t) ^ (3 : ℕ) = 1 := by
        have h1 : a ^ (3 * t) = 1 := mul_left_cancel (hτ3b.symm.trans (mul_one b).symm)
        rwa [← zpow_natCast, ← zpow_mul, mul_comm]
      have hat_2 : (a ^ t) ^ (2 ^ m) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow]
      have hat1 : a ^ t = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right m (by decide : Nat.Coprime 3 2))
          (orderOf_dvd_of_pow_eq_one hat3) (orderOf_dvd_of_pow_eq_one hat_2))
      have hτb_fix : τ b = b := by rw [hτb, hat1, mul_one]
      rcases hτ_ne with ⟨x, hx⟩
      rcases hcosets x with hxA | hbxA
      · rcases Subgroup.mem_zpowers_iff.mp hxA with ⟨t', rfl⟩
        exact hx (by rw [map_zpow, hfix])
      · rcases Subgroup.mem_zpowers_iff.mp hbxA with ⟨t', ht'⟩
        have hx_eq : x = b * a ^ t' := by rw [ht']; group
        exact hx (by rw [hx_eq, map_mul, map_zpow, hτb_fix, hfix])
    have hm2 : m = 2 := by
      by_contra hne2
      have hm3 : 3 ≤ m := by omega
      have hτa_in : τ a ∈ Subgroup.zpowers a := by
        by_contra hnot
        have hsq : (τ a) ^ 2 = z := houtside_sq (τ a) hnot
        have h4 : (τ a) ^ 4 = 1 := by
          calc (τ a) ^ 4 = ((τ a) ^ 2) ^ 2 := by rw [← pow_mul]
          _ = 1 := by rw [hsq, hz2]
        have hord4 : orderOf (τ.toMonoidHom a) ∣ 4 := orderOf_dvd_of_pow_eq_one h4
        rw [orderOf_injective τ.toMonoidHom τ.injective a, ha_ord] at hord4
        have hle := Nat.le_of_dvd (by omega) hord4
        have hge8 : 8 ≤ 2 ^ m := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm3
        omega
      exact hτa_ne (hfix_pow2_cyclic a m ha_ord hτa_in)
    subst hm2
    have hb_ord : orderOf b = 4 := by
      have h4 : b ^ 4 = 1 := by
        calc b ^ 4 = (b ^ 2) ^ 2 := by rw [← pow_mul]
        _ = 1 := by rw [hb2, hz2]
      have hd := orderOf_dvd_of_pow_eq_one h4
      have hne1 : orderOf b ≠ 1 := fun h => hb_not ((orderOf_eq_one_iff.mp h).symm ▸ Subgroup.one_mem _)
      have hne2 : orderOf b ≠ 2 := fun h => hz_ne1 (hb2 ▸ (h ▸ pow_orderOf_eq_one b))
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos := orderOf_pos b
      interval_cases h : orderOf b <;> simp_all
    exact ⟨a, b, ha_ord, hb_ord, hT_card, by simpa using haz, hb2, hba, hτa_ne, hb_not, hcosets⟩

/-! ## Section 3: Solvable Semi-Rational `{2, 3}`-Group Classifications -/

/-- No finite semi-rational group with cyclic Sylow `3`-subgroup has order divisible by `9`. -/
theorem no_order9_of_sr_23_cyclic_syl3 {H : Type*} [Group H] [Fintype H]
    (hSR : IsSemiRational H)
    (hcyc3 : ∀ P3 : Sylow 3 H, ∃ c : P3, Subgroup.zpowers c = ⊤) :
    ¬ (9 ∣ Fintype.card H) := by
  intro h9
  obtain ⟨P3⟩ := Sylow.nonempty (p := 3) (G := H)
  obtain ⟨c, hc_top⟩ := hcyc3 P3
  have hP3_card_eq : Fintype.card P3 = 3 ^ (Fintype.card H).factorization 3 := by
    rw [← Nat.card_eq_fintype_card, P3.card_eq_multiplicity, Nat.card_eq_fintype_card]
  have ha_ge2 : 2 ≤ (Fintype.card H).factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Fintype.card_ne_zero).mp
      (show 3 ^ 2 ∣ Fintype.card H from h9)
  let a := (Fintype.card H).factorization 3
  have hc_ord : orderOf (c : H) = 3 ^ a := by
    have h1 : orderOf c = Fintype.card P3 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← hc_top, Nat.card_zpowers]
    exact (orderOf_injective P3.toSubgroup.subtype Subtype.coe_injective c).trans (h1.trans hP3_card_eq)
  have : NeZero (orderOf (c : H)) := ⟨(orderOf_pos _).ne'⟩
  have hcop2 : Nat.Coprime 2 (orderOf (c : H)) := by
    rw [hc_ord]; exact Nat.Coprime.pow_right a (by decide : Nat.Coprime 2 3)
  let u2 : (ZMod (orderOf (c : H)))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu4 : u2 ^ 2 ∈ BSubgroup H (c : H) := sq_mem_BSubgroup (c : H) (hSR c.1) u2
  have h4_lt : 4 < orderOf (c : H) := by
    rw [hc_ord]
    calc 4 < 3 ^ 2 := by norm_num
    _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha_ge2
  have hconj4 : IsConj (c : H) ((c : H) ^ 4) := by
    have hval : (((u2 ^ 2 : (ZMod (orderOf (c : H)))ˣ) : ZMod (orderOf (c : H))).val) = 4 := by
      have hcast : ((u2 ^ 2 : (ZMod (orderOf (c : H)))ˣ) : ZMod (orderOf (c : H))) = (4 : ℕ) := by
        simp [u2, sq]; norm_num
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt h4_lt]
    change IsConj (c : H) ((c : H) ^ (((u2 ^ 2 : (ZMod (orderOf (c : H)))ˣ) : ZMod (orderOf (c : H))).val)) at hu4
    rwa [hval] at hu4
  rcases isConj_iff.mp hconj4 with ⟨g, hg⟩
  let s : ℕ := (orderOf g).factorization 3
  let m : ℕ := orderOf g / 3 ^ s
  have h3s_dvd : 3 ^ s ∣ orderOf g := Nat.ordProj_dvd (orderOf g) 3
  have hm_mul : 3 ^ s * m = orderOf g := Nat.mul_div_cancel' h3s_dvd
  have hm_not3 : ¬ (3 ∣ m) := by
    intro h3m
    have hpow : 3 ^ (s + 1) ∣ orderOf g := by
      rcases h3m with ⟨m', hm'⟩
      exact ⟨m', by rw [← hm_mul, hm', pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (orderOf_pos g).ne').mp hpow
    omega
  let w : H := g ^ m
  have hw_3el : w ^ (3 ^ s) = 1 := by
    dsimp [w]; rw [← pow_mul, mul_comm, hm_mul, pow_orderOf_eq_one]
  have hwc : w * (c : H) * w⁻¹ = (c : H) ^ (4 ^ m) := conj_pow_iterate hg m
  have h4m_mod9 : 4 ^ m % 9 ≠ 1 := by
    have h4_pow3 : ∀ k : ℕ, 4 ^ (3 * k) % 9 = 1 := by
      intro k; induction k with
      | zero => decide
      | succ k ih =>
        rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add, Nat.mul_mod, ih]; decide
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hrem_ne0 : m % 3 ≠ 0 := fun h => hm_not3 (Nat.dvd_of_mod_eq_zero h)
    have hrem_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
    rw [hdiv, pow_add, Nat.mul_mod, h4_pow3 (m / 3)]
    interval_cases h : m % 3
    · omega
    · decide
    · decide
  have hwc_ne : w * (c : H) * w⁻¹ ≠ (c : H) := by
    intro heq
    rw [hwc] at heq
    have hm_ord : 4 ^ m ≡ 1 [MOD orderOf (c : H)] := pow_inj_mod.mp (heq.trans (pow_one _).symm)
    have h9_dvd : 9 ∣ orderOf (c : H) := by
      rw [hc_ord]; exact pow_dvd_pow 3 ha_ge2
    have hm9 : 4 ^ m ≡ 1 [MOD 9] := hm_ord.of_dvd h9_dvd
    exact h4m_mod9 hm9
  have hP3_eq : (P3 : Subgroup H) = Subgroup.zpowers (c : H) := by
    apply le_antisymm
    · intro x hx
      rcases Subgroup.mem_zpowers_iff.mp (by rw [hc_top]; trivial : (⟨x, hx⟩ : P3) ∈ _) with ⟨t, ht⟩
      exact ⟨t, by simpa using congrArg Subtype.val ht⟩
    · exact Subgroup.zpowers_le.mpr c.2
  have hw_notP3 : w ∉ (P3 : Subgroup H) := by
    intro hwP3
    rw [hP3_eq] at hwP3
    rcases Subgroup.mem_zpowers_iff.mp hwP3 with ⟨t, ht⟩
    exact hwc_ne (by rw [← ht, ((Commute.refl (c : H)).zpow_left t).eq]; group)
  let K : Subgroup H := (P3 : Subgroup H) ⊔ Subgroup.zpowers w
  have hw_norm_P3 : ∀ x ∈ (P3 : Subgroup H), w * x * w⁻¹ ∈ (P3 : Subgroup H) := by
    intro x hx; rw [hP3_eq] at hx ⊢
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨t, rfl⟩
    have : w * (c : H) ^ t * w⁻¹ = (w * (c : H) * w⁻¹) ^ t := by simp
    rw [this, hwc, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers (c : H) _
  have hw_inv_norm_P3 : ∀ x ∈ (P3 : Subgroup H), w⁻¹ * x * w ∈ (P3 : Subgroup H) := by
    intro x hx
    have hwinv : w⁻¹ = w ^ (3 ^ s - 1) :=
      (eq_inv_of_mul_eq_one_right (by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow s 3 (by omega)), hw_3el])).symm
    have hiter : ∀ k : ℕ, ∀ y ∈ (P3 : Subgroup H), w ^ k * y * (w ^ k)⁻¹ ∈ (P3 : Subgroup H) := by
      intro k; induction k with
      | zero => intro y hy; simpa using hy
      | succ k ihk =>
        intro y hy
        have heq : w ^ (k + 1) * y * (w ^ (k + 1))⁻¹ = w * (w ^ k * y * (w ^ k)⁻¹) * w⁻¹ := by
          rw [pow_succ']; group
        rw [heq]; exact hw_norm_P3 _ (ihk y hy)
    have h1 := hiter (3 ^ s - 1) x hx
    rwa [← hwinv, inv_inv] at h1
  let P3_K : Subgroup K := (P3 : Subgroup H).comap K.subtype
  let W_K : Subgroup K := (Subgroup.zpowers w).comap K.subtype
  have hP3K_norm : P3_K.Normal := by
    refine ⟨fun x hx y => ?_⟩
    change y.1 * x.1 * y.1⁻¹ ∈ (P3 : Subgroup H)
    have hyK : y.1 ∈ K := y.2
    have hnorm_le : K ≤ Subgroup.normalizer ((P3 : Subgroup H) : Set H) := by
      refine sup_le (fun p hp => ?_) (Subgroup.zpowers_le.mpr ?_)
      · rw [Subgroup.mem_normalizer_iff]; intro z
        constructor <;> intro hz
        · exact P3.mul_mem (P3.mul_mem hp hz) (P3.inv_mem hp)
        · have h1 := P3.mul_mem (P3.mul_mem (P3.inv_mem hp) hz) hp
          simpa [mul_assoc] using h1
      · rw [Subgroup.mem_normalizer_iff]; intro z
        constructor <;> intro hz
        · exact hw_norm_P3 z hz
        · have h1 := hw_inv_norm_P3 (w * z * w⁻¹) hz
          simpa [mul_assoc] using h1
    exact (Subgroup.mem_normalizer_iff.mp (hnorm_le hyK) x.1).mp hx
  have : P3_K.Normal := hP3K_norm
  have hsup_K : P3_K ⊔ W_K = ⊤ := by
    have hle : K ≤ (P3_K ⊔ W_K).map K.subtype := by
      refine sup_le
        (fun x hx => ⟨⟨x, (le_sup_left : (P3 : Subgroup H) ≤ K) hx⟩,
          (le_sup_left : P3_K ≤ P3_K ⊔ W_K) hx, rfl⟩)
        (fun x hx => ⟨⟨x, (le_sup_right : Subgroup.zpowers w ≤ K) hx⟩,
          (le_sup_right : W_K ≤ P3_K ⊔ W_K) hx, rfl⟩)
    rw [eq_top_iff]; intro x _
    rcases hle x.2 with ⟨y, hy, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hy
  have hcard_prod := card_sup_mul_card_inf_of_normal P3_K W_K
  rw [hsup_K, Subgroup.card_top] at hcard_prod
  have hP3K_card : Nat.card P3_K = 3 ^ a := by
    have he : P3_K ≃ P3 :=
      ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, (le_sup_left : (P3 : Subgroup H) ≤ K) y.2⟩, y.2⟩,
       fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, hP3_card_eq]
  have hWK_pg : IsPGroup 3 W_K := by
    intro ⟨⟨x, _⟩, hxW⟩
    rcases Subgroup.mem_zpowers_iff.mp hxW with ⟨t, ht⟩
    refine ⟨s, Subtype.ext (Subtype.ext ?_)⟩
    change x ^ (3 ^ s) = 1
    have hxt : x = w ^ t := ht.symm
    rw [hxt, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw_3el, one_zpow]
  obtain ⟨kw, hkw⟩ := hWK_pg.exists_card_eq
  have hK_dvd_pow : Nat.card K ∣ 3 ^ (a + kw) := by
    refine ⟨Nat.card ↥(P3_K ⊓ W_K : Subgroup K), ?_⟩
    rw [pow_add, ← hP3K_card, ← hkw, ← hcard_prod]
  obtain ⟨kK, _, hkK⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hK_dvd_pow
  have hkK_le_a : kK ≤ a := by
    have hK_dvd_H : 3 ^ kK ∣ Fintype.card H := by
      rw [← hkK, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card K
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Fintype.card_ne_zero).mp hK_dvd_H
  have hP3_lt_K : (P3 : Subgroup H) < K := lt_of_le_of_ne le_sup_left fun heq =>
    hw_notP3 (heq ▸ (le_sup_right : Subgroup.zpowers w ≤ K) (Subgroup.mem_zpowers w))
  have hP3_le_K_card : Nat.card P3 ≤ Nat.card K := Subgroup.card_le_of_le le_sup_left
  have hP3_ne_K_card : Nat.card P3 ≠ Nat.card K := fun hc =>
    hP3_lt_K.ne (Subgroup.eq_of_le_of_card_ge le_sup_left hc.ge)
  rw [Nat.card_eq_fintype_card, hP3_card_eq, hkK] at hP3_le_K_card hP3_ne_K_card
  change 3 ^ a ≤ 3 ^ kK at hP3_le_K_card
  change 3 ^ a ≠ 3 ^ kK at hP3_ne_K_card
  have hpow_le : 3 ^ kK ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) hkK_le_a
  omega

/-- Shared helper: if `Q ⊴ H` is isomorphic to `Q_8` (`Q = ⟨i, j⟩`) and `C_H(Q) ≤ Q`,
then `H ⧸ Q` embeds into `Equiv.Perm (Fin 3)` (acting on the three order-`4` cyclic subgroups
`⟨i⟩, ⟨j⟩, ⟨i * j⟩` of `Q`). Consequently `Fintype.card (H ⧸ Q) ∣ 6` and `H ⧸ Q` has no element
of order `6`. -/
lemma q8_normal_quotient_embeds_perm3 {H : Type*} [Group H] [Fintype H]
    {Q : Subgroup H} [hQ_norm : Q.Normal]
    {z i j : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (hiQ : i ∈ Q) (hjQ : j ∈ Q) (hi_ord : orderOf i = 4) (hj_ord : orderOf j = 4)
    (hi2 : i ^ 2 = z) (hj2 : j ^ 2 = z) (hji : j * i * j⁻¹ = i⁻¹)
    (hj_not : j ∉ Subgroup.zpowers i)
    (hQ_cosets : ∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i)
    (hC_le : Subgroup.centralizer (Q : Set H) ≤ Q) :
    ∃ φ : H ⧸ Q →* Equiv.Perm (Fin 3), Function.Injective φ := by
  let k : H := i * j
  have hi_inv : i⁻¹ = i * z := (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hi2, ← sq, hz2])).symm
  have hj_inv : j⁻¹ = j * z := (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hj2, ← sq, hz2])).symm
  have hiz : i * z = z * i := by rw [← hi2, ← pow_succ', pow_succ]
  have hjz : j * z = z * j := by rw [← hj2, ← pow_succ', pow_succ]
  have hij_ji : i * j = j * i * z := by
    have h1 : j * i = i⁻¹ * j := by calc j * i = (j * i * j⁻¹) * j := by group
      _ = i⁻¹ * j := by rw [hji]
    rw [h1, hi_inv]; calc i * j = i * (z * z) * j := by rw [← sq, hz2, mul_one]
    _ = i * z * (z * j) := by group
    _ = i * z * (j * z) := by rw [hjz]
    _ = i * z * j * z := by group
  have hk2 : k ^ 2 = z := by
    dsimp [k]; rw [sq]; calc i * j * (i * j) = i * (j * i) * j := by group
    _ = i * (i⁻¹ * j) * j := by
          have h1 : j * i = i⁻¹ * j := by calc j * i = (j * i * j⁻¹) * j := by group
            _ = i⁻¹ * j := by rw [hji]
          rw [h1]
    _ = j ^ 2 := by rw [sq]; group
    _ = z := hj2
  have hk_inv : k⁻¹ = k * z := (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hk2, ← sq, hz2])).symm
  have hkz : k * z = z * k := by rw [← hk2, ← pow_succ', pow_succ]
  have hne_i_1 : i ≠ 1 := fun h => by rw [h, orderOf_one] at hi_ord; omega
  have hne_i_z : i ≠ z := fun h => hz_ne1 (by rw [← hi2, h, hz2])
  have hne_j_1 : j ≠ 1 := fun h => by rw [h, orderOf_one] at hj_ord; omega
  have hne_j_z : j ≠ z := fun h => hz_ne1 (by rw [← hj2, h, hz2])
  have hne_k_1 : k ≠ 1 := fun h => hz_ne1 (by rw [← hk2, h, one_pow])
  have hne_k_z : k ≠ z := fun h => hz_ne1 (by rw [← hk2, h, hz2])
  have hne_ij : i ≠ j := fun h => hj_not (h ▸ Subgroup.mem_zpowers i)
  have hne_ij' : i⁻¹ ≠ j := fun h => hj_not (h ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers i))
  have hne_ik : i ≠ k := fun h => hne_j_1 (mul_left_cancel (h.symm.trans (mul_one i).symm))
  have hne_ik' : i⁻¹ ≠ k := fun h => hne_j_z (by
    dsimp [k] at h
    have h1 : j = i⁻¹ * i⁻¹ := by calc j = i⁻¹ * (i * j) := by group
      _ = i⁻¹ * i⁻¹ := by rw [← h]
    rw [h1, ← sq, inv_pow, hi2, inv_eq_of_mul_eq_one_right (by rwa [← sq])])
  have hne_jk : j ≠ k := fun h => hne_i_1 (mul_right_cancel (h.symm.trans (one_mul j).symm))
  have hne_jk' : j⁻¹ ≠ k := fun h => by
    dsimp [k] at h
    have h1 : i = j⁻¹ * j⁻¹ := by calc i = (i * j) * j⁻¹ := by group
      _ = j⁻¹ * j⁻¹ := by rw [← h]
    exact hne_i_z (by rw [h1, ← sq, inv_pow, hj2, inv_eq_of_mul_eq_one_right (by rwa [← sq])])
  have hQ_enum : ∀ x ∈ Q, x = 1 ∨ x = z ∨ x = i ∨ x = i⁻¹ ∨ x = j ∨ x = j⁻¹ ∨ x = k ∨ x = k⁻¹ := by
    have hzp_i : ∀ y ∈ Subgroup.zpowers i, y = 1 ∨ y = i ∨ y = z ∨ y = i⁻¹ := by
      intro y hy; rcases Subgroup.mem_zpowers_iff.mp hy with ⟨t, rfl⟩
      let m : ℕ := (t % (4 : ℤ)).toNat
      have hm_eq : i ^ t = i ^ m := by
        have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
        have hoZ : (4 : ℤ) = (orderOf i : ℤ) := by rw [hi_ord]; rfl
        rw [← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
      have hm_lt : m < 4 := by
        have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
        have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0)
        omega
      rw [hm_eq]; interval_cases m
      · left; simp
      · right; left; simp
      · right; right; left; exact hi2
      · right; right; right
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hi2, pow_one, ← hiz, ← hi_inv]
    intro x hx
    rcases hQ_cosets x hx with hxi | hjxi
    · rcases hzp_i x hxi with rfl | rfl | rfl | rfl <;> tauto
    · rcases hzp_i (j⁻¹ * x) hjxi with h | h | h | h
      · have : x = j := by calc x = j * (j⁻¹ * x) := by group
          _ = j := by rw [h, mul_one]
        tauto
      · have : x = k⁻¹ := by
          calc x = j * (j⁻¹ * x) := by group
          _ = j * i := by rw [h]
          _ = k * z := by
                have h1 : j * i = (i * j) * z := by
                  calc j * i = j * i * (z * z) := by rw [← sq, hz2, mul_one]
                  _ = (j * i * z) * z := by group
                  _ = (i * j) * z := by rw [← hij_ji]
                exact h1
          _ = k⁻¹ := hk_inv.symm
        tauto
      · have : x = j⁻¹ := by calc x = j * (j⁻¹ * x) := by group
          _ = j * z := by rw [h]
          _ = j⁻¹ := hj_inv.symm
        tauto
      · have : x = k := by
          calc x = j * (j⁻¹ * x) := by group
          _ = j * i⁻¹ := by rw [h]
          _ = j * (i * z) := by rw [hi_inv]
          _ = j * i * z := by group
          _ = k := hij_ji.symm
        tauto
  let S : Fin 3 → Subgroup H := fun r =>
    match r with
    | ⟨0, _⟩ => Subgroup.zpowers i
    | ⟨1, _⟩ => Subgroup.zpowers j
    | ⟨2, _⟩ => Subgroup.zpowers k
  have hS_inj : Function.Injective S := by
    intro a b hab
    have hmem_iff : ∀ x y : H, orderOf x = 4 → x ^ 2 = z →
        (y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x ∨ y = z ∨ y = x⁻¹) := by
      intro x y hx4 hx2; constructor
      · intro hy; rcases Subgroup.mem_zpowers_iff.mp hy with ⟨t, rfl⟩
        let m : ℕ := (t % (4 : ℤ)).toNat
        have hm_eq : x ^ t = x ^ m := by
          have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
          have hoZ : (4 : ℤ) = (orderOf x : ℤ) := by rw [hx4]; rfl
          rw [← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
        have hm_lt : m < 4 := by
          have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
        rw [hm_eq]; interval_cases m
        · left; simp
        · right; left; simp
        · right; right; left; exact hx2
        · right; right; right
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, show (3 : ℕ) + 1 = 4 by rfl, ← hx4, pow_orderOf_eq_one]
      · rintro (hy | hy | hy | hy) <;> rw [hy]
        · exact Subgroup.one_mem _
        · exact Subgroup.mem_zpowers x
        · exact hx2 ▸ Subgroup.npow_mem_zpowers x 2
        · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x)
    have hk_ord : orderOf k = 4 := by
      have h4 : k ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hk2, hz2]
      have hd := orderOf_dvd_of_pow_eq_one h4
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos := orderOf_pos k
      have h1 : orderOf k ≠ 1 := fun h => hne_k_1 (orderOf_eq_one_iff.mp h)
      have h2 : orderOf k ≠ 2 := fun h => hz_ne1 (hk2 ▸ (h ▸ pow_orderOf_eq_one k))
      interval_cases h : orderOf k <;> simp_all
    fin_cases a <;> fin_cases b <;> first | rfl | exfalso
    · change Subgroup.zpowers i = Subgroup.zpowers j at hab
      exact hj_not (hab.symm ▸ Subgroup.mem_zpowers j)
    · change Subgroup.zpowers i = Subgroup.zpowers k at hab
      have hk_in : k ∈ Subgroup.zpowers i := hab.symm ▸ Subgroup.mem_zpowers k
      rcases (hmem_iff i k hi_ord hi2).mp hk_in with h | h | h | h
      · exact hne_k_1 h
      · exact hne_ik h.symm
      · exact hne_k_z h
      · exact hne_ik' h.symm
    · change Subgroup.zpowers j = Subgroup.zpowers i at hab
      have hi_in : i ∈ Subgroup.zpowers j := hab.symm ▸ Subgroup.mem_zpowers i
      rcases (hmem_iff j i hj_ord hj2).mp hi_in with h | h | h | h
      · exact hne_i_1 h
      · exact hne_ij h
      · exact hne_i_z h
      · exact hne_ij' (inv_eq_iff_eq_inv.mpr h)
    · change Subgroup.zpowers j = Subgroup.zpowers k at hab
      have hk_in : k ∈ Subgroup.zpowers j := hab.symm ▸ Subgroup.mem_zpowers k
      rcases (hmem_iff j k hj_ord hj2).mp hk_in with h | h | h | h
      · exact hne_k_1 h
      · exact hne_jk h.symm
      · exact hne_k_z h
      · exact hne_jk' h.symm
    · change Subgroup.zpowers k = Subgroup.zpowers i at hab
      have hi_in : i ∈ Subgroup.zpowers k := hab.symm ▸ Subgroup.mem_zpowers i
      rcases (hmem_iff k i hk_ord hk2).mp hi_in with h | h | h | h
      · exact hne_i_1 h
      · exact hne_ik h
      · exact hne_i_z h
      · exact hne_ik' (inv_eq_iff_eq_inv.mpr h)
    · change Subgroup.zpowers k = Subgroup.zpowers j at hab
      have hj_in : j ∈ Subgroup.zpowers k := hab.symm ▸ Subgroup.mem_zpowers j
      rcases (hmem_iff k j hk_ord hk2).mp hj_in with h | h | h | h
      · exact hne_j_1 h
      · exact hne_jk h
      · exact hne_j_z h
      · exact hne_jk' (inv_eq_iff_eq_inv.mpr h)
  have hconj_S : ∀ (g : H) (r : Fin 3), ∃ r' : Fin 3, (S r).map (MulAut.conj g).toMonoidHom = S r' := by
    intro g r
    have hmap_zp : ∀ x : H, (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * x * g⁻¹) := by
      intro x; ext y; constructor
      · rintro ⟨w, hw, rfl⟩; rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩
        exact ⟨t, by simp⟩
      · rintro ⟨t, rfl⟩; exact ⟨x ^ t, Subgroup.zpow_mem_zpowers x t, by simp⟩
    have hord_of : ∀ x : H, x ∈ Q → orderOf x = 4 → ∃ r' : Fin 3, Subgroup.zpowers x = S r' := by
      intro x hxQ hx4
      rcases hQ_enum x hxQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [orderOf_one] at hx4; omega
      · exfalso; have := orderOf_dvd_of_pow_eq_one hz2; rw [hx4] at this; omega
      · exact ⟨0, rfl⟩
      · exact ⟨0, Subgroup.zpowers_inv⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, Subgroup.zpowers_inv⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, Subgroup.zpowers_inv⟩
    have hk_ord : orderOf k = 4 := by
      have h4 : k ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hk2, hz2]
      have hd := orderOf_dvd_of_pow_eq_one h4
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos := orderOf_pos k
      have h1 : orderOf k ≠ 1 := fun h => hne_k_1 (orderOf_eq_one_iff.mp h)
      have h2 : orderOf k ≠ 2 := fun h => hz_ne1 (hk2 ▸ (h ▸ pow_orderOf_eq_one k))
      interval_cases h : orderOf k <;> simp_all
    fin_cases r
    · rw [show S 0 = Subgroup.zpowers i from rfl, hmap_zp]
      exact hord_of _ (hQ_norm.conj_mem i hiQ g) (by rw [orderOf_conj_eq, hi_ord])
    · rw [show S 1 = Subgroup.zpowers j from rfl, hmap_zp]
      exact hord_of _ (hQ_norm.conj_mem j hjQ g) (by rw [orderOf_conj_eq, hj_ord])
    · rw [show S 2 = Subgroup.zpowers k from rfl, hmap_zp]
      exact hord_of _ (hQ_norm.conj_mem k (Q.mul_mem hiQ hjQ) g) (by rw [orderOf_conj_eq, hk_ord])
  let actFun : H → Fin 3 → Fin 3 := fun g r => (hconj_S g r).choose
  have hact_spec : ∀ g r, (S r).map (MulAut.conj g).toMonoidHom = S (actFun g r) :=
    fun g r => (hconj_S g r).choose_spec
  have hact_one : ∀ r, actFun 1 r = r := fun r => hS_inj (by
    rw [← hact_spec 1 r]; ext x; simp)
  have hact_mul : ∀ g1 g2 r, actFun (g1 * g2) r = actFun g1 (actFun g2 r) := fun g1 g2 r => hS_inj (by
    rw [← hact_spec (g1 * g2) r, ← hact_spec g1, ← hact_spec g2, Subgroup.map_map]
    ext x; simp [MulAut.conj_apply, mul_assoc])
  let ψ : H →* Equiv.Perm (Fin 3) :=
    { toFun := fun g =>
        { toFun := actFun g
          invFun := actFun g⁻¹
          left_inv := fun r => by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun r => by rw [← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := Equiv.ext hact_one
      map_mul' := fun g1 g2 => Equiv.ext (hact_mul g1 g2) }
  have hker_eq : ψ.ker = Q := by
    apply le_antisymm
    · intro g hg
      have hfix0 : actFun g 0 = 0 := Equiv.congr_fun hg 0
      have hfix1 : actFun g 1 = 1 := Equiv.congr_fun hg 1
      have hgi_in : g * i * g⁻¹ ∈ Subgroup.zpowers i := by
        have h1 : g * i * g⁻¹ ∈ (S 0).map (MulAut.conj g).toMonoidHom :=
          ⟨i, Subgroup.mem_zpowers i, rfl⟩
        rwa [hact_spec g 0, hfix0] at h1
      have hgj_in : g * j * g⁻¹ ∈ Subgroup.zpowers j := by
        have h1 : g * j * g⁻¹ ∈ (S 1).map (MulAut.conj g).toMonoidHom :=
          ⟨j, Subgroup.mem_zpowers j, rfl⟩
        rwa [hact_spec g 1, hfix1] at h1
      have hgi_pm : g * i * g⁻¹ = i ∨ g * i * g⁻¹ = i⁻¹ := by
        have hord4 : orderOf (g * i * g⁻¹) = 4 := by rw [orderOf_conj_eq, hi_ord]
        rcases Subgroup.mem_zpowers_iff.mp hgi_in with ⟨t, ht⟩
        let m : ℕ := (t % (4 : ℤ)).toNat
        have hm_eq : g * i * g⁻¹ = i ^ m := by
          have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
          have hoZ : (4 : ℤ) = (orderOf i : ℤ) := by rw [hi_ord]; rfl
          rw [← ht, ← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
        have hm_lt : m < 4 := by
          have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
        rw [hm_eq] at hord4 ⊢; interval_cases m
        · exfalso; simp [orderOf_one] at hord4
        · left; simp
        · exfalso; rw [hi2] at hord4; have := orderOf_dvd_of_pow_eq_one hz2; rw [hord4] at this; omega
        · right; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hi2, pow_one, ← hiz, ← hi_inv]
      have hgj_pm : g * j * g⁻¹ = j ∨ g * j * g⁻¹ = j⁻¹ := by
        have hord4 : orderOf (g * j * g⁻¹) = 4 := by rw [orderOf_conj_eq, hj_ord]
        rcases Subgroup.mem_zpowers_iff.mp hgj_in with ⟨t, ht⟩
        let m : ℕ := (t % (4 : ℤ)).toNat
        have hm_eq : g * j * g⁻¹ = j ^ m := by
          have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
          have hoZ : (4 : ℤ) = (orderOf j : ℤ) := by rw [hj_ord]; rfl
          rw [← ht, ← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
        have hm_lt : m < 4 := by
          have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
        rw [hm_eq] at hord4 ⊢; interval_cases m
        · exfalso; simp [orderOf_one] at hord4
        · left; simp
        · exfalso; rw [hj2] at hord4; have := orderOf_dvd_of_pow_eq_one hz2; rw [hord4] at this; omega
        · right; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hj2, pow_one, ← hjz, ← hj_inv]
      have hcomm_Q : ∀ w : H, w * i * w⁻¹ = i → w * j * w⁻¹ = j → w ∈ Q := by
        intro w hwi hwj
        apply hC_le; rw [Subgroup.mem_centralizer_iff]; intro x hxQ
        have hci : Commute w i := by rw [commute_iff_eq]; calc w * i = (w * i * w⁻¹) * w := by group
          _ = i * w := by rw [hwi]
        have hcj : Commute w j := by rw [commute_iff_eq]; calc w * j = (w * j * w⁻¹) * w := by group
          _ = j * w := by rw [hwj]
        rcases hQ_cosets x hxQ with hxi | hjxi
        · rcases Subgroup.mem_zpowers_iff.mp hxi with ⟨t, rfl⟩; exact (hci.zpow_right t).symm.eq
        · rcases Subgroup.mem_zpowers_iff.mp hjxi with ⟨t, ht⟩
          have hx_eq : x = j * i ^ t := by rw [ht]; group
          rw [hx_eq]; exact (hcj.mul_right (hci.zpow_right t)).symm.eq
      have hij_inv : i * j * i⁻¹ = j⁻¹ := by
        calc i * j * i⁻¹ = (j * i * z) * i⁻¹ := by rw [hij_ji]
        _ = j * (i * z * i⁻¹) := by group
        _ = j * z := by rw [hiz]; group
        _ = j⁻¹ := hj_inv.symm
      rcases hgi_pm with hgi1 | hgi2 <;> rcases hgj_pm with hgj1 | hgj2
      · exact hcomm_Q g hgi1 hgj1
      · have hmem : i * g ∈ Q := hcomm_Q (i * g)
          (by calc (i * g) * i * (i * g)⁻¹ = i * (g * i * g⁻¹) * i⁻¹ := by group
              _ = i := by rw [hgi1]; group)
          (by calc (i * g) * j * (i * g)⁻¹ = i * (g * j * g⁻¹) * i⁻¹ := by group
              _ = i * j⁻¹ * i⁻¹ := by rw [hgj2]
              _ = (i * j * i⁻¹)⁻¹ := by group
              _ = j := by rw [hij_inv, inv_inv])
        rw [show g = i⁻¹ * (i * g) by group]; exact Q.mul_mem (Q.inv_mem hiQ) hmem
      · have hmem : j * g ∈ Q := hcomm_Q (j * g)
          (by calc (j * g) * i * (j * g)⁻¹ = j * (g * i * g⁻¹) * j⁻¹ := by group
              _ = j * i⁻¹ * j⁻¹ := by rw [hgi2]
              _ = (j * i * j⁻¹)⁻¹ := by group
              _ = i := by rw [hji, inv_inv])
          (by calc (j * g) * j * (j * g)⁻¹ = j * (g * j * g⁻¹) * j⁻¹ := by group
              _ = j := by rw [hgj1]; group)
        rw [show g = j⁻¹ * (j * g) by group]; exact Q.mul_mem (Q.inv_mem hjQ) hmem
      · have hmem : (i * j) * g ∈ Q := hcomm_Q ((i * j) * g)
          (by calc (i * j * g) * i * (i * j * g)⁻¹ = i * (j * (g * i * g⁻¹) * j⁻¹) * i⁻¹ := by group
              _ = i * (j * i⁻¹ * j⁻¹) * i⁻¹ := by rw [hgi2]
              _ = i * (j * i * j⁻¹)⁻¹ * i⁻¹ := by group
              _ = i := by rw [hji, inv_inv]; group)
          (by calc (i * j * g) * j * (i * j * g)⁻¹ = i * (j * (g * j * g⁻¹) * j⁻¹) * i⁻¹ := by group
              _ = i * (j * j⁻¹ * j⁻¹) * i⁻¹ := by rw [hgj2]
              _ = i * j⁻¹ * i⁻¹ := by group
              _ = (i * j * i⁻¹)⁻¹ := by group
              _ = j := by rw [hij_inv, inv_inv])
        rw [show g = (i * j)⁻¹ * ((i * j) * g) by group]
        exact Q.mul_mem (Q.inv_mem (Q.mul_mem hiQ hjQ)) hmem
    ·
      have hgen_ker : ∀ g : H, (g * i * g⁻¹ = i ∨ g * i * g⁻¹ = i⁻¹) →
          (g * j * g⁻¹ = j ∨ g * j * g⁻¹ = j⁻¹) → g ∈ ψ.ker := by
        intro g hgi hgj
        have hmap_zp : ∀ x : H, (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (g * x * g⁻¹) := by
          intro x; ext y; constructor
          · rintro ⟨w, hw, rfl⟩; rcases Subgroup.mem_zpowers_iff.mp hw with ⟨t, rfl⟩; exact ⟨t, by simp⟩
          · rintro ⟨t, rfl⟩; exact ⟨x ^ t, Subgroup.zpow_mem_zpowers x t, by simp⟩
        have hfix0 : actFun g 0 = 0 := hS_inj (by
          rw [← hact_spec g 0, show S 0 = Subgroup.zpowers i from rfl, hmap_zp]
          rcases hgi with h | h
          · rw [h]
          · rw [h]; exact Subgroup.zpowers_inv)
        have hfix1 : actFun g 1 = 1 := hS_inj (by
          rw [← hact_spec g 1, show S 1 = Subgroup.zpowers j from rfl, hmap_zp]
          rcases hgj with h | h
          · rw [h]
          · rw [h]; exact Subgroup.zpowers_inv)
        have hfix2 : actFun g 2 = 2 := by
          have hbij := (ψ g).bijective
          have hne0 : actFun g 2 ≠ 0 := fun h => by
            have : (2 : Fin 3) = 0 := hbij.1 (h.trans hfix0.symm); exact absurd this (by decide)
          have hne1 : actFun g 2 ≠ 1 := fun h => by
            have : (2 : Fin 3) = 1 := hbij.1 (h.trans hfix1.symm); exact absurd this (by decide)
          generalize hr : actFun g 2 = r
          fin_cases r
          · exact absurd hr hne0
          · exact absurd hr hne1
          · rfl
        change ψ g = 1
        ext r; fin_cases r
        · exact congrArg Fin.val hfix0
        · exact congrArg Fin.val hfix1
        · exact congrArg Fin.val hfix2
      have hij_inv : i * j * i⁻¹ = j⁻¹ := by
        calc i * j * i⁻¹ = (j * i * z) * i⁻¹ := by rw [hij_ji]
        _ = j * (i * z * i⁻¹) := by group
        _ = j * z := by rw [hiz]; group
        _ = j⁻¹ := hj_inv.symm
      have hi_ker : i ∈ ψ.ker := hgen_ker i (Or.inl (by group)) (Or.inr hij_inv)
      have hj_ker : j ∈ ψ.ker := hgen_ker j (Or.inr hji) (Or.inl (by group))
      intro x hxQ
      rcases hQ_cosets x hxQ with hxi | hjxi
      · exact (Subgroup.zpowers_le.mpr hi_ker) hxi
      · rcases Subgroup.mem_zpowers_iff.mp hjxi with ⟨t, ht⟩
        have hx_eq : x = j * i ^ t := by rw [ht]; group
        rw [hx_eq]; exact ψ.ker.mul_mem hj_ker (ψ.ker.zpow_mem hi_ker t)
  refine ⟨QuotientGroup.lift Q ψ (fun x hx => hker_eq.symm ▸ hx), ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q q
  have hg_ker : g ∈ ψ.ker := hq
  rw [hker_eq] at hg_ker
  exact (mk'_eq_one_iff Q g).mpr hg_ker

/-- A solvable semi-rational `{2, 3}`-group with cyclic Sylow `3`-subgroup, unique involution `z`,
and an element of order `12` has a unique normal Sylow `3`-subgroup of order `3`. -/
theorem sr_23_frob_complement_with_order12 {H : Type*} [Group H] [Fintype H] [Group.IsSolvable H]
    (hSR : IsSemiRational H)
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p = 2 ∨ p = 3)
    (hcyc3 : ∀ P3 : Sylow 3 H, ∃ c : P3, Subgroup.zpowers c = ⊤)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (h12 : ∃ h : H, orderOf h = 12) :
    ∃ c : H, orderOf c = 3 ∧ (Subgroup.zpowers c).Normal ∧
      ∀ x : H, orderOf x = 3 → x ∈ Subgroup.zpowers c := by
  have hnot9 : ¬ (9 ∣ Fintype.card H) := no_order9_of_sr_23_cyclic_syl3 hSR hcyc3
  rcases h12 with ⟨h, hh12⟩
  have hO3_ne : Op H 3 ≠ ⊥ := by
    intro hO3_bot
    have hother : ∀ p : ℕ, p.Prime → p ≠ 2 → Op H p = ⊥ := by
      intro p hp hp2
      by_cases hp3 : p = 3
      · subst hp3; exact hO3_bot
      · rw [Subgroup.eq_bot_iff_forall]; intro x hx
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) p).exists_card_eq
        have hk0 : k = 0 := by
          by_contra hne0
          have hd0 : Nat.card (Op H p) ∣ Nat.card H := Subgroup.card_subgroup_dvd_card (Op H p)
          rw [hk, Nat.card_eq_fintype_card] at hd0
          have hpd : p ∣ Fintype.card H := dvd_trans (dvd_pow_self p hne0) hd0
          rcases h23 p hp hpd with rfl | rfl <;> contradiction
        rw [hk0, pow_zero] at hk
        have hsub : Subsingleton (Op H p) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Op H p) 1)
    have hC_le : Subgroup.centralizer (Op H 2 : Set H) ≤ Op H 2 := centralizer_Op_le_of_solvable (q := 2) hother
    let Q := Op H 2
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have hz_mem : z ∈ Q := hC_le (by
        rw [Subgroup.mem_centralizer_iff]; intro a ha
        have : a ∈ (⊥ : Subgroup H) := hbot ▸ ha
        rw [Subgroup.mem_bot.mp this]; simp)
      exact hz_ne1 (Subgroup.mem_bot.mp (hbot ▸ hz_mem))
    have hzQ : z ∈ Q := by
      obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) 2).exists_card_eq
      have hk_ne0 : k ≠ 0 := by
        intro hk0; rw [hk0, pow_zero] at hk
        apply hQ_ne; rw [Subgroup.eq_bot_iff_forall]; intro x hx
        have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by change Nat.card (Op H 2) ≤ 1; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Q) 1)
      obtain ⟨u, hu2⟩ := exists_prime_orderOf_dvd_card (G := Q) 2
        (by rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self 2 hk_ne0)
      have hu_sq : u.1 ^ 2 = 1 := by
        have h1 := pow_orderOf_eq_one u; rw [hu2] at h1; exact congrArg Subtype.val h1
      have hu_ne1 : u.1 ≠ 1 := fun h => by
        have : u = 1 := Subtype.ext h; rw [this, orderOf_one] at hu2; omega
      exact ((huniq u.1 hu_sq).resolve_left hu_ne1) ▸ u.2
    let c : H := h ^ 4
    let q : H := h ^ 3
    have hc3 : orderOf c = 3 := by
      dsimp [c]; rw [orderOf_pow_of_dvd (by omega) (by rw [hh12]; decide), hh12]
    have hq4 : orderOf q = 4 := by
      dsimp [q]; rw [orderOf_pow_of_dvd (by omega) (by rw [hh12]; decide), hh12]
    have hc_notQ : c ∉ Q := fun hcQ => by
      obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) 2) ⟨c, hcQ⟩
      have h2k : c ^ (2 ^ k) = 1 := congrArg Subtype.val hk
      have h1 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by decide : Nat.Coprime 3 2))
        hc3.dvd (orderOf_dvd_of_pow_eq_one h2k)
      rw [hc3] at h1; omega
    have hc_notC : c ∉ Subgroup.centralizer (Q : Set H) := fun hcC => hc_notQ (hC_le hcC)
    let τ : MulAut Q :=
      { toFun := fun x => ⟨c * x.1 * c⁻¹, (Op_normal (G := H) 2).conj_mem x.1 x.2 c⟩
        invFun := fun x => ⟨c⁻¹ * x.1 * c, by have h0 := (Op_normal (G := H) 2).conj_mem x.1 x.2 c⁻¹; rwa [inv_inv] at h0⟩
        left_inv := fun x => Subtype.ext (by group)
        right_inv := fun x => Subtype.ext (by group)
        map_mul' := fun x y => Subtype.ext (by
          change c * (x.1 * y.1) * c⁻¹ = (c * x.1 * c⁻¹) * (c * y.1 * c⁻¹); group) }
    have hτ3 : ∀ x : Q, τ (τ (τ x)) = x := fun x => Subtype.ext (by
      change c * (c * (c * x.1 * c⁻¹) * c⁻¹) * c⁻¹ = x.1
      have hc3' : c ^ 3 = 1 := hc3 ▸ pow_orderOf_eq_one c
      have h1 : c * (c * (c * x.1 * c⁻¹) * c⁻¹) * c⁻¹ = c ^ 3 * x.1 * (c ^ 3)⁻¹ := by
        rw [pow_succ, pow_succ, pow_one]; group
      rw [h1, hc3']; group)
    have hτ_ne : ∃ x : Q, τ x ≠ x := by
      by_contra hall; push Not at hall
      apply hc_notC; rw [Subgroup.mem_centralizer_iff]; intro x hx
      have h1 : c * x * c⁻¹ = x := congrArg Subtype.val (hall ⟨x, hx⟩)
      calc x * c = c * x * c⁻¹ * c := by rw [h1]
      _ = c * x := by group
    obtain ⟨iQ, jQ, hi_ord, hj_ord, hQ_card, hi2, hj2, hji, hτi_ne, hj_not, hQ_cosets⟩ :=
      aut_order3_of_unique_involution_2group (Op_isPGroup (G := H) 2)
        (show (⟨z, hzQ⟩ : Q) ≠ 1 from fun h1 => hz_ne1 (congrArg Subtype.val h1))
        (Subtype.ext hz2)
        (fun x hx => by
          rcases huniq x.1 (congrArg Subtype.val hx) with h1 | h2
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h2) τ hτ3 hτ_ne
    have hq_notQ : q ∉ Q := by
      intro hqQ
      have hcq : c * q * c⁻¹ = q := by
        have hcomm : Commute c q := (Commute.refl h).pow_pow 4 3
        calc c * q * c⁻¹ = q * c * c⁻¹ := by rw [hcomm.eq]
        _ = q := by group
      have hqQ_ord : orderOf (⟨q, hqQ⟩ : Q) = 4 :=
        (orderOf_injective Q.subtype Subtype.coe_injective _).symm.trans hq4
      have hτq : τ ⟨q, hqQ⟩ = ⟨q, hqQ⟩ := Subtype.ext hcq
      obtain ⟨y, hy_not⟩ : ∃ y : Q, y ∉ Subgroup.zpowers (⟨q, hqQ⟩ : Q) := by
        by_contra hall; push Not at hall
        have htop : Subgroup.zpowers (⟨q, hqQ⟩ : Q) = ⊤ := eq_top_iff.mpr fun x _ => hall x
        have hc8 : Fintype.card (Op H 2) = 4 := by
          change Fintype.card Q = 4
          rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers, hqQ_ord]
        omega
      have hidx2 : ∀ w : Q, w ∈ Subgroup.zpowers (⟨q, hqQ⟩ : Q) ∨ y⁻¹ * w ∈ Subgroup.zpowers (⟨q, hqQ⟩ : Q) := by
        intro w
        have hnorm_q : (Subgroup.zpowers (⟨q, hqQ⟩ : Q)).Normal := by
          have hcard_z : Nat.card (Subgroup.zpowers (⟨q, hqQ⟩ : Q)) = 4 := by rw [Nat.card_zpowers, hqQ_ord]
          have hlag := Subgroup.card_mul_index (Subgroup.zpowers (⟨q, hqQ⟩ : Q))
          rw [hcard_z, Nat.card_eq_fintype_card, hQ_card] at hlag
          exact Subgroup.normal_of_index_eq_two (by omega)
        have hidx : (Subgroup.zpowers (⟨q, hqQ⟩ : Q)).index = 2 := by
          have hlag := Subgroup.card_mul_index (Subgroup.zpowers (⟨q, hqQ⟩ : Q))
          rw [Nat.card_zpowers, hqQ_ord, Nat.card_eq_fintype_card, hQ_card] at hlag; omega
        have hcardQ2 : Fintype.card (Q ⧸ Subgroup.zpowers (⟨q, hqQ⟩ : Q)) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
        have hne1 : QuotientGroup.mk' (Subgroup.zpowers (⟨q, hqQ⟩ : Q)) y ≠ 1 := fun h =>
          hy_not ((mk'_eq_one_iff _ y).mp h)
        have hpair : (Finset.univ : Finset (Q ⧸ Subgroup.zpowers (⟨q, hqQ⟩ : Q))) =
            {1, QuotientGroup.mk' _ y} := by
          exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_pair hne1.symm, Finset.card_univ, hcardQ2])).symm
        have hmem : QuotientGroup.mk' (Subgroup.zpowers (⟨q, hqQ⟩ : Q)) w ∈ ({1, QuotientGroup.mk' _ y} : Finset _) := by
          rw [← hpair]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · left; exact (mk'_eq_one_iff _ w).mp h1
        · right; rw [← mk'_eq_one_iff, map_mul, map_inv, h2, inv_mul_cancel]
      have hτy_not : τ y ∉ Subgroup.zpowers (⟨q, hqQ⟩ : Q) := fun hmem => by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        exact hy_not (by
          have : y = (⟨q, hqQ⟩ : Q) ^ t := τ.injective (by rw [← ht, map_zpow, hτq])
          rw [this]; exact Subgroup.zpow_mem_zpowers _ t)
      rcases Subgroup.mem_zpowers_iff.mp ((hidx2 (τ y)).resolve_left hτy_not) with ⟨t, ht⟩
      have hτy : τ y = y * (⟨q, hqQ⟩ : Q) ^ t := by rw [ht]; group
      have hτ3y : τ (τ (τ y)) = y * (⟨q, hqQ⟩ : Q) ^ (3 * t) := by
        calc τ (τ (τ y)) = τ (τ (y * ⟨q, hqQ⟩ ^ t)) := by rw [hτy]
        _ = τ (τ y * ⟨q, hqQ⟩ ^ t) := by rw [map_mul, map_zpow, hτq]
        _ = τ (y * ⟨q, hqQ⟩ ^ t * ⟨q, hqQ⟩ ^ t) := by rw [hτy]
        _ = τ y * ⟨q, hqQ⟩ ^ t * ⟨q, hqQ⟩ ^ t := by rw [map_mul, map_mul, map_zpow, hτq]
        _ = y * ⟨q, hqQ⟩ ^ t * ⟨q, hqQ⟩ ^ t * ⟨q, hqQ⟩ ^ t := by rw [hτy]
        _ = y * ⟨q, hqQ⟩ ^ (3 * t) := by rw [show (3 : ℤ) * t = t + t + t by ring, zpow_add, zpow_add]; group
      rw [hτ3 y] at hτ3y
      have hqt3 : ((⟨q, hqQ⟩ : Q) ^ t) ^ (3 : ℕ) = 1 := by
        have h1 : (⟨q, hqQ⟩ : Q) ^ (3 * t) = 1 := mul_left_cancel (hτ3y.symm.trans (mul_one y).symm)
        rwa [← zpow_natCast, ← zpow_mul, mul_comm]
      have hqt4 : ((⟨q, hqQ⟩ : Q) ^ t) ^ (4 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hqQ_ord, pow_orderOf_eq_one, one_zpow]
      have hqt1 : (⟨q, hqQ⟩ : Q) ^ t = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4)
          (orderOf_dvd_of_pow_eq_one hqt3) (orderOf_dvd_of_pow_eq_one hqt4))
      have hτy_fix : τ y = y := by rw [hτy, hqt1, mul_one]
      apply hτi_ne
      rcases hidx2 iQ with hi1 | hi2'
      · rcases Subgroup.mem_zpowers_iff.mp hi1 with ⟨s, rfl⟩; rw [map_zpow, hτq]
      · rcases Subgroup.mem_zpowers_iff.mp hi2' with ⟨s, hs⟩
        have heq : iQ = y * ⟨q, hqQ⟩ ^ s := by rw [hs]; group
        rw [heq, map_mul, map_zpow, hτy_fix, hτq]
    obtain ⟨φ, hφ_inj⟩ := q8_normal_quotient_embeds_perm3 hz_ne1 hz2 iQ.2 jQ.2
      ((orderOf_injective Q.subtype Subtype.coe_injective iQ).trans hi_ord)
      ((orderOf_injective Q.subtype Subtype.coe_injective jQ).trans hj_ord)
      (congrArg Subtype.val hi2) (congrArg Subtype.val hj2)
      (congrArg Subtype.val hji)
      (fun hmem => hj_not (by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        exact ⟨t, Subtype.ext ht⟩))
      (fun x hxQ => by
        rcases hQ_cosets ⟨x, hxQ⟩ with h1 | h2
        · left; rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨t, ht⟩; exact ⟨t, congrArg Subtype.val ht⟩
        · right; rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨t, ht⟩; exact ⟨t, congrArg Subtype.val ht⟩)
      hC_le
    have hord_c_bar : orderOf (QuotientGroup.mk' Q c) = 3 := by
      have h3 : (QuotientGroup.mk' Q c) ^ 3 = 1 := by rw [← map_pow, ← hc3, pow_orderOf_eq_one, map_one]
      exact ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3)).resolve_left
        (fun h1 => hc_notQ ((mk'_eq_one_iff Q c).mp (orderOf_eq_one_iff.mp h1)))
    have hq2_z : q ^ 2 = z := by
      have hsq : (q ^ 2) ^ 2 = 1 := by rw [← pow_mul, show 2 * 2 = 4 by rfl, ← hq4, pow_orderOf_eq_one]
      exact (huniq (q ^ 2) hsq).resolve_left fun h1 => by
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [hq4] at hd; omega
    have hord_q_bar : orderOf (QuotientGroup.mk' Q q) = 2 := by
      have h2 : (QuotientGroup.mk' Q q) ^ 2 = 1 := by
        rw [← map_pow, hq2_z]; exact (mk'_eq_one_iff Q z).mpr hzQ
      exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)).resolve_left
        (fun h1 => hq_notQ ((mk'_eq_one_iff Q q).mp (orderOf_eq_one_iff.mp h1)))
    have hcomm_bar : Commute (QuotientGroup.mk' Q c) (QuotientGroup.mk' Q q) := by
      rw [commute_iff_eq, ← map_mul, ← map_mul, ((Commute.refl h).pow_pow 4 3).eq]
    have hord_6 : orderOf (QuotientGroup.mk' Q c * QuotientGroup.mk' Q q) = 6 := by
      rw [hcomm_bar.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hord_c_bar, hord_q_bar]; decide),
        hord_c_bar, hord_q_bar]
    have hperm6 : orderOf (φ (QuotientGroup.mk' Q c * QuotientGroup.mk' Q q)) = 6 :=
      (orderOf_injective φ hφ_inj _).trans hord_6
    have hno6 : ∀ σ : Equiv.Perm (Fin 3), σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by decide
    rcases hno6 (φ (QuotientGroup.mk' Q c * QuotientGroup.mk' Q q)) with h2 | h3
    · have hd := orderOf_dvd_of_pow_eq_one h2; rw [hperm6] at hd; omega
    · have hd := orderOf_dvd_of_pow_eq_one h3; rw [hperm6] at hd; omega
  obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) 3).exists_card_eq
  have hk_ne0 : k ≠ 0 := by
    intro hk0; rw [hk0, pow_zero] at hk
    apply hO3_ne; rw [Subgroup.eq_bot_iff_forall]; intro x hx
    have hsub : Subsingleton (Op H 3) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Op H 3) 1)
  have hk1 : k = 1 := by
    by_contra hne1
    have h9 : 9 ∣ Fintype.card H := dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ k))
      (by rw [← hk, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card (Op H 3))
    exact hnot9 h9
  rw [hk1, pow_one] at hk
  obtain ⟨c0, hc0_ord⟩ := exists_prime_orderOf_dvd_card (G := Op H 3) 3
    (by rw [← Nat.card_eq_fintype_card, hk])
  have hc0_ordH : orderOf (c0 : H) = 3 :=
    (orderOf_injective (Op H 3).subtype Subtype.coe_injective c0).trans hc0_ord
  have hO3_eq_zp : Op H 3 = Subgroup.zpowers (c0 : H) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr c0.2)
      (by rw [Nat.card_zpowers, hc0_ordH, hk])).symm
  have hzp_norm : (Subgroup.zpowers (c0 : H)).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hxO : x ∈ Op H 3 := Set.ext_iff.mp (congrArg SetLike.coe hO3_eq_zp) x |>.mpr hx
    exact Set.ext_iff.mp (congrArg SetLike.coe hO3_eq_zp) _ |>.mp ((Op_normal (G := H) 3).conj_mem x hxO g)
  refine ⟨c0.1, hc0_ordH, hzp_norm, fun x hx3 => ?_⟩
  have hnot3_idx : ¬ (3 ∣ Fintype.card (H ⧸ Op H 3)) := by
    intro h3q
    have hlag := Subgroup.card_mul_index (Op H 3)
    rw [Subgroup.index_eq_card, hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    rcases h3q with ⟨m, hm⟩
    exact hnot9 ⟨m, by rw [← hlag, hm]; ring⟩
  have hx_bar1 : QuotientGroup.mk' (Op H 3) x = 1 := by
    have hx3p : x ^ 3 = 1 := hx3 ▸ pow_orderOf_eq_one x
    have hd1 : orderOf (QuotientGroup.mk' (Op H 3) x) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx3p, map_one])
    have hd2 : orderOf (QuotientGroup.mk' (Op H 3) x) ∣ Fintype.card (H ⧸ Op H 3) :=
      orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (((Nat.dvd_prime Nat.prime_three).mp hd1).resolve_right
      (fun h3 => hnot3_idx (by rwa [h3] at hd2)))
  exact Set.ext_iff.mp (congrArg SetLike.coe hO3_eq_zp) x |>.mp ((mk'_eq_one_iff (Op H 3) x).mp hx_bar1)

/-- Any finite semi-rational `2`-group `T` with unique involution `z` and an element of order `4`
is `C_4`, `Q_8`, or `Q_16`. -/
theorem sr_2group_unique_involution_order {T : Type*} [Group T] [Fintype T]
    (hT : IsPGroup 2 T) (hSR : IsSemiRational T)
    {z : T} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : T, x ^ 2 = 1 → x = 1 ∨ x = z)
    (h4 : ∃ q : T, orderOf q = 4) :
    (Fintype.card T = 4 ∧ ∃ a : T, orderOf a = 4) ∨
    (Fintype.card T = 8 ∧ ∃ i j : T, orderOf i = 4 ∧ orderOf j = 4 ∧
      i ^ 2 = z ∧ j ^ 2 = z ∧ j * i * j⁻¹ = i⁻¹ ∧ j ∉ Subgroup.zpowers i ∧
      ∀ x : T, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) ∨
    (Fintype.card T = 16 ∧ ∃ a b : T, orderOf a = 8 ∧ a ^ 4 = z ∧ b ^ 2 = z ∧
      b * a * b⁻¹ = a⁻¹ ∧ b ∉ Subgroup.zpowers a ∧
      ∀ x : T, x ∈ Subgroup.zpowers a ∨ b⁻¹ * x ∈ Subgroup.zpowers a) := by
  rcases unique_involution_2group_structure hT hz_ne1 hz2 huniq with ⟨a, ha_top⟩ |
      ⟨a, b, m, hm_ge2, ha_ord, hT_card, hb_not, hb2, haz, hba, hcosets⟩
  ·
    obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.mp hT) a
    have hT_card : Fintype.card T = 2 ^ m := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← ha_top, Nat.card_zpowers, hm]
    have hm_ge2 : 2 ≤ m := by
      rcases h4 with ⟨q, hq4⟩
      have hd : 4 ∣ 2 ^ m := by rw [← hT_card, ← hq4]; exact orderOf_dvd_card
      have hle := Nat.le_of_dvd (by positivity) hd
      by_contra hlt; have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> norm_num at hle
    have hm_le2 : m ≤ 2 := by
      by_contra hgt
      have hm3 : 3 ≤ m := by omega
      have hcomm : ∀ x y : T, x * y = y * x := by
        intro x y
        rcases Subgroup.mem_zpowers_iff.mp (by rw [ha_top]; trivial : x ∈ _) with ⟨tx, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp (by rw [ha_top]; trivial : y ∈ _) with ⟨ty, rfl⟩
        exact ((Commute.refl a).zpow_zpow tx ty).eq
      have hconj_eq : ∀ x y : T, IsConj x y → x = y := by
        rintro x y h; rcases isConj_iff.mp h with ⟨g, rfl⟩
        rw [hcomm g x]; group
      rcases hSR a with ⟨r, hr⟩
      have hcop3 : Nat.Coprime 3 (orderOf a) := by rw [hm]; exact Nat.Coprime.pow_right m (by decide)
      have hcop5 : Nat.Coprime 5 (orderOf a) := by rw [hm]; exact Nat.Coprime.pow_right m (by decide)
      have h8_le : 8 ≤ 2 ^ m := calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm3
      have hne13 : a ≠ a ^ 3 := fun heq => by
        have h1 : a ^ 2 = 1 := by
          have : a ^ 2 * a = 1 * a := by rw [← pow_succ, one_mul]; exact heq.symm
          exact mul_right_cancel this
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [hm] at hd
        have := Nat.le_of_dvd (by omega) hd; omega
      have hne15 : a ≠ a ^ 5 := fun heq => by
        have h1 : a ^ 4 = 1 := by
          have : a ^ 4 * a = 1 * a := by rw [← pow_succ, one_mul]; exact heq.symm
          exact mul_right_cancel this
        have hd := orderOf_dvd_of_pow_eq_one h1; rw [hm] at hd
        have := Nat.le_of_dvd (by omega) hd; omega
      have hr3 : a ^ r = a ^ 3 := hconj_eq _ _ ((hr 3 hcop3).resolve_left fun h => hne13 (hconj_eq _ _ h))
      have hr5 : a ^ r = a ^ 5 := hconj_eq _ _ ((hr 5 hcop5).resolve_left fun h => hne15 (hconj_eq _ _ h))
      have h35 : a ^ 3 = a ^ 5 := hr3.symm.trans hr5
      have ha2 : a ^ 2 = 1 := by
        have : a ^ 2 * a ^ 3 = 1 * a ^ 3 := by rw [← pow_add, one_mul]; exact h35.symm
        exact mul_right_cancel this
      have hd := orderOf_dvd_of_pow_eq_one ha2; rw [hm] at hd
      have := Nat.le_of_dvd (by omega) hd; omega
    have hm2 : m = 2 := by omega
    subst hm2
    left; exact ⟨hT_card, a, hm⟩
  ·
    have hm_le3 : m ≤ 3 := by
      by_contra hgt
      have hm4 : 4 ≤ m := by omega
      have h16_le : 16 ≤ 2 ^ m := calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm4
      have hconj_pm : ∀ (s : ℕ) (x : T), IsConj (a ^ s) x → x = a ^ s ∨ x = (a ^ s)⁻¹ := by
        intro s x hx
        rcases isConj_iff.mp hx with ⟨g, rfl⟩
        rcases hcosets g with hgA | hbgA
        · left; rcases Subgroup.mem_zpowers_iff.mp hgA with ⟨t, rfl⟩
          rw [(((Commute.refl a).zpow_left t).pow_right s).eq]; group
        · right; rcases Subgroup.mem_zpowers_iff.mp hbgA with ⟨t, ht⟩
          have hg_eq : g = b * a ^ t := by rw [ht]; group
          rw [hg_eq]
          calc (b * a ^ t) * a ^ s * (b * a ^ t)⁻¹ = b * (a ^ t * a ^ s * (a ^ t)⁻¹) * b⁻¹ := by group
          _ = b * a ^ s * b⁻¹ := by rw [(((Commute.refl a).zpow_left t).pow_right s).eq]; group
          _ = (b * a * b⁻¹) ^ s := by simp
          _ = (a⁻¹) ^ s := by rw [hba]
          _ = (a ^ s)⁻¹ := inv_pow a s
      rcases hSR a with ⟨r, hr⟩
      have hcop3 : Nat.Coprime 3 (orderOf a) := by rw [ha_ord]; exact Nat.Coprime.pow_right m (by decide)
      have hcop5 : Nat.Coprime 5 (orderOf a) := by rw [ha_ord]; exact Nat.Coprime.pow_right m (by decide)
      have hnot_c3 : ¬ IsConj a (a ^ 3) := fun h => by
        rcases hconj_pm 1 (a ^ 3) (by simpa using h) with h1 | h2
        · rw [pow_one] at h1
          have ha2 : a ^ 2 = 1 := by
            have : a ^ 2 * a = 1 * a := by rw [← pow_succ, one_mul]; exact h1
            exact mul_right_cancel this
          have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha2); omega
        · have ha4 : a ^ 4 = 1 := by
            have : a ^ 3 * a = 1 := by rw [h2, pow_one, inv_mul_cancel]
            rwa [← pow_succ] at this
          have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha4); omega
      have hnot_c5 : ¬ IsConj a (a ^ 5) := fun h => by
        rcases hconj_pm 1 (a ^ 5) (by simpa using h) with h1 | h2
        · rw [pow_one] at h1
          have ha4 : a ^ 4 = 1 := by
            have : a ^ 4 * a = 1 * a := by rw [← pow_succ, one_mul]; exact h1
            exact mul_right_cancel this
          have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha4); omega
        · have ha6 : a ^ 6 = 1 := by
            have : a ^ 5 * a = 1 := by rw [h2, pow_one, inv_mul_cancel]
            rwa [← pow_succ] at this
          have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha6); omega
      have hc35 : IsConj (a ^ 3) (a ^ 5) :=
        ((hr 3 hcop3).resolve_left hnot_c3).symm.trans ((hr 5 hcop5).resolve_left hnot_c5)
      rcases hconj_pm 3 (a ^ 5) hc35 with h1 | h2
      · have ha2 : a ^ 2 = 1 := by
          have : a ^ 2 * a ^ 3 = 1 * a ^ 3 := by rw [← pow_add, one_mul]; exact h1
          exact mul_right_cancel this
        have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha2); omega
      · have ha8 : a ^ 8 = 1 := by
          have : a ^ 5 * a ^ 3 = 1 := by rw [h2, inv_mul_cancel]
          rwa [← pow_add] at this
        have := Nat.le_of_dvd (by omega) (ha_ord ▸ orderOf_dvd_of_pow_eq_one ha8); omega
    have hm_cases : m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl
    · right; left
      have hb_ord : orderOf b = 4 := by
        have h4' : b ^ 4 = 1 := by calc b ^ 4 = (b ^ 2) ^ 2 := by rw [← pow_mul]
          _ = 1 := by rw [hb2, hz2]
        have hd := orderOf_dvd_of_pow_eq_one h4'
        have hle := Nat.le_of_dvd (by omega) hd
        have h1 : orderOf b ≠ 1 := fun h => hb_not ((orderOf_eq_one_iff.mp h).symm ▸ Subgroup.one_mem _)
        have h2 : orderOf b ≠ 2 := fun h => hz_ne1 (hb2 ▸ (h ▸ pow_orderOf_eq_one b))
        interval_cases (orderOf b) <;> simp_all
      exact ⟨hT_card, a, b, ha_ord, hb_ord, by simpa using haz, hb2, hba, hb_not, hcosets⟩
    · right; right
      exact ⟨hT_card, a, b, ha_ord, by simpa using haz, hb2, hba, hb_not, hcosets⟩

/-- Clean 5-case structural classification for `H ⧸ O_3(H)` (`C_4, Q_8, Q_16, SL_2(3), 2.S_4`). -/
def QuotientModO3Type (H : Type*) [Group H] [Fintype H] (z : H) : Prop :=
  -- Case 1: `C_4`
  (Fintype.card H = 4 ∧ ∃ q : H, orderOf q = 4) ∨
  -- Case 2: `Q_8`
  (Fintype.card H = 8 ∧ ∃ i j : H, orderOf i = 4 ∧ orderOf j = 4 ∧
    i ^ 2 = z ∧ j ^ 2 = z ∧ j * i * j⁻¹ = i⁻¹ ∧ j ∉ Subgroup.zpowers i ∧
    ∀ x : H, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) ∨
  -- Case 3: `Q_16`
  (Fintype.card H = 16 ∧ ∃ a b : H, orderOf a = 8 ∧ a ^ 4 = z ∧ b ^ 2 = z ∧
    b * a * b⁻¹ = a⁻¹ ∧ b ∉ Subgroup.zpowers a ∧
    ∀ x : H, x ∈ Subgroup.zpowers a ∨ b⁻¹ * x ∈ Subgroup.zpowers a) ∨
  -- Case 4: `SL_2(3)`
  (Fintype.card H = 24 ∧ ∃ (Q : Subgroup H) (i j c0 : H), Q.Normal ∧ Fintype.card Q = 8 ∧
    i ∈ Q ∧ j ∈ Q ∧ orderOf i = 4 ∧ orderOf j = 4 ∧ i ^ 2 = z ∧ j ^ 2 = z ∧
    j * i * j⁻¹ = i⁻¹ ∧ j ∉ Subgroup.zpowers i ∧
    (∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) ∧
    orderOf c0 = 3 ∧ c0 * i * c0⁻¹ = j ∧ c0 * j * c0⁻¹ = i * j) ∨
  -- Case 5: `2.S_4`
  (Fintype.card H = 48 ∧ ∃ (Q L : Subgroup H) (i j c0 a : H), Q.Normal ∧ L.Normal ∧
    Fintype.card Q = 8 ∧ Fintype.card L = 24 ∧ Q ≤ L ∧ i ∈ Q ∧ j ∈ Q ∧
    orderOf i = 4 ∧ orderOf j = 4 ∧ i ^ 2 = z ∧ j ^ 2 = z ∧
    j * i * j⁻¹ = i⁻¹ ∧ j ∉ Subgroup.zpowers i ∧
    (∀ x ∈ Q, x ∈ Subgroup.zpowers i ∨ j⁻¹ * x ∈ Subgroup.zpowers i) ∧
    c0 ∈ L ∧ orderOf c0 = 3 ∧ c0 * i * c0⁻¹ = j ∧ c0 * j * c0⁻¹ = i * j ∧
    a ∉ L ∧ orderOf a = 8 ∧ a ^ 2 = i ∧ j * a * j⁻¹ = a⁻¹)

/-- **Classification of `H ⧸ O_3(H)`**:
Every finite solvable semi-rational `{2, 3}`-group `H` with `O_3(H) = ⊥`, unique involution `z`,
and an element of order `4` satisfies `QuotientModO3Type H z` (`C_4, Q_8, Q_16, SL_2(3),` or `2.S_4`). -/
theorem quotient_mod_O3_classification {H : Type*} [Group H] [Fintype H] [Group.IsSolvable H]
    (hSR : IsSemiRational H)
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p = 2 ∨ p = 3)
    (hO3_bot : Op H 3 = ⊥)
    {z : H} (hz_ne1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (huniq : ∀ x : H, x ^ 2 = 1 → x = 1 ∨ x = z)
    (h4 : ∃ q : H, orderOf q = 4) :
    QuotientModO3Type H z := by
  by_cases h3 : 3 ∣ Fintype.card H
  ·
    have hother : ∀ p : ℕ, p.Prime → p ≠ 2 → Op H p = ⊥ := by
      intro p hp hp2
      by_cases hp3 : p = 3
      · subst hp3; exact hO3_bot
      · rw [Subgroup.eq_bot_iff_forall]; intro x hx
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) p).exists_card_eq
        have hk0 : k = 0 := by
          by_contra hne0
          have hd0 : Nat.card (Op H p) ∣ Nat.card H := Subgroup.card_subgroup_dvd_card (Op H p)
          rw [hk, Nat.card_eq_fintype_card] at hd0
          have hpd : p ∣ Fintype.card H := dvd_trans (dvd_pow_self p hne0) hd0
          rcases h23 p hp hpd with rfl | rfl <;> contradiction
        rw [hk0, pow_zero] at hk
        have hsub : Subsingleton (Op H p) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Op H p) 1)
    let Q := Op H 2
    have hC_le : Subgroup.centralizer (Q : Set H) ≤ Q := centralizer_Op_le_of_solvable (q := 2) hother
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have hz_mem : z ∈ Q := hC_le (by
        rw [Subgroup.mem_centralizer_iff]; intro a ha
        have : a ∈ (⊥ : Subgroup H) := hbot ▸ ha
        rw [Subgroup.mem_bot.mp this]; simp)
      exact hz_ne1 (Subgroup.mem_bot.mp (hbot ▸ hz_mem))
    have hzQ : z ∈ Q := by
      obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) 2).exists_card_eq
      have hk_ne0 : k ≠ 0 := by
        intro hk0; rw [hk0, pow_zero] at hk
        apply hQ_ne; rw [Subgroup.eq_bot_iff_forall]; intro x hx
        have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by change Nat.card (Op H 2) ≤ 1; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Q) 1)
      obtain ⟨u, hu2⟩ := exists_prime_orderOf_dvd_card (G := Q) 2
        (by rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self 2 hk_ne0)
      have hu_sq : u.1 ^ 2 = 1 := by
        have h1 := pow_orderOf_eq_one u; rw [hu2] at h1; exact congrArg Subtype.val h1
      have hu_ne1 : u.1 ≠ 1 := fun h => by
        have : u = 1 := Subtype.ext h; rw [this, orderOf_one] at hu2; omega
      exact ((huniq u.1 hu_sq).resolve_left hu_ne1) ▸ u.2
    obtain ⟨c0, hc0_ord⟩ := exists_prime_orderOf_dvd_card (G := H) 3 h3
    have hc0_notQ : c0 ∉ Q := fun hcQ => by
      obtain ⟨k, hk⟩ := (Op_isPGroup (G := H) 2) ⟨c0, hcQ⟩
      have h2k : c0 ^ (2 ^ k) = 1 := congrArg Subtype.val hk
      have h1 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by decide : Nat.Coprime 3 2))
        hc0_ord.dvd (orderOf_dvd_of_pow_eq_one h2k)
      rw [hc0_ord] at h1; omega
    let τ : MulAut Q :=
      { toFun := fun x => ⟨c0 * x.1 * c0⁻¹, (Op_normal (G := H) 2).conj_mem x.1 x.2 c0⟩
        invFun := fun x => ⟨c0⁻¹ * x.1 * c0, by have h0 := (Op_normal (G := H) 2).conj_mem x.1 x.2 c0⁻¹; rwa [inv_inv] at h0⟩
        left_inv := fun x => Subtype.ext (by group)
        right_inv := fun x => Subtype.ext (by group)
        map_mul' := fun x y => Subtype.ext (by
          change c0 * (x.1 * y.1) * c0⁻¹ = (c0 * x.1 * c0⁻¹) * (c0 * y.1 * c0⁻¹); group) }
    have hτ3 : ∀ x : Q, τ (τ (τ x)) = x := fun x => Subtype.ext (by
      change c0 * (c0 * (c0 * x.1 * c0⁻¹) * c0⁻¹) * c0⁻¹ = x.1
      have hc3' : c0 ^ 3 = 1 := hc0_ord ▸ pow_orderOf_eq_one c0
      have h1 : c0 * (c0 * (c0 * x.1 * c0⁻¹) * c0⁻¹) * c0⁻¹ = c0 ^ 3 * x.1 * (c0 ^ 3)⁻¹ := by
        rw [pow_succ, pow_succ, pow_one]; group
      rw [h1, hc3']; group)
    have hτ_ne : ∃ x : Q, τ x ≠ x := by
      by_contra hall; push Not at hall
      apply hc0_notQ; apply hC_le; rw [Subgroup.mem_centralizer_iff]; intro x hx
      have h1 : c0 * x * c0⁻¹ = x := congrArg Subtype.val (hall ⟨x, hx⟩)
      calc x * c0 = c0 * x * c0⁻¹ * c0 := by rw [h1]
      _ = c0 * x := by group
    obtain ⟨iQ, jQ, hiQ_ord, hjQ_ord, hQ_card, hiQ2, hjQ2, hjiQ, hτi_ne, hjQ_not, hQ_cosets⟩ :=
      aut_order3_of_unique_involution_2group (Op_isPGroup (G := H) 2)
        (show (⟨z, hzQ⟩ : Q) ≠ 1 from fun h1 => hz_ne1 (congrArg Subtype.val h1))
        (Subtype.ext hz2)
        (fun x hx => by
          rcases huniq x.1 (congrArg Subtype.val hx) with h1 | h2
          · left; exact Subtype.ext h1
          · right; exact Subtype.ext h2) τ hτ3 hτ_ne
    have hQ_cosetsH : ∀ x ∈ Q, x ∈ Subgroup.zpowers iQ.1 ∨ jQ.1⁻¹ * x ∈ Subgroup.zpowers iQ.1 := by
      intro x hxQ
      rcases hQ_cosets ⟨x, hxQ⟩ with h1 | h2
      · left; rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨t, ht⟩; exact ⟨t, congrArg Subtype.val ht⟩
      · right; rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨t, ht⟩; exact ⟨t, congrArg Subtype.val ht⟩
    obtain ⟨φ, hφ_inj⟩ := q8_normal_quotient_embeds_perm3 hz_ne1 hz2 iQ.2 jQ.2
      ((orderOf_injective Q.subtype Subtype.coe_injective iQ).trans hiQ_ord)
      ((orderOf_injective Q.subtype Subtype.coe_injective jQ).trans hjQ_ord)
      (congrArg Subtype.val hiQ2) (congrArg Subtype.val hjQ2)
      (congrArg Subtype.val hjiQ)
      (fun hmem => hjQ_not (by rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩; exact ⟨t, Subtype.ext ht⟩))
      hQ_cosetsH hC_le
    have hHQ_dvd6 : Fintype.card (H ⧸ Q) ∣ 6 := by
      have hcard_range : Nat.card φ.range = Fintype.card (H ⧸ Q) := by
        rw [Nat.card_congr (Equiv.ofBijective (fun x => (⟨φ x, x, rfl⟩ : φ.range))
          ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm,
          Nat.card_eq_fintype_card]
      have hd := Subgroup.card_subgroup_dvd_card φ.range
      rw [hcard_range, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hd
      exact hd
    have h3_dvd_HQ : 3 ∣ Fintype.card (H ⧸ Q) := by
      have hord3 : orderOf (QuotientGroup.mk' Q c0) = 3 := by
        have h3p : (QuotientGroup.mk' Q c0) ^ 3 = 1 := by rw [← map_pow, ← hc0_ord, pow_orderOf_eq_one, map_one]
        exact ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3p)).resolve_left
          (fun h1 => hc0_notQ ((mk'_eq_one_iff Q c0).mp (orderOf_eq_one_iff.mp h1)))
      rw [← hord3]; exact orderOf_dvd_card
    have hHQ_cases : Fintype.card (H ⧸ Q) = 3 ∨ Fintype.card (H ⧸ Q) = 6 := by
      have hle := Nat.le_of_dvd (by omega) hHQ_dvd6
      have hpos : 0 < Fintype.card (H ⧸ Q) := Fintype.card_pos
      rcases h3_dvd_HQ with ⟨m, hm⟩
      have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl
      · left; omega
      · right; omega
    have hH_card_mul : Fintype.card H = 8 * Fintype.card (H ⧸ Q) := by
      have hlag := Subgroup.card_mul_index Q
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hQ_card] at hlag
      exact hlag.symm
    have h_orient_Q8 : ∀ (i0 c : H), i0 ∈ Q → orderOf i0 = 4 → i0 ^ 2 = z →
        orderOf c = 3 → c * i0 * c⁻¹ ∉ Subgroup.zpowers i0 →
        ∃ (i' j' : H), (i' = i0 ∨ i' = i0⁻¹) ∧ i' ∈ Q ∧ j' ∈ Q ∧
          orderOf i' = 4 ∧ orderOf j' = 4 ∧ i' ^ 2 = z ∧ j' ^ 2 = z ∧
          j' * i' * j'⁻¹ = i'⁻¹ ∧ j' ∉ Subgroup.zpowers i' ∧
          (∀ x ∈ Q, x ∈ Subgroup.zpowers i' ∨ j'⁻¹ * x ∈ Subgroup.zpowers i') ∧
          c * i' * c⁻¹ = j' ∧ c * j' * c⁻¹ = i' * j' := by
      intro i0 c hi0Q hi0_ord hi02 hc3 hci_not
      let j0 : H := c * i0 * c⁻¹
      have hj0Q : j0 ∈ Q := (Op_normal (G := H) 2).conj_mem i0 hi0Q c
      have hj0_ord : orderOf j0 = 4 := by dsimp [j0]; rw [orderOf_conj_eq, hi0_ord]
      have hj02 : j0 ^ 2 = z := by
        have hsq : (j0 ^ 2) ^ 2 = 1 := by rw [← pow_mul, show 2 * 2 = 4 by rfl, ← hj0_ord, pow_orderOf_eq_one]
        exact (huniq (j0 ^ 2) hsq).resolve_left fun h1 => by
          have := Nat.le_of_dvd (by omega) (hj0_ord ▸ orderOf_dvd_of_pow_eq_one h1); omega
      have hcosets0 : ∀ x ∈ Q, x ∈ Subgroup.zpowers i0 ∨ j0⁻¹ * x ∈ Subgroup.zpowers i0 := by
        let Z0 : Subgroup Q := Subgroup.zpowers (⟨i0, hi0Q⟩ : Q)
        have hZ0_card : Nat.card Z0 = 4 := by
          rw [Nat.card_zpowers]; exact (orderOf_injective Q.subtype Subtype.coe_injective _).symm.trans hi0_ord
        have hZ0_idx : Z0.index = 2 := by
          have hlag := Subgroup.card_mul_index Z0
          rw [hZ0_card, Nat.card_eq_fintype_card, hQ_card] at hlag; omega
        have : Z0.Normal := Subgroup.normal_of_index_eq_two hZ0_idx
        have hne1 : QuotientGroup.mk' Z0 ⟨j0, hj0Q⟩ ≠ 1 := fun h =>
          hci_not (by rcases Subgroup.mem_zpowers_iff.mp ((mk'_eq_one_iff Z0 _).mp h) with ⟨t, ht⟩
                      exact ⟨t, congrArg Subtype.val ht⟩)
        have hpair : (Finset.univ : Finset (Q ⧸ Z0)) = {1, QuotientGroup.mk' Z0 ⟨j0, hj0Q⟩} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_pair hne1.symm, Finset.card_univ, ← Nat.card_eq_fintype_card,
              ← Subgroup.index_eq_card, hZ0_idx])).symm
        intro x hxQ
        have hmem : QuotientGroup.mk' Z0 ⟨x, hxQ⟩ ∈ ({1, QuotientGroup.mk' Z0 ⟨j0, hj0Q⟩} : Finset _) := by
          rw [← hpair]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · left; rcases Subgroup.mem_zpowers_iff.mp ((mk'_eq_one_iff Z0 _).mp h1) with ⟨t, ht⟩
          exact ⟨t, congrArg Subtype.val ht⟩
        · right
          have hdiff : QuotientGroup.mk' Z0 (⟨j0, hj0Q⟩⁻¹ * ⟨x, hxQ⟩) = 1 := by
            rw [map_mul, map_inv, h2, inv_mul_cancel]
          rcases Subgroup.mem_zpowers_iff.mp ((mk'_eq_one_iff Z0 _).mp hdiff) with ⟨t, ht⟩
          exact ⟨t, congrArg Subtype.val ht⟩
      have hj0i0 : j0 * i0 * j0⁻¹ = i0⁻¹ := by
        have hmem : j0 * i0 * j0⁻¹ ∈ Subgroup.zpowers i0 := by
          let Z0 : Subgroup Q := Subgroup.zpowers (⟨i0, hi0Q⟩ : Q)
          have hZ0_idx : Z0.index = 2 := by
            have hlag := Subgroup.card_mul_index Z0
            have hi0Q_ord : orderOf (⟨i0, hi0Q⟩ : Q) = 4 :=
              (orderOf_injective Q.subtype Subtype.coe_injective ⟨i0, hi0Q⟩).symm.trans hi0_ord
            rw [Nat.card_zpowers, hi0Q_ord, Nat.card_eq_fintype_card, hQ_card] at hlag; omega
          have hnorm := Subgroup.normal_of_index_eq_two hZ0_idx
          rcases Subgroup.mem_zpowers_iff.mp (hnorm.conj_mem ⟨i0, hi0Q⟩ (Subgroup.mem_zpowers _) ⟨j0, hj0Q⟩) with ⟨t, ht⟩
          exact ⟨t, congrArg Subtype.val ht⟩
        have hord4 : orderOf (j0 * i0 * j0⁻¹) = 4 := by rw [orderOf_conj_eq, hi0_ord]
        have hne_eq : j0 * i0 * j0⁻¹ ≠ i0 := by
          intro hcomm
          have hci : Commute j0 i0 := by rw [commute_iff_eq]; calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
            _ = i0 * j0 := by rw [hcomm]
          have hQ_ab : ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x := by
            intro x hx y hy
            have hgen : ∀ w ∈ Q, ∃ (b : Bool) (t : ℤ), w = (if b then j0 else 1) * i0 ^ t := by
              intro w hw; rcases hcosets0 w hw with h1 | h2
              · rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨t, rfl⟩; exact ⟨false, t, by simp⟩
              · rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨t, ht⟩
                exact ⟨true, t, by simp only [ite_true]; rw [ht]; group⟩
            obtain ⟨bx, tx, rfl⟩ := hgen x hx
            obtain ⟨by_, ty, rfl⟩ := hgen y hy
            cases bx <;> cases by_
            · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              exact ((Commute.refl i0).zpow_zpow tx ty).eq
            · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              calc i0 ^ tx * (j0 * i0 ^ ty) = (i0 ^ tx * j0) * i0 ^ ty := by group
              _ = (j0 * i0 ^ tx) * i0 ^ ty := by rw [(hci.zpow_right tx).symm.eq]
              _ = j0 * (i0 ^ tx * i0 ^ ty) := by group
              _ = j0 * (i0 ^ ty * i0 ^ tx) := by rw [((Commute.refl i0).zpow_zpow tx ty).eq]
              _ = j0 * i0 ^ ty * i0 ^ tx := by group
            · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              calc j0 * i0 ^ tx * i0 ^ ty = j0 * (i0 ^ tx * i0 ^ ty) := by group
              _ = j0 * (i0 ^ ty * i0 ^ tx) := by rw [((Commute.refl i0).zpow_zpow tx ty).eq]
              _ = (j0 * i0 ^ ty) * i0 ^ tx := by group
              _ = (i0 ^ ty * j0) * i0 ^ tx := by rw [(hci.zpow_right ty).eq]
              _ = i0 ^ ty * (j0 * i0 ^ tx) := by group
            · simp only [↓reduceIte]
              calc j0 * i0 ^ tx * (j0 * i0 ^ ty) = j0 * (i0 ^ tx * j0) * i0 ^ ty := by group
              _ = j0 * (j0 * i0 ^ tx) * i0 ^ ty := by rw [(hci.zpow_right tx).symm.eq]
              _ = j0 * j0 * (i0 ^ tx * i0 ^ ty) := by group
              _ = j0 * j0 * (i0 ^ ty * i0 ^ tx) := by rw [((Commute.refl i0).zpow_zpow tx ty).eq]
              _ = j0 * (j0 * i0 ^ ty) * i0 ^ tx := by group
              _ = j0 * (i0 ^ ty * j0) * i0 ^ tx := by rw [(hci.zpow_right ty).eq]
              _ = j0 * i0 ^ ty * (j0 * i0 ^ tx) := by group
          have hji_eq : jQ.1 * iQ.1 * jQ.1⁻¹ = iQ.1 := by rw [hQ_ab jQ.1 jQ.2 iQ.1 iQ.2]; group
          have hi_inv_eq : iQ.1 = iQ.1⁻¹ := hji_eq.symm.trans (congrArg Subtype.val hjiQ)
          have hi_sq1 : iQ.1 ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel iQ.1]; rw [← hi_inv_eq]
          exact hz_ne1 ((congrArg Subtype.val hiQ2).symm.trans hi_sq1)
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        let m : ℕ := (t % (4 : ℤ)).toNat
        have hm_eq : j0 * i0 * j0⁻¹ = i0 ^ m := by
          have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
          have hoZ : (4 : ℤ) = (orderOf i0 : ℤ) := by rw [hi0_ord]; rfl
          rw [← ht, ← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
        have hm_lt : m < 4 := by
          have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
        rw [hm_eq] at hord4 hne_eq ⊢; interval_cases m
        · exfalso; simp [orderOf_one] at hord4
        · exfalso; exact hne_eq (pow_one i0)
        · exfalso; rw [hi02] at hord4; have := orderOf_dvd_of_pow_eq_one hz2; rw [hord4] at this; omega
        · apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, show (3 : ℕ) + 1 = 4 by rfl, ← hi0_ord, pow_orderOf_eq_one]
      let k0 : H := c * j0 * c⁻¹
      have hk0Q : k0 ∈ Q := (Op_normal (G := H) 2).conj_mem j0 hj0Q c
      have hk0_ord : orderOf k0 = 4 := by dsimp [k0]; rw [orderOf_conj_eq, hj0_ord]
      have hk0_not_i0 : k0 ∉ Subgroup.zpowers i0 := by
        intro hmem; rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        have h1 : c ^ 2 * i0 * (c ^ 2)⁻¹ = i0 ^ t := by
          calc c ^ 2 * i0 * (c ^ 2)⁻¹ = c * (c * i0 * c⁻¹) * c⁻¹ := by rw [sq]; group
          _ = k0 := rfl
          _ = i0 ^ t := ht.symm
        have hc3' : c ^ 3 = 1 := hc3 ▸ pow_orderOf_eq_one c
        exact hci_not (by
          have h4 : c ^ 2 * (c ^ 2 * i0 * (c ^ 2)⁻¹) * (c ^ 2)⁻¹ = c * i0 * c⁻¹ := by
            have hc4 : c ^ 4 = c := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hc3', one_mul, pow_one]
            calc c ^ 2 * (c ^ 2 * i0 * (c ^ 2)⁻¹) * (c ^ 2)⁻¹ = c ^ 4 * i0 * (c ^ 4)⁻¹ := by
                  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; group
            _ = c * i0 * c⁻¹ := by rw [hc4]
          rw [← h4, h1, show c ^ 2 * i0 ^ t * (c ^ 2)⁻¹ = (c ^ 2 * i0 * (c ^ 2)⁻¹) ^ t by simp, h1]
          exact Subgroup.zpow_mem _ (Subgroup.zpow_mem_zpowers i0 t) t)
      have hk0_cases : k0 = i0 * j0 ∨ k0 = (i0 * j0)⁻¹ := by
        have hk0_not_j0 : k0 ∉ Subgroup.zpowers j0 := by
          intro hmem; rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
          have h1 : c * j0 * c⁻¹ = j0 ^ t := ht.symm
          have h2 : c⁻¹ * (c * j0 * c⁻¹) * c = j0 := by group
          have hc3' : c ^ 3 = 1 := hc3 ▸ pow_orderOf_eq_one c
          have h4 : c * (c * (c * i0 * c⁻¹) * c⁻¹) * c⁻¹ = i0 := by
            have h0 : c * (c * (c * i0 * c⁻¹) * c⁻¹) * c⁻¹ = c ^ 3 * i0 * (c ^ 3)⁻¹ := by
              rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]; group
            rw [h0, hc3']; group
          have hi0_in_j0 : i0 ∈ Subgroup.zpowers j0 := by
            rw [← h4]; change c * k0 * c⁻¹ ∈ Subgroup.zpowers j0
            rw [show k0 = j0 ^ t from ht.symm, show c * j0 ^ t * c⁻¹ = (c * j0 * c⁻¹) ^ t by simp, h1]
            exact Subgroup.zpow_mem _ (Subgroup.zpow_mem_zpowers j0 t) t
          have heq : Subgroup.zpowers i0 = Subgroup.zpowers j0 :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hi0_in_j0)
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hi0_ord, hj0_ord])
          exact hci_not (heq ▸ Subgroup.mem_zpowers j0)
        rcases hcosets0 k0 hk0Q with hk_i | hk_ji
        · exact absurd hk_i hk0_not_i0
        · rcases Subgroup.mem_zpowers_iff.mp hk_ji with ⟨t, ht⟩
          let m : ℕ := (t % (4 : ℤ)).toNat
          have hm_eq : j0⁻¹ * k0 = i0 ^ m := by
            have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
            have hoZ : (4 : ℤ) = (orderOf i0 : ℤ) := by rw [hi0_ord]; rfl
            rw [← ht, ← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
          have hm_lt : m < 4 := by
            have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
            have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
          have hk0_eq : k0 = j0 * i0 ^ m := by rw [← hm_eq]; group
          interval_cases m
          · exfalso; rw [pow_zero, mul_one] at hk0_eq; exact hk0_not_j0 (hk0_eq ▸ Subgroup.mem_zpowers j0)
          · right
            rw [pow_one] at hk0_eq; rw [hk0_eq]
            apply eq_inv_of_mul_eq_one_left
            calc j0 * i0 * (i0 * j0) = j0 * (i0 * i0) * j0 := by group
            _ = j0 * z * j0 := by rw [← sq, hi02]
            _ = j0 * (j0 ^ 2) * j0 := by rw [hj02]
            _ = j0 ^ 4 := by rw [show (4 : ℕ) = 1 + (2 + 1) by rfl, pow_add, pow_add, pow_one]; group
            _ = 1 := by rw [← hj0_ord, pow_orderOf_eq_one]
          · exfalso; rw [hi02, ← hj02] at hk0_eq
            exact hk0_not_j0 (hk0_eq ▸ Subgroup.mul_mem _ (Subgroup.mem_zpowers j0) (Subgroup.npow_mem_zpowers j0 2))
          · left
            have hi03 : i0 ^ 3 = i0⁻¹ := by
              apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, show (3 : ℕ) + 1 = 4 by rfl, ← hi0_ord, pow_orderOf_eq_one]
            rw [hk0_eq, hi03]
            have hji_eq : j0 * i0⁻¹ = i0 * j0 := by
              calc j0 * i0⁻¹ = (j0 * i0 * j0⁻¹)⁻¹ * j0 := by group
              _ = i0 * j0 := by rw [hj0i0, inv_inv]
            exact hji_eq
      rcases hk0_cases with hk_pos | hk_neg
      · exact ⟨i0, j0, Or.inl rfl, hi0Q, hj0Q, hi0_ord, hj0_ord, hi02, hj02, hj0i0, hci_not, hcosets0, rfl, hk_pos⟩
      · refine ⟨i0⁻¹, j0⁻¹, Or.inr rfl, Q.inv_mem hi0Q, Q.inv_mem hj0Q,
          by rwa [orderOf_inv], by rwa [orderOf_inv],
          by rw [inv_pow, hi02, inv_eq_of_mul_eq_one_right (by rwa [← sq])],
          by rw [inv_pow, hj02, inv_eq_of_mul_eq_one_right (by rwa [← sq])],
          ?_, ?_, ?_, ?_, ?_⟩
        · calc j0⁻¹ * i0⁻¹ * (j0⁻¹)⁻¹ = (j0⁻¹ * i0 * j0)⁻¹ := by group
          _ = (i0⁻¹)⁻¹ := by
                have h1 : j0⁻¹ * i0 * j0 = i0⁻¹ := by
                  have hji_inv : j0⁻¹ = j0 * z :=
                    (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hj02, ← sq, hz2])).symm
                  have hz_i0 : i0 * z = z * i0 := by rw [← hi02, ← pow_succ', pow_succ]
                  have hjz : j0⁻¹ * z = z * j0⁻¹ := by
                    rw [← hj02]; exact (((Commute.refl j0).inv_left).pow_right 2).eq
                  calc j0⁻¹ * i0 * j0 = j0 * z * i0 * (j0⁻¹ * z) := by
                        rw [hji_inv]; calc _ = j0 * z * i0 * (j0 * (z * z)) := by rw [← sq, hz2, mul_one]
                        _ = _ := by group
                  _ = (j0 * i0 * j0⁻¹) * (z * z) := by
                        calc j0 * z * i0 * (j0⁻¹ * z) = j0 * (z * i0) * (j0⁻¹ * z) := by group
                        _ = j0 * (i0 * z) * (j0⁻¹ * z) := by rw [← hz_i0]
                        _ = j0 * i0 * (z * j0⁻¹) * z := by group
                        _ = j0 * i0 * (j0⁻¹ * z) * z := by rw [← hjz]
                        _ = _ := by group
                  _ = i0⁻¹ := by rw [hj0i0, ← sq, hz2, mul_one]
                rw [h1]
        · intro hmem; rw [Subgroup.zpowers_inv] at hmem
          exact hci_not (by simpa using Subgroup.inv_mem _ hmem)
        · intro x hxQ; rw [Subgroup.zpowers_inv, inv_inv]
          rcases hcosets0 x hxQ with h1 | h2
          · left; exact h1
          · right
            have hj2_in : j0 ^ 2 ∈ Subgroup.zpowers i0 := hj02.symm ▸ (hi02 ▸ Subgroup.npow_mem_zpowers i0 2)
            rw [show j0 * x = j0 ^ 2 * (j0⁻¹ * x) by rw [sq]; group]
            exact Subgroup.mul_mem _ hj2_in h2
        · calc c * i0⁻¹ * c⁻¹ = (c * i0 * c⁻¹)⁻¹ := by group
          _ = j0⁻¹ := rfl
        · calc c * j0⁻¹ * c⁻¹ = (c * j0 * c⁻¹)⁻¹ := by group
          _ = k0⁻¹ := rfl
          _ = i0 * j0 := by rw [hk_neg, inv_inv]
          _ = i0⁻¹ * j0⁻¹ := by
                have h1 : i0⁻¹ * j0⁻¹ = (j0 * i0)⁻¹ := (mul_inv_rev j0 i0).symm
                have h2 : j0 * i0 = i0⁻¹ * j0 := by calc j0 * i0 = (j0 * i0 * j0⁻¹) * j0 := by group
                  _ = i0⁻¹ * j0 := by rw [hj0i0]
                have h3 : (i0⁻¹ * j0)⁻¹ = j0⁻¹ * i0 := by rw [mul_inv_rev, inv_inv]
                have h4 : j0⁻¹ * i0 = i0 * j0 := by
                  have hi_inv : i0⁻¹ = i0 * z :=
                    (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hi02, ← sq, hz2])).symm
                  have hj_inv : j0⁻¹ = j0 * z :=
                    (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, hj02, ← sq, hz2])).symm
                  have hjz : j0 * z = z * j0 := by rw [← hj02, ← pow_succ', pow_succ]
                  calc j0⁻¹ * i0 = i0⁻¹ * j0⁻¹ := by rw [← h3, ← h2, ← h1]
                  _ = (i0 * z) * (j0 * z) := by rw [hi_inv, hj_inv]
                  _ = i0 * (z * j0) * z := by group
                  _ = i0 * (j0 * z) * z := by rw [hjz]
                  _ = i0 * j0 * (z * z) := by group
                  _ = i0 * j0 := by rw [← sq, hz2, mul_one]
                rw [h1, h2, h3, h4]
    rcases hHQ_cases with hHQ3 | hHQ6
    ·
      right; right; right; left
      have hci_not : c0 * iQ.1 * c0⁻¹ ∉ Subgroup.zpowers iQ.1 := by
        intro hmem
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        have hiQ_ordH : orderOf iQ.1 = 4 := (orderOf_injective Q.subtype Subtype.coe_injective iQ).trans hiQ_ord
        let m : ℕ := (t % (4 : ℤ)).toNat
        have hm_eq : c0 * iQ.1 * c0⁻¹ = iQ.1 ^ m := by
          have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
          have hoZ : (4 : ℤ) = (orderOf iQ.1 : ℤ) := by rw [hiQ_ordH]; rfl
          rw [← ht, ← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
        have hm_lt : m < 4 := by
          have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
        have hord4 : orderOf (c0 * iQ.1 * c0⁻¹) = 4 := by rw [orderOf_conj_eq, hiQ_ordH]
        rw [hm_eq] at hord4
        have hm_cases : m = 1 ∨ m = 3 := by
          interval_cases m
          · exfalso; simp [orderOf_one] at hord4
          · left; rfl
          · exfalso; rw [show iQ.1 ^ 2 = z from congrArg Subtype.val hiQ2] at hord4
            have := orderOf_dvd_of_pow_eq_one hz2; rw [hord4] at this; omega
          · right; rfl
        rcases hm_cases with hm1 | hm3
        · rw [hm1, pow_one] at hm_eq; exact hτi_ne (Subtype.ext hm_eq)
        ·
          have hinv : c0 * iQ.1 * c0⁻¹ = iQ.1⁻¹ := by
            rw [hm_eq, hm3]; apply eq_inv_of_mul_eq_one_left
            rw [← pow_succ, show (3 : ℕ) + 1 = 4 by rfl, ← hiQ_ordH, pow_orderOf_eq_one]
          have hc3_i : c0 ^ 3 * iQ.1 * (c0 ^ 3)⁻¹ = iQ.1⁻¹ := by
            calc c0 ^ 3 * iQ.1 * (c0 ^ 3)⁻¹ = c0 * (c0 * (c0 * iQ.1 * c0⁻¹) * c0⁻¹) * c0⁻¹ := by
                  rw [show (3 : ℕ) = 1 + (1 + 1) by rfl]; simp only [pow_add, pow_one]; group
            _ = c0 * (c0 * iQ.1⁻¹ * c0⁻¹) * c0⁻¹ := by rw [hinv]
            _ = c0 * (c0 * iQ.1 * c0⁻¹)⁻¹ * c0⁻¹ := by group
            _ = c0 * iQ.1 * c0⁻¹ := by conv_lhs => rw [hinv, inv_inv]
            _ = iQ.1⁻¹ := hinv
          rw [← hc0_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hc3_i
          have hsq1 : iQ.1 ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel iQ.1]; rw [← hc3_i]
          exact hz_ne1 ((congrArg Subtype.val hiQ2).symm.trans hsq1)
      obtain ⟨i', j', _, hi'Q, hj'Q, hi'_ord, hj'_ord, hi'2, hj'2, hj'i', hj'_not, hcos', hci', hcj'⟩ :=
        h_orient_Q8 iQ.1 c0 iQ.2 ((orderOf_injective Q.subtype Subtype.coe_injective iQ).trans hiQ_ord)
          (congrArg Subtype.val hiQ2) hc0_ord hci_not
      exact ⟨by omega, Q, i', j', c0, Op_normal (G := H) 2, hQ_card, hi'Q, hj'Q, hi'_ord, hj'_ord,
        hi'2, hj'2, hj'i', hj'_not, hcos', hc0_ord, hci', hcj'⟩
    ·
      right; right; right; right
      have hH48 : Fintype.card H = 48 := by omega
      let A3 : Subgroup (Equiv.Perm (Fin 3)) :=
        { carrier := {σ : Equiv.Perm (Fin 3) | σ ^ 3 = 1}
          one_mem' := by decide
          mul_mem' := by decide
          inv_mem' := by decide }
      have hA3_norm : A3.Normal := ⟨fun σ hσ g => by
        change (g * σ * g⁻¹) ^ 3 = 1
        calc (g * σ * g⁻¹) ^ 3 = g * σ ^ 3 * g⁻¹ := by simp
        _ = 1 := by rw [hσ]; group⟩
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφ_inj, by rw [hHQ6, Fintype.card_perm, Fintype.card_fin]; decide⟩
      let Lbar : Subgroup (H ⧸ Q) := A3.comap φ
      have hLbar_norm : Lbar.Normal := hA3_norm.comap φ
      have hLbar_card : Fintype.card Lbar = 3 := by
        have hA3_card : Fintype.card A3 = 3 := by
          have he0 : Fintype.card A3 = Fintype.card {σ : Equiv.Perm (Fin 3) // σ ^ 3 = 1} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
          rw [he0, Fintype.card_subtype]
          decide
        have he : Lbar ≃ A3 :=
          ⟨fun x => ⟨φ x.1, x.2⟩,
           fun y => ⟨(Equiv.ofBijective φ hφ_bij).symm y.1, by
             change (Equiv.ofBijective φ hφ_bij) ((Equiv.ofBijective φ hφ_bij).symm y.1) ∈ A3
             rw [(Equiv.ofBijective φ hφ_bij).apply_symm_apply]; exact y.2⟩,
           fun x => Subtype.ext ((Equiv.ofBijective φ hφ_bij).symm_apply_apply x.1),
           fun y => Subtype.ext ((Equiv.ofBijective φ hφ_bij).apply_symm_apply y.1)⟩
        rw [Fintype.card_congr he, hA3_card]
      let L : Subgroup H := Lbar.comap (QuotientGroup.mk' Q)
      have hL_norm : L.Normal := hLbar_norm.comap (QuotientGroup.mk' Q)
      have hQ_le_L : Q ≤ L := fun x hx => by
        change QuotientGroup.mk' Q x ∈ Lbar; rw [(mk'_eq_one_iff Q x).mpr hx]; exact Lbar.one_mem
      have hL_card : Fintype.card L = 24 := by
        let f : L →* Lbar :=
          { toFun := fun x => ⟨QuotientGroup.mk' Q x.1, x.2⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
        have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
          obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Q y
          exact ⟨⟨x, by change QuotientGroup.mk' Q x ∈ Lbar; rw [hx]; exact hy⟩, Subtype.ext hx⟩
        have hker_card : Fintype.card f.ker = 8 := by
          have he : f.ker ≃ Q :=
            ⟨fun x => ⟨x.1.1, (mk'_eq_one_iff Q x.1.1).mp (congrArg Subtype.val x.2)⟩,
             fun q => ⟨⟨q.1, hQ_le_L q.2⟩, Subtype.ext ((mk'_eq_one_iff Q q.1).mpr q.2)⟩,
             fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
          rw [Fintype.card_congr he, hQ_card]
        have hquot := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
        have hlag := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, Nat.card_congr hquot.toEquiv, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hker_card, hLbar_card] at hlag
        exact hlag.symm
      have hc0_in_L : c0 ∈ L := by
        change (φ (QuotientGroup.mk' Q c0)) ^ 3 = 1
        have hc0_3 : c0 ^ 3 = 1 := hc0_ord ▸ pow_orderOf_eq_one c0
        rw [← map_pow, ← map_pow, hc0_3, map_one, map_one]
      obtain ⟨S2⟩ := Sylow.nonempty (p := 2) (G := H)
      have hS2_card : Fintype.card S2 = 16 := by
        rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, Nat.card_eq_fintype_card, hH48]
        have hf48 : (48 : ℕ).factorization 2 = 4 := by
          rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 3)), add_zero]
        rw [hf48]; norm_num
      have hQ_le_S2 : Q ≤ (S2 : Subgroup H) := by
        obtain ⟨S2', hQ_le_S2'⟩ := (Op_isPGroup (G := H) 2).exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H S2' S2
        rw [← hg]
        intro x hx
        have hconj : g⁻¹ * x * g ∈ Q := by have h0 := (Op_normal (G := H) 2).conj_mem x hx g⁻¹; rwa [inv_inv] at h0
        have hmem : g⁻¹ * x * g ∈ (S2' : Subgroup H) := hQ_le_S2' hconj
        exact ⟨g⁻¹ * x * g, hmem, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
      have hzS2 : z ∈ (S2 : Subgroup H) := hQ_le_S2 hzQ
      rcases unique_involution_2group_structure S2.isPGroup'
          (show (⟨z, hzS2⟩ : S2) ≠ 1 from fun h1 => hz_ne1 (congrArg Subtype.val h1))
          (Subtype.ext hz2)
          (fun x hx => by
            rcases huniq x.1 (congrArg Subtype.val hx) with h1 | h2
            · left; exact Subtype.ext h1
            · right; exact Subtype.ext h2) with ⟨aS, haS_top⟩ |
          ⟨aS, bS, mS, hmS_ge2, haS_ord, hS2_pow, hbS_not, hbS2, haSz, hbaS, hS2_cosets⟩
      · exfalso
        have hS2_ab : ∀ x y : S2, x * y = y * x := by
          intro x y
          rcases Subgroup.mem_zpowers_iff.mp (by rw [haS_top]; trivial : x ∈ _) with ⟨tx, rfl⟩
          rcases Subgroup.mem_zpowers_iff.mp (by rw [haS_top]; trivial : y ∈ _) with ⟨ty, rfl⟩
          exact ((Commute.refl aS).zpow_zpow tx ty).eq
        have hji_eq : jQ.1 * iQ.1 * jQ.1⁻¹ = iQ.1 := by
          have h1 : jQ.1 * iQ.1 = iQ.1 * jQ.1 :=
            congrArg Subtype.val (hS2_ab ⟨jQ.1, hQ_le_S2 jQ.2⟩ ⟨iQ.1, hQ_le_S2 iQ.2⟩)
          rw [h1]; group
        have hi_sq1 : iQ.1 ^ 2 = 1 := by
          have heq : iQ.1 = iQ.1⁻¹ := hji_eq.symm.trans (congrArg Subtype.val hjiQ)
          rw [sq]; conv_rhs => rw [← mul_inv_cancel iQ.1]; rw [← heq]
        exact hz_ne1 ((congrArg Subtype.val hiQ2).symm.trans hi_sq1)
      · have hmS3 : mS = 3 := by
          rw [hS2_card] at hS2_pow
          have : 2 ^ 4 = 2 ^ (mS + 1) := by simpa using hS2_pow
          have := Nat.pow_right_injective (by omega : 1 < 2) this; omega
        subst hmS3
        have ha_ord : orderOf (aS : H) = 8 :=
          (orderOf_injective S2.toSubgroup.subtype Subtype.coe_injective aS).trans haS_ord
        have ha_notQ : (aS : H) ∉ Q := fun haQ => by
          have ha_in_Q : (⟨aS.1, haQ⟩ : Q) ^ 4 = 1 := by
            rcases hQ_cosets ⟨aS.1, haQ⟩ with h1 | h2
            · rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨t, ht⟩
              rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hiQ_ord, pow_orderOf_eq_one, one_zpow]
            · rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨t, ht⟩
              have heq : (⟨aS.1, haQ⟩ : Q) = jQ * iQ ^ t := by rw [ht]; group
              have hsq : (jQ * iQ ^ t) ^ 2 = ⟨z, hzQ⟩ := by
                calc (jQ * iQ ^ t) ^ 2 = (jQ * iQ ^ t * jQ⁻¹) * jQ ^ 2 * iQ ^ t := by rw [sq, sq]; group
                _ = (iQ⁻¹) ^ t * ⟨z, hzQ⟩ * iQ ^ t := by
                      rw [show jQ * iQ ^ t * jQ⁻¹ = (jQ * iQ * jQ⁻¹) ^ t by simp, hjiQ, hjQ2]
                _ = (iQ ^ t)⁻¹ * iQ ^ t * ⟨z, hzQ⟩ := by
                      rw [inv_zpow]
                      have hcz : (⟨z, hzQ⟩ : Q) * iQ ^ t = iQ ^ t * ⟨z, hzQ⟩ := by
                        rw [← hiQ2]; exact (((Commute.refl iQ).pow_left 2).zpow_right t).eq
                      calc (iQ ^ t)⁻¹ * ⟨z, hzQ⟩ * iQ ^ t = (iQ ^ t)⁻¹ * (⟨z, hzQ⟩ * iQ ^ t) := by group
                      _ = (iQ ^ t)⁻¹ * (iQ ^ t * ⟨z, hzQ⟩) := by rw [hcz]
                      _ = _ := by group
                _ = ⟨z, hzQ⟩ := by group
              rw [heq, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; exact Subtype.ext hz2
          have hd := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ha_in_Q)
          rw [ha_ord] at hd; omega
        have ha_notL : (aS : H) ∉ L := by
          intro haL
          have hbar : QuotientGroup.mk' Q aS.1 ∈ Lbar := haL
          have h2p : (QuotientGroup.mk' Q aS.1) ^ 8 = 1 := by rw [← map_pow, ← ha_ord, pow_orderOf_eq_one, map_one]
          have h3p : (QuotientGroup.mk' Q aS.1) ^ 3 = 1 := by
            have h1 := pow_card_eq_one (x := (⟨QuotientGroup.mk' Q aS.1, hbar⟩ : Lbar))
            rw [hLbar_card] at h1; exact congrArg Subtype.val h1
          have h1 : QuotientGroup.mk' Q aS.1 = 1 := orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 8 3)
              (orderOf_dvd_of_pow_eq_one h2p) (orderOf_dvd_of_pow_eq_one h3p))
          exact ha_notQ ((mk'_eq_one_iff Q aS.1).mp h1)
        have ha2_inQ : aS.1 ^ 2 ∈ Q := by
          let Q_S2 : Subgroup S2 := Q.comap S2.toSubgroup.subtype
          have hQS2_card : Nat.card Q_S2 = 8 := by
            have he : Q_S2 ≃ Q :=
              ⟨fun x => ⟨x.1.1, x.2⟩, fun q => ⟨⟨q.1, hQ_le_S2 q.2⟩, q.2⟩,
               fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
            rw [Nat.card_congr he, Nat.card_eq_fintype_card, hQ_card]
          have hQS2_idx : Q_S2.index = 2 := by
            have hlag := Subgroup.card_mul_index Q_S2
            rw [hQS2_card, Nat.card_eq_fintype_card, hS2_card] at hlag; omega
          have : Q_S2.Normal := Subgroup.normal_of_index_eq_two hQS2_idx
          have hqcard : Fintype.card (S2 ⧸ Q_S2) = 2 := by
            rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hQS2_idx]
          have hsq1 : (QuotientGroup.mk' Q_S2 aS) ^ 2 = 1 := by
            have h0 := pow_card_eq_one (x := QuotientGroup.mk' Q_S2 aS)
            rwa [hqcard] at h0
          rw [← map_pow, mk'_eq_one_iff] at hsq1
          exact hsq1
        have ha2_ord : orderOf (aS.1 ^ 2) = 4 := by
          rw [orderOf_pow_of_dvd (by omega) (by rw [ha_ord]; decide), ha_ord]
        have ha2_sq : (aS.1 ^ 2) ^ 2 = z := by
          rw [← pow_mul]; exact congrArg Subtype.val haSz
        have hca2_not : c0 * (aS.1 ^ 2) * c0⁻¹ ∉ Subgroup.zpowers (aS.1 ^ 2) := by
          intro hmem
          rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
          let m : ℕ := (t % (4 : ℤ)).toNat
          have hm_eq : c0 * (aS.1 ^ 2) * c0⁻¹ = (aS.1 ^ 2) ^ m := by
            have hmZ : (m : ℤ) = t % (4 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
            have hoZ : (4 : ℤ) = (orderOf (aS.1 ^ 2) : ℤ) := by rw [ha2_ord]; rfl
            rw [← ht]; conv_rhs => rw [← zpow_natCast, hmZ, hoZ, zpow_mod_orderOf]
          have hm_lt : m < 4 := by
            have hlt := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 4)
            have hnn := Int.emod_nonneg t (by omega : (4 : ℤ) ≠ 0); omega
          have hord4 : orderOf (c0 * (aS.1 ^ 2) * c0⁻¹) = 4 := by rw [orderOf_conj_eq, ha2_ord]
          rw [hm_eq] at hord4
          have hm_cases : m = 1 ∨ m = 3 := by
            interval_cases m
            · exfalso; simp [orderOf_one] at hord4
            · left; rfl
            · exfalso; rw [ha2_sq] at hord4; have := orderOf_dvd_of_pow_eq_one hz2; rw [hord4] at this; omega
            · right; rfl
          have hfix_a2 : c0 * (aS.1 ^ 2) * c0⁻¹ = aS.1 ^ 2 := by
            rcases hm_cases with hm1 | hm3
            · rw [hm1, pow_one] at hm_eq; exact hm_eq
            · exfalso
              have hinv : c0 * (aS.1 ^ 2) * c0⁻¹ = (aS.1 ^ 2)⁻¹ := by
                rw [hm_eq, hm3]; apply eq_inv_of_mul_eq_one_left
                rw [← pow_succ, show (3 : ℕ) + 1 = 4 by rfl, ← ha2_ord, pow_orderOf_eq_one]
              have hc3_a : c0 ^ 3 * (aS.1 ^ 2) * (c0 ^ 3)⁻¹ = (aS.1 ^ 2)⁻¹ := by
                calc c0 ^ 3 * (aS.1 ^ 2) * (c0 ^ 3)⁻¹ =
                    c0 * (c0 * (c0 * (aS.1 ^ 2) * c0⁻¹) * c0⁻¹) * c0⁻¹ := by
                      rw [show (3 : ℕ) = 1 + (1 + 1) by rfl]; simp only [pow_add, pow_one]; group
                _ = c0 * (c0 * (aS.1 ^ 2)⁻¹ * c0⁻¹) * c0⁻¹ := by rw [hinv]
                _ = c0 * (c0 * (aS.1 ^ 2) * c0⁻¹)⁻¹ * c0⁻¹ := by group
                _ = c0 * (aS.1 ^ 2) * c0⁻¹ := by conv_lhs => rw [hinv, inv_inv]
                _ = (aS.1 ^ 2)⁻¹ := hinv
              rw [← hc0_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hc3_a
              have hsq1 : (aS.1 ^ 2) ^ 2 = 1 := by
                rw [sq]; conv_rhs => rw [← mul_inv_cancel (aS.1 ^ 2)]; rw [← hc3_a]
              exact hz_ne1 (ha2_sq.symm.trans hsq1)
          have hτ_a2 : τ ⟨aS.1 ^ 2, ha2_inQ⟩ = ⟨aS.1 ^ 2, ha2_inQ⟩ := Subtype.ext hfix_a2
          have ha2Q_ord : orderOf (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) = 4 :=
            (orderOf_injective Q.subtype Subtype.coe_injective _).symm.trans ha2_ord
          obtain ⟨y, hy_not⟩ : ∃ y : Q, y ∉ Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) := by
            by_contra hall; push Not at hall
            have htop : Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) = ⊤ := eq_top_iff.mpr fun x _ => hall x
            have hc4 : Fintype.card (Op H 2) = 4 := by
              change Fintype.card Q = 4
              rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers, ha2Q_ord]
            omega
          have hidx2 : ∀ w : Q, w ∈ Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ∨
              y⁻¹ * w ∈ Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) := by
            let Z0 : Subgroup Q := Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q)
            have hidx : Z0.index = 2 := by
              have hlag := Subgroup.card_mul_index Z0
              rw [Nat.card_zpowers, ha2Q_ord, Nat.card_eq_fintype_card, hQ_card] at hlag; omega
            have : Z0.Normal := Subgroup.normal_of_index_eq_two hidx
            have hne1 : QuotientGroup.mk' Z0 y ≠ 1 := fun h => hy_not ((mk'_eq_one_iff Z0 y).mp h)
            have hpair : (Finset.univ : Finset (Q ⧸ Z0)) = {1, QuotientGroup.mk' Z0 y} :=
              (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                (by rw [Finset.card_pair hne1.symm, Finset.card_univ, ← Nat.card_eq_fintype_card,
                  ← Subgroup.index_eq_card, hidx])).symm
            intro w
            have hmem : QuotientGroup.mk' Z0 w ∈ ({1, QuotientGroup.mk' Z0 y} : Finset _) := by
              rw [← hpair]; exact Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · left; exact (mk'_eq_one_iff Z0 w).mp h1
            · right; rw [← mk'_eq_one_iff Z0, map_mul, map_inv, h2, inv_mul_cancel]
          have hτy_not : τ y ∉ Subgroup.zpowers (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) := fun hm => by
            rcases Subgroup.mem_zpowers_iff.mp hm with ⟨t, ht⟩
            exact hy_not (by
              have : y = (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ t := τ.injective (by rw [← ht, map_zpow, hτ_a2])
              rw [this]; exact Subgroup.zpow_mem_zpowers _ t)
          rcases Subgroup.mem_zpowers_iff.mp ((hidx2 (τ y)).resolve_left hτy_not) with ⟨t, ht⟩
          have hτy : τ y = y * (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ t := by rw [ht]; group
          have hτ3y : τ (τ (τ y)) = y * (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ (3 * t) := by
            calc τ (τ (τ y)) = τ (τ (y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t)) := by rw [hτy]
            _ = τ (τ y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t) := by rw [map_mul, map_zpow, hτ_a2]
            _ = τ (y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t) := by rw [hτy]
            _ = τ y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t := by rw [map_mul, map_mul, map_zpow, hτ_a2]
            _ = y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ t := by rw [hτy]
            _ = y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ (3 * t) := by rw [show (3 : ℤ) * t = t + t + t by ring, zpow_add, zpow_add]; group
          rw [hτ3 y] at hτ3y
          have hqt3 : ((⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ t) ^ (3 : ℕ) = 1 := by
            have h1 : (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ (3 * t) = 1 := mul_left_cancel (hτ3y.symm.trans (mul_one y).symm)
            rwa [← zpow_natCast, ← zpow_mul, mul_comm]
          have hqt4 : ((⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ t) ^ (4 : ℕ) = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha2Q_ord, pow_orderOf_eq_one, one_zpow]
          have hqt1 : (⟨aS.1 ^ 2, ha2_inQ⟩ : Q) ^ t = 1 := orderOf_eq_one_iff.mp
            (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 4)
              (orderOf_dvd_of_pow_eq_one hqt3) (orderOf_dvd_of_pow_eq_one hqt4))
          have hτy_fix : τ y = y := by rw [hτy, hqt1, mul_one]
          apply hτi_ne
          rcases hidx2 iQ with hi1 | hi2'
          · rcases Subgroup.mem_zpowers_iff.mp hi1 with ⟨s, rfl⟩; rw [map_zpow, hτ_a2]
          · rcases Subgroup.mem_zpowers_iff.mp hi2' with ⟨s, hs⟩
            have heq : iQ = y * ⟨aS.1 ^ 2, ha2_inQ⟩ ^ s := by rw [hs]; group
            rw [heq, map_mul, map_zpow, hτy_fix, hτ_a2]
        obtain ⟨i', j', hi'_choice, hi'Q, hj'Q, hi'_ord, hj'_ord, hi'2, hj'2, hj'i', hj'_not, hcos', hci', hcj'⟩ :=
          h_orient_Q8 (aS.1 ^ 2) c0 ha2_inQ ha2_ord ha2_sq hc0_ord hca2_not
        let a' : H := if i' = aS.1 ^ 2 then aS.1 else aS.1⁻¹
        have ha'_sq : a' ^ 2 = i' := by
          dsimp [a']; split_ifs with h1
          · exact h1.symm
          · rw [inv_pow]; exact (hi'_choice.resolve_left h1).symm
        have ha'_ord : orderOf a' = 8 := by
          dsimp [a']; split_ifs
          · exact ha_ord
          · rw [orderOf_inv, ha_ord]
        have ha'_notL : a' ∉ L := by
          dsimp [a']; split_ifs
          · exact ha_notL
          · exact fun h => ha_notL (by simpa using L.inv_mem h)
        have hj'_inv_a' : j' * a' * j'⁻¹ = a'⁻¹ := by
          have hj'S2 : j' ∈ (S2 : Subgroup H) := hQ_le_S2 hj'Q
          have hj'_not_aS : (⟨j', hj'S2⟩ : S2) ∉ Subgroup.zpowers aS := by
            intro hmem
            rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
            have ht_even : (2 : ℤ) ∣ t := by
              have h4p : aS ^ (4 * t) = 1 := by
                rw [mul_comm, zpow_mul, ht, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
                exact Subtype.ext (hj'_ord ▸ pow_orderOf_eq_one j')
              have hd : (8 : ℤ) ∣ 4 * t := by
                have h1 := orderOf_dvd_iff_zpow_eq_one.mpr h4p
                rwa [haS_ord] at h1
              rcases hd with ⟨q, hq⟩; exact ⟨q, by omega⟩
            rcases ht_even with ⟨t', rfl⟩
            have hj'_in : j' ∈ Subgroup.zpowers i' := by
              have h1 : j' = (aS.1 ^ 2) ^ t' := by
                have h0 := congrArg Subtype.val ht
                simpa [zpow_mul] using h0.symm
              rcases hi'_choice with hi1 | hi2
              · rw [hi1]; exact ⟨t', h1.symm⟩
              · rw [hi2, Subgroup.zpowers_inv]; exact ⟨t', h1.symm⟩
            exact hj'_not hj'_in
          rcases Subgroup.mem_zpowers_iff.mp ((hS2_cosets ⟨j', hj'S2⟩).resolve_left hj'_not_aS) with ⟨t, ht⟩
          have hj'S2_eq : (⟨j', hj'S2⟩ : S2) = bS * aS ^ t := by rw [ht]; group
          have hj'_aS : j' * aS.1 * j'⁻¹ = aS.1⁻¹ := by
            have h1 : (⟨j', hj'S2⟩ : S2) * aS * (⟨j', hj'S2⟩ : S2)⁻¹ = aS⁻¹ := by
              rw [hj'S2_eq]
              calc (bS * aS ^ t) * aS * (bS * aS ^ t)⁻¹ = bS * (aS ^ t * aS * (aS ^ t)⁻¹) * bS⁻¹ := by group
              _ = bS * aS * bS⁻¹ := by rw [((Commute.refl aS).zpow_left t).eq]; group
              _ = aS⁻¹ := hbaS
            exact congrArg Subtype.val h1
          dsimp [a']; split_ifs
          · exact hj'_aS
          · calc j' * aS.1⁻¹ * j'⁻¹ = (j' * aS.1 * j'⁻¹)⁻¹ := by group
            _ = aS.1⁻¹⁻¹ := by rw [hj'_aS]
        exact ⟨hH48, Q, L, i', j', c0, a', Op_normal (G := H) 2, hL_norm, hQ_card, hL_card, hQ_le_L,
          hi'Q, hj'Q, hi'_ord, hj'_ord, hi'2, hj'2, hj'i', hj'_not, hcos',
          hc0_in_L, hc0_ord, hci', hcj', ha'_notL, ha'_ord, ha'_sq, hj'_inv_a'⟩
  ·
    have hH2 : IsPGroup 2 H := by
      rw [IsPGroup.iff_card]
      have hpow2 : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro hn hdiv
          by_cases h1 : n = 1
          · exact ⟨0, h1⟩
          · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
            have hp2 : p = 2 := hdiv p hp hpn
            subst hp2
            rcases hpn with ⟨m, rfl⟩
            have hm_ne : m ≠ 0 := by omega
            have hm_lt : m < 2 * m := by omega
            obtain ⟨k, hk⟩ := ih m hm_lt hm_ne (fun q hq hqm => hdiv q hq (dvd_mul_of_dvd_right hqm 2))
            exact ⟨k + 1, by rw [hk, pow_succ']⟩
      rw [Nat.card_eq_fintype_card]
      exact hpow2 (Fintype.card H) Fintype.card_ne_zero fun p hp hpd =>
        (h23 p hp hpd).resolve_right (fun hp3 => h3 (hp3 ▸ hpd))
    rcases sr_2group_unique_involution_order hH2 hSR hz_ne1 hz2 huniq h4 with hC4 | hQ8 | hQ16
    · exact Or.inl hC4
    · exact Or.inr (Or.inl hQ8)
    · exact Or.inr (Or.inr (Or.inl hQ16))

end GK2313Solvable
