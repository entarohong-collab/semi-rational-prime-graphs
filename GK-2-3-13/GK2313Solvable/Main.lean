import GK2313Solvable.Elimination
import GK2313Solvable.Boundaries

/-!
# Main Theorems: the Graphs `(2 — 3 — 13)` and `[x*]` Are Not Realized by Finite Solvable
Semi-Rational Groups

This module reduces a minimal counterexample to the statement on `{2, 3}`-groups
`no_faithful_solvable_23_action_with_order39_rigidity` and states the main theorems:

1. `order39_rigidity_of_no_edge_2_13`: semi-rational elements of order 39.
2. `not_exists_solvable_semiRational_gk_2_3_13`: the graph `(s)` of Crispi–Debón–Pacifici–del
   Río–Vergani (`arXiv:2606.29037v3`) is not realized by a finite solvable semi-rational group.
3. `not_exists_solvable_usr_gk_2_3_13`: the same for uniformly semi-rational (USR) groups.
4. `not_exists_solvable_semiRational_nprime_xStar`: the N-prime graph `[x*]` of Jindal–Maheshwary
   (`arXiv:2607.18880v1`, Theorem 6.2) is not realized by a finite solvable semi-rational group.
5. `not_exists_solvable_usr_nprime_xStar`: the same for USR groups.
6. `exists_solvable_usr_gk_2_3_7`: the example `G_126` (`USR`, `Γ_GK = (2 - 3 - 7)`).
7. `exists_solvable_not_semiRational_gk_2_3_13`: the example `G_234` (solvable,
   `Γ_GK = (2 - 3 - 13)`, non-semi-rational).
-/

namespace GK2313Solvable

open scoped Classical
open Subgroup QuotientGroup

set_option maxHeartbeats 2000000

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma conj_pow {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ :=
  (map_pow (MulAut.conj g) x n).symm

private lemma conj_zpow {G : Type*} [Group G] (g x : G) (n : ℤ) :
    (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ :=
  (map_zpow (MulAut.conj g) x n).symm

private lemma conj_inv {G : Type*} [Group G] (g x : G) :
    (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ :=
  (map_inv (MulAut.conj g) x).symm

private lemma linearEquiv_one_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (v : V) : (1 : V ≃ₗ[R] V) v = v := rfl

private lemma exists_ne_one_of_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 1 := by
  by_contra hall; push Not at hall; exact h ((Subgroup.eq_bot_iff_forall H).mpr hall)

private lemma eq_pow2_mul_pow3_of_prime_dvd {m : ℕ} (hm : m ≠ 0)
    (h23 : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3) :
    m = 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) := by
  set a := m.factorization 2 with ha_def
  set b := m.factorization 3 with hb_def
  have hd2 : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have hd3 : 3 ^ b ∣ m := Nat.ordProj_dvd m 3
  have hd23 : 2 ^ a * 3 ^ b ∣ m :=
    ((by decide : Nat.Coprime 2 3).pow a b).mul_dvd_of_dvd_of_dvd hd2 hd3
  obtain ⟨k, hk⟩ := hd23
  have hk1 : k = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hne
    have hqm : q ∣ m := hk.symm ▸ dvd_mul_of_dvd_right hqk _
    rcases h23 q hq hqm with rfl | rfl
    · have h2p : 2 ^ (a + 1) ∣ m := by
        rw [pow_succ, hk]; exact mul_dvd_mul (dvd_mul_right (2 ^ a) (3 ^ b)) hqk
      have hle : a + 1 ≤ a := by
        rw [ha_def]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm).mp h2p
      omega
    · have h3p : 3 ^ (b + 1) ∣ m := by
        rw [pow_succ, hk]; exact mul_dvd_mul (dvd_mul_left (3 ^ b) (2 ^ a)) hqk
      have hle : b + 1 ≤ b := by
        rw [hb_def]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm).mp h3p
      omega
  rw [hk, hk1, mul_one]

/-! ## Section 1: Elementary Lifting & Coprime Action Helpers -/

/-- Lift an element of order `p` (prime) from `G ⧸ M` to an element of order `p` in `G`
whenever `p ∤ |M|`. -/
private lemma lift_prime_order_coprime {G : Type*} [Group G] [Fintype G]
    (M : Subgroup G) [M.Normal] {p : ℕ} (hp : p.Prime)
    (hcop : ¬ (p ∣ Fintype.card M)) {xbar : G ⧸ M} (hxbar : orderOf xbar = p) :
    ∃ x : G, QuotientGroup.mk' M x = xbar ∧ orderOf x = p := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M xbar
  have hgp_mem : g ^ p ∈ M := by
    rw [← mk'_eq_one_iff M, map_pow, hg, ← hxbar, pow_orderOf_eq_one]
  let m : ℕ := Fintype.card M
  have hgm : (g ^ p) ^ m = 1 := by
    have h1 : (⟨g ^ p, hgp_mem⟩ : M) ^ m = 1 := pow_card_eq_one
    exact congrArg Subtype.val h1
  have hcop_mp : Nat.Coprime m p :=
    (hp.coprime_iff_not_dvd.mpr hcop).symm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (m * d) % p = 1 % p := by
    refine ⟨((m : ZMod p)⁻¹).val, ?_⟩
    have hu : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime m p).mpr hcop_mp
    have hmul : (m : ZMod p) * ((m : ZMod p)⁻¹) = 1 := mul_inv_cancel₀ hu.ne_zero
    have hv := congrArg ZMod.val hmul
    have h1v : (1 : ZMod p).val = 1 % p := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_mul, ZMod.val_natCast, h1v] at hv
    simpa [Nat.mul_mod] using hv
  let x : G := g ^ (m * d)
  have hx_map : QuotientGroup.mk' M x = xbar := by
    change QuotientGroup.mk' M (g ^ (m * d)) = xbar
    rw [map_pow, hg, ← pow_mod_orderOf xbar (m * d), hxbar, hd, ← hxbar,
      pow_mod_orderOf xbar 1, pow_one]
  have hx_pow : x ^ p = 1 := by
    dsimp [x]
    calc (g ^ (m * d)) ^ p = ((g ^ p) ^ m) ^ d := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ = 1 := by rw [hgm, one_pow]
  have hd1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hx_pow
  have hd2 : p ∣ orderOf x := by rw [← hxbar, ← hx_map]; exact orderOf_map_dvd (QuotientGroup.mk' M) x
  exact ⟨x, hx_map, Nat.dvd_antisymm hd1 hd2⟩

/-- If `M ⊴ G` is a solvable `{2, 3}`-subgroup (`13 ∤ |M|`) and `¬ HasGKEdge G 2 13`, then
`¬ HasGKEdge (G ⧸ M) 2 13`. -/
private lemma no_edge_2_13_quotient {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G]
    (M : Subgroup G) [M.Normal] (hM_not13 : ¬ (13 ∣ Fintype.card M))
    (hno2_13 : ¬ HasGKEdge G 2 13) : ¬ HasGKEdge (G ⧸ M) 2 13 := by
  rintro ⟨_, qbar, hqbar⟩
  let xbar := qbar ^ 2
  let zbar := qbar ^ 13
  have hxbar_ord : orderOf xbar = 13 := by
    dsimp [xbar]; rw [orderOf_pow_of_dvd (by omega) (by rw [hqbar]; decide), hqbar]
  have hzbar_ord : orderOf zbar = 2 := by
    dsimp [zbar]; rw [orderOf_pow_of_dvd (by omega) (by rw [hqbar]; decide), hqbar]
  have hcomm_bar : xbar * zbar = zbar * xbar := by
    dsimp [xbar, zbar]; exact ((Commute.refl qbar).pow_pow 2 13).eq
  obtain ⟨x, hx_map, hx_ord⟩ := lift_prime_order_coprime M (by decide : Nat.Prime 13) hM_not13 hxbar_ord
  -- Form `K0 := (Subgroup.zpowers zbar).comap (mk' M) ≤ G` (`|K0| = 2 * |M|`, solvable, `13 ∤ |K0|`):
  let K0 : Subgroup G := (Subgroup.zpowers zbar).comap (QuotientGroup.mk' M)
  have hM_le_K0 : M ≤ K0 := fun m hm => by
    change QuotientGroup.mk' M m ∈ Subgroup.zpowers zbar
    rw [(mk'_eq_one_iff M m).mpr hm]; exact one_mem _
  have hK0_card : Fintype.card K0 = 2 * Fintype.card M := by
    let π0 : K0 →* Subgroup.zpowers zbar :=
      { toFun := fun k => ⟨QuotientGroup.mk' M k.1, k.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hπ0_surj : Function.Surjective π0 := by
      rintro ⟨y, hy⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y
      exact ⟨⟨g, by change QuotientGroup.mk' M g ∈ Subgroup.zpowers zbar; rw [hg]; exact hy⟩, Subtype.ext hg⟩
    have hker : Fintype.card π0.ker = Fintype.card M := by
      refine Fintype.card_congr
        { toFun := fun k => ⟨k.1.1, (mk'_eq_one_iff M k.1.1).mp (congrArg Subtype.val k.2)⟩
          invFun := fun m => ⟨⟨m.1, hM_le_K0 m.2⟩, Subtype.ext ((mk'_eq_one_iff M m.1).mpr m.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hq := QuotientGroup.quotientKerEquivOfSurjective π0 hπ0_surj
    have hm := Subgroup.card_mul_index π0.ker
    have hidx : π0.ker.index = 2 := by
      rw [Subgroup.index_eq_card]
      calc Nat.card (K0 ⧸ π0.ker) = Nat.card (Subgroup.zpowers zbar) := Nat.card_congr hq.toEquiv
      _ = 2 := by rw [Nat.card_zpowers, hzbar_ord]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hker, hidx] at hm
    omega
  let Q : Subgroup G := Subgroup.zpowers x
  have hQ_card : Fintype.card Q = 13 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx_ord]
  have hcop : Nat.Coprime (Fintype.card Q) (Fintype.card K0) := by
    rw [hQ_card, hK0_card]
    refine (by decide : Nat.Coprime 13 2).mul_right ?_
    exact (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hM_not13
  have hx_conj_K0 : ∀ (q : Q) (k : K0), q.1 * k.1 * q.1⁻¹ ∈ K0 ∧ q.1 * k.1 * q.1⁻¹ * k.1⁻¹ ∈ M := by
    intro q k
    rcases Subgroup.mem_zpowers_iff.mp q.2 with ⟨m, hm⟩
    rcases Subgroup.mem_zpowers_iff.mp k.2 with ⟨n, hn⟩
    have hqbar_comm : QuotientGroup.mk' M q.1 * QuotientGroup.mk' M k.1 =
        QuotientGroup.mk' M k.1 * QuotientGroup.mk' M q.1 := by
      have h1 : QuotientGroup.mk' M q.1 = xbar ^ m := by rw [← hm, map_zpow, hx_map]
      have h2 : QuotientGroup.mk' M k.1 = zbar ^ n := hn.symm
      rw [h1, h2]
      exact ((show Commute xbar zbar from hcomm_bar).zpow_left m |>.zpow_right n).eq
    have hmod1 : QuotientGroup.mk' M (q.1 * k.1 * q.1⁻¹ * k.1⁻¹) = 1 := by
      simp only [map_mul, map_inv, hqbar_comm]; group
    have hmemM : q.1 * k.1 * q.1⁻¹ * k.1⁻¹ ∈ M := (mk'_eq_one_iff M _).mp hmod1
    refine ⟨?_, hmemM⟩
    change QuotientGroup.mk' M (q.1 * k.1 * q.1⁻¹) ∈ Subgroup.zpowers zbar
    rw [map_mul, map_mul, map_inv, hqbar_comm, mul_inv_cancel_right]; exact k.2
  let M0 : Subgroup K0 := M.subgroupOf K0
  have hM0_norm : M0.Normal :=
    { conj_mem := fun a ha g => (inferInstance : M.Normal).conj_mem a.1 ha g.1 }
  let φ : Q →* MulAut K0 :=
    { toFun := fun q =>
        { toFun := fun k => ⟨q.1 * k.1 * q.1⁻¹, (hx_conj_K0 q k).1⟩
          invFun := fun k => ⟨q.1⁻¹ * k.1 * q.1, by
            have h := (hx_conj_K0 q⁻¹ k).1; simpa using h⟩
          left_inv := fun k => Subtype.ext (by group)
          right_inv := fun k => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change q.1 * (a.1 * b.1) * q.1⁻¹ = (q.1 * a.1 * q.1⁻¹) * (q.1 * b.1 * q.1⁻¹); group) }
      map_one' := by ext k; simp
      map_mul' := fun q1 q2 => by
        apply MulEquiv.ext; intro k; apply Subtype.ext
        change (q1.1 * q2.1) * k.1 * (q1.1 * q2.1)⁻¹ = q1.1 * (q2.1 * k.1 * q2.1⁻¹) * q1.1⁻¹; group }
  obtain ⟨t, ht_map⟩ := QuotientGroup.mk'_surjective M zbar
  have ht_K0 : t ∈ K0 := by change QuotientGroup.mk' M t ∈ Subgroup.zpowers zbar; rw [ht_map]; exact Subgroup.mem_zpowers zbar
  obtain ⟨t0, ht0_fix, ht0_mod⟩ :=
    coprime_fixed_lift_solvable (Fintype.card M0) K0 M0 rfl hcop φ
      (fun q n hn => (inferInstance : M.Normal).conj_mem n.1 hn q.1)
      ⟨t, ht_K0⟩ (fun q => (hx_conj_K0 q ⟨t, ht_K0⟩).2)
  have ht0_map : QuotientGroup.mk' M t0.1 = zbar := by
    have h1 : QuotientGroup.mk' M (t0.1 * t⁻¹) = 1 := (mk'_eq_one_iff M _).mpr ht0_mod
    rw [map_mul, map_inv, ht_map] at h1
    exact eq_of_mul_inv_eq_one h1
  have h2_dvd : 2 ∣ orderOf t0.1 := by
    rw [← hzbar_ord, ← ht0_map]; exact orderOf_map_dvd (QuotientGroup.mk' M) t0.1
  let z0 : G := t0.1 ^ (orderOf t0.1 / 2)
  have hz0_ord : orderOf z0 = 2 := by
    dsimp [z0]
    have hpos : 0 < orderOf t0.1 := orderOf_pos t0.1
    have hge2 : 2 ≤ orderOf t0.1 := Nat.le_of_dvd hpos h2_dvd
    rw [orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd h2_dvd), Nat.div_div_self h2_dvd (by omega)]
  have hcomm_xz0 : Commute z0 x := by
    have hx_t0 : x * t0.1 = t0.1 * x := by
      have h := congrArg Subtype.val (ht0_fix ⟨x, Subgroup.mem_zpowers x⟩)
      change x * t0.1 * x⁻¹ = t0.1 at h
      calc x * t0.1 = (x * t0.1 * x⁻¹) * x := by group
      _ = t0.1 * x := by rw [h]
    exact (Commute.symm hx_t0).pow_left _
  exact hno2_13 ⟨by decide, z0 * x, by
    rw [hcomm_xz0.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz0_ord, hx_ord]; decide),
      hz0_ord, hx_ord]⟩

/-- If an automorphism `σ` of a finite abelian `p`-group `K` has order coprime to `p` and fixes
`Ω_1(K) = {x ∈ K | x^p = 1}` pointwise, then `σ = id` on all of `K`. -/
private lemma coprime_aut_trivial_of_omega1_abelian {K : Type*} [CommGroup K] [Fintype K]
    {p : ℕ} [_hp : Fact p.Prime] (hK : IsPGroup p K)
    (σ : MulAut K) {m : ℕ} (hm_cop : Nat.Coprime m p) (hσm : ∀ x : K, (σ ^ m) x = x)
    (hΩ1 : ∀ x : K, x ^ p = 1 → σ x = x) : ∀ x : K, σ x = x := by
  -- Induct on `r` where `orderOf x = p ^ r`:
  suffices h : ∀ r : ℕ, ∀ x : K, x ^ (p ^ r) = 1 → σ x = x by
    intro x; obtain ⟨r, hr⟩ := hK x; exact h r x hr
  intro r
  induction r with
  | zero =>
    intro x hx; rw [pow_zero, pow_one] at hx; rw [hx, map_one]
  | succ r ih =>
    intro x hx
    have hxp_fix : σ (x ^ p) = x ^ p := ih (x ^ p) (by rwa [← pow_mul, ← pow_succ'])
    let d : K := σ x * x⁻¹
    have hdp : d ^ p = 1 := by
      dsimp [d]; rw [mul_pow, inv_pow, ← map_pow, hxp_fix, mul_inv_cancel]
    have hσd : σ d = d := hΩ1 d hdp
    have hiter : ∀ n : ℕ, (σ ^ n) x = x * d ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        calc (σ ^ (n + 1)) x = σ ((σ ^ n) x) := by rw [pow_succ', MulAut.mul_apply]
        _ = σ (x * d ^ n) := by rw [ihn]
        _ = σ x * d ^ n := by rw [map_mul, map_pow, hσd]
        _ = (x * d) * d ^ n := by dsimp [d]; rw [mul_comm (σ x) x⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = x * d ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
    have hdm : d ^ m = 1 := by
      have h1 := (hσm x).symm.trans (hiter m)
      exact mul_left_cancel (h1.symm.trans (mul_one x).symm)
    have hd1 : d = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hm_cop (orderOf_dvd_of_pow_eq_one hdm) (orderOf_dvd_of_pow_eq_one hdp))
    exact eq_of_mul_inv_eq_one hd1

/-- In a finite group `G` with `¬ HasGKEdge G 2 13` and normal `13`-subgroup `K ⊴ G` satisfying
`C_G(K) ≤ K`, if `2 ∣ |G|` then `K` is abelian, `H = G ⧸ K` has a unique involution `z` (which
inverts `K`), and `13 ∤ |H|`. -/
private lemma op13_abelian_unique_involution_and_not13 {G : Type*} [Group G] [Fintype G]
    (h2_dvd : 2 ∣ Fintype.card G) (hno2_13 : ¬ HasGKEdge G 2 13)
    (K : Subgroup G) [K.Normal] (hK : IsPGroup 13 K)
    (hCK : Subgroup.centralizer (K : Set G) ≤ K) :
    (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) ∧
    (∃ z0 : G, orderOf z0 = 2 ∧ (∀ k ∈ K, z0 * k * z0⁻¹ = k⁻¹) ∧
      (∀ q : G ⧸ K, q ^ 2 = 1 → q = 1 ∨ q = QuotientGroup.mk' K z0)) ∧
    ¬ (13 ∣ Fintype.card (G ⧸ K)) := by
  have hK_odd : ¬ (2 ∣ Fintype.card K) := by
    obtain ⟨r, hr⟩ := hK.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
    intro hd; exact (by decide : ¬ (2 ∣ 13)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd)
  have h2_H : 2 ∣ Fintype.card (G ⧸ K) := by
    have hm := Subgroup.card_mul_index K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    have h2' : 2 ∣ Fintype.card K * Fintype.card (G ⧸ K) := by
      have : Fintype.card (G ⧸ K) = K.index := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [this, hm]; exact h2_dvd
    exact ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hK_odd).dvd_of_dvd_mul_left h2'
  obtain ⟨z_bar, hz_bar_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_H
  have hinv_act : ∀ q : G, orderOf q = 2 →
      (∀ k ∈ K, q * k * q⁻¹ = k⁻¹) ∧ (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) := by
    intro q hq2
    let σ : MulAut K :=
      { toFun := fun k => ⟨q * k.1 * q⁻¹, (inferInstance : K.Normal).conj_mem k.1 k.2 q⟩
        invFun := fun k => ⟨q⁻¹ * k.1 * q, by
          have h := (inferInstance : K.Normal).conj_mem k.1 k.2 q⁻¹; rwa [inv_inv] at h⟩
        left_inv := fun k => Subtype.ext (by group)
        right_inv := fun k => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change q * (a.1 * b.1) * q⁻¹ = (q * a.1 * q⁻¹) * (q * b.1 * q⁻¹); group) }
    have hσ2 : ∀ k : K, σ (σ k) = k := fun k => Subtype.ext (by
      change q * (q * k.1 * q⁻¹) * q⁻¹ = k.1
      have hqsq : q ^ 2 = 1 := hq2 ▸ pow_orderOf_eq_one q
      have hqinv : q⁻¹ = q := eq_inv_of_mul_eq_one_left (by rwa [← sq]) |>.symm
      rw [hqinv]; calc q * (q * k.1 * q) * q = q ^ 2 * k.1 * q ^ 2 := by rw [sq]; group
      _ = k.1 := by rw [hqsq, one_mul, mul_one])
    have hfpf : ∀ k : K, σ k = k → k = 1 := fun k hk => by
      by_contra hk_ne1
      obtain ⟨r, hr⟩ := hK k
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hr) with ⟨e, _, he⟩
      have he_pos : 1 ≤ e := by
        by_contra h0; push Not at h0; have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he; exact hk_ne1 (orderOf_eq_one_iff.mp he)
      let x : G := k.1 ^ (13 ^ (e - 1))
      have hx13 : orderOf x = 13 := by
        dsimp [x]
        have hord_k : orderOf k.1 = 13 ^ e := (Subgroup.orderOf_mk k.1 k.2).symm.trans he
        rw [orderOf_pow_of_dvd (by positivity) (by rw [hord_k]; exact Nat.pow_dvd_pow 13 (by omega)), hord_k,
          show 13 ^ e = 13 ^ (e - 1) * 13 by rw [← pow_succ, Nat.sub_add_cancel he_pos],
          Nat.mul_div_cancel_left 13 (by positivity)]
      have hcomm : Commute q x := by
        have hqk : q * k.1 = k.1 * q := by
          have h1 : q * k.1 * q⁻¹ = k.1 := congrArg Subtype.val hk
          calc q * k.1 = (q * k.1 * q⁻¹) * q := by group
          _ = k.1 * q := by rw [h1]
        exact (show Commute q k.1 from hqk).pow_right _
      exact hno2_13 ⟨by decide, q * x, by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hq2, hx13]; decide), hq2, hx13]⟩
    obtain ⟨hinv, hcomm⟩ := fpf_involution_abelian_and_inverts σ hσ2 hfpf
    exact ⟨fun k hk => congrArg Subtype.val (hinv ⟨k, hk⟩),
           fun a ha b hb => congrArg Subtype.val (hcomm ⟨a, ha⟩ ⟨b, hb⟩)⟩
  obtain ⟨z0, hz0_map, hz0_ord⟩ := lift_prime_order_coprime K (by decide : Nat.Prime 2) hK_odd hz_bar_ord
  obtain ⟨hz0_inv, hK_ab⟩ := hinv_act z0 hz0_ord
  have huniq : ∀ q : G ⧸ K, q ^ 2 = 1 → q = 1 ∨ q = QuotientGroup.mk' K z0 := by
    intro q hq2
    by_cases h1 : q = 1
    · exact Or.inl h1
    · right
      have hq_ord : orderOf q = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hq2) with ha | hb
        · exact absurd (orderOf_eq_one_iff.mp ha) h1
        · exact hb
      obtain ⟨q0, hq0_map, hq0_ord⟩ := lift_prime_order_coprime K (by decide : Nat.Prime 2) hK_odd hq_ord
      obtain ⟨hq0_inv, _⟩ := hinv_act q0 hq0_ord
      have hmemK : q0 * z0⁻¹ ∈ K := hCK (by
        rw [Subgroup.mem_centralizer_iff]; intro k hk
        have hz0inv : z0⁻¹ = z0 := (eq_inv_of_mul_eq_one_left (by rw [← sq, ← hz0_ord, pow_orderOf_eq_one])).symm
        have h1' : (q0 * z0⁻¹) * k * (q0 * z0⁻¹)⁻¹ = k := by
          calc (q0 * z0⁻¹) * k * (q0 * z0⁻¹)⁻¹ = q0 * (z0⁻¹ * k * z0) * q0⁻¹ := by group
          _ = q0 * (z0 * k * z0⁻¹) * q0⁻¹ := by rw [hz0inv]
          _ = q0 * k⁻¹ * q0⁻¹ := by rw [hz0_inv k hk]
          _ = (q0 * k * q0⁻¹)⁻¹ := by group
          _ = k := by rw [hq0_inv k hk, inv_inv]
        calc k * (q0 * z0⁻¹) = ((q0 * z0⁻¹) * k * (q0 * z0⁻¹)⁻¹) * (q0 * z0⁻¹) := by rw [h1']
        _ = (q0 * z0⁻¹) * k := by group)
      have h1' : QuotientGroup.mk' K (q0 * z0⁻¹) = 1 := (mk'_eq_one_iff K _).mpr hmemK
      rw [map_mul, map_inv, hq0_map] at h1'
      exact eq_of_mul_inv_eq_one h1'
  have hnot13_H : ¬ (13 ∣ Fintype.card (G ⧸ K)) := by
    let Cz : Subgroup G := Subgroup.centralizer ({z0} : Set G)
    have h13_not_Cz : ¬ (13 ∣ Fintype.card Cz) := by
      intro hd13
      obtain ⟨x, hx13⟩ := exists_prime_orderOf_dvd_card 13 hd13
      have hx_ordG : orderOf x.1 = 13 := (Subgroup.orderOf_mk x.1 x.2).symm.trans hx13
      have hcomm : Commute z0 x.1 := x.2 z0 (Set.mem_singleton z0)
      exact hno2_13 ⟨by decide, z0 * x.1, by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz0_ord, hx_ordG]; decide),
          hz0_ord, hx_ordG]⟩
    have hsurj : Function.Surjective ((QuotientGroup.mk' K).comp Cz.subtype) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      have hconj_eq : QuotientGroup.mk' K (g * z0 * g⁻¹) = QuotientGroup.mk' K z0 := by
        have hsq : (QuotientGroup.mk' K (g * z0 * g⁻¹)) ^ 2 = 1 := by
          rw [← map_pow, sq, show g * z0 * g⁻¹ * (g * z0 * g⁻¹) = g * z0 ^ 2 * g⁻¹ by rw [sq]; group,
            ← hz0_ord, pow_orderOf_eq_one, mul_one, mul_inv_cancel, map_one]
        have hne1 : QuotientGroup.mk' K (g * z0 * g⁻¹) ≠ 1 := fun h1 => by
          have hzK : z0 ∈ K := by
            have hmem : g * z0 * g⁻¹ ∈ K := (mk'_eq_one_iff K _).mp h1
            have h1 := (inferInstance : K.Normal).conj_mem _ hmem g⁻¹
            have h2 : g⁻¹ * (g * z0 * g⁻¹) * (g⁻¹)⁻¹ = z0 := by group
            rwa [h2] at h1
          have h2 : 2 ∣ Fintype.card K := by
            rw [← hz0_ord, ← Subgroup.orderOf_mk z0 hzK]; exact orderOf_dvd_card
          exact hK_odd h2
        exact (huniq _ hsq).resolve_left hne1
      have hk'K : g * z0 * g⁻¹ * z0⁻¹ ∈ K :=
        (mk'_eq_one_iff K _).mp (by rw [map_mul, map_inv, hconj_eq, mul_inv_cancel])
      obtain ⟨r, hr⟩ := hK ⟨g * z0 * g⁻¹ * z0⁻¹, hk'K⟩
      let k' : G := g * z0 * g⁻¹ * z0⁻¹
      have hk'_pow : k' ^ (13 ^ r) = 1 := congrArg Subtype.val hr
      have h13r_odd : Odd (13 ^ r) := Odd.pow (by decide : Odd 13)
      rcases h13r_odd with ⟨t, ht⟩
      let k : G := k' ^ (t + 1)
      have hkK : k ∈ K := pow_mem hk'K (t + 1)
      have hk2 : k ^ 2 = k' := by
        dsimp [k]
        rw [← pow_mul, show (t + 1) * 2 = (2 * t + 1) + 1 by omega, ← ht, pow_add, hk'_pow, one_mul, pow_one]
      have hkg_Cz : k⁻¹ * g ∈ Cz := by
        rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
        have hkz0 : k * z0 * k⁻¹ = k ^ 2 * z0 := by
          have h1 : z0 * k⁻¹ * z0⁻¹ = k := by
            have h2 := hz0_inv k hkK; calc z0 * k⁻¹ * z0⁻¹ = (z0 * k * z0⁻¹)⁻¹ := by group
            _ = k := by rw [h2, inv_inv]
          calc k * z0 * k⁻¹ = k * (z0 * k⁻¹ * z0⁻¹) * z0 := by group
          _ = k * k * z0 := by rw [h1]
          _ = k ^ 2 * z0 := by rw [sq]
        have hgz : g * z0 * g⁻¹ = k ^ 2 * z0 := by rw [hk2]; dsimp [k']; group
        have hcomm : (k⁻¹ * g) * z0 * (k⁻¹ * g)⁻¹ = z0 := by
          calc (k⁻¹ * g) * z0 * (k⁻¹ * g)⁻¹ = k⁻¹ * (g * z0 * g⁻¹) * k := by group
          _ = k⁻¹ * (k * z0 * k⁻¹) * k := by rw [hgz, ← hkz0]
          _ = z0 := by group
        calc z0 * (k⁻¹ * g) = ((k⁻¹ * g) * z0 * (k⁻¹ * g)⁻¹) * (k⁻¹ * g) := by rw [hcomm]
        _ = (k⁻¹ * g) * z0 := by group
      refine ⟨⟨k⁻¹ * g, hkg_Cz⟩, ?_⟩
      change QuotientGroup.mk' K (k⁻¹ * g) = QuotientGroup.mk' K g
      rw [map_mul, (mk'_eq_one_iff K k⁻¹).mpr (K.inv_mem hkK), one_mul]
    intro hd13
    let f := (QuotientGroup.mk' K).comp Cz.subtype
    have hq := QuotientGroup.quotientKerEquivOfSurjective f hsurj
    have hm := Subgroup.card_mul_index f.ker
    have hidx : f.ker.index = Fintype.card (G ⧸ K) := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]; exact Nat.card_congr hq.toEquiv
    have hd_Cz : Fintype.card (G ⧸ K) ∣ Fintype.card Cz := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hidx] at hm
      exact ⟨Fintype.card f.ker, by rw [mul_comm]; exact hm.symm⟩
    exact h13_not_Cz (dvd_trans hd13 hd_Cz)
  exact ⟨hK_ab, ⟨z0, hz0_ord, hz0_inv, huniq⟩, hnot13_H⟩

/-! ## Section 2: The Induction -/

/-- **Main Strong Induction Theorem**:
No finite solvable semi-rational group of cardinality `n` realizes `Γ_GK(G) = (2 - 3 - 13)`. -/
private theorem no_solvable_counterexample_of_card.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G] [Group.IsSolvable G],
      Fintype.card G = n → IsSemiRational G → ¬ HasGKGraph_2_3_13 G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcardG hSR hGK
    rcases hGK with ⟨hspec, hedge23, hedge3_13, hno2_13⟩
    have h2_mem : 2 ∈ PrimeSpectrum G := by rw [hspec]; simp
    have h3_mem : 3 ∈ PrimeSpectrum G := by rw [hspec]; simp
    have h13_mem : 13 ∈ PrimeSpectrum G := by rw [hspec]; simp
    have h2_dvd : 2 ∣ Fintype.card G := h2_mem.2
    have h3_dvd : 3 ∣ Fintype.card G := h3_mem.2
    have h13_dvd : 13 ∣ Fintype.card G := h13_mem.2
    have hspec_only : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p = 2 ∨ p = 3 ∨ p = 13 := by
      intro p hp hpd
      have hmem : p ∈ ({2, 3, 13} : Set ℕ) := hspec ▸ ⟨hp, hpd⟩
      simpa using hmem
    obtain ⟨_, z39, hz39⟩ := hedge3_13
    have hO2_bot : Op G 2 = ⊥ := by
      by_contra hO2_ne
      obtain ⟨p, hp, hp_dvd, M, hM_norm, hM_le, hM_ne, _, hM_pg, _, _⟩ :=
        exists_minimal_normal_elemAbelian_le_of_solvable (Op G 2) hO2_ne
      have hp2 : p = 2 := by
        obtain ⟨k, hk⟩ := (Op_isPGroup (G := G) 2).exists_card_eq
        rw [Nat.card_eq_fintype_card] at hk; rw [hk] at hp_dvd
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_dvd)
      subst hp2
      have hM_not13 : ¬ (13 ∣ Fintype.card M) := by
        obtain ⟨k, hk⟩ := hM_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hk; rw [hk]
        intro h13; exact (by decide : ¬ (13 ∣ 2)) ((by decide : Nat.Prime 13).dvd_of_dvd_pow h13)
      have : M.Normal := hM_norm
      let Gbar := G ⧸ M
      have hGbar_lt : Fintype.card Gbar < n := by
        have hm := Subgroup.card_mul_index M
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardG] at hm
        have hM_gt1 : 1 < Fintype.card M := by
          by_contra hle; push Not at hle
          have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp hle
          exact hM_ne ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
            congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1))
        have hidx_pos : 0 < Fintype.card Gbar := Fintype.card_pos
        have hidx_eq : M.index = Fintype.card Gbar := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
        rw [hidx_eq] at hm; nlinarith
      have hSR_bar : IsSemiRational Gbar := hSR.quotient M
      have hno2_13_bar : ¬ HasGKEdge Gbar 2 13 := no_edge_2_13_quotient M hM_not13 hno2_13
      have hz39_bar : orderOf (QuotientGroup.mk' M z39) = 39 := by
        have hd1 : orderOf (QuotientGroup.mk' M z39) ∣ 39 := by
          rw [show (39 : ℕ) = 3 * 13 by rfl, ← hz39]; exact orderOf_map_dvd (QuotientGroup.mk' M) z39
        have hm_pow : z39 ^ orderOf (QuotientGroup.mk' M z39) ∈ M :=
          (mk'_eq_one_iff M _).mp (by rw [map_pow, pow_orderOf_eq_one])
        obtain ⟨k, hk⟩ := hM_pg ⟨z39 ^ orderOf (QuotientGroup.mk' M z39), hm_pow⟩
        have hpow : z39 ^ (orderOf (QuotientGroup.mk' M z39) * 2 ^ k) = 1 := by
          rw [pow_mul]; exact congrArg Subtype.val hk
        have hd2 : 39 ∣ orderOf (QuotientGroup.mk' M z39) * 2 ^ k := by
          rw [show (39 : ℕ) = 3 * 13 by rfl, ← hz39]; exact orderOf_dvd_of_pow_eq_one hpow
        have hd2' : 39 ∣ orderOf (QuotientGroup.mk' M z39) :=
          ((by decide : Nat.Coprime 39 2).pow_right k).dvd_of_dvd_mul_right hd2
        exact Nat.dvd_antisymm hd1 hd2'
      have hedge3_13_bar : HasGKEdge Gbar 3 13 := ⟨by decide, QuotientGroup.mk' M z39, hz39_bar⟩
      have hx13_bar : orderOf ((QuotientGroup.mk' M z39) ^ 3) = 13 := by
        rw [orderOf_pow_of_dvd (by omega) (by rw [hz39_bar]; decide), hz39_bar]
      have hedge23_bar : HasGKEdge Gbar 2 3 :=
        hasGKEdge_2_3_of_order13_semiRational hx13_bar (hSR_bar _)
      have hspec_bar : PrimeSpectrum Gbar = {2, 3, 13} := by
        ext q; simp only [PrimeSpectrum, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hq, hqd⟩
          have hdG : Fintype.card Gbar ∣ Fintype.card G := by
            have hm := Subgroup.card_mul_index M
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hm
            exact ⟨Fintype.card M, by rw [mul_comm, hm]⟩
          exact hspec_only q hq (dvd_trans hqd hdG)
        · rintro (rfl | rfl | rfl)
          · refine ⟨by decide, ?_⟩
            rcases hedge23_bar with ⟨_, g6, hg6⟩
            exact dvd_trans (by decide : 2 ∣ 6) (by rw [show (6 : ℕ) = 2 * 3 by rfl, ← hg6]; exact orderOf_dvd_card)
          · refine ⟨by decide, ?_⟩
            exact dvd_trans (by decide : 3 ∣ 39) (hz39_bar ▸ orderOf_dvd_card)
          · refine ⟨by decide, ?_⟩
            exact dvd_trans (by decide : 13 ∣ 39) (hz39_bar ▸ orderOf_dvd_card)
      exact ih (Fintype.card Gbar) hGbar_lt Gbar rfl hSR_bar
        ⟨hspec_bar, hedge23_bar, hedge3_13_bar, hno2_13_bar⟩
    have hO3_bot : Op G 3 = ⊥ := by
      by_contra hO3_ne
      obtain ⟨p, hp, hp_dvd, U, hU_norm, hU_le, hU_ne, hU_min, hU_pg, hU_comm, hU_exp⟩ :=
        exists_minimal_normal_elemAbelian_le_of_solvable (Op G 3) hO3_ne
      have hp3 : p = 3 := by
        obtain ⟨k, hk⟩ := (Op_isPGroup (G := G) 3).exists_card_eq
        rw [Nat.card_eq_fintype_card] at hk; rw [hk] at hp_dvd
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hp_dvd)
      subst hp3
      have hU_not13 : ¬ (13 ∣ Fintype.card U) := by
        obtain ⟨k, hk⟩ := hU_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hk; rw [hk]
        intro h13; exact (by decide : ¬ (13 ∣ 3)) ((by decide : Nat.Prime 13).dvd_of_dvd_pow h13)
      have : U.Normal := hU_norm
      let Gbar := G ⧸ U
      let πU := QuotientGroup.mk' U
      have hGbar_lt : Fintype.card Gbar < n := by
        have hm := Subgroup.card_mul_index U
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardG] at hm
        have hU_gt1 : 1 < Fintype.card U := by
          by_contra hle; push Not at hle
          have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hle
          exact hU_ne ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
            congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U) 1))
        have hidx_pos : 0 < Fintype.card Gbar := Fintype.card_pos
        have hidx_eq : U.index = Fintype.card Gbar := by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
        rw [hidx_eq] at hm; nlinarith
      have hSR_bar : IsSemiRational Gbar := hSR.quotient U
      have hno2_13_bar : ¬ HasGKEdge Gbar 2 13 := no_edge_2_13_quotient U hU_not13 hno2_13
      let x13 := z39 ^ 3
      have hx13_ord : orderOf x13 = 13 := by
        dsimp [x13]; rw [orderOf_pow_of_dvd (by omega) (by rw [hz39]; decide), hz39]
      have hx13_bar_ord : orderOf (πU x13) = 13 := by
        have hd1 : orderOf (πU x13) ∣ 13 := by rw [← hx13_ord]; exact orderOf_map_dvd πU x13
        have hne1 : πU x13 ≠ 1 := fun h1 => by
          have hxU : x13 ∈ U := (mk'_eq_one_iff U x13).mp h1
          have hd : 13 ∣ Fintype.card U := by rw [← hx13_ord, ← Subgroup.orderOf_mk x13 hxU]; exact orderOf_dvd_card
          exact hU_not13 hd
        rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd1 with h1 | h13
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h13
      have hedge23_bar : HasGKEdge Gbar 2 3 :=
        hasGKEdge_2_3_of_order13_semiRational hx13_bar_ord (hSR_bar _)
      have hspec_bar : PrimeSpectrum Gbar = {2, 3, 13} := by
        ext q; simp only [PrimeSpectrum, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hq, hqd⟩
          have hdG : Fintype.card Gbar ∣ Fintype.card G := by
            have hm := Subgroup.card_mul_index U
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hm
            exact ⟨Fintype.card U, by rw [mul_comm, hm]⟩
          exact hspec_only q hq (dvd_trans hqd hdG)
        · rintro (rfl | rfl | rfl)
          · refine ⟨by decide, ?_⟩
            rcases hedge23_bar with ⟨_, g6, hg6⟩
            exact dvd_trans (by decide : 2 ∣ 6) (by rw [show (6 : ℕ) = 2 * 3 by rfl, ← hg6]; exact orderOf_dvd_card)
          · refine ⟨by decide, ?_⟩
            rcases hedge23_bar with ⟨_, g6, hg6⟩
            exact dvd_trans (by decide : 3 ∣ 6) (by rw [show (6 : ℕ) = 2 * 3 by rfl, ← hg6]; exact orderOf_dvd_card)
          · exact ⟨by decide, hx13_bar_ord ▸ orderOf_dvd_card⟩
      have h2_bar : 2 ∣ Fintype.card Gbar := (by rw [hspec_bar]; simp : 2 ∈ PrimeSpectrum Gbar).2
      have h3_bar : 3 ∣ Fintype.card Gbar := (by rw [hspec_bar]; simp : 3 ∈ PrimeSpectrum Gbar).2
      have h13_bar : 13 ∣ Fintype.card Gbar := (by rw [hspec_bar]; simp : 13 ∈ PrimeSpectrum Gbar).2
      have hno3_13_bar : ¬ HasGKEdge Gbar 3 13 := fun hedge3_13_bar =>
        ih (Fintype.card Gbar) hGbar_lt Gbar rfl hSR_bar
          ⟨hspec_bar, hedge23_bar, hedge3_13_bar, hno2_13_bar⟩
      obtain ⟨_, _, _, _, ⟨g12, _, _, hg12_x⟩⟩ := order39_rigidity hno2_13 hz39 (hSR z39)
      have hg12_bar_12 : 12 ∣ orderOf (πU g12) := by
        have hconj : πU g12 * πU x13 * (πU g12)⁻¹ = (πU x13) ^ 2 := by
          have h := congrArg πU hg12_x; simpa [x13, map_mul, map_inv, map_pow] using h
        have hi := conj_pow_iterate hconj (orderOf (πU g12))
        rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hi
        have hmod : 1 % 13 = 2 ^ orderOf (πU g12) % 13 := by
          have hm := pow_inj_mod.mp ((pow_one _).trans hi); rwa [hx13_bar_ord] at hm
        have hpow12 : ∀ r : ℕ, 2 ^ (12 * r) % 13 = 1 := by
          intro r; induction r with
          | zero => decide
          | succ r ihr => rw [show 12 * (r + 1) = 12 + 12 * r by omega, pow_add, Nat.mul_mod, ihr]; decide
        have hdiv : orderOf (πU g12) % 12 = 0 := by
          have heq := (Nat.div_add_mod (orderOf (πU g12)) 12).symm
          rw [heq, pow_add, Nat.mul_mod, hpow12 (orderOf (πU g12) / 12)] at hmod
          have hlt := Nat.mod_lt (orderOf (πU g12)) (by omega : 0 < 12)
          interval_cases h : orderOf (πU g12) % 12 <;> norm_num [h] at hmod; rfl
        exact Nat.dvd_of_mod_eq_zero hdiv
      by_cases hO13_bot : Op Gbar 13 = ⊥
      · -- =====================================================================
        let Nbar := O_coprime Gbar 13
        have : Nbar.Normal := O_coprime_normal 13
        have hNbar_not13 : ¬ (13 ∣ Fintype.card Nbar) := by
          have hcop := O_coprime_coprime (G := Gbar) 13
          rw [Nat.card_eq_fintype_card] at hcop
          exact fun hd => (by decide : ¬ (13 ∣ 1)) (Nat.dvd_gcd hd (dvd_refl 13) |>.trans (by rw [hcop]))
        have hNbar_ne : Nbar ≠ ⊥ := by
          intro hbot
          have hGbar_ne : (⊤ : Subgroup Gbar) ≠ ⊥ := by
            intro ht; have hsub : Subsingleton Gbar := ⟨fun a b => by
              have ha : a ∈ (⊥ : Subgroup Gbar) := ht ▸ Subgroup.mem_top a
              have hb : b ∈ (⊥ : Subgroup Gbar) := ht ▸ Subgroup.mem_top b
              rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩
            have hc := Fintype.card_le_one_iff_subsingleton.mpr hsub
            have := Nat.le_of_dvd Fintype.card_pos h13_bar; omega
          obtain ⟨q, hq, _, Mbar, hMbar_norm, _, hMbar_ne, _, hMbar_pg, _, _⟩ :=
            exists_minimal_normal_elemAbelian_le_of_solvable (⊤ : Subgroup Gbar) hGbar_ne
          have : Fact q.Prime := ⟨hq⟩
          by_cases hq13 : q = 13
          · subst hq13
            have hle : Mbar ≤ Op Gbar 13 := le_Op hMbar_norm hMbar_pg
            rw [hO13_bot] at hle; exact hMbar_ne (le_bot_iff.mp hle)
          · have hcop : Nat.Coprime (Nat.card Mbar) 13 := by
              obtain ⟨r, hr⟩ := hMbar_pg.exists_card_eq; rw [hr]
              exact ((hq.coprime_iff_not_dvd.mpr fun hd =>
                hq13 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp hd)).pow_left r)
            have hle : Mbar ≤ Nbar := le_O_coprime hMbar_norm hcop
            rw [hbot] at hle; exact hMbar_ne (le_bot_iff.mp hle)
        let G2 := Gbar ⧸ Nbar
        have hO_cop_bot : O_coprime G2 13 = ⊥ := O_coprime_quotient_eq_bot 13
        have hother_G2 : ∀ q : ℕ, q.Prime → q ≠ 13 → Op G2 q = ⊥ := by
          intro q hq hq13
          have : Fact q.Prime := ⟨hq⟩
          have hcop : Nat.Coprime (Nat.card (Op G2 q)) 13 := by
            obtain ⟨r, hr⟩ := (Op_isPGroup (G := G2) q).exists_card_eq; rw [hr]
            exact (hq.coprime_iff_not_dvd.mpr fun hd =>
              hq13 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp hd)).pow_left r
          have hle : Op G2 q ≤ O_coprime G2 13 := le_O_coprime (Op_normal q) hcop
          rw [hO_cop_bot] at hle; exact le_bot_iff.mp hle
        let P2 := Op G2 13
        have : P2.Normal := Op_normal 13
        have hP2_pg : IsPGroup 13 P2 := Op_isPGroup 13
        have hCP2 : Subgroup.centralizer (P2 : Set G2) ≤ P2 :=
          centralizer_Op_le_of_solvable (q := 13) hother_G2
        let Lbar : Subgroup Gbar := P2.comap (QuotientGroup.mk' Nbar)
        obtain ⟨q, hq, _, Mbar, hMbar_norm, hMbar_le, hMbar_ne, _, hMbar_pg, hMbar_comm, hMbar_exp⟩ :=
          exists_minimal_normal_elemAbelian_le_of_solvable Nbar hNbar_ne
        have hq_ne13 : q ≠ 13 := fun hq13 => by
          subst hq13
          have hd : 13 ∣ Fintype.card Nbar := by
            have hcard_M : 13 ∣ Fintype.card Mbar := by
              obtain ⟨r, hr⟩ := hMbar_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr
              have hr_pos : 1 ≤ r := by
                by_contra h0; push Not at h0; have : r = 0 := by omega
                rw [this, pow_zero] at hr
                have hsub : Subsingleton Mbar := Fintype.card_le_one_iff_subsingleton.mp (by omega)
                exact hMbar_ne ((Subgroup.eq_bot_iff_forall _).mpr fun x hx =>
                  congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Mbar) 1))
              rw [hr]; exact dvd_pow_self 13 (by omega)
            have hd_sub : Nat.card (Mbar.subgroupOf Nbar) ∣ Nat.card Nbar := Subgroup.card_subgroup_dvd_card _
            have heq : Nat.card (Mbar.subgroupOf Nbar) = Fintype.card Mbar := by
              rw [← Nat.card_eq_fintype_card]
              exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hMbar_le x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
            rw [heq, Nat.card_eq_fintype_card] at hd_sub; exact dvd_trans hcard_M hd_sub
          exact hNbar_not13 hd
        have hP2_cyc : ∃ p0 : P2, Subgroup.zpowers p0 = ⊤ := by
          obtain ⟨S13⟩ := Sylow.nonempty (p := 13) (G := Lbar)
          let fS : S13 →* P2 :=
            { toFun := fun s => ⟨QuotientGroup.mk' Nbar s.1.1, s.1.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
          have hfS_inj : Function.Injective fS := by
            rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
            intro s hs
            have hsN : s.1.1 ∈ Nbar := (mk'_eq_one_iff Nbar s.1.1).mp (congrArg Subtype.val hs)
            obtain ⟨r, hr⟩ := S13.isPGroup' s
            have hd1 : orderOf s ∣ 13 ^ r := orderOf_dvd_of_pow_eq_one hr
            have hd2 : orderOf s ∣ Fintype.card Nbar := by
              have hord_eq : orderOf s = orderOf (⟨s.1.1, hsN⟩ : Nbar) := by
                have h1 : orderOf s = orderOf s.1 := Subgroup.orderOf_mk s.1 s.2
                have h2 : orderOf s.1 = orderOf s.1.1 := Subgroup.orderOf_mk s.1.1 s.1.2
                have h3 : orderOf (⟨s.1.1, hsN⟩ : Nbar) = orderOf s.1.1 := Subgroup.orderOf_mk s.1.1 hsN
                rw [h1, h2, h3]
              rw [hord_eq]; exact orderOf_dvd_card
            have hcop := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hNbar_not13).pow_left r
            exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
          have hfS_card : Fintype.card S13 = Fintype.card P2 := by
            obtain ⟨kP, hkP⟩ := hP2_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hkP
            let πL : Lbar →* P2 :=
              { toFun := fun x => ⟨QuotientGroup.mk' Nbar x.1, x.2⟩
                map_one' := Subtype.ext (map_one _)
                map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
            have hπL_surj : Function.Surjective πL := by
              rintro ⟨y, hy⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Nbar y
              exact ⟨⟨g, hy⟩, rfl⟩
            have hkerL : Fintype.card πL.ker = Fintype.card Nbar := by
              refine Fintype.card_congr
                { toFun := fun x => ⟨x.1.1, (mk'_eq_one_iff Nbar x.1.1).mp (congrArg Subtype.val x.2)⟩
                  invFun := fun y => ⟨⟨y.1, by change QuotientGroup.mk' Nbar y.1 ∈ P2; rw [(mk'_eq_one_iff Nbar y.1).mpr y.2]; exact one_mem _⟩,
                    Subtype.ext ((mk'_eq_one_iff Nbar y.1).mpr y.2)⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            have hmL := Subgroup.card_mul_index πL.ker
            have hidxL : πL.ker.index = Fintype.card P2 := by
              rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
              exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πL hπL_surj).toEquiv
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hkerL, hidxL, hkP] at hmL
            rw [← Nat.card_eq_fintype_card, S13.card_eq_multiplicity, Nat.card_eq_fintype_card, ← hmL,
              Nat.factorization_mul Fintype.card_ne_zero (by positivity), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hNbar_not13, zero_add,
              Nat.Prime.factorization_pow (by decide : Nat.Prime 13), Finsupp.single_eq_same, hkP]
          have hfS_bij : Function.Bijective fS :=
            (Fintype.bijective_iff_injective_and_card fS).mpr ⟨hfS_inj, hfS_card⟩
          let : CommGroup Mbar := { (inferInstance : Group Mbar) with mul_comm := fun a b => Subtype.ext (hMbar_comm a.1 a.2 b.1 b.2) }
          let φM : S13 →* MulAut Mbar :=
            { toFun := fun s =>
                { toFun := fun m => ⟨s.1.1 * m.1 * s.1.1⁻¹, hMbar_norm.conj_mem m.1 m.2 s.1.1⟩
                  invFun := fun m => ⟨s.1.1⁻¹ * m.1 * s.1.1, by
                    have h := hMbar_norm.conj_mem m.1 m.2 s.1.1⁻¹; rwa [inv_inv] at h⟩
                  left_inv := fun m => Subtype.ext (by group)
                  right_inv := fun m => Subtype.ext (by group)
                  map_mul' := fun a b => Subtype.ext (by
                    change s.1.1 * (a.1 * b.1) * s.1.1⁻¹ = (s.1.1 * a.1 * s.1.1⁻¹) * (s.1.1 * b.1 * s.1.1⁻¹); group) }
              map_one' := by apply MulEquiv.ext; intro m; apply Subtype.ext; change 1 * m.1 * 1⁻¹ = m.1; group
              map_mul' := fun s1 s2 => by
                apply MulEquiv.ext; intro m; apply Subtype.ext
                change (s1.1.1 * s2.1.1) * m.1 * (s1.1.1 * s2.1.1)⁻¹ = s1.1.1 * (s2.1.1 * m.1 * s2.1.1⁻¹) * s1.1.1⁻¹; group }
          have hfpf_S : ∀ s : S13, s ≠ 1 → ∀ m : Mbar, φM s m = m → m = 1 := by
            intro s hs1 m hm
            by_contra hm1
            obtain ⟨r, hr⟩ := S13.isPGroup' s
            rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hr) with ⟨e, _, he⟩
            have he_pos : 1 ≤ e := by
              by_contra h0; push Not at h0; have : e = 0 := by omega
              rw [this, pow_zero] at he; exact hs1 (orderOf_eq_one_iff.mp he)
            let x : Gbar := s.1.1 ^ (13 ^ (e - 1))
            have hx13 : orderOf x = 13 := by
              dsimp [x]
              have hs_ord : orderOf s.1.1 = 13 ^ e := by
                have h1 : orderOf s = orderOf s.1 := Subgroup.orderOf_mk s.1 s.2
                have h2 : orderOf s.1 = orderOf s.1.1 := Subgroup.orderOf_mk s.1.1 s.1.2
                omega
              rw [orderOf_pow_of_dvd (by positivity) (by rw [hs_ord]; exact Nat.pow_dvd_pow 13 (by omega)), hs_ord,
                show 13 ^ e = 13 ^ (e - 1) * 13 by rw [← pow_succ, Nat.sub_add_cancel he_pos],
                Nat.mul_div_cancel_left 13 (by positivity)]
            have hm_ord : orderOf m.1 = q := by
              rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one (hMbar_exp m.1 m.2)) with h1 | hq'
              · exact absurd (Subtype.ext (orderOf_eq_one_iff.mp h1)) hm1
              · exact hq'
            have hcomm : Commute m.1 x := by
              have hsm : s.1.1 * m.1 = m.1 * s.1.1 := by
                have h1 : s.1.1 * m.1 * s.1.1⁻¹ = m.1 := congrArg Subtype.val hm
                calc s.1.1 * m.1 = (s.1.1 * m.1 * s.1.1⁻¹) * s.1.1 := by group
                _ = m.1 * s.1.1 := by rw [h1]
              exact (show Commute m.1 s.1.1 from hsm.symm).pow_right _
            have hq_23 : q = 2 ∨ q = 3 := by
              have hdGbar : q ∣ Fintype.card Gbar := hm_ord ▸ orderOf_dvd_card
              have hmem : q ∈ ({2, 3, 13} : Set ℕ) := hspec_bar ▸ ⟨hq, hdGbar⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hq_ne13
            rcases hq_23 with rfl | rfl
            · exact hno2_13_bar ⟨by decide, m.1 * x, by
                rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hm_ord, hx13]; decide), hm_ord, hx13]⟩
            · exact hno3_13_bar ⟨by decide, m.1 * x, by
                rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hm_ord, hx13]; decide), hm_ord, hx13]⟩
          obtain ⟨m0, hm0_mem, hm0_ne1⟩ := exists_ne_one_of_ne_bot hMbar_ne
          obtain ⟨s0, hs0_top⟩ := cyclic_of_odd_prime_fpf (p := 13) (q := q) (by decide) hq hq_ne13.symm
            S13.isPGroup' (fun m => Subtype.ext (hMbar_exp m.1 m.2))
            ⟨⟨m0, hm0_mem⟩, fun h => hm0_ne1 (congrArg Subtype.val h)⟩ φM hfpf_S
          refine ⟨fS s0, ?_⟩
          rw [eq_top_iff]; intro p2 _
          obtain ⟨s, rfl⟩ := hfS_bij.2 p2
          rcases Subgroup.mem_zpowers_iff.mp (hs0_top ▸ Subgroup.mem_top s) with ⟨k, rfl⟩
          exact ⟨k, (map_zpow fS s0 k).symm⟩
        let A := G2 ⧸ P2
        have hSR_A : IsSemiRational A := (hSR_bar.quotient Nbar).quotient P2
        have hA_comm : ∀ a b : A, a * b = b * a := by
          obtain ⟨p0, hp0_top⟩ := hP2_cyc
          have hP2_ab : ∀ x y : P2, x * y = y * x := by
            intro x y
            rcases Subgroup.mem_zpowers_iff.mp (hp0_top ▸ Subgroup.mem_top x) with ⟨m, rfl⟩
            rcases Subgroup.mem_zpowers_iff.mp (hp0_top ▸ Subgroup.mem_top y) with ⟨k, rfl⟩
            rw [← zpow_add, add_comm, zpow_add]
          let conjP2 : G2 →* MulAut P2 :=
            { toFun := fun g =>
                { toFun := fun x => ⟨g * x.1 * g⁻¹, (Op_normal 13).conj_mem x.1 x.2 g⟩
                  invFun := fun x => ⟨g⁻¹ * x.1 * g, by have h := (Op_normal 13).conj_mem x.1 x.2 g⁻¹; rwa [inv_inv] at h⟩
                  left_inv := fun x => Subtype.ext (by group)
                  right_inv := fun x => Subtype.ext (by group)
                  map_mul' := fun x y => Subtype.ext (by
                    change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
              map_one' := by apply MulEquiv.ext; intro x; apply Subtype.ext; change 1 * x.1 * 1⁻¹ = x.1; group
              map_mul' := fun g1 g2 => by
                apply MulEquiv.ext; intro x; apply Subtype.ext
                change (g1 * g2) * x.1 * (g1 * g2)⁻¹ = g1 * (g2 * x.1 * g2⁻¹) * g1⁻¹; group }
          have hAut_ab : ∀ σ τ : MulAut P2, σ * τ = τ * σ := by
            intro σ τ
            rcases Subgroup.mem_zpowers_iff.mp (hp0_top ▸ Subgroup.mem_top (σ p0)) with ⟨m, hm⟩
            rcases Subgroup.mem_zpowers_iff.mp (hp0_top ▸ Subgroup.mem_top (τ p0)) with ⟨k, hk⟩
            apply MulEquiv.ext; intro x
            rcases Subgroup.mem_zpowers_iff.mp (hp0_top ▸ Subgroup.mem_top x) with ⟨r, rfl⟩
            change σ (τ (p0 ^ r)) = τ (σ (p0 ^ r))
            rw [map_zpow, ← hk, map_zpow, map_zpow, ← hm, map_zpow, ← hm, map_zpow, map_zpow, ← hk,
              ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]; congr 1; ring
          let emb : A →* MulAut P2 := QuotientGroup.lift P2 conjP2 fun x hx => by
            apply MulEquiv.ext; intro y; apply Subtype.ext; change x * y.1 * x⁻¹ = y.1
            have hc : x * y.1 = y.1 * x := congrArg Subtype.val (hP2_ab ⟨x, hx⟩ y)
            calc x * y.1 * x⁻¹ = (y.1 * x) * x⁻¹ := by rw [hc]
            _ = y.1 := by group
          have hemb_inj : Function.Injective emb := by
            rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
            intro a ha
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P2 a
            refine (mk'_eq_one_iff P2 g).mpr (hCP2 ?_)
            rw [Subgroup.mem_centralizer_iff]; intro k hk
            have h1 : g * k * g⁻¹ = k := congrArg Subtype.val (MulEquiv.congr_fun ha ⟨k, hk⟩)
            calc k * g = (g * k * g⁻¹) * g := by rw [h1]
            _ = g * k := by group
          intro a b; exact hemb_inj (by rw [map_mul, map_mul, hAut_ab])
        let gA : A := QuotientGroup.mk' P2 (QuotientGroup.mk' Nbar g12)
        have h12_dvd_A : 12 ∣ orderOf gA := by
          let x2 : G2 := QuotientGroup.mk' Nbar (πU x13)
          have hx2_ord : orderOf x2 = 13 := by
            have hd : orderOf x2 ∣ 13 := by rw [← hx13_bar_ord]; exact orderOf_map_dvd (QuotientGroup.mk' Nbar) (πU x13)
            have hne1 : x2 ≠ 1 := fun h1 => by
              have hmem : πU x13 ∈ Nbar := (mk'_eq_one_iff Nbar _).mp h1
              have hd13 : 13 ∣ Fintype.card Nbar := by
                have h1 : orderOf (⟨πU x13, hmem⟩ : Nbar) = orderOf (πU x13) := Subgroup.orderOf_mk (πU x13) hmem
                rw [← hx13_bar_ord, ← h1]; exact orderOf_dvd_card
              exact hNbar_not13 hd13
            rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd with h1 | h13
            · exact absurd (orderOf_eq_one_iff.mp h1) hne1
            · exact h13
          let g2 : G2 := QuotientGroup.mk' Nbar (πU g12)
          have h12_g2 : 12 ∣ orderOf g2 := by
            have hconj : g2 * x2 * g2⁻¹ = x2 ^ 2 := by
              have h := congrArg (QuotientGroup.mk' Nbar) (congrArg πU hg12_x)
              simpa [g2, x2, x13, map_mul, map_inv, map_pow] using h
            have hi := conj_pow_iterate hconj (orderOf g2)
            rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hi
            have hmod : 1 % 13 = 2 ^ orderOf g2 % 13 := by
              have hm := pow_inj_mod.mp ((pow_one x2).trans hi); rwa [hx2_ord] at hm
            have hpow12 : ∀ r : ℕ, 2 ^ (12 * r) % 13 = 1 := by
              intro r; induction r with
              | zero => decide
              | succ r ihr => rw [show 12 * (r + 1) = 12 + 12 * r by omega, pow_add, Nat.mul_mod, ihr]; decide
            have hdiv : orderOf g2 % 12 = 0 := by
              have heq := (Nat.div_add_mod (orderOf g2) 12).symm
              rw [heq, pow_add, Nat.mul_mod, hpow12 (orderOf g2 / 12)] at hmod
              have hlt := Nat.mod_lt (orderOf g2) (by omega : 0 < 12)
              interval_cases h : orderOf g2 % 12 <;> norm_num [h] at hmod; rfl
            exact Nat.dvd_of_mod_eq_zero hdiv
          have hpowP : g2 ^ orderOf gA ∈ P2 :=
            (mk'_eq_one_iff P2 _).mp (by rw [map_pow]; exact pow_orderOf_eq_one gA)
          obtain ⟨r, hr⟩ := hP2_pg ⟨g2 ^ orderOf gA, hpowP⟩
          have hpow1 : g2 ^ (orderOf gA * 13 ^ r) = 1 := by rw [pow_mul]; exact congrArg Subtype.val hr
          have hd : orderOf g2 ∣ orderOf gA * 13 ^ r := orderOf_dvd_of_pow_eq_one hpow1
          exact ((by decide : Nat.Coprime 12 13).pow_right r).dvd_of_dvd_mul_right (dvd_trans h12_g2 hd)
        let w12 : A := gA ^ (orderOf gA / 12)
        have hw12_ord : orderOf w12 = 12 := by
          dsimp [w12]
          have hpos := orderOf_pos gA
          have hge := Nat.le_of_dvd hpos h12_dvd_A
          rw [orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd h12_dvd_A), Nat.div_div_self h12_dvd_A (by omega)]
        have hB1 : Fintype.card (BSubgroup A w12) ≤ 1 := by
          have hsub : Subsingleton (BSubgroup A w12) := ⟨fun a b => by
            have h1 : ∀ u ∈ BSubgroup A w12, u = 1 := fun u hu => by
              rcases isConj_iff.mp hu with ⟨x, hx⟩
              rw [hA_comm x w12, mul_inv_cancel_right] at hx
              have hmod := pow_inj_mod.mp ((pow_one w12).trans hx)
              apply Units.ext
              have hlt := ZMod.val_lt (u : ZMod (orderOf w12))
              have h1lt : 1 < orderOf w12 := by rw [hw12_ord]; omega
              rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt] at hmod
              rw [← ZMod.natCast_zmod_val (u : ZMod (orderOf w12)), ← hmod, Nat.cast_one]; rfl
            exact Subtype.ext ((h1 a.1 a.2).trans (h1 b.1 b.2).symm)⟩
          exact Fintype.card_le_one_iff_subsingleton.mpr hsub
        have hcard_u : Fintype.card (ZMod (orderOf w12))ˣ = 4 := by
          rw [ZMod.card_units_eq_totient, hw12_ord]; decide
        have hb := card_units_le_two_mul_card_BSubgroup w12 (hSR_A w12)
        omega
      · -- =====================================================================
        -- SUBCASE A2 (`Op Gbar 13 ≠ ⊥`):
        -- `Kbar = Op Gbar 13` abelian, `C_{Gbar}(Kbar) ≤ Kbar`, unique involution `z0bar` in `H0 = Gbar ⧸ Kbar`,
        -- `13 ∤ |H0|`, `L = Kbar.comap πU = U ⋊ K` (`K ≅ Kbar` abelian `13`-group).
        -- =====================================================================
        let Kbar := Op Gbar 13
        have : Kbar.Normal := Op_normal 13
        have hKbar_pg : IsPGroup 13 Kbar := Op_isPGroup 13
        have hother_Gbar : ∀ q : ℕ, q.Prime → q ≠ 13 → Op Gbar q = ⊥ := by
          intro q hq hq13
          by_contra hOq_ne
          have : Fact q.Prime := ⟨hq⟩
          have hOq_pg : IsPGroup q (Op Gbar q) := Op_isPGroup q
          obtain ⟨a, ha_mem, ha_ne1⟩ := exists_ne_one_of_ne_bot hOq_ne
          obtain ⟨b, hb_mem, hb_ne1⟩ := exists_ne_one_of_ne_bot hO13_bot
          obtain ⟨ra, hra⟩ := hOq_pg ⟨a, ha_mem⟩
          rcases (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hra)) with ⟨ea, _, hea⟩
          have hea_pos : 1 ≤ ea := by
            by_contra h0; push Not at h0; have : ea = 0 := by omega
            rw [this, pow_zero] at hea; exact ha_ne1 (orderOf_eq_one_iff.mp hea)
          let a0 := a ^ (q ^ (ea - 1))
          have ha0_mem : a0 ∈ Op Gbar q := pow_mem ha_mem _
          have ha0_ord : orderOf a0 = q := by
            dsimp [a0]
            rw [orderOf_pow_of_dvd (Nat.pow_pos hq.pos).ne' (by rw [hea]; exact Nat.pow_dvd_pow q (by omega)), hea,
              show q ^ ea = q ^ (ea - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hea_pos],
              Nat.mul_div_cancel_left q (Nat.pow_pos hq.pos)]
          obtain ⟨rb, hrb⟩ := hKbar_pg ⟨b, hb_mem⟩
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hrb)) with ⟨eb, _, heb⟩
          have heb_pos : 1 ≤ eb := by
            by_contra h0; push Not at h0; have : eb = 0 := by omega
            rw [this, pow_zero] at heb; exact hb_ne1 (orderOf_eq_one_iff.mp heb)
          let b0 := b ^ (13 ^ (eb - 1))
          have hb0_mem : b0 ∈ Kbar := pow_mem hb_mem _
          have hb0_ord : orderOf b0 = 13 := by
            dsimp [b0]
            rw [orderOf_pow_of_dvd (by positivity) (by rw [heb]; exact Nat.pow_dvd_pow 13 (by omega)), heb,
              show 13 ^ eb = 13 ^ (eb - 1) * 13 by rw [← pow_succ, Nat.sub_add_cancel heb_pos],
              Nat.mul_div_cancel_left 13 (by positivity)]
          have hcomm_ab : Commute a0 b0 := by
            have h1 : a0 * b0 * a0⁻¹ * b0⁻¹ ∈ Op Gbar q := by
              have h := (Op_normal q).conj_mem a0⁻¹ ((Op Gbar q).inv_mem ha0_mem) b0
              have h2 : a0 * b0 * a0⁻¹ * b0⁻¹ = a0 * (b0 * a0⁻¹ * b0⁻¹) := by group
              rw [h2]; exact (Op Gbar q).mul_mem ha0_mem h
            have h2 : a0 * b0 * a0⁻¹ * b0⁻¹ ∈ Kbar :=
              Kbar.mul_mem ((Op_normal 13).conj_mem b0 hb0_mem a0) (Kbar.inv_mem hb0_mem)
            obtain ⟨r1, hr1⟩ := hOq_pg ⟨_, h1⟩
            obtain ⟨r2, hr2⟩ := hKbar_pg ⟨_, h2⟩
            have hcop := (hq.coprime_iff_not_dvd.mpr fun hd =>
              hq13 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp hd)).pow r1 r2
            have htriv : a0 * b0 * a0⁻¹ * b0⁻¹ = 1 := orderOf_eq_one_iff.mp
              (Nat.eq_one_of_dvd_coprimes hcop
                (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr1))
                (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr2)))
            rw [commute_iff_eq]; calc a0 * b0 = (a0 * b0 * a0⁻¹ * b0⁻¹) * (b0 * a0) := by group
            _ = b0 * a0 := by rw [htriv, one_mul]
          have hq_23 : q = 2 ∨ q = 3 := by
            have hmem : q ∈ ({2, 3, 13} : Set ℕ) := hspec_bar ▸ ⟨hq, ha0_ord ▸ orderOf_dvd_card⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hq13
          rcases hq_23 with rfl | rfl
          · exact hno2_13_bar ⟨by decide, a0 * b0, by
              rw [hcomm_ab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha0_ord, hb0_ord]; decide), ha0_ord, hb0_ord]⟩
          · exact hno3_13_bar ⟨by decide, a0 * b0, by
              rw [hcomm_ab.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha0_ord, hb0_ord]; decide), ha0_ord, hb0_ord]⟩
        have hCKbar : Subgroup.centralizer (Kbar : Set Gbar) ≤ Kbar :=
          centralizer_Op_le_of_solvable (q := 13) hother_Gbar
        obtain ⟨hKbar_ab, ⟨z0bar, hz0bar_ord, hz0bar_inv, huniq_H0⟩, hnot13_H0⟩ :=
          op13_abelian_unique_involution_and_not13 h2_bar hno2_13_bar Kbar hKbar_pg hCKbar
        let H0 := Gbar ⧸ Kbar
        let L : Subgroup G := Kbar.comap πU
        have hL_norm : L.Normal := (Op_normal 13).comap πU
        have hU_le_L : U ≤ L := fun u hu => by
          change πU u ∈ Kbar; rw [(mk'_eq_one_iff U u).mpr hu]; exact one_mem _
        obtain ⟨K⟩ := Sylow.nonempty (p := 13) (G := L)
        let fK : K →* Kbar :=
          { toFun := fun k => ⟨πU k.1.1, k.1.2⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
        have hfK_inj : Function.Injective fK := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro k hk
          have hkU : k.1.1 ∈ U := (mk'_eq_one_iff U k.1.1).mp (congrArg Subtype.val hk)
          obtain ⟨r1, hr1⟩ := K.isPGroup' k
          obtain ⟨r2, hr2⟩ := hU_pg ⟨k.1.1, hkU⟩
          have hord_eq : orderOf k = orderOf k.1.1 := by
            have h1 : orderOf k = orderOf k.1 := Subgroup.orderOf_mk k.1 k.2
            have h2 : orderOf k.1 = orderOf k.1.1 := Subgroup.orderOf_mk k.1.1 k.1.2
            exact h1.trans h2
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
            ((by decide : Nat.Coprime 13 3).pow r1 r2)
            (orderOf_dvd_of_pow_eq_one hr1)
            (by rw [hord_eq]; exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr2)))
        have hfK_card : Fintype.card K = Fintype.card Kbar := by
          obtain ⟨kK, hkK⟩ := hKbar_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hkK
          let πL : L →* Kbar :=
            { toFun := fun x => ⟨πU x.1, x.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
          have hπL_surj : Function.Surjective πL := by
            rintro ⟨y, hy⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U y; exact ⟨⟨g, hy⟩, rfl⟩
          have hkerL : Fintype.card πL.ker = Fintype.card U := by
            refine Fintype.card_congr
              { toFun := fun x => ⟨x.1.1, (mk'_eq_one_iff U x.1.1).mp (congrArg Subtype.val x.2)⟩
                invFun := fun u => ⟨⟨u.1, hU_le_L u.2⟩, Subtype.ext ((mk'_eq_one_iff U u.1).mpr u.2)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hmL := Subgroup.card_mul_index πL.ker
          have hidxL : πL.ker.index = Fintype.card Kbar := by
            rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
            exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πL hπL_surj).toEquiv
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hkerL, hidxL, hkK] at hmL
          rw [← Nat.card_eq_fintype_card, K.card_eq_multiplicity, Nat.card_eq_fintype_card, ← hmL,
            Nat.factorization_mul Fintype.card_ne_zero (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hU_not13, zero_add,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 13), Finsupp.single_eq_same, hkK]
        have hfK_bij : Function.Bijective fK :=
          (Fintype.bijective_iff_injective_and_card fK).mpr ⟨hfK_inj, hfK_card⟩
        have hK_ab : ∀ a b : K, a * b = b * a := fun a b =>
          hfK_inj (by rw [map_mul, map_mul]; exact Subtype.ext (hKbar_ab (fK a).1 (fK a).2 (fK b).1 (fK b).2))
        let : CommGroup K := { (inferInstance : Group K) with mul_comm := hK_ab }
        have hex_z0 : ∃ z0 : G, orderOf z0 = 2 ∧ πU z0 = z0bar ∧
            ∀ k : K, z0 * k.1.1 * z0⁻¹ = (k⁻¹).1.1 := by
          have hU_not2 : ¬ (2 ∣ Fintype.card U) := by
            obtain ⟨r, hr⟩ := hU_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
            intro h2; exact (by decide : ¬ (2 ∣ 3)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
          obtain ⟨z1, hz1_map, hz1_ord⟩ := lift_prime_order_coprime U (by decide : Nat.Prime 2) hU_not2 hz0bar_ord
          have hL_conj : ∀ x : L, z1⁻¹ * x.1 * z1 ∈ L := fun x => by
            have h := hL_norm.conj_mem x.1 x.2 z1⁻¹; rwa [inv_inv] at h
          let Kconj : Subgroup L :=
            { carrier := {x : L | (⟨z1⁻¹ * x.1 * z1, hL_conj x⟩ : L) ∈ (K : Subgroup L)}
              one_mem' := by
                have hsub : (⟨z1⁻¹ * (1 : L).1 * z1, hL_conj 1⟩ : L) = 1 := Subtype.ext (by change z1⁻¹ * 1 * z1 = 1; group)
                change (⟨z1⁻¹ * (1 : L).1 * z1, hL_conj 1⟩ : L) ∈ (K : Subgroup L)
                rw [hsub]; exact K.toSubgroup.one_mem
              mul_mem' := fun {a b} ha hb => by
                have hsub : (⟨z1⁻¹ * (a * b).1 * z1, hL_conj (a * b)⟩ : L) =
                    ⟨z1⁻¹ * a.1 * z1, hL_conj a⟩ * ⟨z1⁻¹ * b.1 * z1, hL_conj b⟩ :=
                  Subtype.ext (by change z1⁻¹ * (a.1 * b.1) * z1 = (z1⁻¹ * a.1 * z1) * (z1⁻¹ * b.1 * z1); group)
                change (⟨z1⁻¹ * (a * b).1 * z1, hL_conj (a * b)⟩ : L) ∈ (K : Subgroup L)
                rw [hsub]; exact K.toSubgroup.mul_mem ha hb
              inv_mem' := fun {a} ha => by
                have hsub : (⟨z1⁻¹ * (a⁻¹).1 * z1, hL_conj a⁻¹⟩ : L) = (⟨z1⁻¹ * a.1 * z1, hL_conj a⟩ : L)⁻¹ :=
                  Subtype.ext (by change z1⁻¹ * a.1⁻¹ * z1 = (z1⁻¹ * a.1 * z1)⁻¹; group)
                change (⟨z1⁻¹ * (a⁻¹).1 * z1, hL_conj a⁻¹⟩ : L) ∈ (K : Subgroup L)
                rw [hsub]; exact K.toSubgroup.inv_mem ha }
          have hKconj_pg : IsPGroup 13 Kconj := fun x => by
            obtain ⟨r, hr⟩ := K.isPGroup' ⟨⟨z1⁻¹ * x.1.1 * z1, hL_conj x.1⟩, x.2⟩
            refine ⟨r, Subtype.ext (Subtype.ext ?_)⟩
            have h1 : (z1⁻¹ * x.1.1 * z1) ^ (13 ^ r) = 1 := congrArg (fun u : K => u.1.1) hr
            have h2 : z1⁻¹ * x.1.1 ^ (13 ^ r) * z1 = 1 := by
              have hp : (z1⁻¹ * x.1.1 * z1) ^ (13 ^ r) = z1⁻¹ * x.1.1 ^ (13 ^ r) * z1 := by
                have h := conj_pow z1⁻¹ x.1.1 (13 ^ r); rwa [inv_inv] at h
              exact hp.symm.trans h1
            calc x.1.1 ^ (13 ^ r) = z1 * (z1⁻¹ * x.1.1 ^ (13 ^ r) * z1) * z1⁻¹ := by group
            _ = 1 := by rw [h2]; group
          obtain ⟨K', hle_K'⟩ := hKconj_pg.exists_le_sylow
          obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L K' K
          have hl_eq : ∃ (k_l : K) (u : U), l.1 = k_l.1.1 * u.1 := by
            obtain ⟨k_l, hk_l⟩ := hfK_bij.2 ⟨πU l.1, l.2⟩
            have huU : k_l.1.1⁻¹ * l.1 ∈ U := (mk'_eq_one_iff U _).mp (by
              have hk_l_eq : πU k_l.1.1 = πU l.1 := congrArg Subtype.val hk_l
              change πU (k_l.1.1⁻¹ * l.1) = 1
              rw [map_mul, map_inv, hk_l_eq, inv_mul_cancel])
            exact ⟨k_l, ⟨k_l.1.1⁻¹ * l.1, huU⟩, by group⟩
          obtain ⟨k_l, u, hlu⟩ := hl_eq
          let z2 : G := u.1 * z1
          have hz2_map : πU z2 = z0bar := by
            dsimp [z2]; rw [map_mul, (mk'_eq_one_iff U u.1).mpr u.2, one_mul, hz1_map]
          have hz2_norm_K : ∀ k : K, ∃ k' : K, z2 * k.1.1 * z2⁻¹ = k'.1.1 := by
            intro k
            have h1 : (⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩ : L) ∈ Kconj := by
              let zk : L := ⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩
              change (⟨z1⁻¹ * zk.1 * z1, hL_conj zk⟩ : L) ∈ (K : Subgroup L)
              have hsub : (⟨z1⁻¹ * zk.1 * z1, hL_conj zk⟩ : L) = k.1 :=
                Subtype.ext (by change z1⁻¹ * (z1 * k.1.1 * z1⁻¹) * z1 = k.1.1; group)
              rw [hsub]; exact k.2
            have h2 : (⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩ : L) ∈ (K' : Subgroup L) := hle_K' h1
            have h3 : l * ⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩ * l⁻¹ ∈ (K : Subgroup L) := by
              have hmem : l * ⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩ * l⁻¹ ∈ ((l • K' : Sylow 13 L) : Subgroup L) :=
                ⟨_, h2, rfl⟩
              rwa [hl] at hmem
            have h4 : k_l.1⁻¹ * (l * ⟨z1 * k.1.1 * z1⁻¹, hL_norm.conj_mem k.1.1 k.1.2 z1⟩ * l⁻¹) * k_l.1 ∈ (K : Subgroup L) :=
              K.toSubgroup.mul_mem (K.toSubgroup.mul_mem (K.toSubgroup.inv_mem k_l.2) h3) k_l.2
            refine ⟨⟨_, h4⟩, ?_⟩
            change z2 * k.1.1 * z2⁻¹ = k_l.1.1⁻¹ * (l.1 * (z1 * k.1.1 * z1⁻¹) * l.1⁻¹) * k_l.1.1
            have hu_eq : u.1 = k_l.1.1⁻¹ * l.1 := by rw [hlu]; group
            dsimp [z2]; rw [hu_eq]; group
          have hz2_sq_U : z2 ^ 2 ∈ U := (mk'_eq_one_iff U _).mp (by
            rw [map_pow, hz2_map, ← hz0bar_ord, pow_orderOf_eq_one])
          obtain ⟨s, hs⟩ := hU_pg ⟨z2 ^ 2, hz2_sq_U⟩
          let z0 : G := z2 ^ (3 ^ s)
          have hz0_sq : z0 ^ 2 = 1 := by
            dsimp [z0]; rw [← pow_mul, mul_comm (3 ^ s) 2, pow_mul]; exact congrArg Subtype.val hs
          have hz0_map : πU z0 = z0bar := by
            dsimp [z0]; rw [map_pow, hz2_map, ← pow_mod_orderOf z0bar (3 ^ s), hz0bar_ord]
            have hodd : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by
              induction m with
              | zero => decide
              | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
            rw [hodd s, pow_one]
          have hz0_ord : orderOf z0 = 2 := by
            have hd := orderOf_dvd_of_pow_eq_one hz0_sq
            have hne1 : z0 ≠ 1 := fun h1 => by
              have hbar1 : z0bar = 1 := by rw [← hz0_map, h1, map_one]
              rw [hbar1, orderOf_one] at hz0bar_ord; omega
            rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
            · exact absurd (orderOf_eq_one_iff.mp h1) hne1
            · exact h2
          have hz2_pow_norm : ∀ m : ℕ, ∀ k : K, ∃ k' : K, z2 ^ m * k.1.1 * (z2 ^ m)⁻¹ = k'.1.1 := by
            intro m; induction m with
            | zero => intro k; exact ⟨k, by simp⟩
            | succ m ih =>
              intro k; obtain ⟨k1, hk1⟩ := ih k; obtain ⟨k2, hk2⟩ := hz2_norm_K k1
              refine ⟨k2, ?_⟩
              calc z2 ^ (m + 1) * k.1.1 * (z2 ^ (m + 1))⁻¹
                  = z2 * (z2 ^ m * k.1.1 * (z2 ^ m)⁻¹) * z2⁻¹ := by rw [pow_succ']; group
              _ = z2 * k1.1.1 * z2⁻¹ := by rw [hk1]
              _ = k2.1.1 := hk2
          refine ⟨z0, hz0_ord, hz0_map, fun k => ?_⟩
          obtain ⟨k', hk'⟩ := hz2_pow_norm (3 ^ s) k
          have hk'_eq : k' = k⁻¹ := hfK_inj (Subtype.ext (by
            change πU k'.1.1 = πU (k⁻¹).1.1
            rw [← hk', map_mul, map_mul, map_inv, hz0_map]
            have h1 : (k⁻¹).1.1 = k.1.1⁻¹ := rfl
            rw [h1, map_inv]; exact hz0bar_inv (πU k.1.1) k.1.2))
          rw [hk', hk'_eq]
        -- Let `ΩK := {k : K | k ^ 13 = 1}` (`ΩK ≠ ⊥`):
        let ΩK : Subgroup G :=
          { carrier := {x : G | ∃ k : K, k.1.1 = x ∧ k ^ 13 = 1}
            one_mem' := ⟨1, rfl, one_pow 13⟩
            mul_mem' := by
              rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
              exact ⟨a * b, rfl, by rw [mul_pow, ha, hb, one_mul]⟩
            inv_mem' := by
              rintro _ ⟨a, rfl, ha⟩
              exact ⟨a⁻¹, rfl, by rw [inv_pow, ha, inv_one]⟩ }
        have hΩK_ne : ΩK ≠ ⊥ := by
          obtain ⟨b, hb_mem, hb_ne1⟩ := exists_ne_one_of_ne_bot hO13_bot
          obtain ⟨k, hk⟩ := hfK_bij.2 ⟨b, hb_mem⟩
          have hk_ne1 : k ≠ 1 := fun h1 => hb_ne1 (by rw [h1, map_one] at hk; exact (congrArg Subtype.val hk).symm)
          obtain ⟨r, hr⟩ := K.isPGroup' k
          rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hr) with ⟨e, _, he⟩
          have he_pos : 1 ≤ e := by
            by_contra h0; push Not at h0; have : e = 0 := by omega
            rw [this, pow_zero] at he; exact hk_ne1 (orderOf_eq_one_iff.mp he)
          let k1 := k ^ (13 ^ (e - 1))
          have hk1_ord : orderOf k1 = 13 := by
            dsimp [k1]
            rw [orderOf_pow_of_dvd (by positivity) (by rw [he]; exact Nat.pow_dvd_pow 13 (by omega)), he,
              show 13 ^ e = 13 ^ (e - 1) * 13 by rw [← pow_succ, Nat.sub_add_cancel he_pos],
              Nat.mul_div_cancel_left 13 (by positivity)]
          intro hbot
          have hmem : k1.1.1 ∈ ΩK := ⟨k1, rfl, by have h := pow_orderOf_eq_one k1; rwa [hk1_ord] at h⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          have hk1_1 : k1 = 1 := Subtype.ext (Subtype.ext hmem)
          rw [hk1_1, orderOf_one] at hk1_ord; omega
        by_cases hcomm_UK : ∀ a ∈ ΩK, ∀ u ∈ U, a * u = u * a
        · -- ===================================================================
          -- CASE A2.1 (`[ΩK, U] = ⊥`):
          -- ===================================================================
          have hΩK_norm : ΩK.Normal :=
            { conj_mem := fun x hx g => by
                rcases hx with ⟨k, rfl, hk13⟩
                have hgxL : g * k.1.1 * g⁻¹ ∈ L := hL_norm.conj_mem k.1.1 k.1.2 g
                obtain ⟨k', hk'⟩ := hfK_bij.2 ⟨πU (g * k.1.1 * g⁻¹), hgxL⟩
                let u' : G := (g * k.1.1 * g⁻¹) * k'.1.1⁻¹
                have hu'U : u' ∈ U := (mk'_eq_one_iff U u').mp (by
                  have hk'_eq : πU k'.1.1 = πU (g * k.1.1 * g⁻¹) := congrArg Subtype.val hk'
                  change πU ((g * k.1.1 * g⁻¹) * k'.1.1⁻¹) = 1
                  rw [map_mul, map_inv, hk'_eq, mul_inv_cancel])
                have hgx_comm_u' : Commute (g * k.1.1 * g⁻¹) u' := by
                  rw [commute_iff_eq]
                  have hu'_conj : g⁻¹ * u' * g ∈ U := by
                    have h := hU_norm.conj_mem u' hu'U g⁻¹; rwa [inv_inv] at h
                  have h1 := hcomm_UK k.1.1 ⟨k, rfl, hk13⟩ (g⁻¹ * u' * g) hu'_conj
                  calc g * k.1.1 * g⁻¹ * u' = g * (k.1.1 * (g⁻¹ * u' * g)) * g⁻¹ := by group
                  _ = g * ((g⁻¹ * u' * g) * k.1.1) * g⁻¹ := by rw [h1]
                  _ = u' * (g * k.1.1 * g⁻¹) := by group
                have hk'_comm_u' : Commute k'.1.1 u' := by
                  have h1 : k'.1.1 = u'⁻¹ * (g * k.1.1 * g⁻¹) := by dsimp [u']; group
                  rw [commute_iff_eq, h1]
                  calc u'⁻¹ * (g * k.1.1 * g⁻¹) * u' = u'⁻¹ * (u' * (g * k.1.1 * g⁻¹)) := by rw [mul_assoc, hgx_comm_u'.eq]
                  _ = u' * (u'⁻¹ * (g * k.1.1 * g⁻¹)) := by group
                have hgx13 : (g * k.1.1 * g⁻¹) ^ 13 = 1 := by
                  have hk13' : k.1.1 ^ 13 = 1 := congrArg (fun u : K => u.1.1) hk13
                  calc (g * k.1.1 * g⁻¹) ^ 13 = g * k.1.1 ^ 13 * g⁻¹ := (map_pow (MulAut.conj g) k.1.1 13).symm
                  _ = 1 := by rw [hk13']; group
                have hku' : g * k.1.1 * g⁻¹ = k'.1.1 * u' := by
                  have : g * k.1.1 * g⁻¹ = u' * k'.1.1 := by dsimp [u']; group
                  rw [this, hk'_comm_u'.eq]
                rw [hku', hk'_comm_u'.mul_pow] at hgx13
                have hu'13_K : u' ^ 13 = 1 := by
                  have hbar1 : πU (k'.1.1 ^ 13) = 1 := by
                    have hu'1_bar : πU u' = 1 := (mk'_eq_one_iff U u').mpr hu'U
                    calc πU (k'.1.1 ^ 13) = πU (k'.1.1 ^ 13) * 1 := (mul_one _).symm
                    _ = πU (k'.1.1 ^ 13) * πU (u' ^ 13) := by rw [map_pow πU u' 13, hu'1_bar, one_pow]
                    _ = πU (k'.1.1 ^ 13 * u' ^ 13) := (map_mul _ _ _).symm
                    _ = 1 := by rw [hgx13, map_one]
                  have hk'13 : k' ^ 13 = 1 := hfK_inj (Subtype.ext (by
                    change πU (k' ^ 13).1.1 = 1
                    have : (k' ^ 13).1.1 = k'.1.1 ^ 13 := rfl
                    rw [this]; exact hbar1))
                  have hk'13_val : k'.1.1 ^ 13 = 1 := congrArg (fun w : K => w.1.1) hk'13
                  rwa [hk'13_val, one_mul] at hgx13
                have hu'1 : u' = 1 := by
                  obtain ⟨r, hr⟩ := hU_pg ⟨u', hu'U⟩
                  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
                    ((by decide : Nat.Coprime 13 3).pow_right r)
                    (orderOf_dvd_of_pow_eq_one hu'13_K)
                    (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr)))
                have hgx_eq : g * k.1.1 * g⁻¹ = k'.1.1 := by rw [hku', hu'1, mul_one]
                have hk'13 : k' ^ 13 = 1 := Subtype.ext (Subtype.ext (by
                  change k'.1.1 ^ 13 = 1
                  rw [hu'1, one_pow, mul_one] at hgx13; exact hgx13))
                exact ⟨k', hgx_eq.symm, hk'13⟩ }
          have hΩK_ab : ∀ x y : ΩK, x * y = y * x := fun x y => by
            rcases x.2 with ⟨kx, hkx, _⟩; rcases y.2 with ⟨ky, hky, _⟩
            apply Subtype.ext; change x.1 * y.1 = y.1 * x.1; rw [← hkx, ← hky]
            exact congrArg (fun w : K => w.1.1) (hK_ab kx ky)
          let : CommGroup ΩK := { (inferInstance : Group ΩK) with mul_comm := hΩK_ab }
          have hΩK_exp : ∀ x : ΩK, x ^ 13 = 1 := fun x => by
            rcases x.2 with ⟨kx, hkx, hkx13⟩
            exact Subtype.ext (by change x.1 ^ 13 = 1; rw [← hkx]; exact congrArg (fun w : K => w.1.1) hkx13)
          let : Module (ZMod 13) (Additive ΩK) := elemAbelianModule hΩK_exp
          let π0 : G →* H0 := (QuotientGroup.mk' Kbar).comp πU
          have hπ0_surj : Function.Surjective π0 :=
            (QuotientGroup.mk'_surjective Kbar).comp (QuotientGroup.mk'_surjective U)
          have hπ0_ker : π0.ker = L := by
            ext g; change QuotientGroup.mk' Kbar (πU g) = 1 ↔ πU g ∈ Kbar; exact mk'_eq_one_iff Kbar (πU g)
          let actG0 : G →* MulAut ΩK :=
            { toFun := fun g =>
                { toFun := fun x => ⟨g * x.1 * g⁻¹, hΩK_norm.conj_mem x.1 x.2 g⟩
                  invFun := fun x => ⟨g⁻¹ * x.1 * g, by have h := hΩK_norm.conj_mem x.1 x.2 g⁻¹; rwa [inv_inv] at h⟩
                  left_inv := fun x => Subtype.ext (by group)
                  right_inv := fun x => Subtype.ext (by group)
                  map_mul' := fun a b => Subtype.ext (by
                    change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
              map_one' := by apply MulEquiv.ext; intro x; apply Subtype.ext; change 1 * x.1 * 1⁻¹ = x.1; group
              map_mul' := fun g1 g2 => by
                apply MulEquiv.ext; intro x; apply Subtype.ext
                change (g1 * g2) * x.1 * (g1 * g2)⁻¹ = g1 * (g2 * x.1 * g2⁻¹) * g1⁻¹; group }
          have hL_triv_ΩK : ∀ l ∈ L, actG0 l = 1 := fun l hl => by
            obtain ⟨kl, hkl⟩ := hfK_bij.2 ⟨πU l, hl⟩
            have hul : l * kl.1.1⁻¹ ∈ U := (mk'_eq_one_iff U _).mp (by
              have hkl_eq : πU kl.1.1 = πU l := congrArg Subtype.val hkl
              change πU (l * kl.1.1⁻¹) = 1
              rw [map_mul, map_inv, hkl_eq, mul_inv_cancel])
            have hl_eq : l = (l * kl.1.1⁻¹) * kl.1.1 := by group
            ext x; change l * x.1 * l⁻¹ = x.1
            rcases x.2 with ⟨kx, hkx, _⟩
            have hkl_comm : kl.1.1 * x.1 = x.1 * kl.1.1 := by
              rw [← hkx]; exact congrArg (fun w : K => w.1.1) (hK_ab kl kx)
            have hul_comm : (l * kl.1.1⁻¹) * x.1 = x.1 * (l * kl.1.1⁻¹) :=
              (hcomm_UK x.1 x.2 _ hul).symm
            calc l * x.1 * l⁻¹ = (l * kl.1.1⁻¹) * (kl.1.1 * x.1 * kl.1.1⁻¹) * (l * kl.1.1⁻¹)⁻¹ := by rw [hl_eq]; group
            _ = (l * kl.1.1⁻¹) * x.1 * (l * kl.1.1⁻¹)⁻¹ := by rw [hkl_comm]; group
            _ = x.1 := by rw [hul_comm]; group
          let isoH0 : G ⧸ L ≃* H0 :=
            (QuotientGroup.quotientMulEquivOfEq hπ0_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective π0 hπ0_surj)
          let actH0 : H0 →* MulAut ΩK := (QuotientGroup.lift L actG0 hL_triv_ΩK).comp isoH0.symm.toMonoidHom
          have hactH0_eq : ∀ (g : G) (x : ΩK), (actH0 (π0 g) x).1 = g * x.1 * g⁻¹ := fun g x => by
            have h1 : isoH0.symm (π0 g) = QuotientGroup.mk' L g :=
              isoH0.injective (by rw [isoH0.apply_symm_apply]; rfl)
            change ((QuotientGroup.lift L actG0 hL_triv_ΩK) (isoH0.symm (π0 g)) x).1 = g * x.1 * g⁻¹
            rw [h1]; rfl
          let ρ0 : H0 →* (Additive ΩK ≃ₗ[ZMod 13] Additive ΩK) :=
            (mulAutToLinearEquiv hΩK_exp).comp actH0
          have hSR_H0 : IsSemiRational H0 := hSR_bar.quotient Kbar
          have h23_H0 : ∀ q : ℕ, q.Prime → q ∣ Fintype.card H0 → q = 2 ∨ q = 3 := by
            intro q hq hqd
            have hdGbar : Fintype.card H0 ∣ Fintype.card Gbar := by
              have hm := Subgroup.card_mul_index Kbar
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hm
              exact ⟨Fintype.card Kbar, by rw [mul_comm, hm]⟩
            have hmem : q ∈ ({2, 3, 13} : Set ℕ) := hspec_bar ▸ ⟨hq, dvd_trans hqd hdGbar⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hqd hnot13_H0
          have hfpf_H0 : ∀ h : H0, h ≠ 1 → ∀ x : ΩK, actH0 h x = x → x = 1 := by
            intro h hh x hfix
            by_contra hx1
            have hord_ne1 : orderOf h ≠ 1 := fun h1 => hh (orderOf_eq_one_iff.mp h1)
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord_ne1
            have hq_23 : q = 2 ∨ q = 3 := h23_H0 q hq (dvd_trans hqd orderOf_dvd_card)
            let h1 : H0 := h ^ (orderOf h / q)
            have hh1_ord : orderOf h1 = q := by
              dsimp [h1]; have hpos := orderOf_pos h; have hge := Nat.le_of_dvd hpos hqd
              have hdiv_pos : 0 < orderOf h / q := Nat.div_pos hge hq.pos
              rw [orderOf_pow_of_dvd hdiv_pos.ne' (Nat.div_dvd_of_dvd hqd), Nat.div_div_self hqd hpos.ne']
            have hh1_fix : actH0 h1 x = x := by
              dsimp [h1]; rw [map_pow]
              have hiter : ∀ m : ℕ, ((actH0 h) ^ m) x = x := fun m => by
                induction m with
                | zero => simp
                | succ m ih => rw [pow_succ', MulAut.mul_apply, ih, hfix]
              exact hiter _
            have hKbar_notq : ¬ (q ∣ Fintype.card Kbar) := by
              obtain ⟨r, hr⟩ := hKbar_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
              intro hdq; have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hdq)
              omega
            obtain ⟨gbar1, hgb1_map, hgb1_ord⟩ := lift_prime_order_coprime Kbar hq hKbar_notq hh1_ord
            obtain ⟨g1, hg1⟩ := QuotientGroup.mk'_surjective U gbar1
            have hpi0_g1 : π0 g1 = h1 := by change QuotientGroup.mk' Kbar (πU g1) = h1; rw [hg1, hgb1_map]
            have hcomm_bar : Commute gbar1 (πU x.1) := by
              have h1' : g1 * x.1 * g1⁻¹ = x.1 := by
                rw [← hactH0_eq g1 x, hpi0_g1, hh1_fix]
              have h2' := congrArg πU h1'
              rw [map_mul, map_mul, map_inv, hg1] at h2'
              rw [commute_iff_eq]; calc gbar1 * πU x.1 = (gbar1 * πU x.1 * gbar1⁻¹) * gbar1 := by group
              _ = πU x.1 * gbar1 := by rw [h2']
            have hx_bar_ord : orderOf (πU x.1) = 13 := by
              rcases x.2 with ⟨kx, hkx, hkx13⟩
              have hkx_ne1 : kx ≠ 1 := fun h1' => hx1 (Subtype.ext (by rw [← hkx, h1']; rfl))
              have hbar_ne1 : πU x.1 ≠ 1 := fun h1' => hkx_ne1 (hfK_inj (Subtype.ext (by
                change πU kx.1.1 = 1; rw [hkx]; exact h1')))
              have h13 : (πU x.1) ^ 13 = 1 := by
                rw [← map_pow, ← hkx, show kx.1.1 ^ 13 = 1 from congrArg (fun w : K => w.1.1) hkx13, map_one]
              rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one h13) with h1' | h13'
              · exact absurd (orderOf_eq_one_iff.mp h1') hbar_ne1
              · exact h13'
            rcases hq_23 with rfl | rfl
            · exact hno2_13_bar ⟨by decide, gbar1 * πU x.1, by
                rw [hcomm_bar.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hgb1_ord, hx_bar_ord]; decide),
                  hgb1_ord, hx_bar_ord]⟩
            · exact hno3_13_bar ⟨by decide, gbar1 * πU x.1, by
                rw [hcomm_bar.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hgb1_ord, hx_bar_ord]; decide),
                  hgb1_ord, hx_bar_ord]⟩
          have hfaith0 : Function.Injective ρ0 := by
            rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
            intro h hh; by_contra hh1
            obtain ⟨x0, hx0_mem, hx0_ne1⟩ := exists_ne_one_of_ne_bot hΩK_ne
            have hact1 : actH0 h = 1 := (mulAutToLinearEquiv_injective hΩK_exp) (hh.trans (map_one _).symm)
            have hx_eq1 := hfpf_H0 h hh1 ⟨x0, hx0_mem⟩ (MulEquiv.congr_fun hact1 ⟨x0, hx0_mem⟩)
            exact hx0_ne1 (congrArg Subtype.val hx_eq1)
          have hcyc3_H0 : ∀ P3 : Sylow 3 H0, ∃ c : P3, Subgroup.zpowers c = ⊤ := fun P3 => by
            obtain ⟨x0, hx0_mem, hx0_ne1⟩ := exists_ne_one_of_ne_bot hΩK_ne
            exact cyclic_of_odd_prime_fpf (by decide : (3 : ℕ) ≠ 2) (by decide : Nat.Prime 13)
              (by decide : (3 : ℕ) ≠ 13) P3.isPGroup' hΩK_exp ⟨⟨x0, hx0_mem⟩, fun h => hx0_ne1 (congrArg Subtype.val h)⟩
              (actH0.comp P3.toSubgroup.subtype) (fun a ha m hm => hfpf_H0 a.1 (fun h => ha (Subtype.ext h)) m hm)
          let zH0 : H0 := QuotientGroup.mk' Kbar z0bar
          have hzH0_ne1 : zH0 ≠ 1 := fun h1 => by
            have hzK : z0bar ∈ Kbar := (mk'_eq_one_iff Kbar z0bar).mp h1
            obtain ⟨r, hr⟩ := hKbar_pg ⟨z0bar, hzK⟩
            have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 13).pow_right r)
              (hz0bar_ord ▸ dvd_rfl) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
            rw [hz0bar_ord] at h1'; omega
          have hzH0_sq : zH0 ^ 2 = 1 := by
            have hz02 : z0bar ^ 2 = 1 := by have h := pow_orderOf_eq_one z0bar; rwa [hz0bar_ord] at h
            change (QuotientGroup.mk' Kbar z0bar) ^ 2 = 1
            rw [← map_pow, hz02, map_one]
          have h12_H0 : ∃ h : H0, orderOf h = 12 := by
            have h12_dvd : 12 ∣ orderOf (π0 g12) := by
              have hpow : (πU g12) ^ orderOf (π0 g12) ∈ Kbar :=
                (mk'_eq_one_iff Kbar _).mp (by rw [map_pow]; exact pow_orderOf_eq_one (π0 g12))
              obtain ⟨r, hr⟩ := hKbar_pg ⟨_, hpow⟩
              have h1 : (πU g12) ^ (orderOf (π0 g12) * 13 ^ r) = 1 := by rw [pow_mul]; exact congrArg Subtype.val hr
              exact ((by decide : Nat.Coprime 12 13).pow_right r).dvd_of_dvd_mul_right
                (dvd_trans hg12_bar_12 (orderOf_dvd_of_pow_eq_one h1))
            refine ⟨(π0 g12) ^ (orderOf (π0 g12) / 12), ?_⟩
            have hpos := orderOf_pos (π0 g12); have hge := Nat.le_of_dvd hpos h12_dvd
            rw [orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd h12_dvd), Nat.div_div_self h12_dvd (by omega)]
          obtain ⟨c, hc3, hc_norm, hc_uniq⟩ :=
            sr_23_frob_complement_with_order12 hSR_H0 h23_H0 hcyc3_H0 hzH0_ne1 hzH0_sq huniq_H0 h12_H0
          have hc_cent : ∀ h : H0, h * c = c * h := by
            have hc_eig : ∀ v : Additive ΩK, ρ0 c v = (3 : ZMod 13) • v ∨ ρ0 c v = (9 : ZMod 13) • v := by
              intro v
              by_cases hv0 : v = 0
              · left; rw [hv0, map_zero, smul_zero]
              · let x : ΩK := Additive.toMul v
                have hx_ne1 : x.1 ≠ 1 := fun h1 => hv0 (by
                  change Additive.ofMul x = Additive.ofMul 1; congr 1; exact Subtype.ext h1)
                have hx_ord : orderOf x.1 = 13 := by
                  have h13 : x.1 ^ 13 = 1 := congrArg Subtype.val (hΩK_exp x)
                  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one h13) with h1 | h13'
                  · exact absurd (orderOf_eq_one_iff.mp h1) hx_ne1
                  · exact h13'
                obtain ⟨g, hg⟩ := isConj_iff.mp (order13_conj_pow3_of_semiRational hx_ord (hSR x.1))
                let h := π0 g
                have hρh : ρ0 h v = (3 : ZMod 13) • v := by
                  change Additive.ofMul (actH0 (π0 g) x) = Additive.ofMul (x ^ (3 : ZMod 13).val)
                  congr 1; apply Subtype.ext; rw [hactH0_eq g x, hg]; rfl
                -- Write `orderOf h = 2^a * 3^b`:
                have hord_23 : ∀ q : ℕ, q.Prime → q ∣ orderOf h → q = 2 ∨ q = 3 := fun q hq hqd =>
                  h23_H0 q hq (dvd_trans hqd orderOf_dvd_card)
                let a := (orderOf h).factorization 2
                let b := (orderOf h).factorization 3
                have hord_fac : orderOf h = 2 ^ a * 3 ^ b :=
                  eq_pow2_mul_pow3_of_prime_dvd (orderOf_pos h).ne' hord_23
                let h' : H0 := h ^ (2 ^ a)
                have hh'_ord : orderOf h' = 3 ^ b := by
                  dsimp [h']
                  rw [orderOf_pow_of_dvd (by positivity) (by rw [hord_fac]; exact dvd_mul_right _ _),
                    hord_fac, Nat.mul_div_cancel_left _ (by positivity)]
                have hiter_h : ∀ m : ℕ, ρ0 (h ^ m) v = ((3 : ZMod 13) ^ m) • v := fun m => by
                  induction m with
                  | zero => simp
                  | succ m ih =>
                    rw [pow_succ', map_mul, LinearEquiv.mul_apply, ih, map_smul, hρh, smul_smul, ← pow_succ]
                have hρh' : ρ0 h' v = ((3 : ZMod 13) ^ (2 ^ a)) • v := hiter_h (2 ^ a)
                have h3_2a : (3 : ZMod 13) ^ (2 ^ a) = 3 ∨ (3 : ZMod 13) ^ (2 ^ a) = 9 := by
                  have h33 : (3 : ZMod 13) ^ 3 = 1 := by decide
                  have hmod : 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
                    induction a with
                    | zero => left; decide
                    | succ k ihk =>
                      rcases ihk with h1 | h2
                      · right; rw [pow_succ, Nat.mul_mod, h1]
                      · left; rw [pow_succ, Nat.mul_mod, h2]
                  have hdiv := (Nat.div_add_mod (2 ^ a) 3).symm
                  rcases hmod with h1 | h2
                  · left; rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul, h1, pow_one]
                  · right; rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul, h2]; decide
                have hb_eq1 : b = 1 := by
                  by_contra hne1
                  rcases (show b = 0 ∨ 2 ≤ b by omega) with hb0 | hb2
                  · rw [hb0, pow_zero] at hh'_ord
                    have hh'1 : h' = 1 := orderOf_eq_one_iff.mp hh'_ord
                    rw [hh'1, map_one, linearEquiv_one_apply] at hρh'
                    rcases h3_2a with h3 | h9
                    · rw [h3] at hρh'
                      have h2 : (2 : ZMod 13) • v = 0 := by
                        have : (3 : ZMod 13) • v - (1 : ZMod 13) • v = 0 := by rw [← hρh', one_smul, sub_self]
                        rwa [← sub_smul] at this
                      exact hv0 (by
                        calc v = ((7 : ZMod 13) * 2) • v := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
                        _ = (7 : ZMod 13) • ((2 : ZMod 13) • v) := mul_smul 7 2 _
                        _ = 0 := by rw [h2, smul_zero])
                    · rw [h9] at hρh'
                      have h8 : (8 : ZMod 13) • v = 0 := by
                        have : (9 : ZMod 13) • v - (1 : ZMod 13) • v = 0 := by rw [← hρh', one_smul, sub_self]
                        rwa [← sub_smul] at this
                      exact hv0 (by
                        calc v = ((5 : ZMod 13) * 8) • v := by have : (5 : ZMod 13) * 8 = 1 := (by decide); rw [this, one_smul]
                        _ = (5 : ZMod 13) • ((8 : ZMod 13) • v) := mul_smul 5 8 _
                        _ = 0 := by rw [h8, smul_zero])
                  ·
                    have hh'3_ne1 : h' ^ 3 ≠ 1 := fun h1 => by
                      have hd := orderOf_dvd_of_pow_eq_one h1; rw [hh'_ord] at hd
                      have h9 : 9 ≤ 3 ^ b := calc 9 = 3 ^ 2 := by norm_num
                        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hb2
                      have := Nat.le_of_dvd (by omega) hd; omega
                    have hfix3 : ρ0 (h' ^ 3) v = v := by
                      rw [map_pow]
                      have h1 : ∀ m : ℕ, ((ρ0 h') ^ m) v = (((3 : ZMod 13) ^ (2 ^ a)) ^ m) • v := fun m => by
                        induction m with
                        | zero => simp
                        | succ m ih => rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, hρh', smul_smul, ← pow_succ]
                      rw [h1 3, ← pow_mul, mul_comm (2 ^ a) 3, pow_mul, show (3 : ZMod 13) ^ 3 = 1 by decide,
                        one_pow, one_smul]
                    have hx_eq1 := hfpf_H0 (h' ^ 3) hh'3_ne1 x (Additive.ofMul.injective hfix3)
                    exact hx_ne1 (congrArg Subtype.val hx_eq1)
                rw [hb_eq1, pow_one] at hh'_ord
                have hh'_in_c : h' ∈ Subgroup.zpowers c := hc_uniq h' hh'_ord
                rcases mem_zpowers_of_orderOf_three hc3 hh'_in_c with h1 | hc1 | hc2
                · rw [h1, orderOf_one] at hh'_ord; omega
                · rw [hc1] at hρh'
                  rcases h3_2a with h3 | h9
                  · left; rwa [h3] at hρh'
                  · right; rwa [h9] at hρh'
                · have hc_eq : c = h' ^ 2 := by
                    rw [hc2, ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, pow_one,
                      ← hc3, pow_orderOf_eq_one, one_mul]
                  rw [hc_eq, map_pow, sq, LinearEquiv.mul_apply, hρh', map_smul, hρh', smul_smul]
                  rcases h3_2a with h3 | h9
                  · right; rw [h3, show (3 : ZMod 13) * 3 = 9 by decide]
                  · left; rw [h9, show (9 : ZMod 13) * 9 = 3 by decide]
            have hscalar : (∀ v : Additive ΩK, ρ0 c v = (3 : ZMod 13) • v) ∨
                (∀ v : Additive ΩK, ρ0 c v = (9 : ZMod 13) • v) := by
              by_contra hnot; push Not at hnot
              rcases hnot with ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
              have hu9 : ρ0 c u = (9 : ZMod 13) • u := (hc_eig u).resolve_left hu
              have hw3 : ρ0 c w = (3 : ZMod 13) • w := (hc_eig w).resolve_right hw
              rcases hc_eig (u + w) with h3 | h9
              · rw [map_add, hu9, hw3, smul_add] at h3
                have h6 : (6 : ZMod 13) • u = 0 := by
                  have hsub : (9 : ZMod 13) • u + (3 : ZMod 13) • w - ((3 : ZMod 13) • u + (3 : ZMod 13) • w) = 0 := by
                    rw [h3, sub_self]
                  have : (9 : ZMod 13) • u - (3 : ZMod 13) • u = 0 := by simpa [add_sub_add_right_eq_sub] using hsub
                  rwa [← sub_smul] at this
                have hu0 : u = 0 := by
                  calc u = ((11 : ZMod 13) * 6) • u := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
                  _ = (11 : ZMod 13) • ((6 : ZMod 13) • u) := mul_smul 11 6 _
                  _ = 0 := by rw [h6, smul_zero]
                exact hu (by rw [hu0, map_zero, smul_zero])
              · rw [map_add, hu9, hw3, smul_add] at h9
                have h6 : (6 : ZMod 13) • w = 0 := by
                  have hsub : (9 : ZMod 13) • u + (9 : ZMod 13) • w - ((9 : ZMod 13) • u + (3 : ZMod 13) • w) = 0 := by
                    rw [← h9, sub_self]
                  have : (9 : ZMod 13) • w - (3 : ZMod 13) • w = 0 := by simpa [add_sub_add_left_eq_sub] using hsub
                  rwa [← sub_smul] at this
                have hw0 : w = 0 := by
                  calc w = ((11 : ZMod 13) * 6) • w := by have : (11 : ZMod 13) * 6 = 1 := (by decide); rw [this, one_smul]
                  _ = (11 : ZMod 13) • ((6 : ZMod 13) • w) := mul_smul 11 6 _
                  _ = 0 := by rw [h6, smul_zero]
                exact hw (by rw [hw0, map_zero, smul_zero])
            intro h; apply hfaith0; apply LinearEquiv.ext; intro v
            rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
            rcases hscalar with hs | hs
            · rw [hs, hs, map_smul]
            · rw [hs, hs, map_smul]
          have hnot9_H0 : ¬ (9 ∣ Fintype.card H0) := by
            intro h9
            obtain ⟨P3⟩ := Sylow.nonempty (p := 3) (G := H0)
            have h9_P3 : 9 ∣ Fintype.card P3 := by
              rw [← Nat.card_eq_fintype_card, P3.card_eq_multiplicity, Nat.card_eq_fintype_card]
              have h2_le : 2 ≤ (Fintype.card H0).factorization 3 :=
                (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Fintype.card_ne_zero).mp h9
              exact Nat.pow_dvd_pow 3 h2_le
            obtain ⟨gP, hgP_top⟩ := hcyc3_H0 P3
            have hgP_ord : orderOf gP = Fintype.card P3 := by
              rw [← Nat.card_zpowers, hgP_top, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Subgroup.topEquiv (G := P3)).toEquiv
            let w : H0 := (gP ^ (Fintype.card P3 / 9)).1
            have hw_ord : orderOf w = 9 := by
              have hdiv_pos : 0 < Fintype.card P3 / 9 := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos h9_P3) (by omega)
              have hw_eq : orderOf (gP ^ (Fintype.card P3 / 9)) = orderOf w :=
                Subgroup.orderOf_mk (gP ^ (Fintype.card P3 / 9)).1 (gP ^ (Fintype.card P3 / 9)).2
              rw [← hw_eq, orderOf_pow_of_dvd hdiv_pos.ne'
                (by rw [hgP_ord]; exact Nat.div_dvd_of_dvd h9_P3), hgP_ord, Nat.div_div_self h9_P3 (by omega)]
            have : NeZero (orderOf w) := ⟨by rw [hw_ord]; omega⟩
            let e9 : (ZMod (orderOf w))ˣ ≃* (ZMod 9)ˣ :=
              Units.mapEquiv (ZMod.ringEquivCongr hw_ord).toMulEquiv
            have hcard9 : Fintype.card (ZMod (orderOf w))ˣ = 6 := by
              rw [Fintype.card_congr e9.toEquiv]; decide
            have hB_ge3 : 3 ≤ Fintype.card (BSubgroup H0 w) := by
              have hb := card_units_le_two_mul_card_BSubgroup w (hSR_H0 w); rw [hcard9] at hb; omega
            have hex_u : ∃ u : (ZMod (orderOf w))ˣ, u ∈ BSubgroup H0 w ∧
                (u : ZMod (orderOf w)).val ≠ 1 ∧ (u : ZMod (orderOf w)).val ≠ 8 := by
              by_contra hall; push Not at hall
              let S2 : Finset (ZMod (orderOf w))ˣ :=
                Finset.univ.filter (fun u => (u : ZMod (orderOf w)).val = 1 ∨ (u : ZMod (orderOf w)).val = 8)
              have hS2_card : S2.card = 2 := by
                have h9_2 : (Finset.univ.filter (fun v : (ZMod 9)ˣ => (v : ZMod 9).val = 1 ∨ (v : ZMod 9).val = 8)).card = 2 := by decide
                rw [← h9_2]
                refine Finset.card_bij (fun u _ => e9 u) ?_ (fun _ _ _ _ h => e9.injective h) ?_
                · intro u hu
                  have hv : ((e9 u : (ZMod 9)ˣ) : ZMod 9).val = (u : ZMod (orderOf w)).val :=
                    ZMod.ringEquivCongr_val hw_ord (u : ZMod (orderOf w))
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact (Finset.mem_filter.mp hu).2⟩
                · intro v hv
                  refine ⟨e9.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e9.apply_symm_apply v⟩
                  have hv' := ZMod.ringEquivCongr_val hw_ord ((e9.symm v) : ZMod (orderOf w))
                  change ((e9 (e9.symm v) : (ZMod 9)ˣ) : ZMod 9).val = _ at hv'
                  rw [e9.apply_symm_apply] at hv'; rw [← hv']; exact (Finset.mem_filter.mp hv).2
              have hle : (Finset.univ.filter (fun u : (ZMod (orderOf w))ˣ => u ∈ BSubgroup H0 w)).card ≤ S2.card :=
                Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
                  have h := hall u (Finset.mem_filter.mp hu).2
                  by_cases h1 : (u : ZMod (orderOf w)).val = 1
                  · exact Or.inl h1
                  · exact Or.inr (h h1)⟩)
              rw [← Fintype.card_subtype, hS2_card] at hle; omega
            obtain ⟨u, huB, hu1, hu8⟩ := hex_u
            rcases isConj_iff.mp huB with ⟨x, hx⟩
            let k := (u : ZMod (orderOf w)).val
            have hk_sq : (k * k) % 9 = 4 ∨ (k * k) % 9 = 7 := by
              have hv : ((e9 u : (ZMod 9)ˣ) : ZMod 9).val = k := ZMod.ringEquivCongr_val hw_ord (u : ZMod (orderOf w))
              have hcases : ∀ v : (ZMod 9)ˣ, (v : ZMod 9).val ≠ 1 → (v : ZMod 9).val ≠ 8 →
                  ((v : ZMod 9).val * (v : ZMod 9).val) % 9 = 4 ∨ ((v : ZMod 9).val * (v : ZMod 9).val) % 9 = 7 := by decide
              rw [← hv]; exact hcases (e9 u) (hv.symm ▸ hu1) (hv.symm ▸ hu8)
            let x2 := x ^ 2
            have hx2_w : x2 * w * x2⁻¹ = w ^ (k * k) := by
              have h1 := conj_pow_iterate hx 2
              simpa [x2, sq] using h1
            let ax := (orderOf x2).factorization 2
            let bx := (orderOf x2).factorization 3
            have hx2_fac : orderOf x2 = 2 ^ ax * 3 ^ bx :=
              eq_pow2_mul_pow3_of_prime_dvd (orderOf_pos x2).ne'
                (fun q hq hqd => h23_H0 q hq (dvd_trans hqd orderOf_dvd_card))
            let y : H0 := x2 ^ (2 ^ ax)
            have hy_3 : y ^ (3 ^ bx) = 1 := by
              dsimp [y]; rw [← pow_mul, ← hx2_fac, pow_orderOf_eq_one]
            have hy_w : y * w * y⁻¹ = w ^ ((k * k) ^ (2 ^ ax)) := conj_pow_iterate hx2_w (2 ^ ax)
            have hpow_ne1 : (k * k) ^ (2 ^ ax) % 9 = 4 ∨ (k * k) ^ (2 ^ ax) % 9 = 7 := by
              have hstep : ∀ (r t : ℕ), (r % 9 = 4 ∨ r % 9 = 7) → r ^ (2 ^ t) % 9 = 4 ∨ r ^ (2 ^ t) % 9 = 7 := by
                intro r t hr; induction t with
                | zero => simpa using hr
                | succ t iht =>
                  rw [pow_succ, pow_mul, Nat.pow_mod]
                  rcases iht with h4 | h7
                  · right; rw [h4]
                  · left; rw [h7]
              exact hstep (k * k) ax hk_sq
            have hy_norm_w : y ∈ Subgroup.normalizer (Subgroup.zpowers w) := by
              refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers w : Set H0)) ?_
              rintro _ ⟨m, rfl⟩; refine ⟨m * (((k * k) ^ (2 ^ ax) : ℕ) : ℤ), ?_⟩
              calc w ^ (m * (((k * k) ^ (2 ^ ax) : ℕ) : ℤ)) = (w ^ ((k * k) ^ (2 ^ ax))) ^ m := by
                    rw [mul_comm, zpow_mul, zpow_natCast]
              _ = (y * w * y⁻¹) ^ m := by rw [← hy_w]
              _ = y * w ^ m * y⁻¹ := (map_zpow (MulAut.conj y) w m).symm
            let N3 : Subgroup H0 := Subgroup.zpowers w ⊔ Subgroup.zpowers y
            have hN3_pg : IsPGroup 3 N3 := by
              have hnorm_sub : (Subgroup.zpowers w).subgroupOf N3 |>.Normal :=
                { conj_mem := fun ⟨u, hu⟩ huw ⟨g, hg⟩ => by
                    change g * u * g⁻¹ ∈ Subgroup.zpowers w
                    have hgN : g ∈ Subgroup.normalizer (Subgroup.zpowers w) := by
                      have hle : N3 ≤ Subgroup.normalizer (Subgroup.zpowers w) :=
                        sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hy_norm_w)
                      exact hle hg
                    exact (Subgroup.mem_normalizer_iff.mp hgN u).mp huw }
              have hq_pg : IsPGroup 3 (N3 ⧸ (Subgroup.zpowers w).subgroupOf N3) := by
                intro q; obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
                have hmem_y : g ∈ Subgroup.closure ((Subgroup.zpowers w : Set H0) ∪ (Subgroup.zpowers y : Set H0)) := by
                  rwa [← Subgroup.sup_eq_closure]
                have hyN3 : y ∈ N3 := Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
                have hpow3 : (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨g, hg⟩) ^ (3 ^ bx) = 1 := by
                  have hmap : ∀ z (hz : z ∈ N3),
                      (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨z, hz⟩) ∈
                        Subgroup.zpowers (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨y, hyN3⟩) := by
                    intro z hz
                    have hz_cl : z ∈ Subgroup.closure ((Subgroup.zpowers w : Set H0) ∪ (Subgroup.zpowers y : Set H0)) := by
                      rwa [← Subgroup.sup_eq_closure]
                    refine Subgroup.closure_induction
                      (p := fun z _ => ∀ hz : z ∈ N3,
                        (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨z, hz⟩) ∈
                          Subgroup.zpowers (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨y, hyN3⟩))
                      ?_ ?_ ?_ ?_ hz_cl hz
                    · intro a ha haN
                      rcases ha with haw | hay
                      · have h1 : QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) ⟨a, haN⟩ = 1 :=
                          (mk'_eq_one_iff _ _).mpr haw
                        rw [h1]; exact one_mem _
                      · rcases Subgroup.mem_zpowers_iff.mp hay with ⟨m, rfl⟩
                        exact ⟨m, by dsimp only; rw [← map_zpow]; rfl⟩
                    · intro _; exact one_mem _
                    · intro a b ha hb iha ihb habN
                      have haN : a ∈ N3 := by dsimp [N3]; rwa [Subgroup.sup_eq_closure]
                      have hbN : b ∈ N3 := by dsimp [N3]; rwa [Subgroup.sup_eq_closure]
                      have hmul : (⟨a * b, habN⟩ : N3) = ⟨a, haN⟩ * ⟨b, hbN⟩ := rfl
                      rw [hmul, map_mul]; exact mul_mem (iha haN) (ihb hbN)
                    · intro a ha iha ha'N
                      have haN : a ∈ N3 := by dsimp [N3]; rwa [Subgroup.sup_eq_closure]
                      have hinv : (⟨a⁻¹, ha'N⟩ : N3) = (⟨a, haN⟩ : N3)⁻¹ := rfl
                      rw [hinv, map_inv]; exact inv_mem (iha haN)
                  rcases Subgroup.mem_zpowers_iff.mp (hmap g hg) with ⟨m, hm⟩
                  rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, ← map_pow]
                  have hy1 : (⟨y, hyN3⟩ : N3) ^ (3 ^ bx) = 1 := Subtype.ext hy_3
                  rw [hy1, map_one, one_zpow]
                exact ⟨bx, hpow3⟩
              have hw_pg : IsPGroup 3 ((Subgroup.zpowers w).subgroupOf N3) := fun ⟨⟨u, _⟩, hu⟩ => by
                rcases Subgroup.mem_zpowers_iff.mp hu with ⟨m, hm⟩
                refine ⟨2, Subtype.ext (Subtype.ext (by
                  change u ^ 9 = 1
                  have hu_eq : w ^ m = u := hm
                  rw [← hu_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                    ← hw_ord, pow_orderOf_eq_one, one_zpow]))⟩
              intro x
              obtain ⟨r1, hr1⟩ := hq_pg (QuotientGroup.mk' ((Subgroup.zpowers w).subgroupOf N3) x)
              have hmem : x ^ (3 ^ r1) ∈ (Subgroup.zpowers w).subgroupOf N3 :=
                (mk'_eq_one_iff _ _).mp (by rwa [map_pow])
              obtain ⟨r2, hr2⟩ := hw_pg ⟨x ^ (3 ^ r1), hmem⟩
              exact ⟨r1 + r2, by rw [pow_add, pow_mul]; exact congrArg Subtype.val hr2⟩
            obtain ⟨P3', hle_P3'⟩ := hN3_pg.exists_le_sylow
            obtain ⟨g', hg'_top⟩ := hcyc3_H0 P3'
            have hP3'_comm : ∀ a b : P3', a * b = b * a := fun a b => by
              rcases Subgroup.mem_zpowers_iff.mp (hg'_top ▸ Subgroup.mem_top a) with ⟨ma, rfl⟩
              rcases Subgroup.mem_zpowers_iff.mp (hg'_top ▸ Subgroup.mem_top b) with ⟨mb, rfl⟩
              rw [← zpow_add, ← zpow_add, add_comm]
            have hyw_eq : y * w = w * y := congrArg Subtype.val
              (hP3'_comm ⟨y, hle_P3' (Subgroup.mem_sup_right (Subgroup.mem_zpowers y))⟩
                ⟨w, hle_P3' (Subgroup.mem_sup_left (Subgroup.mem_zpowers w))⟩)
            have hw_eq : w ^ ((k * k) ^ (2 ^ ax)) = w := by rw [← hy_w, hyw_eq]; group
            have hmod := pow_inj_mod.mp (hw_eq.trans (pow_one w).symm)
            rw [hw_ord] at hmod
            rcases hpow_ne1 with h4 | h7 <;> omega
          obtain ⟨S2⟩ := Sylow.nonempty (p := 2) (G := H0)
          have hS2_iso : ∃ e : S2 ≃* (H0 ⧸ Subgroup.zpowers c), ∀ s : S2, e s = QuotientGroup.mk' (Subgroup.zpowers c) s.1 := by
            let f : S2 →* (H0 ⧸ Subgroup.zpowers c) := (QuotientGroup.mk' (Subgroup.zpowers c)).comp S2.toSubgroup.subtype
            have hf_inj : Function.Injective f := by
              rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
              intro s hs
              have hs_c : s.1 ∈ Subgroup.zpowers c := (mk'_eq_one_iff (Subgroup.zpowers c) s.1).mp hs
              obtain ⟨r, hr⟩ := S2.isPGroup' s
              have hs3 : s.1 ^ 3 = 1 := by
                rcases Subgroup.mem_zpowers_iff.mp hs_c with ⟨m, hm⟩
                rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                  ← hc3, pow_orderOf_eq_one, one_zpow]
              exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
                ((by decide : Nat.Coprime 2 3).pow_left r)
                (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
                (orderOf_dvd_of_pow_eq_one hs3)))
            have hcard_eq : Fintype.card S2 = Fintype.card (H0 ⧸ Subgroup.zpowers c) := by
              have hH0_23 : Fintype.card H0 = 2 ^ (Fintype.card H0).factorization 2 * 3 := by
                have hfac := eq_pow2_mul_pow3_of_prime_dvd Fintype.card_ne_zero h23_H0
                have h3_1 : (Fintype.card H0).factorization 3 = 1 := by
                  have hge1 : 1 ≤ (Fintype.card H0).factorization 3 :=
                    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Fintype.card_ne_zero).mp
                      (by rw [pow_one, ← hc3]; exact orderOf_dvd_card)
                  have hlt2 : ¬ (2 ≤ (Fintype.card H0).factorization 3) := fun h2 =>
                    hnot9_H0 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three Fintype.card_ne_zero).mpr h2)
                  omega
                rw [h3_1, pow_one] at hfac; exact hfac
              have hS2_card : Fintype.card S2 = 2 ^ (Fintype.card H0).factorization 2 := by
                rw [← Nat.card_eq_fintype_card, S2.card_eq_multiplicity, Nat.card_eq_fintype_card]
              have hmul := Subgroup.card_mul_index (Subgroup.zpowers c)
              rw [Nat.card_zpowers, hc3, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
                Nat.card_eq_fintype_card, hH0_23] at hmul
              omega
            exact ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩), fun _ => rfl⟩
          obtain ⟨eS2, heS2⟩ := hS2_iso
          have hSR_S2 : IsSemiRational S2 :=
            (hSR_H0.quotient (Subgroup.zpowers c)).of_surjective eS2.symm.toMonoidHom eS2.symm.surjective
          have h2_in_S2 : ∀ h : H0, ∀ k : ℕ, h ^ (2 ^ k) = 1 → h ∈ (S2 : Subgroup H0) := by
            intro h k hk
            let s : S2 := eS2.symm (QuotientGroup.mk' (Subgroup.zpowers c) h)
            have hsc : h * s.1⁻¹ ∈ Subgroup.zpowers c := (mk'_eq_one_iff (Subgroup.zpowers c) _).mp (by
              rw [map_mul, map_inv, ← heS2 s, eS2.apply_symm_apply, mul_inv_cancel])
            have hcomm_hs : Commute h s.1⁻¹ := by
              rcases Subgroup.mem_zpowers_iff.mp hsc with ⟨m, hm⟩
              have heq : h = c ^ m * s.1 := by calc h = (h * s.1⁻¹) * s.1 := by group
                _ = c ^ m * s.1 := by rw [← hm]
              have hcs : c ^ m * s.1 = s.1 * c ^ m := by
                have hiter : ∀ n : ℤ, c ^ n * s.1 = s.1 * c ^ n := fun n => by
                  induction n using Int.induction_on with
                  | zero => simp
                  | succ n ih => rw [zpow_add, zpow_one, mul_assoc, ← hc_cent s.1, ← mul_assoc, ih, mul_assoc]
                  | pred n ih =>
                    have hci : c⁻¹ * s.1 = s.1 * c⁻¹ := by
                      calc c⁻¹ * s.1 = c⁻¹ * (s.1 * c) * c⁻¹ := by group
                      _ = c⁻¹ * (c * s.1) * c⁻¹ := by rw [← hc_cent s.1]
                      _ = s.1 * c⁻¹ := by group
                    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_assoc, hci, ← mul_assoc, ih, mul_assoc]
                exact hiter m
              rw [commute_iff_eq, heq]; calc c ^ m * s.1 * s.1⁻¹ = c ^ m := by group
              _ = s.1⁻¹ * (s.1 * c ^ m) := by group
              _ = s.1⁻¹ * (c ^ m * s.1) := by rw [← hcs]
            obtain ⟨r, hr⟩ := S2.isPGroup' s
            have hpow2 : (h * s.1⁻¹) ^ (2 ^ (k + r)) = 1 := by
              have hs2r : s.1 ^ (2 ^ r) = 1 := by simpa using congrArg Subtype.val hr
              rw [hcomm_hs.mul_pow, pow_add, pow_mul, hk, one_pow, one_mul, inv_pow,
                mul_comm (2 ^ k), pow_mul, hs2r, one_pow, inv_one]
            have hpow3 : (h * s.1⁻¹) ^ 3 = 1 := by
              rcases Subgroup.mem_zpowers_iff.mp hsc with ⟨m, hm⟩
              rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                ← hc3, pow_orderOf_eq_one, one_zpow]
            have h1 : h * s.1⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
              ((by decide : Nat.Coprime 2 3).pow_left (k + r))
              (orderOf_dvd_of_pow_eq_one hpow2) (orderOf_dvd_of_pow_eq_one hpow3))
            have : h = s.1 := mul_inv_eq_one.mp h1
            rw [this]; exact s.2
          have hzH0_S2 : zH0 ∈ (S2 : Subgroup H0) := h2_in_S2 zH0 1 (by simpa using hzH0_sq)
          have h4_S2 : ∃ q : S2, orderOf q = 4 := by
            obtain ⟨h12, hh12⟩ := h12_H0
            have h4 : orderOf (h12 ^ 3) = 4 := by
              rw [orderOf_pow_of_dvd (by omega) (by rw [hh12]; decide), hh12]
            have hmem : h12 ^ 3 ∈ (S2 : Subgroup H0) := h2_in_S2 (h12 ^ 3) 2 (by
              rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← h4, pow_orderOf_eq_one])
            exact ⟨⟨h12 ^ 3, hmem⟩, by rw [Subgroup.orderOf_mk]; exact h4⟩
          have hS2_types := sr_2group_unique_involution_order S2.isPGroup' hSR_S2
            (z := ⟨zH0, hzH0_S2⟩) (fun h => hzH0_ne1 (congrArg Subtype.val h))
            (Subtype.ext hzH0_sq)
            (fun x hx => by
              rcases huniq_H0 x.1 (congrArg Subtype.val hx) with h1 | hz
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext hz))
            h4_S2
          rcases hS2_types with ⟨hcard4, a4, ha4_ord⟩ | hQ8_or_Q16
          ·
            have hH0_ab : ∀ x y : H0, x * y = y * x := by
              have hS2_ab : ∀ x y : S2, x * y = y * x := by
                have hgen : Subgroup.zpowers a4 = ⊤ := Subgroup.eq_top_of_card_eq _
                  (by rw [Nat.card_zpowers, ha4_ord, Nat.card_eq_fintype_card, hcard4])
                intro x y
                rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top x) with ⟨mx, rfl⟩
                rcases Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top y) with ⟨my, rfl⟩
                rw [← zpow_add, ← zpow_add, add_comm]
              have hdecomp : ∀ x : H0, ∃ (m : ℤ) (s : S2), x = c ^ m * s.1 := fun x => by
                let s : S2 := eS2.symm (QuotientGroup.mk' (Subgroup.zpowers c) x)
                have hmem : x * s.1⁻¹ ∈ Subgroup.zpowers c := (mk'_eq_one_iff (Subgroup.zpowers c) _).mp (by
                  rw [map_mul, map_inv, ← heS2 s, eS2.apply_symm_apply, mul_inv_cancel])
                rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
                exact ⟨m, s, by calc x = (x * s.1⁻¹) * s.1 := by group
                  _ = c ^ m * s.1 := by rw [← hm]⟩
              have hc_zpow_comm : ∀ (n : ℤ) (y : H0), c ^ n * y = y * c ^ n := fun n y => by
                induction n using Int.induction_on with
                | zero => simp
                | succ n ih => rw [zpow_add, zpow_one, mul_assoc, ← hc_cent y, ← mul_assoc, ih, mul_assoc]
                | pred n ih =>
                  have hci : c⁻¹ * y = y * c⁻¹ := by
                    calc c⁻¹ * y = c⁻¹ * (y * c) * c⁻¹ := by group
                    _ = c⁻¹ * (c * y) * c⁻¹ := by rw [← hc_cent y]
                    _ = y * c⁻¹ := by group
                  rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_assoc, hci, ← mul_assoc, ih, mul_assoc]
              intro x y
              obtain ⟨mx, sx, rfl⟩ := hdecomp x
              obtain ⟨my, sy, rfl⟩ := hdecomp y
              calc c ^ mx * sx.1 * (c ^ my * sy.1) = c ^ mx * (sx.1 * c ^ my) * sy.1 := by group
              _ = c ^ mx * (c ^ my * sx.1) * sy.1 := by rw [hc_zpow_comm my sx.1]
              _ = (c ^ mx * c ^ my) * (sx.1 * sy.1) := by group
              _ = (c ^ my * c ^ mx) * (sy.1 * sx.1) := by
                    have hab : sx.1 * sy.1 = sy.1 * sx.1 := congrArg Subtype.val (hS2_ab sx sy)
                    rw [← zpow_add, ← zpow_add, add_comm mx my, hab]
              _ = c ^ my * (c ^ mx * sy.1) * sx.1 := by group
              _ = c ^ my * (sy.1 * c ^ mx) * sx.1 := by rw [hc_zpow_comm mx sy.1]
              _ = c ^ my * sy.1 * (c ^ mx * sx.1) := by group
            obtain ⟨w12, hw12_ord⟩ := h12_H0
            have hB1 : Fintype.card (BSubgroup H0 w12) ≤ 1 := by
              have hsub : Subsingleton (BSubgroup H0 w12) := ⟨fun a b => by
                have h1 : ∀ u ∈ BSubgroup H0 w12, u = 1 := fun u hu => by
                  rcases isConj_iff.mp hu with ⟨x, hx⟩
                  rw [hH0_ab x w12, mul_inv_cancel_right] at hx
                  have hmod := pow_inj_mod.mp ((pow_one w12).trans hx)
                  apply Units.ext
                  have hlt := ZMod.val_lt (u : ZMod (orderOf w12))
                  have h1lt : 1 < orderOf w12 := by rw [hw12_ord]; omega
                  rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt] at hmod
                  rw [← ZMod.natCast_zmod_val (u : ZMod (orderOf w12)), ← hmod, Nat.cast_one]; rfl
                exact Subtype.ext ((h1 a.1 a.2).trans (h1 b.1 b.2).symm)⟩
              exact Fintype.card_le_one_iff_subsingleton.mpr hsub
            have hcard_u : Fintype.card (ZMod (orderOf w12))ˣ = 4 := by
              rw [ZMod.card_units_eq_totient, hw12_ord]; decide
            have hb := card_units_le_two_mul_card_BSubgroup w12 (hSR_H0 w12); omega
          ·
            have hρz0 : ∀ v : Additive ΩK, ρ0 zH0 v = -v := fun v => by
              obtain ⟨z0, _, hz0_map, hz0_inv⟩ := hex_z0
              have hpi0_z0 : π0 z0 = zH0 := by change QuotientGroup.mk' Kbar (πU z0) = zH0; rw [hz0_map]
              rw [← hpi0_z0]
              change Additive.ofMul (actH0 (π0 z0) (Additive.toMul v)) = Additive.ofMul ((Additive.toMul v)⁻¹)
              congr 1; apply Subtype.ext; rw [hactH0_eq z0 (Additive.toMul v)]
              rcases (Additive.toMul v).2 with ⟨kv, hkv, _⟩
              rw [← hkv, hz0_inv kv]
              change (kv⁻¹).1.1 = ((Additive.toMul v).1)⁻¹
              rw [← hkv]; rfl
            let S4 : Finset S2 := Finset.univ.filter (fun q : S2 => orderOf q = 4)
            have hS4_card_le10 : S4.card ≤ 10 := by
              rcases hQ8_or_Q16 with ⟨hcard8, _⟩ | ⟨hcard16, a8, b8, ha8_ord, _, _, _, _, _⟩
              · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard8]; omega)
              · let bad : Finset S2 := {1, ⟨zH0, hzH0_S2⟩, a8, a8 ^ 3, a8 ^ 5, a8 ^ 7}
                have hbad_ord : ∀ x ∈ bad, orderOf x ≠ 4 := by
                  intro x hx; simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · rw [orderOf_one]; omega
                  · intro h4; have hd := orderOf_dvd_of_pow_eq_one (Subtype.ext hzH0_sq : (⟨zH0, hzH0_S2⟩ : S2) ^ 2 = 1)
                    rw [h4] at hd; exact absurd hd (by decide)
                  · rw [ha8_ord]; omega
                  · rw [orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega
                  · rw [orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega
                  · rw [orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega
                have hbad_card : bad.card = 6 := by
                  have hne_pow : ∀ m n : ℕ, m < 8 → n < 8 → m ≠ n → a8 ^ m ≠ a8 ^ n := by
                    intro m n hm hn hmn heq
                    have h1 := pow_inj_mod.mp heq
                    rw [ha8_ord, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h1; exact hmn h1
                  have hz_ord2 : orderOf (⟨zH0, hzH0_S2⟩ : S2) = 2 := by
                    have hd := orderOf_dvd_of_pow_eq_one (Subtype.ext hzH0_sq : (⟨zH0, hzH0_S2⟩ : S2) ^ 2 = 1)
                    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
                    · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp h1)) hzH0_ne1
                    · exact h2
                  have hne_ord : ∀ x y : S2, orderOf x ≠ orderOf y → x ≠ y := fun x y h heq => h (heq ▸ rfl)
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp only [Finset.mem_singleton]; exact hne_pow 5 7 (by omega) (by omega) (by omega)
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hne_pow 3 5 (by omega) (by omega) (by omega), hne_pow 3 7 (by omega) (by omega) (by omega)⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    refine ⟨?_, ?_, ?_⟩
                    · simpa using hne_pow 1 3 (by omega) (by omega) (by omega)
                    · simpa using hne_pow 1 5 (by omega) (by omega) (by omega)
                    · simpa using hne_pow 1 7 (by omega) (by omega) (by omega)
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    refine ⟨hne_ord _ _ (by rw [hz_ord2, ha8_ord]; omega),
                      hne_ord _ _ (by rw [hz_ord2, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega),
                      hne_ord _ _ (by rw [hz_ord2, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega),
                      hne_ord _ _ (by rw [hz_ord2, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega)⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    refine ⟨hne_ord _ _ (by rw [orderOf_one, hz_ord2]; omega),
                      hne_ord _ _ (by rw [orderOf_one, ha8_ord]; omega),
                      hne_ord _ _ (by rw [orderOf_one, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega),
                      hne_ord _ _ (by rw [orderOf_one, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega),
                      hne_ord _ _ (by rw [orderOf_one, orderOf_pow_eq_of_coprime a8 (by rw [ha8_ord]; decide), ha8_ord]; omega)⟩
                have hdisj : Disjoint S4 bad := Finset.disjoint_left.mpr fun x hx4 hxb =>
                  hbad_ord x hxb (Finset.mem_filter.mp hx4).2
                have hle := Finset.card_le_card (Finset.subset_univ (S4 ∪ bad))
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hcard16, hbad_card] at hle; omega
            have hS4_half : ∀ q ∈ S4,
                2 * Module.finrank (ZMod 13) (LinearMap.ker ((ρ0 q.1).toLinearMap - (5 : ZMod 13) • 1)) =
                  Module.finrank (ZMod 13) (Additive ΩK) := by
              intro q hq4
              have hq_ord4 : orderOf q = 4 := (Finset.mem_filter.mp hq4).2
              have hq_sq : q.1 ^ 2 = zH0 := by
                have h4 : q ^ 4 = 1 := hq_ord4 ▸ pow_orderOf_eq_one q
                have hsq2 : (q ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact h4
                have hne1 : q ^ 2 ≠ 1 := fun h1 => by
                  have hd := orderOf_dvd_of_pow_eq_one h1; rw [hq_ord4] at hd; exact absurd hd (by decide)
                exact (huniq_H0 (q.1 ^ 2) (congrArg Subtype.val hsq2)).resolve_left (fun h => hne1 (Subtype.ext h))
              have hzS2_sq : (⟨zH0, hzH0_S2⟩ : S2) ^ 2 = 1 := Subtype.ext hzH0_sq
              have hqS2_sq : q ^ 2 = ⟨zH0, hzH0_S2⟩ := Subtype.ext hq_sq
              have hex_inv : ∃ h : S2, h * q * h⁻¹ = q⁻¹ := by
                rcases hQ8_or_Q16 with ⟨_, i, j, _, _, hi2, hj2, hjij, _, hcos⟩ | ⟨_, a8, b8, ha8_ord, ha84, hb82, hb8a8, _, hcos⟩
                · rcases hcos q with h | h
                  · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
                    exact ⟨j, by calc j * i ^ m * j⁻¹ = (j * i * j⁻¹) ^ m := map_zpow (MulAut.conj j) i m
                      _ = (i ^ m)⁻¹ := by rw [hjij, inv_zpow]⟩
                  · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
                    have hq_eq : q = j * i ^ m := by calc q = j * (j⁻¹ * q) := by group
                      _ = j * i ^ m := by rw [← hm]
                    have hij_ji : i * j * i⁻¹ = j⁻¹ := by
                      have hj_inv : j⁻¹ = j * ⟨zH0, hzH0_S2⟩ := by
                        calc j⁻¹ = j⁻¹ * j ^ 2 * ⟨zH0, hzH0_S2⟩ := by rw [hj2, mul_assoc, ← sq, hzS2_sq, mul_one]
                        _ = j * ⟨zH0, hzH0_S2⟩ := by rw [sq]; group
                      have hi_inv : i⁻¹ = i * ⟨zH0, hzH0_S2⟩ := by
                        calc i⁻¹ = i⁻¹ * i ^ 2 * ⟨zH0, hzH0_S2⟩ := by rw [hi2, mul_assoc, ← sq, hzS2_sq, mul_one]
                        _ = i * ⟨zH0, hzH0_S2⟩ := by rw [sq]; group
                      have hzc : ∀ x : S2, x * ⟨zH0, hzH0_S2⟩ = ⟨zH0, hzH0_S2⟩ * x := fun x => Subtype.ext (by
                        apply hfaith0; apply LinearEquiv.ext; intro v; simp [hρz0])
                      calc i * j * i⁻¹ = i * (j * i⁻¹ * j⁻¹) * j := by group
                      _ = i * (j * i * j⁻¹)⁻¹ * j := by congr 2; exact map_inv (MulAut.conj j) i
                      _ = i * i * j := by rw [hjij, inv_inv]
                      _ = j * ⟨zH0, hzH0_S2⟩ := by rw [← sq, hi2, ← hzc j]
                      _ = j⁻¹ := hj_inv.symm
                    refine ⟨i, ?_⟩
                    have hq_inv : q⁻¹ = q * ⟨zH0, hzH0_S2⟩ := by
                      calc q⁻¹ = q⁻¹ * q ^ 2 * ⟨zH0, hzH0_S2⟩ := by rw [hqS2_sq, mul_assoc, ← sq, hzS2_sq, mul_one]
                      _ = q * ⟨zH0, hzH0_S2⟩ := by rw [sq]; group
                    have hzc : ∀ x : S2, x * ⟨zH0, hzH0_S2⟩ = ⟨zH0, hzH0_S2⟩ * x := fun x => Subtype.ext (by
                      apply hfaith0; apply LinearEquiv.ext; intro v; simp [hρz0])
                    have hj_inv : j⁻¹ = j * ⟨zH0, hzH0_S2⟩ := by
                      calc j⁻¹ = j⁻¹ * j ^ 2 * ⟨zH0, hzH0_S2⟩ := by rw [hj2, mul_assoc, ← sq, hzS2_sq, mul_one]
                      _ = j * ⟨zH0, hzH0_S2⟩ := by rw [sq]; group
                    rw [hq_inv, hq_eq]
                    calc i * (j * i ^ m) * i⁻¹ = (i * j * i⁻¹) * (i * i ^ m * i⁻¹) := by group
                    _ = j⁻¹ * i ^ m := by rw [hij_ji]; congr 1; group
                    _ = j * ⟨zH0, hzH0_S2⟩ * i ^ m := by rw [hj_inv]
                    _ = j * i ^ m * ⟨zH0, hzH0_S2⟩ := by rw [mul_assoc j, ← hzc (i ^ m), ← mul_assoc]
                · rcases hcos q with h | h
                  · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, rfl⟩
                    exact ⟨b8, by calc b8 * a8 ^ m * b8⁻¹ = (b8 * a8 * b8⁻¹) ^ m := map_zpow (MulAut.conj b8) a8 m
                      _ = (a8 ^ m)⁻¹ := by rw [hb8a8, inv_zpow]⟩
                  · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
                    have hq_eq : q = b8 * a8 ^ m := by calc q = b8 * (b8⁻¹ * q) := by group
                      _ = b8 * a8 ^ m := by rw [← hm]
                    refine ⟨a8 ^ 2, ?_⟩
                    have hq_inv : q⁻¹ = q * ⟨zH0, hzH0_S2⟩ := by
                      calc q⁻¹ = q⁻¹ * q ^ 2 * ⟨zH0, hzH0_S2⟩ := by rw [hqS2_sq, mul_assoc, ← sq, hzS2_sq, mul_one]
                      _ = q * ⟨zH0, hzH0_S2⟩ := by rw [sq]; group
                    have hzc : ∀ x : S2, x * ⟨zH0, hzH0_S2⟩ = ⟨zH0, hzH0_S2⟩ * x := fun x => Subtype.ext (by
                      apply hfaith0; apply LinearEquiv.ext; intro v; simp [hρz0])
                    have ha2b : a8 ^ 2 * b8 * (a8 ^ 2)⁻¹ = b8 * ⟨zH0, hzH0_S2⟩ := by
                      have hb_a2 : b8 * (a8 ^ 2)⁻¹ * b8⁻¹ = a8 ^ 2 := by
                        calc b8 * (a8 ^ 2)⁻¹ * b8⁻¹ = (b8 * a8 ^ 2 * b8⁻¹)⁻¹ := map_inv (MulAut.conj b8) (a8 ^ 2)
                        _ = ((b8 * a8 * b8⁻¹) ^ 2)⁻¹ := by congr 1; exact map_pow (MulAut.conj b8) a8 2
                        _ = a8 ^ 2 := by rw [hb8a8, inv_pow, inv_inv]
                      calc a8 ^ 2 * b8 * (a8 ^ 2)⁻¹ = a8 ^ 2 * (b8 * (a8 ^ 2)⁻¹ * b8⁻¹) * b8 := by group
                      _ = a8 ^ 4 * b8 := by rw [hb_a2, ← pow_add]
                      _ = b8 * ⟨zH0, hzH0_S2⟩ := by rw [ha84, ← hzc b8]
                    rw [hq_inv, hq_eq]
                    calc a8 ^ 2 * (b8 * a8 ^ m) * (a8 ^ 2)⁻¹ = (a8 ^ 2 * b8 * (a8 ^ 2)⁻¹) * (a8 ^ 2 * a8 ^ m * (a8 ^ 2)⁻¹) := by group
                    _ = b8 * ⟨zH0, hzH0_S2⟩ * a8 ^ m := by
                          rw [ha2b]; congr 1
                          have hc : a8 ^ 2 * a8 ^ m = a8 ^ m * a8 ^ 2 := by
                            rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
                          rw [hc]; group
                    _ = b8 * a8 ^ m * ⟨zH0, hzH0_S2⟩ := by rw [mul_assoc b8, ← hzc (a8 ^ m), ← mul_assoc]
              obtain ⟨h, hh_inv⟩ := hex_inv
              have hq_sq_ρ : ∀ v : Additive ΩK, ρ0 q.1 (ρ0 q.1 v) = -v := fun v => by
                rw [← LinearEquiv.mul_apply, ← map_mul, ← sq, hq_sq, hρz0]
              have hanti : ∀ v : Additive ΩK, ρ0 h.1 (ρ0 q.1 v) = -(ρ0 q.1 (ρ0 h.1 v)) := fun v => by
                have h1 : h.1 * q.1 = zH0 * q.1 * h.1 := by
                  have hinv' : h.1 * q.1 * h.1⁻¹ = q.1⁻¹ := congrArg Subtype.val hh_inv
                  calc h.1 * q.1 = (h.1 * q.1 * h.1⁻¹) * h.1 := by group
                  _ = q.1⁻¹ * h.1 := by rw [hinv']
                  _ = q.1⁻¹ * q.1 ^ 2 * zH0 * h.1 := by rw [hq_sq, mul_assoc q.1⁻¹ zH0 zH0, ← sq zH0, hzH0_sq, mul_one]
                  _ = zH0 * q.1 * h.1 := by
                        have hzc : q.1 * zH0 = zH0 * q.1 := hfaith0 (by apply LinearEquiv.ext; intro w; simp [hρz0])
                        rw [sq, ← mul_assoc q.1⁻¹ q.1 q.1, inv_mul_cancel, one_mul, hzc]
                rw [← LinearEquiv.mul_apply, ← map_mul, h1, map_mul, map_mul,
                  LinearEquiv.mul_apply, LinearEquiv.mul_apply, hρz0]
              exact half_dim_eigenspace_of_anti_comm (ρ0 q.1) (ρ0 h.1) hq_sq_ρ hanti
            obtain ⟨q0, hq0_ord⟩ := h4_S2
            let r : ℕ := Module.finrank (ZMod 13) (LinearMap.ker ((ρ0 q0.1).toLinearMap - (5 : ZMod 13) • 1))
            have hdimV : Module.finrank (ZMod 13) (Additive ΩK) = 2 * r :=
              (hS4_half q0 (Finset.mem_filter.mpr ⟨Finset.mem_univ q0, hq0_ord⟩)).symm
            have hr_pos : 1 ≤ r := by
              obtain ⟨x0, hx0_mem, hx0_ne1⟩ := exists_ne_one_of_ne_bot hΩK_ne
              have hpos := finrank_pos_of_nontrivial (p := 13) (V := Additive ΩK)
                ⟨Additive.ofMul ⟨x0, hx0_mem⟩, fun h => hx0_ne1 (congrArg Subtype.val (Additive.ofMul.injective h))⟩
              omega
            have hcard_lt : S4.card < 13 ^ r + 1 := by
              have h13r : 13 ≤ 13 ^ r := calc 13 = 13 ^ 1 := (pow_one 13).symm
                _ ≤ 13 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
              omega
            obtain ⟨v, hv0, hv_out⟩ := subspace_union_contradiction_of_lt hr_pos hdimV S4
              (fun q => LinearMap.ker ((ρ0 q.1).toLinearMap - (5 : ZMod 13) • 1)) hcard_lt
              (fun q hq => by have := hS4_half q hq; omega)
            obtain ⟨u0, hu0_mem, hu0_ne1⟩ := exists_ne_one_of_ne_bot hU_ne
            have hu0_ord : orderOf u0 = 3 := by
              rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (hU_exp u0 hu0_mem)) with h1 | h3
              · exact absurd (orderOf_eq_one_iff.mp h1) hu0_ne1
              · exact h3
            let x0 : ΩK := Additive.toMul v
            have hx0_ne1 : x0.1 ≠ 1 := fun h1 => hv0 (by
              change Additive.ofMul x0 = Additive.ofMul 1; congr 1; exact Subtype.ext h1)
            have hx0_ord : orderOf x0.1 = 13 := by
              rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp
                (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val (hΩK_exp x0))) with h1 | h13
              · exact absurd (orderOf_eq_one_iff.mp h1) hx0_ne1
              · exact h13
            have hcomm_x0u0 : Commute x0.1 u0 := hcomm_UK x0.1 x0.2 u0 hu0_mem
            let w39 : G := x0.1 * u0
            have hw39_ord : orderOf w39 = 39 := by
              dsimp [w39]; rw [hcomm_x0u0.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx0_ord, hu0_ord]; decide),
                hx0_ord, hu0_ord]
            obtain ⟨_, _, ⟨t, _, ht4, _, ht_x5⟩, _, _⟩ := order39_rigidity hno2_13 hw39_ord (hSR w39)
            have ht_x0 : t * x0.1 * t⁻¹ = x0.1 ^ 5 := by
              have hw39_3 : w39 ^ 3 = x0.1 ^ 3 := by
                dsimp [w39]; rw [hcomm_x0u0.mul_pow, ← hu0_ord, pow_orderOf_eq_one, mul_one]
              have hx0_eq : (w39 ^ 3) ^ 9 = x0.1 := by
                rw [hw39_3, ← pow_mul, show (3 * 9 : ℕ) = 13 * 2 + 1 by rfl, pow_add, pow_mul,
                  ← hx0_ord, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
              calc t * x0.1 * t⁻¹ = t * (w39 ^ 3) ^ 9 * t⁻¹ := by rw [hx0_eq]
              _ = (t * w39 ^ 3 * t⁻¹) ^ 9 := map_pow (MulAut.conj t) _ 9
              _ = ((w39 ^ 3) ^ 5) ^ 9 := by rw [ht_x5]
              _ = ((w39 ^ 3) ^ 9) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
              _ = x0.1 ^ 5 := by rw [hx0_eq]
            have hρt_v : ρ0 (π0 t) v = (5 : ZMod 13) • v := by
              change Additive.ofMul (actH0 (π0 t) x0) = Additive.ofMul (x0 ^ (5 : ZMod 13).val)
              congr 1; apply Subtype.ext; rw [hactH0_eq t x0, ht_x0]; rfl
            have ht_S2 : π0 t ∈ (S2 : Subgroup H0) := h2_in_S2 (π0 t) 2 (by
              rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ← map_pow, ← ht4, pow_orderOf_eq_one, map_one])
            have ht_ord4 : orderOf (⟨π0 t, ht_S2⟩ : S2) = 4 := by
              rw [Subgroup.orderOf_mk]
              have hd4 : orderOf (π0 t) ∣ 4 := by rw [← ht4]; exact orderOf_map_dvd π0 t
              have hsq_ne1 : (π0 t) ^ 2 ≠ 1 := fun h1 => by
                have h25 : ρ0 ((π0 t) ^ 2) v = ((25 : ZMod 13)) • v := by
                  rw [sq, map_mul, LinearEquiv.mul_apply, hρt_v, map_smul, hρt_v, smul_smul]; rfl
                rw [h1, map_one, linearEquiv_one_apply] at h25
                have h2 : (2 : ZMod 13) • v = 0 := by
                  have h25' : (25 : ZMod 13) = -1 := by decide
                  rw [h25', neg_one_smul] at h25
                  have : v + v = 0 := by calc v + v = (-v) + v := by rw [← h25]
                    _ = 0 := neg_add_cancel v
                  simpa [two_smul] using this
                exact hv0 (by
                  calc v = ((7 : ZMod 13) * 2) • v := by have : (7 : ZMod 13) * 2 = 1 := (by decide); rw [this, one_smul]
                  _ = (7 : ZMod 13) • ((2 : ZMod 13) • v) := mul_smul 7 2 _
                  _ = 0 := by rw [h2, smul_zero])
              have hle4 := Nat.le_of_dvd (by omega) hd4; have hpos := orderOf_pos (π0 t)
              by_contra hne4
              have hd2 : orderOf (π0 t) ∣ 2 := by
                rcases (show orderOf (π0 t) = 1 ∨ orderOf (π0 t) = 2 ∨ orderOf (π0 t) = 3 by omega) with h1 | h2 | h3
                · rw [h1]; exact one_dvd 2
                · rw [h2]
                · rw [h3] at hd4; exact absurd hd4 (by decide)
              exact hsq_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd2)
            exact hv_out ⟨π0 t, ht_S2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord4⟩)
              (by
                rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
                change ρ0 (π0 t) v - (5 : ZMod 13) • v = 0
                rw [hρt_v, sub_self])
        · -- ===================================================================
          -- CASE A2.2 (`[ΩK, U] ≠ ⊥`):
          -- ===================================================================
          obtain ⟨z0, hz0_ord, hz0_map, hz0_inv⟩ := hex_z0
          let CU : Subgroup G :=
            { carrier := {u : G | u ∈ U ∧ ∀ a ∈ ΩK, a * u = u * a}
              one_mem' := ⟨U.one_mem, fun _ _ => by simp⟩
              mul_mem' := fun {u1 u2} ⟨hu1, h1⟩ ⟨hu2, h2⟩ => ⟨U.mul_mem hu1 hu2, fun a ha => by
                calc a * (u1 * u2) = (a * u1) * u2 := by group
                _ = u1 * (a * u2) := by rw [h1 a ha]; group
                _ = u1 * u2 * a := by rw [h2 a ha]; group⟩
              inv_mem' := fun {u} ⟨hu, h1⟩ => ⟨U.inv_mem hu, fun a ha => by
                calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
                _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← h1 a ha]
                _ = u⁻¹ * a := by group⟩ }
          have hCU_norm : CU.Normal :=
            { conj_mem := fun u ⟨huU, huΩ⟩ g => ⟨hU_norm.conj_mem u huU g, fun a ha => by
                have hgaL : g⁻¹ * a * g ∈ L := by
                  have h := hL_norm.conj_mem a (by rcases ha with ⟨k, rfl, _⟩; exact k.1.2) g⁻¹
                  rwa [inv_inv] at h
                obtain ⟨k1, hk1⟩ := hfK_bij.2 ⟨πU (g⁻¹ * a * g), hgaL⟩
                have hk1_eq : πU k1.1.1 = πU (g⁻¹ * a * g) := congrArg Subtype.val hk1
                have hu1U : (g⁻¹ * a * g) * k1.1.1⁻¹ ∈ U := (mk'_eq_one_iff U _).mp (by
                  change πU ((g⁻¹ * a * g) * k1.1.1⁻¹) = 1
                  rw [map_mul, map_inv, hk1_eq, mul_inv_cancel])
                have hk1_Ω : k1.1.1 ∈ ΩK := by
                  refine ⟨k1, rfl, hfK_inj (Subtype.ext (by
                    change πU (k1 ^ 13).1.1 = 1
                    have h1 : (k1 ^ 13).1.1 = k1.1.1 ^ 13 := rfl
                    rw [h1, map_pow, hk1_eq, ← map_pow]
                    rcases ha with ⟨ka, rfl, hka13⟩
                    have hka13' : ka.1.1 ^ 13 = 1 := congrArg (fun w : K => w.1.1) hka13
                    have h13 : (g⁻¹ * ka.1.1 * g) ^ 13 = 1 := by
                      calc (g⁻¹ * ka.1.1 * g) ^ 13 = g⁻¹ * ka.1.1 ^ 13 * g := by
                            have h := conj_pow g⁻¹ ka.1.1 13; rwa [inv_inv] at h
                      _ = 1 := by rw [hka13']; group
                    rw [h13, map_one]))⟩
                have hga_eq : g⁻¹ * a * g = ((g⁻¹ * a * g) * k1.1.1⁻¹) * k1.1.1 := by group
                have hcomm_ga_u : (g⁻¹ * a * g) * u = u * (g⁻¹ * a * g) := by
                  rw [hga_eq]
                  calc ((g⁻¹ * a * g) * k1.1.1⁻¹) * k1.1.1 * u
                      = ((g⁻¹ * a * g) * k1.1.1⁻¹) * (k1.1.1 * u) := by group
                  _ = ((g⁻¹ * a * g) * k1.1.1⁻¹) * (u * k1.1.1) := by rw [huΩ k1.1.1 hk1_Ω]
                  _ = (((g⁻¹ * a * g) * k1.1.1⁻¹) * u) * k1.1.1 := by group
                  _ = (u * ((g⁻¹ * a * g) * k1.1.1⁻¹)) * k1.1.1 := by rw [hU_comm _ hu1U u huU]
                  _ = u * (((g⁻¹ * a * g) * k1.1.1⁻¹) * k1.1.1) := by group
                calc a * (g * u * g⁻¹) = g * ((g⁻¹ * a * g) * u) * g⁻¹ := by group
                _ = g * (u * (g⁻¹ * a * g)) * g⁻¹ := by rw [hcomm_ga_u]
                _ = (g * u * g⁻¹) * a := by group⟩ }
          have hCU_bot : CU = ⊥ := by
            rcases hU_min CU hCU_norm (fun _ hu => hu.1) with hbot | htop
            · exact hbot
            · exfalso; apply hcomm_UK; intro a ha u hu
              have huCU : u ∈ CU := htop ▸ hu
              exact huCU.2 a ha
          have hex_a1_y3 : ∃ (a1 : K) (y3' : U), orderOf a1 = 13 ∧ y3' ≠ 1 ∧ a1.1.1 * y3'.1 = y3'.1 * a1.1.1 := by
            let y3 : G := z39 ^ 13
            have hy3_ord : orderOf y3 = 3 := by
              dsimp [y3]; rw [orderOf_pow_of_dvd (by omega) (by rw [hz39]; decide), hz39]
            have hcomm_xy : Commute x13 y3 := (Commute.refl z39).pow_pow 3 13
            have hx13_L : x13 ∈ L := by
              change πU x13 ∈ Kbar
              by_contra hnot
              have hbar13 : orderOf (QuotientGroup.mk' Kbar (πU x13)) = 13 := by
                have hd : orderOf (QuotientGroup.mk' Kbar (πU x13)) ∣ 13 := by
                  rw [← hx13_bar_ord]; exact orderOf_map_dvd (QuotientGroup.mk' Kbar) (πU x13)
                have hne1 : QuotientGroup.mk' Kbar (πU x13) ≠ 1 := fun h1 => hnot ((mk'_eq_one_iff Kbar _).mp h1)
                rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd with h1 | h13
                · exact absurd (orderOf_eq_one_iff.mp h1) hne1
                · exact h13
              exact hnot13_H0 (hbar13 ▸ orderOf_dvd_card)
            have hpg_x : IsPGroup 13 (Subgroup.zpowers (⟨x13, hx13_L⟩ : L)) := IsPGroup.of_card (n := 1) (by
              rw [Nat.card_zpowers, Subgroup.orderOf_mk, hx13_ord, pow_one])
            obtain ⟨Kx, hle_Kx⟩ := hpg_x.exists_le_sylow
            obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L Kx K
            have ha1_mem : l * ⟨x13, hx13_L⟩ * l⁻¹ ∈ (K : Subgroup L) := by
              rw [← hl]; exact ⟨_, hle_Kx (Subgroup.mem_zpowers _), rfl⟩
            let a1 : K := ⟨_, ha1_mem⟩
            let y3' : G := l.1 * y3 * l.1⁻¹
            have ha1_ord : orderOf a1 = 13 := by
              rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
              change orderOf (l.1 * x13 * l.1⁻¹) = 13; rw [orderOf_conj_eq, hx13_ord]
            have hy3'_ord : orderOf y3' = 3 := by dsimp [y3']; rw [orderOf_conj_eq, hy3_ord]
            have hcomm' : Commute a1.1.1 y3' := by
              rw [commute_iff_eq]; change (l.1 * x13 * l.1⁻¹) * (l.1 * y3 * l.1⁻¹) = (l.1 * y3 * l.1⁻¹) * (l.1 * x13 * l.1⁻¹)
              calc (l.1 * x13 * l.1⁻¹) * (l.1 * y3 * l.1⁻¹) = l.1 * (x13 * y3) * l.1⁻¹ := by group
              _ = l.1 * (y3 * x13) * l.1⁻¹ := by rw [hcomm_xy.eq]
              _ = (l.1 * y3 * l.1⁻¹) * (l.1 * x13 * l.1⁻¹) := by group
            have hy3'_U : y3' ∈ U := by
              by_contra hnotU
              have hybar3 : orderOf (πU y3') = 3 := by
                have hd : orderOf (πU y3') ∣ 3 := by rw [← hy3'_ord]; exact orderOf_map_dvd πU y3'
                have hne1 : πU y3' ≠ 1 := fun h1 => hnotU ((mk'_eq_one_iff U y3').mp h1)
                rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
                · exact absurd (orderOf_eq_one_iff.mp h1) hne1
                · exact h3
              have habar13 : orderOf (πU a1.1.1) = 13 := by
                have hd : orderOf (πU a1.1.1) ∣ 13 := by
                  have h1 : orderOf a1.1.1 = 13 := by
                    have h1a : orderOf a1 = orderOf a1.1 := Subgroup.orderOf_mk a1.1 a1.2
                    have h1b : orderOf a1.1 = orderOf a1.1.1 := Subgroup.orderOf_mk a1.1.1 a1.1.2
                    omega
                  have h2 := orderOf_map_dvd πU a1.1.1
                  rwa [h1] at h2
                have hne1 : πU a1.1.1 ≠ 1 := fun h1 => by
                  have ha1_1 : a1 = 1 := hfK_inj (Subtype.ext h1)
                  rw [ha1_1, orderOf_one] at ha1_ord; omega
                rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd with h1 | h13
                · exact absurd (orderOf_eq_one_iff.mp h1) hne1
                · exact h13
              exact hno3_13_bar ⟨by decide, πU y3' * πU a1.1.1, by
                rw [(hcomm'.symm.map πU).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hybar3, habar13]; decide),
                  hybar3, habar13]⟩
            exact ⟨a1, ⟨y3', hy3'_U⟩, ha1_ord, fun h1 => by
              have : y3' = 1 := congrArg Subtype.val h1; rw [this, orderOf_one] at hy3'_ord; omega,
              hcomm'.eq⟩
          obtain ⟨a1, y3', ha1_ord, hy3'_ne1, ha1_y3'⟩ := hex_a1_y3
          let : CommGroup U := { (inferInstance : Group U) with mul_comm := fun a b => Subtype.ext (hU_comm a.1 a.2 b.1 b.2) }
          have hU_exp' : ∀ u : U, u ^ 3 = 1 := fun u => Subtype.ext (hU_exp u.1 u.2)
          let : Module (ZMod 3) (Additive U) := elemAbelianModule hU_exp'
          let actKU : K →* MulAut U :=
            { toFun := fun k =>
                { toFun := fun u => ⟨k.1.1 * u.1 * k.1.1⁻¹, hU_norm.conj_mem u.1 u.2 k.1.1⟩
                  invFun := fun u => ⟨k.1.1⁻¹ * u.1 * k.1.1, by have h := hU_norm.conj_mem u.1 u.2 k.1.1⁻¹; rwa [inv_inv] at h⟩
                  left_inv := fun u => Subtype.ext (by group)
                  right_inv := fun u => Subtype.ext (by group)
                  map_mul' := fun a b => Subtype.ext (by
                    change k.1.1 * (a.1 * b.1) * k.1.1⁻¹ = (k.1.1 * a.1 * k.1.1⁻¹) * (k.1.1 * b.1 * k.1.1⁻¹); group) }
              map_one' := by apply MulEquiv.ext; intro u; apply Subtype.ext; change 1 * u.1 * 1⁻¹ = u.1; group
              map_mul' := fun k1 k2 => by
                apply MulEquiv.ext; intro u; apply Subtype.ext
                change (k1.1.1 * k2.1.1) * u.1 * (k1.1.1 * k2.1.1)⁻¹ = k1.1.1 * (k2.1.1 * u.1 * k2.1.1⁻¹) * k1.1.1⁻¹; group }
          let ρU : K →* (Additive U ≃ₗ[ZMod 3] Additive U) := (mulAutToLinearEquiv hU_exp').comp actKU
          let autZ0 : MulAut U :=
            { toFun := fun u => ⟨z0 * u.1 * z0⁻¹, hU_norm.conj_mem u.1 u.2 z0⟩
              invFun := fun u => ⟨z0⁻¹ * u.1 * z0, by have h := hU_norm.conj_mem u.1 u.2 z0⁻¹; rwa [inv_inv] at h⟩
              left_inv := fun u => Subtype.ext (by group)
              right_inv := fun u => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by
                change z0 * (a.1 * b.1) * z0⁻¹ = (z0 * a.1 * z0⁻¹) * (z0 * b.1 * z0⁻¹); group) }
          let z0U : Additive U ≃ₗ[ZMod 3] Additive U := mulAutToLinearEquiv hU_exp' autZ0
          have hz0U2 : ∀ u : Additive U, z0U (z0U u) = u := fun u => by
            change Additive.ofMul (⟨z0 * (z0 * (Additive.toMul u).1 * z0⁻¹) * z0⁻¹, _⟩ : U) = u
            have h1 : z0 * (z0 * (Additive.toMul u).1 * z0⁻¹) * z0⁻¹ = (Additive.toMul u).1 := by
              have hz2 : z0 ^ 2 = 1 := hz0_ord ▸ pow_orderOf_eq_one z0
              calc z0 * (z0 * (Additive.toMul u).1 * z0⁻¹) * z0⁻¹ = z0 ^ 2 * (Additive.toMul u).1 * (z0 ^ 2)⁻¹ := by rw [sq]; group
              _ = (Additive.toMul u).1 := by rw [hz2]; simp
            exact (congrArg Additive.ofMul (Subtype.ext h1 : (⟨_, _⟩ : U) = Additive.toMul u)).trans (by simp)
          have hz0U_inv : ∀ (k : K) (u : Additive U), z0U (ρU k u) = ρU k⁻¹ (z0U u) := fun k u => by
            change Additive.ofMul (⟨z0 * (k.1.1 * (Additive.toMul u).1 * k.1.1⁻¹) * z0⁻¹, _⟩ : U) =
              Additive.ofMul (⟨(k⁻¹).1.1 * (z0 * (Additive.toMul u).1 * z0⁻¹) * (k⁻¹).1.1⁻¹, _⟩ : U)
            congr 1; apply Subtype.ext
            change z0 * (k.1.1 * (Additive.toMul u).1 * k.1.1⁻¹) * z0⁻¹ = (k⁻¹).1.1 * (z0 * (Additive.toMul u).1 * z0⁻¹) * (k⁻¹).1.1⁻¹
            have hk_inv := hz0_inv k
            calc z0 * (k.1.1 * (Additive.toMul u).1 * k.1.1⁻¹) * z0⁻¹
                = (z0 * k.1.1 * z0⁻¹) * (z0 * (Additive.toMul u).1 * z0⁻¹) * (z0 * k.1.1 * z0⁻¹)⁻¹ := by group
            _ = (k⁻¹).1.1 * (z0 * (Additive.toMul u).1 * z0⁻¹) * (k⁻¹).1.1⁻¹ := by rw [hk_inv]
          let U1 : Submodule (ZMod 3) (Additive U) :=
            { carrier := {u | ρU a1 u = u}
              add_mem' := fun {x y} hx hy => by change ρU a1 (x + y) = x + y; rw [map_add, hx, hy]
              zero_mem' := map_zero (ρU a1)
              smul_mem' := fun r {x} hx => by change ρU a1 (r • x) = r • x; rw [map_smul, hx] }
          have hU1_inv : ∀ (k : K) (u : Additive U), u ∈ U1 → ρU k u ∈ U1 := fun k u hu => by
            change ρU a1 (ρU k u) = ρU k u
            rw [← LinearEquiv.mul_apply, ← map_mul, hK_ab a1 k, map_mul, LinearEquiv.mul_apply, hu]
          have hU1_nt : ∃ (k : K) (u : Additive U), u ∈ U1 ∧ ρU k u ≠ u := by
            by_contra hall; push Not at hall
            have hy3'_U1 : Additive.ofMul y3' ∈ U1 := by
              change Additive.ofMul (⟨a1.1.1 * y3'.1 * a1.1.1⁻¹, _⟩ : U) = Additive.ofMul y3'
              congr 1; apply Subtype.ext; change a1.1.1 * y3'.1 * a1.1.1⁻¹ = y3'.1; rw [ha1_y3']; group
            have hy3'_CU : y3'.1 ∈ CU := ⟨y3'.2, fun a ha => by
              rcases ha with ⟨ka, rfl, _⟩
              have h1 : ka.1.1 * y3'.1 * ka.1.1⁻¹ = y3'.1 :=
                congrArg Subtype.val (Additive.ofMul.injective (hall ka (Additive.ofMul y3') hy3'_U1))
              calc ka.1.1 * y3'.1 = (ka.1.1 * y3'.1 * ka.1.1⁻¹) * ka.1.1 := by group
              _ = y3'.1 * ka.1.1 := by rw [h1]⟩
            rw [hCU_bot, Subgroup.mem_bot] at hy3'_CU
            exact hy3'_ne1 (Subtype.ext hy3'_CU)
          have hex_U0 : ∃ U0 : Submodule (ZMod 3) (Additive U), U0 ≤ U1 ∧
              (∀ (k : K) (u : Additive U), u ∈ U0 → ρU k u ∈ U0) ∧
              (∀ S : Submodule (ZMod 3) (Additive U), S ≤ U0 →
                (∀ (k : K) (u : Additive U), u ∈ S → ρU k u ∈ S) → S = ⊥ ∨ S = U0) ∧
              (∃ (k : K) (u : Additive U), u ∈ U0 ∧ ρU k u ≠ u) := by
            have hK_not3 : ¬ (3 ∣ Fintype.card K) := by
              obtain ⟨r, hr⟩ := K.isPGroup'.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
              intro h3; exact (by decide : ¬ (3 ∣ 13)) (Nat.prime_three.dvd_of_dvd_pow h3)
            suffices hrec : ∀ d : ℕ, ∀ U0 : Submodule (ZMod 3) (Additive U),
                Module.finrank (ZMod 3) U0 = d → U0 ≤ U1 →
                (∀ (k : K) (u : Additive U), u ∈ U0 → ρU k u ∈ U0) →
                (∃ (k : K) (u : Additive U), u ∈ U0 ∧ ρU k u ≠ u) →
                ∃ W0 : Submodule (ZMod 3) (Additive U), W0 ≤ U1 ∧
                  (∀ (k : K) (u : Additive U), u ∈ W0 → ρU k u ∈ W0) ∧
                  (∀ S : Submodule (ZMod 3) (Additive U), S ≤ W0 →
                    (∀ (k : K) (u : Additive U), u ∈ S → ρU k u ∈ S) → S = ⊥ ∨ S = W0) ∧
                  (∃ (k : K) (u : Additive U), u ∈ W0 ∧ ρU k u ≠ u) by
              exact hrec _ U1 rfl le_rfl hU1_inv hU1_nt
            intro d; induction d using Nat.strong_induction_on with
            | h d ih =>
              intro U0 hd hle hinv hnt
              by_cases hirr : ∀ S : Submodule (ZMod 3) (Additive U), S ≤ U0 →
                  (∀ (k : K) (u : Additive U), u ∈ S → ρU k u ∈ S) → S = ⊥ ∨ S = U0
              · exact ⟨U0, hle, hinv, hirr, hnt⟩
              · push Not at hirr
                rcases hirr with ⟨S, hS_le, hS_inv, hS_bot, hS_ne⟩
                obtain ⟨S', hS'_inv, hS_sup, hS_inf⟩ := maschke_complement hK_not3 ρU S hS_inv
                let S1 : Submodule (ZMod 3) (Additive U) := U0 ⊓ S'
                have hS1_inv : ∀ (k : K) (u : Additive U), u ∈ S1 → ρU k u ∈ S1 := fun k u ⟨hu0, hu'⟩ =>
                  ⟨hinv k u hu0, hS'_inv k u hu'⟩
                have hsup_eq : S ⊔ S1 = U0 := by
                  apply le_antisymm (sup_le hS_le inf_le_left)
                  intro u hu0
                  have htop : u ∈ S ⊔ S' := by rw [hS_sup]; trivial
                  rcases Submodule.mem_sup.mp htop with ⟨s, hs, s', hs', rfl⟩
                  have hs'_U0 : s' ∈ U0 := by
                    have hsub := U0.sub_mem hu0 (hS_le hs); simpa using hsub
                  exact Submodule.mem_sup.mpr ⟨s, hs, s', ⟨hs'_U0, hs'⟩, rfl⟩
                have hinf_eq : S ⊓ S1 = ⊥ := le_bot_iff.mp (by
                  calc S ⊓ (U0 ⊓ S') ≤ S ⊓ S' := inf_le_inf_left S inf_le_right
                  _ = ⊥ := hS_inf)
                have hdim_sum : Module.finrank (ZMod 3) S + Module.finrank (ZMod 3) S1 = d := by
                  have h := Submodule.finrank_sup_add_finrank_inf_eq S S1
                  rw [hsup_eq, hinf_eq, finrank_bot, add_zero, hd] at h; exact h.symm
                have hS_pos : 1 ≤ Module.finrank (ZMod 3) S := finrank_pos_of_nontrivial (p := 3) (by
                  by_contra h0; push Not at h0
                  exact hS_bot ((Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val (h0 ⟨x, hx⟩)))
                have hS1_pos : 1 ≤ Module.finrank (ZMod 3) S1 := finrank_pos_of_nontrivial (p := 3) (by
                  by_contra h0; push Not at h0
                  have h1 : S1 = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val (h0 ⟨x, hx⟩)
                  rw [h1, sup_bot_eq] at hsup_eq; exact hS_ne hsup_eq)
                by_cases hS_nt : ∃ (k : K) (u : Additive U), u ∈ S ∧ ρU k u ≠ u
                · exact ih (Module.finrank (ZMod 3) S) (by omega) S rfl (hS_le.trans hle) hS_inv hS_nt
                · push Not at hS_nt
                  have hS1_nt : ∃ (k : K) (u : Additive U), u ∈ S1 ∧ ρU k u ≠ u := by
                    by_contra h1; push Not at h1
                    rcases hnt with ⟨k, u, hu0, hku⟩
                    rcases Submodule.mem_sup.mp (hsup_eq ▸ hu0) with ⟨s, hs, s1, hs1, rfl⟩
                    exact hku (by rw [map_add, hS_nt k s hs, h1 k s1 hs1])
                  exact ih (Module.finrank (ZMod 3) S1) (by omega) S1 rfl (inf_le_left.trans hle) hS1_inv hS1_nt
          obtain ⟨U0, hU0_le, hU0_inv, hU0_irred, hU0_nt⟩ := hex_U0
          obtain ⟨hW_fix, ⟨w, hwW, hw0, hw_no_k⟩⟩ :=
            subcase_A2_involution_union_contradiction K.isPGroup' ρU z0U hz0U2 hz0U_inv U0 hU0_inv hU0_irred hU0_nt
          have ha1_fix_w : ρU a1 w = w := hW_fix a1 (fun u hu => hU0_le hu) w hwW
          let wG : U := Additive.toMul w
          have hwG_ne1 : wG.1 ≠ 1 := fun h1 => hw0 (by
            change Additive.ofMul wG = Additive.ofMul 1; congr 1; exact Subtype.ext h1)
          have hwG_ord : orderOf wG.1 = 3 := by
            rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (hU_exp wG.1 wG.2)) with h1 | h3
            · exact absurd (orderOf_eq_one_iff.mp h1) hwG_ne1
            · exact h3
          have ha1_ord_G : orderOf a1.1.1 = 13 := by
            have h1a : orderOf a1 = orderOf a1.1 := Subgroup.orderOf_mk a1.1 a1.2
            have h1b : orderOf a1.1 = orderOf a1.1.1 := Subgroup.orderOf_mk a1.1.1 a1.1.2
            omega
          have hcomm_a1w : Commute a1.1.1 wG.1 := by
            have h1 : a1.1.1 * wG.1 * a1.1.1⁻¹ = wG.1 :=
              congrArg Subtype.val (Additive.ofMul.injective ha1_fix_w)
            rw [commute_iff_eq]; calc a1.1.1 * wG.1 = (a1.1.1 * wG.1 * a1.1.1⁻¹) * a1.1.1 := by group
            _ = wG.1 * a1.1.1 := by rw [h1]
          let w39 : G := a1.1.1 * wG.1
          have hw39_ord : orderOf w39 = 39 := by
            dsimp [w39]; rw [hcomm_a1w.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha1_ord_G, hwG_ord]; decide),
              ha1_ord_G, hwG_ord]
          obtain ⟨_, _, ⟨t, _, ht4, ht_norm, _⟩, _, _⟩ := order39_rigidity hno2_13 hw39_ord (hSR w39)
          have hw39_13 : w39 ^ 13 = wG.1 := by
            have ha1_13 : a1.1.1 ^ 13 = 1 := by have h := pow_orderOf_eq_one a1.1.1; rwa [ha1_ord_G] at h
            have hwG_3 : wG.1 ^ 3 = 1 := by have h := pow_orderOf_eq_one wG.1; rwa [hwG_ord] at h
            dsimp [w39]; rw [hcomm_a1w.mul_pow, ha1_13, one_mul,
              show (13 : ℕ) = 3 * 4 + 1 by rfl, pow_add, pow_mul, hwG_3, one_pow, one_mul, pow_one]
          have ht2_fix_w : t ^ 2 * wG.1 * (t ^ 2)⁻¹ = wG.1 := by
            have htw_mem : t * wG.1 * t⁻¹ ∈ Subgroup.zpowers wG.1 := by
              have h1 : t * w39 * t⁻¹ ∈ Subgroup.zpowers w39 :=
                (Subgroup.mem_normalizer_iff.mp ht_norm w39).mp (Subgroup.mem_zpowers w39)
              rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨r, hr⟩
              refine ⟨r, ?_⟩
              calc wG.1 ^ r = (w39 ^ 13) ^ r := by rw [hw39_13]
              _ = (w39 ^ r) ^ 13 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
              _ = (t * w39 * t⁻¹) ^ 13 := by rw [hr]
              _ = t * w39 ^ 13 * t⁻¹ := by rw [← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
              _ = t * wG.1 * t⁻¹ := by rw [hw39_13]
            have htw_ne1 : t * wG.1 * t⁻¹ ≠ 1 := fun h1 => by
              have : wG.1 = 1 := by calc wG.1 = t⁻¹ * (t * wG.1 * t⁻¹) * t := by group
                _ = 1 := by rw [h1]; group
              exact hwG_ne1 this
            rcases mem_zpowers_of_orderOf_three hwG_ord htw_mem with h1 | h1 | h2
            · exact absurd h1 htw_ne1
            · rw [sq]; calc t * t * wG.1 * (t * t)⁻¹ = t * (t * wG.1 * t⁻¹) * t⁻¹ := by group
              _ = wG.1 := by rw [h1, h1]
            · have hinv : t * wG.1 * t⁻¹ = wG.1⁻¹ := by
                rw [h2]; calc wG.1 ^ 2 = wG.1 ^ 3 * wG.1⁻¹ := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]; group
                _ = wG.1⁻¹ := by rw [← hwG_ord, pow_orderOf_eq_one, one_mul]
              rw [sq]; calc t * t * wG.1 * (t * t)⁻¹ = t * (t * wG.1 * t⁻¹) * t⁻¹ := by group
              _ = t * wG.1⁻¹ * t⁻¹ := by rw [hinv]
              _ = (t * wG.1 * t⁻¹)⁻¹ := map_inv (MulAut.conj t) wG.1
              _ = wG.1 := by rw [hinv, inv_inv]
          have ht2_ord : orderOf (t ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [ht4]; decide), ht4]
          let π0 : G →* H0 := (QuotientGroup.mk' Kbar).comp πU
          have ht2_bar_ne1 : π0 (t ^ 2) ≠ 1 := fun h1 => by
            have ht2L : t ^ 2 ∈ L := (mk'_eq_one_iff Kbar (πU (t ^ 2))).mp h1
            have h2_not_L : ¬ (2 ∣ Fintype.card L) := by
              have hU_not2 : ¬ (2 ∣ Fintype.card U) := by
                obtain ⟨r, hr⟩ := hU_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
                intro h2; exact (by decide : ¬ (2 ∣ 3)) (Nat.prime_two.dvd_of_dvd_pow h2)
              have hK_not2 : ¬ (2 ∣ Fintype.card K) := by
                obtain ⟨r, hr⟩ := K.isPGroup'.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
                intro h2; exact (by decide : ¬ (2 ∣ 13)) (Nat.prime_two.dvd_of_dvd_pow h2)
              let πL : L →* Kbar :=
                { toFun := fun x => ⟨πU x.1, x.2⟩
                  map_one' := Subtype.ext (map_one _)
                  map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
              have hπL_surj : Function.Surjective πL := fun ⟨y, hy⟩ => by
                obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U y; exact ⟨⟨g, hy⟩, rfl⟩
              have hkerL : Fintype.card πL.ker = Fintype.card U := Fintype.card_congr
                { toFun := fun x => ⟨x.1.1, (mk'_eq_one_iff U x.1.1).mp (congrArg Subtype.val x.2)⟩
                  invFun := fun u => ⟨⟨u.1, hU_le_L u.2⟩, Subtype.ext ((mk'_eq_one_iff U u.1).mpr u.2)⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              have hmL := Subgroup.card_mul_index πL.ker
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hkerL, Subgroup.index_eq_card,
                Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πL hπL_surj).toEquiv,
                Nat.card_eq_fintype_card, ← hfK_card] at hmL
              rw [← hmL]; intro h2
              rcases Nat.prime_two.dvd_mul.mp h2 with h2U | h2K
              · exact hU_not2 h2U
              · exact hK_not2 h2K
            have hd2 : 2 ∣ Fintype.card L := by
              have h1 : orderOf (⟨t ^ 2, ht2L⟩ : L) = orderOf (t ^ 2) := Subgroup.orderOf_mk (t ^ 2) ht2L
              rw [← ht2_ord, ← h1]; exact orderOf_dvd_card
            exact h2_not_L hd2
          have ht2_bar_eq : π0 (t ^ 2) = QuotientGroup.mk' Kbar z0bar :=
            (huniq_H0 (π0 (t ^ 2)) (by
              have ht2_2 : (t ^ 2) ^ 2 = 1 := by have h := pow_orderOf_eq_one (t ^ 2); rwa [ht2_ord] at h
              rw [← map_pow, ht2_2, map_one])).resolve_left ht2_bar_ne1
          have ht2_z0_L : t ^ 2 * z0⁻¹ ∈ L := (mk'_eq_one_iff Kbar _).mp (by
            change π0 (t ^ 2 * z0⁻¹) = 1
            rw [map_mul, map_inv, ht2_bar_eq]
            have hz0_bar : π0 z0 = QuotientGroup.mk' Kbar z0bar := by
              change QuotientGroup.mk' Kbar (πU z0) = _; rw [hz0_map]
            rw [hz0_bar, mul_inv_cancel])
          obtain ⟨k1, hk1⟩ := hfK_bij.2 ⟨πU (t ^ 2 * z0⁻¹), ht2_z0_L⟩
          let u1 : G := (t ^ 2 * z0⁻¹) * k1.1.1⁻¹
          have hu1U : u1 ∈ U := (mk'_eq_one_iff U u1).mp (by
            have hk1_eq : πU k1.1.1 = πU (t ^ 2 * z0⁻¹) := congrArg Subtype.val hk1
            change πU ((t ^ 2 * z0⁻¹) * k1.1.1⁻¹) = 1
            rw [map_mul, map_inv, hk1_eq, mul_inv_cancel])
          have ht2_eq : t ^ 2 = u1 * k1.1.1 * z0 := by dsimp [u1]; group
          have hcontra : ρU k1 (z0U w) = w := by
            have hconj_U : k1.1.1 * (z0 * wG.1 * z0⁻¹) * k1.1.1⁻¹ ∈ U :=
              hU_norm.conj_mem _ (hU_norm.conj_mem wG.1 wG.2 z0) k1.1.1
            have h1 : k1.1.1 * (z0 * wG.1 * z0⁻¹) * k1.1.1⁻¹ = wG.1 := by
              calc k1.1.1 * (z0 * wG.1 * z0⁻¹) * k1.1.1⁻¹
                  = u1 * (k1.1.1 * (z0 * wG.1 * z0⁻¹) * k1.1.1⁻¹) * u1⁻¹ := by
                        rw [hU_comm u1 hu1U _ hconj_U]; group
              _ = (u1 * k1.1.1 * z0) * wG.1 * (u1 * k1.1.1 * z0)⁻¹ := by group
              _ = t ^ 2 * wG.1 * (t ^ 2)⁻¹ := by rw [← ht2_eq]
              _ = wG.1 := ht2_fix_w
            exact (congrArg Additive.ofMul (Subtype.ext h1 : (⟨_, _⟩ : U) = wG)).trans (by simp [wG])
          exact hw_no_k k1 hcontra
    have hother_G : ∀ p : ℕ, p.Prime → p ≠ 13 → Op G p = ⊥ := by
      intro p hp hp13
      have : Fact p.Prime := ⟨hp⟩
      by_cases hpG : p ∣ Fintype.card G
      · rcases hspec_only p hp hpG with rfl | rfl | rfl
        · exact hO2_bot
        · exact hO3_bot
        · exact absurd rfl hp13
      · rw [Subgroup.eq_bot_iff_forall]; intro x hx
        obtain ⟨r, hr⟩ := (Op_isPGroup (G := G) p).exists_card_eq
        have hr0 : r = 0 := by
          by_contra hne0
          have hd : p ∣ Fintype.card G := by
            have h1 := Subgroup.card_subgroup_dvd_card (Op G p)
            rw [hr, Nat.card_eq_fintype_card] at h1
            exact dvd_trans (dvd_pow_self p hne0) h1
          exact hpG hd
        rw [hr0, pow_zero] at hr
        have hsub : Subsingleton (Op G p) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Op G p) 1)
    let K13 := Op G 13
    have : K13.Normal := Op_normal 13
    have hK13_pg : IsPGroup 13 K13 := Op_isPGroup 13
    have hCK13 : Subgroup.centralizer (K13 : Set G) ≤ K13 :=
      centralizer_Op_le_of_solvable (q := 13) hother_G
    obtain ⟨hK13_ab, ⟨z0, hz0_ord, hz0_inv, huniq_H⟩, hnot13_H⟩ :=
      op13_abelian_unique_involution_and_not13 h2_dvd hno2_13 K13 hK13_pg hCK13
    let H := G ⧸ K13
    let π13 := QuotientGroup.mk' K13
    have hSR_H : IsSemiRational H := hSR.quotient K13
    have h23_H : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p = 2 ∨ p = 3 := by
      intro p hp hpd
      have hdG : Fintype.card H ∣ Fintype.card G := by
        have hm := Subgroup.card_mul_index K13
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hm
        exact ⟨Fintype.card K13, by rw [mul_comm, hm]⟩
      rcases hspec_only p hp (dvd_trans hpd hdG) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hpd hnot13_H
    let Ω13 : Subgroup G :=
      { carrier := {x : G | x ∈ K13 ∧ x ^ 13 = 1}
        one_mem' := ⟨K13.one_mem, one_pow 13⟩
        mul_mem' := fun {a b} ⟨haK, ha13⟩ ⟨hbK, hb13⟩ =>
          ⟨K13.mul_mem haK hbK, by rw [(show Commute a b from hK13_ab a haK b hbK).mul_pow 13, ha13, hb13, one_mul]⟩
        inv_mem' := fun {a} ⟨haK, ha13⟩ => ⟨K13.inv_mem haK, by rw [inv_pow, ha13, inv_one]⟩ }
    have hΩ13_norm : Ω13.Normal :=
      { conj_mem := fun x ⟨hxK, hx13⟩ g => ⟨(Op_normal 13).conj_mem x hxK g, by rw [conj_pow, hx13, mul_one, mul_inv_cancel]⟩ }
    let : CommGroup Ω13 := { (inferInstance : Group Ω13) with mul_comm := fun a b => Subtype.ext (hK13_ab a.1 a.2.1 b.1 b.2.1) }
    have hΩ13_exp : ∀ x : Ω13, x ^ 13 = 1 := fun x => Subtype.ext x.2.2
    let : Module (ZMod 13) (Additive Ω13) := elemAbelianModule hΩ13_exp
    -- Action `ρ : H →* (Additive Ω13 ≃ₗ[ZMod 13] Additive Ω13)`:
    let actG : G →* MulAut Ω13 :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g * x.1 * g⁻¹, hΩ13_norm.conj_mem x.1 x.2 g⟩
            invFun := fun x => ⟨g⁻¹ * x.1 * g, by have h := hΩ13_norm.conj_mem x.1 x.2 g⁻¹; rwa [inv_inv] at h⟩
            left_inv := fun x => Subtype.ext (by group)
            right_inv := fun x => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
        map_one' := by ext x; simp
        map_mul' := fun g1 g2 => by
          apply MulEquiv.ext; intro x; apply Subtype.ext
          change (g1 * g2) * x.1 * (g1 * g2)⁻¹ = g1 * (g2 * x.1 * g2⁻¹) * g1⁻¹; group }
    let actH : H →* MulAut Ω13 := QuotientGroup.lift K13 actG fun k hk => by
      ext x; change k * x.1 * k⁻¹ = x.1; rw [hK13_ab k hk x.1 x.2.1]; group
    let ρ : H →* (Additive Ω13 ≃ₗ[ZMod 13] Additive Ω13) :=
      (mulAutToLinearEquiv hΩ13_exp).comp actH
    have hfaith : Function.Injective ρ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro h hh
      by_contra hh_ne1
      have hord_ne1 : orderOf h ≠ 1 := fun h1 => hh_ne1 (orderOf_eq_one_iff.mp h1)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord_ne1
      have hp_ne13 : p ≠ 13 := fun hp13 => by
        subst hp13; exact hnot13_H (dvd_trans hpd orderOf_dvd_card)
      let h1 : H := h ^ (orderOf h / p)
      have hh1_ord : orderOf h1 = p := by
        dsimp [h1]
        have hpos := orderOf_pos h; have hge := Nat.le_of_dvd hpos hpd
        have hdiv_pos : 0 < orderOf h / p := Nat.div_pos hge hp.pos
        rw [orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd hpd), Nat.div_div_self hpd (by omega)]
      have hh1_ker : ρ h1 = 1 := by dsimp [h1]; rw [map_pow, hh, one_pow]
      have hK13_notp : ¬ (p ∣ Fintype.card K13) := by
        obtain ⟨r, hr⟩ := hK13_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
        intro hdp; exact hp_ne13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp (hp.dvd_of_dvd_pow hdp))
      obtain ⟨g1, hg1_map, hg1_ord⟩ := lift_prime_order_coprime K13 hp hK13_notp hh1_ord
      let : CommGroup K13 := { (inferInstance : Group K13) with mul_comm := fun a b => Subtype.ext (hK13_ab a.1 a.2 b.1 b.2) }
      let σ : MulAut K13 :=
        { toFun := fun k => ⟨g1 * k.1 * g1⁻¹, (Op_normal 13).conj_mem k.1 k.2 g1⟩
          invFun := fun k => ⟨g1⁻¹ * k.1 * g1, by have h := (Op_normal 13).conj_mem k.1 k.2 g1⁻¹; rwa [inv_inv] at h⟩
          left_inv := fun k => Subtype.ext (by group)
          right_inv := fun k => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change g1 * (a.1 * b.1) * g1⁻¹ = (g1 * a.1 * g1⁻¹) * (g1 * b.1 * g1⁻¹); group) }
      have hσp : ∀ k : K13, (σ ^ p) k = k := fun k => by
        have hiter : ∀ m : ℕ, ((σ ^ m) k).1 = g1 ^ m * k.1 * (g1 ^ m)⁻¹ := fun m => by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ', MulAut.mul_apply]; change g1 * ((σ ^ m) k).1 * g1⁻¹ = _; rw [ihm, pow_succ']; group
        apply Subtype.ext; rw [hiter p, ← hg1_ord, pow_orderOf_eq_one]; simp
      have hσ_Ω1 : ∀ k : K13, k ^ 13 = 1 → σ k = k := fun k hk13 => by
        have hact1 : actH h1 = 1 := (mulAutToLinearEquiv_injective hΩ13_exp) (hh1_ker.trans (map_one _).symm)
        have h1' := MulEquiv.congr_fun hact1 ⟨k.1, k.2, congrArg Subtype.val hk13⟩
        rw [← hg1_map] at h1'
        have hval : g1 * k.1 * g1⁻¹ = k.1 := congrArg Subtype.val h1'
        exact Subtype.ext hval
      have hcop_p13 : Nat.Coprime p 13 := hp.coprime_iff_not_dvd.mpr fun hd =>
        hp_ne13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hd)
      have hσ_triv := coprime_aut_trivial_of_omega1_abelian hK13_pg σ hcop_p13 hσp hσ_Ω1
      have hg1_K13 : g1 ∈ K13 := hCK13 (by
        rw [Subgroup.mem_centralizer_iff]; intro k hk
        have h1' : g1 * k * g1⁻¹ = k := congrArg Subtype.val (hσ_triv ⟨k, hk⟩)
        calc k * g1 = (g1 * k * g1⁻¹) * g1 := by rw [h1']
        _ = g1 * k := by group)
      have hh1_1 : h1 = 1 := by rw [← hg1_map]; exact (mk'_eq_one_iff K13 g1).mpr hg1_K13
      rw [hh1_1, orderOf_one] at hh1_ord; exact hp.ne_one hh1_ord.symm
    -- Verify unique involution `z := π13 z0` (`z ≠ 1`, `z^2 = 1`, `ρ z = -I_V`):
    let z : H := π13 z0
    have hz_ne1 : z ≠ 1 := fun h1 => by
      have hzK : z0 ∈ K13 := (mk'_eq_one_iff K13 z0).mp h1
      obtain ⟨r, hr⟩ := hK13_pg ⟨z0, hzK⟩
      have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 13).pow_right r)
        (show orderOf z0 ∣ 2 by rw [hz0_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
      rw [hz0_ord] at h1'; omega
    have hz2 : z ^ 2 = 1 := by dsimp [z]; rw [← map_pow, ← hz0_ord, pow_orderOf_eq_one, map_one]
    have hρz : ∀ v : Additive Ω13, ρ z v = -v := fun v => by
      change Additive.ofMul (⟨z0 * (Additive.toMul v).1 * z0⁻¹, _⟩ : Ω13) = Additive.ofMul ((Additive.toMul v)⁻¹)
      congr 1; apply Subtype.ext; exact hz0_inv (Additive.toMul v).1 (Additive.toMul v).2.1
    -- Construct `∃ y v, orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v` from `z39`:
    have hex_y : ∃ (y : H) (v : Additive Ω13), orderOf y = 3 ∧ v ≠ 0 ∧ ρ y v = v := by
      let x13 := z39 ^ 3
      let y3 := z39 ^ 13
      have hx13_ord : orderOf x13 = 13 := by dsimp [x13]; rw [orderOf_pow_of_dvd (by omega) (by rw [hz39]; decide), hz39]
      have hy3_ord : orderOf y3 = 3 := by dsimp [y3]; rw [orderOf_pow_of_dvd (by omega) (by rw [hz39]; decide), hz39]
      have hx13_K13 : x13 ∈ K13 := by
        by_contra hnot
        have hbar13 : orderOf (π13 x13) = 13 := by
          have hd : orderOf (π13 x13) ∣ 13 := by rw [← hx13_ord]; exact orderOf_map_dvd π13 x13
          have hne1 : π13 x13 ≠ 1 := fun h1 => hnot ((mk'_eq_one_iff K13 x13).mp h1)
          rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd with h1 | h13
          · exact absurd (orderOf_eq_one_iff.mp h1) hne1
          · exact h13
        exact hnot13_H (hbar13 ▸ orderOf_dvd_card)
      have hx13_Ω : x13 ∈ Ω13 := ⟨hx13_K13, hx13_ord ▸ pow_orderOf_eq_one x13⟩
      have hy_bar3 : orderOf (π13 y3) = 3 := by
        have hd : orderOf (π13 y3) ∣ 3 := by rw [← hy3_ord]; exact orderOf_map_dvd π13 y3
        have hne1 : π13 y3 ≠ 1 := fun h1 => by
          have hyK : y3 ∈ K13 := (mk'_eq_one_iff K13 y3).mp h1
          obtain ⟨r, hr⟩ := hK13_pg ⟨y3, hyK⟩
          have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 3 13).pow_right r)
            (show orderOf y3 ∣ 3 by rw [hy3_ord]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
          rw [hy3_ord] at h1'; omega
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      refine ⟨π13 y3, Additive.ofMul ⟨x13, hx13_Ω⟩, hy_bar3, ?_, ?_⟩
      · intro h0
        have h1 : x13 = 1 := congrArg (fun u : Ω13 => u.1) (Additive.ofMul.injective h0)
        rw [h1, orderOf_one] at hx13_ord; omega
      · change Additive.ofMul (⟨y3 * x13 * y3⁻¹, _⟩ : Ω13) = Additive.ofMul ⟨x13, hx13_Ω⟩
        congr 1; apply Subtype.ext
        have hc : y3 * x13 = x13 * y3 := ((Commute.refl z39).pow_pow 13 3).eq
        change y3 * x13 * y3⁻¹ = x13; rw [hc]; group
    -- Verify `Order39RigidityHyp ρ` from `order39_rigidity`:
    have hR39 : Order39RigidityHyp ρ := by
      intro y v hy3 hv0 hyv
      have hK13_not3 : ¬ (3 ∣ Fintype.card K13) := by
        obtain ⟨r, hr⟩ := hK13_pg.exists_card_eq; rw [Nat.card_eq_fintype_card] at hr; rw [hr]
        intro h3; exact (by decide : ¬ (3 ∣ 13)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
      obtain ⟨y0, hy0_map, hy0_ord⟩ := lift_prime_order_coprime K13 (by decide : Nat.Prime 3) hK13_not3 hy3
      let x0 : Ω13 := Additive.toMul v
      have hx0_ne1 : x0.1 ≠ 1 := fun h1 => hv0 (by
        change Additive.ofMul x0 = Additive.ofMul 1; congr 1; exact Subtype.ext h1)
      have hx0_ord : orderOf x0.1 = 13 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one x0.2.2) with h1 | h13
        · exact absurd (orderOf_eq_one_iff.mp h1) hx0_ne1
        · exact h13
      have hcomm_y0x0 : Commute y0 x0.1 := by
        have h1 : y0 * x0.1 * y0⁻¹ = x0.1 := by
          have h2 := congrArg (fun w : Additive Ω13 => (Additive.toMul w).1) hyv
          rw [← hy0_map] at h2; exact h2
        rw [commute_iff_eq]; calc y0 * x0.1 = (y0 * x0.1 * y0⁻¹) * y0 := by group
        _ = x0.1 * y0 := by rw [h1]
      let w39 : G := y0 * x0.1
      have hw39_ord : orderOf w39 = 39 := by
        dsimp [w39]; rw [hcomm_y0x0.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hy0_ord, hx0_ord]; decide),
          hy0_ord, hx0_ord]
      have hw39_3 : w39 ^ 3 = x0.1 ^ 3 := by
        dsimp [w39]; rw [hcomm_y0x0.mul_pow, ← hy0_ord, pow_orderOf_eq_one, one_mul]
      have hw39_13 : w39 ^ 13 = y0 := by
        dsimp [w39]; rw [hcomm_y0x0.mul_pow, x0.2.2, mul_one,
          show (13 : ℕ) = 3 * 4 + 1 by rfl, pow_add, pow_mul, ← hy0_ord, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
      obtain ⟨_, _, ⟨t, _, ht4, ht_norm, ht_x5⟩, ⟨u, ⟨b, hu3b⟩, hu_comm_y, _, hu_x3⟩, ⟨g, h12_dvd, hg_norm, hg_x2⟩⟩ :=
        order39_rigidity hno2_13 hw39_ord (hSR w39)
      have hconj_x0 : ∀ (q : G) (c : ℕ), q * w39 ^ 3 * q⁻¹ = (w39 ^ 3) ^ c → q * x0.1 * q⁻¹ = x0.1 ^ c := fun q c hq => by
        have hx0_eq : (w39 ^ 3) ^ 9 = x0.1 := by
          rw [hw39_3, ← pow_mul, show (3 * 9 : ℕ) = 13 * 2 + 1 by rfl, pow_add, pow_mul,
            ← hx0_ord, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
        calc q * x0.1 * q⁻¹ = q * (w39 ^ 3) ^ 9 * q⁻¹ := by rw [hx0_eq]
        _ = (q * w39 ^ 3 * q⁻¹) ^ 9 := map_pow (MulAut.conj q) _ 9
        _ = ((w39 ^ 3) ^ c) ^ 9 := by rw [hq]
        _ = ((w39 ^ 3) ^ 9) ^ c := by rw [← pow_mul, mul_comm, pow_mul]
        _ = x0.1 ^ c := by rw [hx0_eq]
      have hnorm_y : ∀ q : G, q ∈ Subgroup.normalizer (Subgroup.zpowers w39) →
          π13 q ∈ Subgroup.normalizer (Subgroup.zpowers y) := fun q hq => by
        refine Subgroup.mem_normalizer_fintype (S := (Subgroup.zpowers y : Set H)) ?_
        rintro _ ⟨m, rfl⟩
        have hqw : q * w39 * q⁻¹ ∈ Subgroup.zpowers w39 :=
          (Subgroup.mem_normalizer_iff.mp hq w39).mp (Subgroup.mem_zpowers w39)
        rcases Subgroup.mem_zpowers_iff.mp hqw with ⟨r, hr⟩
        refine ⟨r * m, ?_⟩
        dsimp only; rw [← hy0_map, ← hw39_13, ← map_zpow, ← map_zpow, ← map_inv, ← map_mul, ← map_mul]
        congr 1
        calc (w39 ^ 13) ^ (r * m) = ((w39 ^ r) ^ 13) ^ m := by
              rw [zpow_mul]; congr 1
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        _ = ((q * w39 * q⁻¹) ^ 13) ^ m := by rw [hr]
        _ = (q * w39 ^ 13 * q⁻¹) ^ m := by congr 1; exact (map_pow (MulAut.conj q) w39 13).symm
        _ = q * (w39 ^ 13) ^ m * q⁻¹ := (map_zpow (MulAut.conj q) _ m).symm
      have hact_smul : ∀ (q : G) (c : ℕ), q * x0.1 * q⁻¹ = x0.1 ^ c → ρ (π13 q) v = (c : ZMod 13) • v := fun q c hqc => by
        change Additive.ofMul (⟨q * x0.1 * q⁻¹, _⟩ : Ω13) = Additive.ofMul (x0 ^ (c : ZMod 13).val)
        congr 1; apply Subtype.ext
        change q * x0.1 * q⁻¹ = x0.1 ^ (c : ZMod 13).val
        rw [hqc, ZMod.val_natCast, ← hx0_ord, pow_mod_orderOf x0.1 c]
      refine ⟨⟨π13 t, ?_, hnorm_y t ht_norm, hact_smul t 5 (hconj_x0 t 5 ht_x5)⟩,
        ⟨π13 u, ⟨b, by rw [← map_pow, hu3b, map_one]⟩, ?_, hact_smul u 3 (hconj_x0 u 3 hu_x3)⟩,
        ⟨π13 g, ?_, hnorm_y g hg_norm, hact_smul g 2 (hconj_x0 g 2 hg_x2)⟩⟩
      · -- `orderOf (π13 t) = 4`:
        have hd1 : orderOf (π13 t) ∣ 4 := by rw [← ht4]; exact orderOf_map_dvd π13 t
        have hsq : (π13 t) ^ 2 ≠ 1 := fun h1 => by
          have hmem : t ^ 2 ∈ K13 := (mk'_eq_one_iff K13 _).mp (by rwa [map_pow])
          have ho2 : orderOf (t ^ 2) = 2 := by rw [orderOf_pow_of_dvd (by omega) (by rw [ht4]; decide), ht4]
          obtain ⟨r, hr⟩ := hK13_pg ⟨t ^ 2, hmem⟩
          have h1' := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 13).pow_right r)
            (show orderOf (t ^ 2) ∣ 2 by rw [ho2]) (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr))
          rw [ho2] at h1'; omega
        have hle := Nat.le_of_dvd (by omega) hd1; have hpos := orderOf_pos (π13 t)
        by_contra hne4
        have hd2 : orderOf (π13 t) ∣ 2 := by
          rcases (show orderOf (π13 t) = 1 ∨ orderOf (π13 t) = 2 ∨ orderOf (π13 t) = 3 by omega) with h1 | h2 | h3
          · rw [h1]; exact one_dvd 2
          · rw [h2]
          · rw [h3] at hd1; exact absurd hd1 (by decide)
        exact hsq (orderOf_dvd_iff_pow_eq_one.mp hd2)
      · -- `Commute (π13 u) y`:
        rw [← hy0_map, ← hw39_13]; exact hu_comm_y.map π13
      · -- `12 ∣ orderOf (π13 g)`:
        have hpow : g ^ orderOf (π13 g) ∈ K13 := (mk'_eq_one_iff K13 _).mp (by rw [map_pow, pow_orderOf_eq_one])
        obtain ⟨r, hr⟩ := hK13_pg ⟨g ^ orderOf (π13 g), hpow⟩
        have h1 : g ^ (orderOf (π13 g) * 13 ^ r) = 1 := by rw [pow_mul]; exact congrArg Subtype.val hr
        exact ((by decide : Nat.Coprime 12 13).pow_right r).dvd_of_dvd_mul_right
          (dvd_trans h12_dvd (orderOf_dvd_of_pow_eq_one h1))
    exact no_faithful_solvable_23_action_with_order39_rigidity hSR_H h23_H ρ hfaith
      hz_ne1 hz2 huniq_H hρz hex_y hR39

/-! ## Section 3: Main Theorems -/

/-- Semi-rational elements of order `39` in groups without elements of order `26`. -/
theorem order39_rigidity_of_no_edge_2_13 {G : Type*} [Group G] [Fintype G]
    (hno2_13 : ¬ HasGKEdge G 2 13) {z : G} (hz : orderOf z = 39)
    (hSR : IsSemiRationalElem G z) :
    Fintype.card (BSubgroup G z) = 12 ∧
    (∀ k : ℕ, Nat.Coprime k 13 → IsConj (z ^ 3) ((z ^ 3) ^ k)) ∧
    (∃ t : G, (∃ a : ℕ, t ^ (2 ^ a) = 1) ∧ orderOf t = 4 ∧
      t ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧
      t * (z ^ 3) * t⁻¹ = (z ^ 3) ^ 5) ∧
    (∃ u : G, (∃ b : ℕ, u ^ (3 ^ b) = 1) ∧ Commute u (z ^ 13) ∧
      u ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧
      u * (z ^ 3) * u⁻¹ = (z ^ 3) ^ 3) ∧
    (∃ g : G, 12 ∣ orderOf g ∧
      g ∈ Subgroup.normalizer (Subgroup.zpowers z) ∧
      g * (z ^ 3) * g⁻¹ = (z ^ 3) ^ 2) :=
  order39_rigidity hno2_13 hz hSR

/-- The Gruenberg-Kegel graph `(2 — 3 — 13)` is not realized by a finite solvable semi-rational group
(graph `(s)` in `arXiv:2606.29037v3`). -/
theorem not_exists_solvable_semiRational_gk_2_3_13 {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] (hSR : IsSemiRational G) : ¬ HasGKGraph_2_3_13 G :=
  no_solvable_counterexample_of_card (Fintype.card G) G rfl hSR

/-- The Gruenberg-Kegel graph `(2 — 3 — 13)` is not realized by a finite solvable USR group. -/
theorem not_exists_solvable_usr_gk_2_3_13 {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] (hUSR : IsUniformlySemiRational G) : ¬ HasGKGraph_2_3_13 G :=
  not_exists_solvable_semiRational_gk_2_3_13 hUSR.isSemiRational

/-- The N-prime graph `[x*]` (`arXiv:2607.18880v1`, Theorem 6.2) is not realized by a finite solvable
semi-rational group. -/
theorem not_exists_solvable_semiRational_nprime_xStar {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] (hSR : IsSemiRational G) : ¬ HasNPrimeGraph_xStar G := fun hN =>
  not_exists_solvable_semiRational_gk_2_3_13 hSR (hasGKGraph_2_3_13_of_hasNPrimeGraph_xStar hN)

/-- The N-prime graph `[x*]` is not realized by a finite solvable USR group. -/
theorem not_exists_solvable_usr_nprime_xStar {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] (hUSR : IsUniformlySemiRational G) : ¬ HasNPrimeGraph_xStar G :=
  not_exists_solvable_semiRational_nprime_xStar hUSR.isSemiRational

/-- There exists a finite solvable USR group
(`G_126 = (C_7 ⋊ C_6) × C_3`) realizing `Γ_GK(G) = (2 — 3 — 7)`. -/
theorem exists_solvable_usr_gk_2_3_7 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Group.IsSolvable G ∧ IsUniformlySemiRational G ∧ HasGKGraph_2_3_7 G :=
  ⟨G126, inferInstance, inferInstance, isSolvable_G126, isUniformlySemiRational_G126,
    hasGKGraph_2_3_7_G126⟩

/-- There exists a finite solvable non-semi-rational
group (`G_234 = C_39 ⋊ C_6`) realizing `Γ_GK(G) = (2 — 3 — 13)`. -/
theorem exists_solvable_not_semiRational_gk_2_3_13 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Group.IsSolvable G ∧ ¬ IsSemiRational G ∧ HasGKGraph_2_3_13 G :=
  ⟨G234, inferInstance, inferInstance, isSolvable_G234,
    fun hSR => @not_exists_solvable_semiRational_gk_2_3_13 G234 _ _ isSolvable_G234 hSR hasGKGraph_2_3_13_G234,
    hasGKGraph_2_3_13_G234⟩

end GK2313Solvable
