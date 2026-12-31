import Meta713Defs

set_option maxHeartbeats 600000

/-!
# Examples Showing That the Hypotheses Are Needed

This module constructs finite groups which show that none of the hypotheses of the main theorem
(`IsMetanilpotent`, the prime `7`, `IsSemiRational`) can be omitted:

1. **`F78Group` ($C_{13} \rtimes_4 C_6$, order `78`)**:
   Metanilpotent and `11`-uniformly semi-rational (`m = 11`, `gcd(11, exp) = 1`), containing
   explicit elements of prime orders `2`, `3`, and `13`.
2. **`H200Group` ($\mathbb{F}_5^2 \rtimes Q_8$, order `200`)**:
   Metanilpotent and **rational** (`IsRational H200Group`), containing an element of order `5`.
   Hence **`G5_13 := H200Group × F78Group`** (order `15,600`) is **metanilpotent** and **`11`-USR**
   with `5 ∣ |G5_13|` and `13 ∣ |G5_13|` (prime `7` replaced by `5`).
3. **`C546Group` ($C_{546}$) and `C14Group × F78Group` (order `1,092`)**:
   - `C546Group` is abelian (hence metanilpotent) and realizes both `(y*)` (`HasGKGraph_yStar`)
     and the 12-arc complete bidirectional `[y*]` (`HasNPrimeGraph_yStar_complete`).
   - `C14Group × F78Group` is metanilpotent and realizes the graph with the 11 arcs of
     Figure 2 `[y*]` (`HasNPrimeGraph_yStar_figure`) (`IsSemiRational` dropped).
4. **`isRational_perm` ($S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$)**:
   Proved for all `n : ℕ` via canonical orbit-minimum phase conjugation.
   Combined with `G5_13`, **`GNonMeta := Equiv.Perm (Fin 7) × G5_13`** (order `78,624,000`) is
   **`11`-USR** with `7 ∣ |GNonMeta|` and `13 ∣ |GNonMeta|`, realizing both `(z*)`
   (`HasGKGraph_zStar`) and `[z*]` (`HasNPrimeGraph_zStar`) (`IsMetanilpotent`
   dropped).
-/

namespace Meta713SR

open Subgroup

/-! ## Helper: Prime-Order Certification from `x ^ p = 1` and `x ≠ 1` -/

lemma orderOf_eq_prime_of_pow_eq_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {x : G} (hpow : x ^ p = 1) (hne : x ≠ 1) : orderOf x = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
    (fun ho1 => hne (orderOf_eq_one_iff.mp ho1))

lemma conj_pow_eq_one {G : Type*} [Group G] {u x : G} {n : ℕ} (hx : x ^ n = 1) :
    (u * x * u⁻¹) ^ n = 1 := by
  have hp : u * x ^ n * u⁻¹ = (u * x * u⁻¹) ^ n := map_pow (MulAut.conj u) x n
  rw [← hp, hx, mul_one, mul_inv_cancel]

/-! ## Part 1: The cyclic groups `C6Group`, `C13Group`, `C14Group`, `C546Group` -/

@[ext]
structure C6Group where
  val : ZMod 6
  deriving DecidableEq

instance : CommGroup C6Group where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := by apply C6Group.ext; exact add_assoc x.val y.val z.val
  one_mul x := by apply C6Group.ext; exact zero_add x.val
  mul_one x := by apply C6Group.ext; exact add_zero x.val
  inv_mul_cancel x := by apply C6Group.ext; exact neg_add_cancel x.val
  mul_comm x y := by apply C6Group.ext; exact add_comm x.val y.val

@[ext]
structure C13Group where
  val : ZMod 13
  deriving DecidableEq

instance : CommGroup C13Group where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := by apply C13Group.ext; exact add_assoc x.val y.val z.val
  one_mul x := by apply C13Group.ext; exact zero_add x.val
  mul_one x := by apply C13Group.ext; exact add_zero x.val
  inv_mul_cancel x := by apply C13Group.ext; exact neg_add_cancel x.val
  mul_comm x y := by apply C13Group.ext; exact add_comm x.val y.val

@[ext]
structure C14Group where
  val : ZMod 14
  deriving DecidableEq

instance : CommGroup C14Group where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := by apply C14Group.ext; exact add_assoc x.val y.val z.val
  one_mul x := by apply C14Group.ext; exact zero_add x.val
  mul_one x := by apply C14Group.ext; exact add_zero x.val
  inv_mul_cancel x := by apply C14Group.ext; exact neg_add_cancel x.val
  mul_comm x y := by apply C14Group.ext; exact add_comm x.val y.val

def c14GroupEquiv : C14Group ≃ ZMod 14 where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype C14Group := Fintype.ofEquiv (ZMod 14) c14GroupEquiv.symm

lemma card_C14Group : Fintype.card C14Group = 14 := by
  rw [Fintype.card_congr c14GroupEquiv, ZMod.card]

lemma c14Group_pow14 (x : C14Group) : x ^ 14 = 1 := by
  revert x; decide

lemma isMetanilpotent_C14Group : IsMetanilpotent C14Group :=
  ⟨⊤, inferInstance, inferInstance, inferInstance⟩

@[ext]
structure C546Group where
  val : ZMod 546
  deriving DecidableEq

instance : CommGroup C546Group where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := by apply C546Group.ext; exact add_assoc x.val y.val z.val
  one_mul x := by apply C546Group.ext; exact zero_add x.val
  mul_one x := by apply C546Group.ext; exact add_zero x.val
  inv_mul_cancel x := by apply C546Group.ext; exact neg_add_cancel x.val
  mul_comm x y := by apply C546Group.ext; exact add_comm x.val y.val

def c546GroupEquiv : C546Group ≃ ZMod 546 where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Finite C546Group := Finite.of_equiv (ZMod 546) c546GroupEquiv.symm

noncomputable instance : Fintype C546Group := Fintype.ofFinite C546Group

lemma card_C546Group : Fintype.card C546Group = 546 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr c546GroupEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

lemma isMetanilpotent_C546Group : IsMetanilpotent C546Group :=
  ⟨⊤, inferInstance, inferInstance, inferInstance⟩

/-! ## Part 2: `F78Group` ($C_{13} \rtimes_4 C_6$, order `78`, metanilpotent and `11`-USR) -/

/-- Action of `ZMod 6` on `ZMod 13` via `b ↦ 4 ^ b.val` (order-`6` square subgroup of `(ZMod 13)ˣ`). -/
def act13 (b : ZMod 6) : ZMod 13 := (4 : ZMod 13) ^ b.val

lemma act13_zero : act13 0 = 1 := rfl

lemma act13_add (b1 b2 : ZMod 6) : act13 (b1 + b2) = act13 b1 * act13 b2 := by
  revert b1 b2; decide

/-- The Frobenius group `F78Group = C_13 ⋊_4 C_6` of order `78`. -/
@[ext]
structure F78Group where
  a : ZMod 13
  b : ZMod 6
  deriving DecidableEq

instance : One F78Group where
  one := ⟨0, 0⟩

instance : Mul F78Group where
  mul x y := ⟨x.a + act13 x.b * y.a, x.b + y.b⟩

instance : Inv F78Group where
  inv x := ⟨-(act13 (-x.b) * x.a), -x.b⟩

instance : Group F78Group where
  mul_assoc x y z := by
    apply F78Group.ext
    · change (x.a + act13 x.b * y.a) + act13 (x.b + y.b) * z.a =
        x.a + act13 x.b * (y.a + act13 y.b * z.a)
      rw [act13_add]; ring
    · exact add_assoc x.b y.b z.b
  one_mul x := by
    apply F78Group.ext
    · change (0 : ZMod 13) + act13 0 * x.a = x.a
      rw [act13_zero, one_mul, zero_add]
    · exact zero_add x.b
  mul_one x := by
    apply F78Group.ext
    · change x.a + act13 x.b * 0 = x.a
      rw [mul_zero, add_zero]
    · exact add_zero x.b
  inv_mul_cancel x := by
    apply F78Group.ext
    · change -(act13 (-x.b) * x.a) + act13 (-x.b) * x.a = 0
      exact neg_add_cancel _
    · exact neg_add_cancel x.b

def f78GroupEquiv : F78Group ≃ ZMod 13 × ZMod 6 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : Finite F78Group := Finite.of_equiv (ZMod 13 × ZMod 6) f78GroupEquiv.symm

noncomputable instance : Fintype F78Group := Fintype.ofFinite F78Group

lemma card_F78Group : Fintype.card F78Group = 78 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr f78GroupEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, ZMod.card]

def projF78 : F78Group →* C6Group where
  toFun g := ⟨g.b⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma isMetanilpotent_F78Group : IsMetanilpotent F78Group := by
  let N : Subgroup F78Group := projF78.ker
  have : N.Normal := projF78.normal_ker
  let fN : C13Group →* N :=
    { toFun := fun a => ⟨⟨a.val, 0⟩, rfl⟩
      map_one' := rfl
      map_mul' := fun a1 a2 => by
        apply Subtype.ext; apply F78Group.ext
        · change a1.val + a2.val = a1.val + act13 0 * a2.val
          rw [act13_zero, one_mul]
        · change (0 : ZMod 6) = 0 + 0; simp }
  have hfN_surj : Function.Surjective fN := by
    intro x
    have hxb : x.1.b = 0 := congrArg C6Group.val x.2
    refine ⟨⟨x.1.a⟩, ?_⟩
    apply Subtype.ext; apply F78Group.ext; rfl; exact hxb.symm
  have hN_nilp : Group.IsNilpotent N := Group.nilpotent_of_surjective fN hfN_surj
  let secQ : C6Group →* F78Group ⧸ N :=
    (QuotientGroup.mk' N).comp
      { toFun := fun y => ⟨0, y.val⟩
        map_one' := rfl
        map_mul' := fun y1 y2 => by
          apply F78Group.ext
          · change (0 : ZMod 13) = 0 + act13 _ * 0; simp
          · rfl }
  have hsecQ_surj : Function.Surjective secQ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    refine ⟨⟨g.b⟩, ?_⟩
    change QuotientGroup.mk' N ⟨0, g.b⟩ = QuotientGroup.mk' N g
    have hdiff : g * (⟨0, g.b⟩ : F78Group)⁻¹ ∈ N := by
      change projF78 (g * (⟨0, g.b⟩ : F78Group)⁻¹) = 1
      rw [map_mul, map_inv]
      exact mul_inv_cancel (⟨g.b⟩ : C6Group)
    have hmk1 : QuotientGroup.mk' N (g * (⟨0, g.b⟩ : F78Group)⁻¹) = 1 :=
      (mk'_eq_one_iff N _).mpr hdiff
    rw [map_mul, map_inv] at hmk1
    exact (eq_of_mul_inv_eq_one hmk1).symm
  have hQ_nilp : Group.IsNilpotent (F78Group ⧸ N) := Group.nilpotent_of_surjective secQ hsecQ_surj
  exact ⟨N, projF78.normal_ker, hN_nilp, hQ_nilp⟩

lemma f78_pow_six_or_thirteen (x : F78Group) :
    (x.b = 0 ∧ x ^ 13 = 1 ∧ (x.a ≠ 0 → orderOf x = 13)) ∨
    (x.b ≠ 0 ∧ x ^ 6 = 1 ∧ IsConj (⟨0, x.b⟩ : F78Group) x) := by
  by_cases hb0 : x.b = 0
  · left
    have hpow : ∀ n : ℕ, x ^ n = ⟨(n : ZMod 13) * x.a, 0⟩ := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]; apply F78Group.ext
        · change (0 : ZMod 13) = (0 : ZMod 13) * x.a; simp
        · rfl
      | succ n ih =>
        rw [pow_succ, ih]; apply F78Group.ext
        · change (n : ZMod 13) * x.a + act13 0 * x.a = ((n + 1 : ℕ) : ZMod 13) * x.a
          rw [act13_zero, one_mul]; push_cast; ring
        · change (0 : ZMod 6) + x.b = 0; rw [hb0, add_zero]
    have hx13 : x ^ 13 = 1 := by
      rw [hpow 13]; apply F78Group.ext
      · change (13 : ZMod 13) * x.a = 0
        have h13 : (13 : ZMod 13) = 0 := rfl
        rw [h13, zero_mul]
      · rfl
    refine ⟨hb0, hx13, fun ha0 => ?_⟩
    exact orderOf_eq_prime_of_pow_eq_one (by decide) hx13 (fun h1 => ha0 (congrArg F78Group.a h1))
  · right
    have hex_inv : ∀ b : ZMod 6, b ≠ 0 → ∃ v : ZMod 13, (1 - act13 b) * v = 1 := by decide
    obtain ⟨v, hv⟩ := hex_inv x.b hb0
    let u : ZMod 13 := x.a * v
    have hconj_u : (⟨u, 0⟩ : F78Group) * ⟨0, x.b⟩ * (⟨u, 0⟩ : F78Group)⁻¹ = x := by
      apply F78Group.ext
      · change (u + act13 0 * 0) + act13 (0 + x.b) * (-(act13 (-0) * u)) = x.a
        rw [act13_zero, zero_add, neg_zero, act13_zero]
        calc (u + 1 * 0) + act13 x.b * (-(1 * u)) = (1 - act13 x.b) * (x.a * v) := by ring
        _ = x.a * ((1 - act13 x.b) * v) := by ring
        _ = x.a := by rw [hv, mul_one]
      · change (0 + x.b) + (-0) = x.b; simp
    have h0b_pow6 : (⟨0, x.b⟩ : F78Group) ^ 6 = 1 := by
      have h0b : ∀ n : ℕ, ((⟨0, x.b⟩ : F78Group) ^ n) = ⟨0, (n : ZMod 6) * x.b⟩ := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]; apply F78Group.ext; rfl
          change (0 : ZMod 6) = (0 : ZMod 6) * x.b; simp
        | succ n ih =>
          rw [pow_succ, ih]; apply F78Group.ext
          · change (0 : ZMod 13) + act13 _ * 0 = 0; simp
          · change (n : ZMod 6) * x.b + x.b = ((n + 1 : ℕ) : ZMod 6) * x.b; push_cast; ring
      rw [h0b 6]; apply F78Group.ext; rfl
      change (6 : ZMod 6) * x.b = 0
      have h6 : (6 : ZMod 6) = 0 := rfl
      rw [h6, zero_mul]
    have hx6 : x ^ 6 = 1 := by
      rw [← hconj_u]
      calc ((⟨u, 0⟩ : F78Group) * ⟨0, x.b⟩ * (⟨u, 0⟩ : F78Group)⁻¹) ^ 6
          = (⟨u, 0⟩ : F78Group) * (⟨0, x.b⟩ ^ 6) * (⟨u, 0⟩ : F78Group)⁻¹ :=
              (map_pow (MulAut.conj (⟨u, 0⟩ : F78Group)) ⟨0, x.b⟩ 6).symm
      _ = 1 := by rw [h0b_pow6]; group
    exact ⟨hb0, hx6, isConj_iff.mpr ⟨⟨u, 0⟩, hconj_u⟩⟩

lemma f78_exp_coprime_11 : Nat.Coprime 11 (Monoid.exponent F78Group) := by
  have hexp : Monoid.exponent F78Group ∣ 78 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    rcases f78_pow_six_or_thirteen x with ⟨_, hx13, _⟩ | ⟨_, hx6, _⟩
    · rw [show (78 : ℕ) = 13 * 6 by rfl, pow_mul, hx13, one_pow]
    · rw [show (78 : ℕ) = 6 * 13 by rfl, pow_mul, hx6, one_pow]
  exact (by decide : Nat.Coprime 11 78).coprime_dvd_right hexp

lemma f78_semiRational_11 :
    ∀ x : F78Group, ∀ k : ℕ, Nat.Coprime k (orderOf x) →
      IsConj x (x ^ k) ∨ IsConj (x ^ 11) (x ^ k) := by
  intro x k hk
  have h_of_pow6 : x ^ 6 = 1 → x ^ k = x ∨ x ^ k = x ^ 11 := by
    intro hx6
    have hd6 : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
    have hle6 : orderOf x ≤ 6 := Nat.le_of_dvd (by omega) hd6
    have hpos : 0 < orderOf x := orderOf_pos x
    have hod : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 6 := by
      have hc : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨
          orderOf x = 4 ∨ orderOf x = 5 ∨ orderOf x = 6 := by omega
      rcases hc with h | h | h | h4 | h5 | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [h4] at hd6; exact absurd hd6 (by decide)
      · rw [h5] at hd6; exact absurd hd6 (by decide)
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hod with ho1 | ho2 | ho3 | ho6
    · left; rw [orderOf_eq_one_iff.mp ho1]; simp
    · left
      rw [ho2] at hk
      have hnc2 : ¬ (2 ∣ k) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm
      have hodd : k % 2 = 1 := by omega
      rw [← pow_mod_orderOf x k, ho2, hodd, pow_one]
    · rw [ho3] at hk
      have hnc3 : ¬ (3 ∣ k) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm
      have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hm1 | hm2
      · left; rw [← pow_mod_orderOf x k, ho3, hm1, pow_one]
      · right; rw [← pow_mod_orderOf x k, ← pow_mod_orderOf x 11, ho3, hm2]
    · rw [ho6] at hk
      have hnc2 : ¬ (2 ∣ k) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right (by decide : 2 ∣ 6)).symm
      have hnc3 : ¬ (3 ∣ k) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      have hmod : k % 6 = 1 ∨ k % 6 = 5 := by omega
      rcases hmod with hm1 | hm5
      · left; rw [← pow_mod_orderOf x k, ho6, hm1, pow_one]
      · right; rw [← pow_mod_orderOf x k, ← pow_mod_orderOf x 11, ho6, hm5]
  rcases f78_pow_six_or_thirteen x with ⟨hb0, _, hord13⟩ | ⟨_, hx6, _⟩
  · by_cases ha0 : x.a = 0
    · have hx1 : x = 1 := by apply F78Group.ext; exact ha0; exact hb0
      left; rw [hx1]; simp
    · have ho13 : orderOf x = 13 := hord13 ha0
      rw [ho13] at hk
      have hk_nz : (k : ZMod 13) ≠ 0 := by
        intro hz
        have hd13 : 13 ∣ k := (ZMod.natCast_eq_zero_iff k 13).mp hz
        exact absurd hd13 ((Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm)
      have hx_pow : ∀ n : ℕ, x ^ n = ⟨(n : ZMod 13) * x.a, 0⟩ := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]; apply F78Group.ext
          · change (0 : ZMod 13) = (0 : ZMod 13) * x.a; simp
          · rfl
        | succ n ih =>
          rw [pow_succ, ih]; apply F78Group.ext
          · change (n : ZMod 13) * x.a + act13 0 * x.a = ((n + 1 : ℕ) : ZMod 13) * x.a
            rw [act13_zero, one_mul]; push_cast; ring
          · change (0 : ZMod 6) + x.b = 0; rw [hb0, add_zero]
      have hconj_scale : ∀ (s : ZMod 6) (a0 : ZMod 13),
          (⟨0, s⟩ : F78Group) * ⟨a0, 0⟩ * (⟨0, s⟩ : F78Group)⁻¹ = ⟨act13 s * a0, 0⟩ := by
        intro s a0
        apply F78Group.ext
        · change ((0 : ZMod 13) + act13 s * a0) + act13 (s + 0) * (-(act13 (-s) * 0)) = act13 s * a0
          simp
        · change (s + 0) + (-s) = 0; simp
      have hcosets : ∀ u : ZMod 13, u ≠ 0 →
          (∃ s : ZMod 6, act13 s = u) ∨ (∃ s : ZMod 6, act13 s * 11 = u) := by decide
      have hx_eta : x = ⟨x.a, 0⟩ := by apply F78Group.ext; rfl; exact hb0
      rcases hcosets (k : ZMod 13) hk_nz with ⟨s, hs⟩ | ⟨s, hs⟩
      · left
        refine isConj_iff.mpr ⟨⟨0, s⟩, ?_⟩
        calc (⟨0, s⟩ : F78Group) * x * (⟨0, s⟩ : F78Group)⁻¹
            = (⟨0, s⟩ : F78Group) * ⟨x.a, 0⟩ * (⟨0, s⟩ : F78Group)⁻¹ := by nth_rw 1 [hx_eta]
        _ = ⟨act13 s * x.a, 0⟩ := hconj_scale s x.a
        _ = x ^ k := by rw [hs, ← hx_pow k]
      · right
        refine isConj_iff.mpr ⟨⟨0, s⟩, ?_⟩
        calc (⟨0, s⟩ : F78Group) * (x ^ 11) * (⟨0, s⟩ : F78Group)⁻¹
            = (⟨0, s⟩ : F78Group) * ⟨(11 : ZMod 13) * x.a, 0⟩ * (⟨0, s⟩ : F78Group)⁻¹ := by
                rw [hx_pow 11]; rfl
        _ = ⟨(act13 s * 11) * x.a, 0⟩ := by
              rw [hconj_scale s ((11 : ZMod 13) * x.a), mul_assoc]
        _ = x ^ k := by rw [hs, ← hx_pow k]
  · rcases h_of_pow6 hx6 with h1 | h11
    · left; rw [h1]
    · right; rw [h11]

lemma isUniformlySemiRational_F78Group : IsUniformlySemiRational F78Group := by
  refine ⟨11, ?_, fun x k hk => ?_⟩
  · change Nat.gcd 11 (Monoid.exponent F78Group) = 1
    exact f78_exp_coprime_11.gcd_eq_one
  · rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact f78_semiRational_11 x k hk

def f78_elem2 : F78Group := ⟨0, 3⟩
def f78_elem3 : F78Group := ⟨0, 2⟩
def f78_elem13 : F78Group := ⟨1, 0⟩

lemma orderOf_f78_elem2 : orderOf f78_elem2 = 2 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_f78_elem3 : orderOf f78_elem3 = 3 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_f78_elem13 : orderOf f78_elem13 = 13 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

/-! ## Part 3: `H200Group` ($\mathbb{F}_5^2 \rtimes Q_8$, order `200`, metanilpotent and rational) -/

abbrev Mat2F5 : Type := (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5)

def matMul5 (A B : Mat2F5) : Mat2F5 :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def q8Mat : Fin 8 → Mat2F5
  | ⟨0, _⟩ => ((1, 0), (0, 1))
  | ⟨1, _⟩ => ((4, 0), (0, 4))
  | ⟨2, _⟩ => ((2, 0), (0, 3))
  | ⟨3, _⟩ => ((3, 0), (0, 2))
  | ⟨4, _⟩ => ((0, 4), (1, 0))
  | ⟨5, _⟩ => ((0, 1), (4, 0))
  | ⟨6, _⟩ => ((0, 3), (3, 0))
  | ⟨7, _⟩ => ((0, 2), (2, 0))

def q8Mul (i j : Fin 8) : Fin 8 :=
  let M := matMul5 (q8Mat i) (q8Mat j)
  if M = q8Mat 0 then 0
  else if M = q8Mat 1 then 1
  else if M = q8Mat 2 then 2
  else if M = q8Mat 3 then 3
  else if M = q8Mat 4 then 4
  else if M = q8Mat 5 then 5
  else if M = q8Mat 6 then 6
  else 7

def q8Inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 7
  | ⟨7, _⟩ => 6

lemma q8Mat_mul (i j : Fin 8) : q8Mat (q8Mul i j) = matMul5 (q8Mat i) (q8Mat j) := by
  revert i j; decide

lemma q8Mul_assoc (i j k : Fin 8) : q8Mul (q8Mul i j) k = q8Mul i (q8Mul j k) := by
  revert i j k; decide

lemma q8Mul_zero_left (i : Fin 8) : q8Mul 0 i = i := by
  revert i; decide

lemma q8Mul_zero_right (i : Fin 8) : q8Mul i 0 = i := by
  revert i; decide

lemma q8Mul_inv_left (i : Fin 8) : q8Mul (q8Inv i) i = 0 := by
  revert i; decide

@[ext]
structure Q8Group where
  idx : Fin 8
  deriving DecidableEq

instance : Group Q8Group where
  one := ⟨0⟩
  mul a b := ⟨q8Mul a.idx b.idx⟩
  inv a := ⟨q8Inv a.idx⟩
  mul_assoc a b c := by apply Q8Group.ext; exact q8Mul_assoc a.idx b.idx c.idx
  one_mul a := by apply Q8Group.ext; exact q8Mul_zero_left a.idx
  mul_one a := by apply Q8Group.ext; exact q8Mul_zero_right a.idx
  inv_mul_cancel a := by apply Q8Group.ext; exact q8Mul_inv_left a.idx

def q8GroupEquiv : Q8Group ≃ Fin 8 where
  toFun x := x.idx
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype Q8Group := Fintype.ofEquiv (Fin 8) q8GroupEquiv.symm

lemma isPGroup_Q8Group : IsPGroup 2 Q8Group := by
  intro q
  refine ⟨2, ?_⟩
  revert q; decide

@[ext]
structure V52Group where
  x : ZMod 5
  y : ZMod 5
  deriving DecidableEq

instance : CommGroup V52Group where
  one := ⟨0, 0⟩
  mul a b := ⟨a.x + b.x, a.y + b.y⟩
  inv a := ⟨-a.x, -a.y⟩
  mul_assoc a b c := by apply V52Group.ext <;> [exact add_assoc _ _ _; exact add_assoc _ _ _]
  one_mul a := by apply V52Group.ext <;> [exact zero_add _; exact zero_add _]
  mul_one a := by apply V52Group.ext <;> [exact add_zero _; exact add_zero _]
  inv_mul_cancel a := by apply V52Group.ext <;> [exact neg_add_cancel _; exact neg_add_cancel _]
  mul_comm a b := by apply V52Group.ext <;> [exact add_comm _ _; exact add_comm _ _]

/-- The Frobenius group `H200Group = F_5^2 ⋊ Q_8` of order `200`. -/
@[ext]
structure H200Group where
  x : ZMod 5
  y : ZMod 5
  q : Fin 8
  deriving DecidableEq

instance : One H200Group where
  one := ⟨0, 0, 0⟩

instance : Mul H200Group where
  mul g h :=
    let M := q8Mat g.q
    ⟨g.x + (M.1.1 * h.x + M.1.2 * h.y),
     g.y + (M.2.1 * h.x + M.2.2 * h.y),
     q8Mul g.q h.q⟩

instance : Inv H200Group where
  inv g :=
    let Mi := q8Mat (q8Inv g.q)
    ⟨-(Mi.1.1 * g.x + Mi.1.2 * g.y),
     -(Mi.2.1 * g.x + Mi.2.2 * g.y),
     q8Inv g.q⟩

instance : Group H200Group where
  mul_assoc a b c := by
    have hM := q8Mat_mul a.q b.q
    apply H200Group.ext
    · change (a.x + ((q8Mat a.q).1.1 * b.x + (q8Mat a.q).1.2 * b.y)) +
          ((q8Mat (q8Mul a.q b.q)).1.1 * c.x + (q8Mat (q8Mul a.q b.q)).1.2 * c.y) =
        a.x + ((q8Mat a.q).1.1 * (b.x + ((q8Mat b.q).1.1 * c.x + (q8Mat b.q).1.2 * c.y)) +
          (q8Mat a.q).1.2 * (b.y + ((q8Mat b.q).2.1 * c.x + (q8Mat b.q).2.2 * c.y)))
      rw [hM]; dsimp [matMul5]; ring
    · change (a.y + ((q8Mat a.q).2.1 * b.x + (q8Mat a.q).2.2 * b.y)) +
          ((q8Mat (q8Mul a.q b.q)).2.1 * c.x + (q8Mat (q8Mul a.q b.q)).2.2 * c.y) =
        a.y + ((q8Mat a.q).2.1 * (b.x + ((q8Mat b.q).1.1 * c.x + (q8Mat b.q).1.2 * c.y)) +
          (q8Mat a.q).2.2 * (b.y + ((q8Mat b.q).2.1 * c.x + (q8Mat b.q).2.2 * c.y)))
      rw [hM]; dsimp [matMul5]; ring
    · exact q8Mul_assoc a.q b.q c.q
  one_mul a := by
    apply H200Group.ext
    · change (0 : ZMod 5) + (1 * a.x + 0 * a.y) = a.x; ring
    · change (0 : ZMod 5) + (0 * a.x + 1 * a.y) = a.y; ring
    · exact q8Mul_zero_left a.q
  mul_one a := by
    apply H200Group.ext
    · change a.x + ((q8Mat a.q).1.1 * 0 + (q8Mat a.q).1.2 * 0) = a.x; ring
    · change a.y + ((q8Mat a.q).2.1 * 0 + (q8Mat a.q).2.2 * 0) = a.y; ring
    · exact q8Mul_zero_right a.q
  inv_mul_cancel a := by
    apply H200Group.ext
    · change -((q8Mat (q8Inv a.q)).1.1 * a.x + (q8Mat (q8Inv a.q)).1.2 * a.y) +
        ((q8Mat (q8Inv a.q)).1.1 * a.x + (q8Mat (q8Inv a.q)).1.2 * a.y) = 0
      exact neg_add_cancel _
    · change -((q8Mat (q8Inv a.q)).2.1 * a.x + (q8Mat (q8Inv a.q)).2.2 * a.y) +
        ((q8Mat (q8Inv a.q)).2.1 * a.x + (q8Mat (q8Inv a.q)).2.2 * a.y) = 0
      exact neg_add_cancel _
    · exact q8Mul_inv_left a.q

def h200GroupEquiv : H200Group ≃ (ZMod 5 × ZMod 5) × Fin 8 where
  toFun g := ((g.x, g.y), g.q)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance : Finite H200Group :=
  Finite.of_equiv ((ZMod 5 × ZMod 5) × Fin 8) h200GroupEquiv.symm

noncomputable instance : Fintype H200Group := Fintype.ofFinite H200Group

lemma card_H200Group : Fintype.card H200Group = 200 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr h200GroupEquiv, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin]

def projH200 : H200Group →* Q8Group where
  toFun g := ⟨g.q⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma isMetanilpotent_H200Group : IsMetanilpotent H200Group := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hQ8_nilp : Group.IsNilpotent Q8Group := isPGroup_Q8Group.isNilpotent
  let N : Subgroup H200Group := projH200.ker
  have : N.Normal := projH200.normal_ker
  let fN : V52Group →* N :=
    { toFun := fun v => ⟨⟨v.x, v.y, 0⟩, rfl⟩
      map_one' := rfl
      map_mul' := fun u v => by
        apply Subtype.ext; apply H200Group.ext
        · change u.x + v.x = u.x + (1 * v.x + 0 * v.y); ring
        · change u.y + v.y = u.y + (0 * v.x + 1 * v.y); ring
        · rfl }
  have hfN_surj : Function.Surjective fN := by
    intro z
    have hzq : z.1.q = 0 := congrArg Q8Group.idx z.2
    refine ⟨⟨z.1.x, z.1.y⟩, ?_⟩
    apply Subtype.ext; apply H200Group.ext; rfl; rfl; exact hzq.symm
  have hN_nilp : Group.IsNilpotent N := Group.nilpotent_of_surjective fN hfN_surj
  let secQ : Q8Group →* H200Group ⧸ N :=
    (QuotientGroup.mk' N).comp
      { toFun := fun q => ⟨0, 0, q.idx⟩
        map_one' := rfl
        map_mul' := fun q1 q2 => by
          apply H200Group.ext
          · change (0 : ZMod 5) = 0 + (_ * 0 + _ * 0); ring
          · change (0 : ZMod 5) = 0 + (_ * 0 + _ * 0); ring
          · rfl }
  have hsecQ_surj : Function.Surjective secQ := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    refine ⟨⟨g.q⟩, ?_⟩
    change QuotientGroup.mk' N ⟨0, 0, g.q⟩ = QuotientGroup.mk' N g
    have hdiff : g * (⟨0, 0, g.q⟩ : H200Group)⁻¹ ∈ N := by
      change projH200 (g * (⟨0, 0, g.q⟩ : H200Group)⁻¹) = 1
      rw [map_mul, map_inv]
      exact mul_inv_cancel (⟨g.q⟩ : Q8Group)
    have hmk1 : QuotientGroup.mk' N (g * (⟨0, 0, g.q⟩ : H200Group)⁻¹) = 1 :=
      (mk'_eq_one_iff N _).mpr hdiff
    rw [map_mul, map_inv] at hmk1
    exact (eq_of_mul_inv_eq_one hmk1).symm
  have hQ_nilp : Group.IsNilpotent (H200Group ⧸ N) := Group.nilpotent_of_surjective secQ hsecQ_surj
  exact ⟨N, projH200.normal_ker, hN_nilp, hQ_nilp⟩

/-- Closed-form shift conjugating `⟨0, 0, q⟩` to `⟨a, b, q⟩` for `q ≠ 0` using
`(I - (-I))⁻¹ = 3 I` (`q = 1`) and `(I - M)⁻¹ = 3 (I + M)` (`M ^ 2 = -I`, `q ∈ {2..7}`). -/
def h200Shift (q : Fin 8) (a b : ZMod 5) : H200Group :=
  if q = 1 then ⟨3 * a, 3 * b, 0⟩
  else
    let M := q8Mat q
    ⟨3 * (a + M.1.1 * a + M.1.2 * b), 3 * (b + M.2.1 * a + M.2.2 * b), 0⟩

lemma h200_conj_to_pure (a b : ZMod 5) (q : Fin 8) (hq : q ≠ 0) :
    (h200Shift q a b) * ⟨0, 0, q⟩ * (h200Shift q a b)⁻¹ = ⟨a, b, q⟩ := by
  revert a b q hq; decide

lemma h200_vec_scale (a b r : ZMod 5) (hr : r ≠ 0) :
    ∃ q : Fin 8,
      (⟨0, 0, q⟩ : H200Group) * ⟨a, b, 0⟩ * (⟨0, 0, q⟩ : H200Group)⁻¹ = ⟨r * a, r * b, 0⟩ := by
  revert a b r hr; decide

lemma h200_pure_pow4 (q : Fin 8) : (⟨0, 0, q⟩ : H200Group) ^ 4 = 1 := by
  revert q; decide

lemma h200_pure_conj_cube (q : Fin 8) :
    ∃ q' : Fin 8,
      (⟨0, 0, q'⟩ : H200Group) * ⟨0, 0, q⟩ * (⟨0, 0, q'⟩ : H200Group)⁻¹ =
        (⟨0, 0, q⟩ : H200Group) ^ 3 := by
  revert q; decide

lemma h200_vec_pow (a b : ZMod 5) (n : ℕ) :
    (⟨a, b, 0⟩ : H200Group) ^ n = ⟨(n : ZMod 5) * a, (n : ZMod 5) * b, 0⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]; apply H200Group.ext
    · change (0 : ZMod 5) = (0 : ZMod 5) * a; simp
    · change (0 : ZMod 5) = (0 : ZMod 5) * b; simp
    · rfl
  | succ n ih =>
    rw [pow_succ, ih]; apply H200Group.ext
    · change (n : ZMod 5) * a + (1 * a + 0 * b) = ((n + 1 : ℕ) : ZMod 5) * a
      push_cast; ring
    · change (n : ZMod 5) * b + (0 * a + 1 * b) = ((n + 1 : ℕ) : ZMod 5) * b
      push_cast; ring
    · rfl

/-- Every element of `H200Group` is rational (`IsRational H200Group`). -/
lemma isRational_H200Group : IsRational H200Group := by
  intro g k hk
  by_cases hq0 : g.q = 0
  · have hg_eta : g = ⟨g.x, g.y, 0⟩ := by apply H200Group.ext; rfl; rfl; exact hq0
    by_cases hv0 : g.x = 0 ∧ g.y = 0
    · have hg1 : g = 1 := by apply H200Group.ext; exact hv0.1; exact hv0.2; exact hq0
      rw [hg1, one_pow]
    · have hg5 : g ^ 5 = 1 := by
        rw [hg_eta, h200_vec_pow g.x g.y 5]
        have h5 : ((5 : ℕ) : ZMod 5) = 0 := rfl
        rw [h5, zero_mul, zero_mul]; rfl
      have hg_ne1 : g ≠ 1 := by
        intro h1
        exact hv0 ⟨congrArg H200Group.x h1, congrArg H200Group.y h1⟩
      have ho5 : orderOf g = 5 := orderOf_eq_prime_of_pow_eq_one (by decide) hg5 hg_ne1
      rw [ho5] at hk
      have hk5_nz : (k : ZMod 5) ≠ 0 := by
        intro hz
        have hd5 : 5 ∣ k := (ZMod.natCast_eq_zero_iff k 5).mp hz
        exact absurd hd5 ((Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm)
      obtain ⟨q, hq⟩ := h200_vec_scale g.x g.y (k : ZMod 5) hk5_nz
      rw [hg_eta, h200_vec_pow g.x g.y k]
      exact isConj_iff.mpr ⟨⟨0, 0, q⟩, hq⟩
  · have hconj_pure : IsConj (⟨0, 0, g.q⟩ : H200Group) g := by
      refine isConj_iff.mpr ⟨h200Shift g.q g.x g.y, ?_⟩
      exact h200_conj_to_pure g.x g.y g.q hq0
    have hg4 : g ^ 4 = 1 := by
      rcases isConj_iff.mp hconj_pure with ⟨u, hu⟩
      rw [← hu]
      exact conj_pow_eq_one (h200_pure_pow4 g.q)
    have hd4 : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
    have hg_ne1 : g ≠ 1 := fun h1 => hq0 (congrArg H200Group.q h1)
    have h2_dvd : 2 ∣ orderOf g := by
      have hle4 : orderOf g ≤ 4 := Nat.le_of_dvd (by omega) hd4
      have hpos : 0 < orderOf g := orderOf_pos g
      have hc : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 := by omega
      rcases hc with h1 | h2 | h3 | h4
      · exact (hg_ne1 (orderOf_eq_one_iff.mp h1)).elim
      · rw [h2]
      · rw [h3] at hd4; exact absurd hd4 (by decide)
      · rw [h4]; decide
    have hk_odd : ¬ (2 ∣ k) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right h2_dvd).symm
    have hgk_mod4 : g ^ k = g ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hg4, one_pow, one_mul]
    have hmod4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · rw [hgk_mod4, hm1, pow_one]
    · rw [hgk_mod4, hm3]
      obtain ⟨q', hq'⟩ := h200_pure_conj_cube g.q
      have hc_pure : IsConj (⟨0, 0, g.q⟩ : H200Group) ((⟨0, 0, g.q⟩ : H200Group) ^ 3) :=
        isConj_iff.mpr ⟨⟨0, 0, q'⟩, hq'⟩
      exact hconj_pure.symm.trans (hc_pure.trans (isConj_pow hconj_pure 3))

lemma h200_exp_coprime_11 : Nat.Coprime 11 (Monoid.exponent H200Group) := by
  have hexp20 : Monoid.exponent H200Group ∣ 20 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro g
    by_cases hq0 : g.q = 0
    · have hg_eta : g = ⟨g.x, g.y, 0⟩ := by apply H200Group.ext; rfl; rfl; exact hq0
      have hg5 : g ^ 5 = 1 := by
        rw [hg_eta, h200_vec_pow g.x g.y 5]
        have h5 : ((5 : ℕ) : ZMod 5) = 0 := rfl
        rw [h5, zero_mul, zero_mul]; rfl
      rw [show (20 : ℕ) = 5 * 4 by rfl, pow_mul, hg5, one_pow]
    · have hg4 : g ^ 4 = 1 := by
        have hg_eta : g = ⟨g.x, g.y, g.q⟩ := by cases g; rfl
        rw [hg_eta, ← h200_conj_to_pure g.x g.y g.q hq0]
        exact conj_pow_eq_one (h200_pure_pow4 g.q)
      rw [show (20 : ℕ) = 4 * 5 by rfl, pow_mul, hg4, one_pow]
  exact (by decide : Nat.Coprime 11 20).coprime_dvd_right hexp20

def h200_elem5 : H200Group := ⟨1, 0, 0⟩

lemma orderOf_h200_elem5 : orderOf h200_elem5 = 5 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

/-! ## The Group (`G5_13 = H200Group × F78Group`): Metanilpotent `11`-USR with `{5, 13}` -/

abbrev G5_13 : Type := H200Group × F78Group

lemma isMetanilpotent_G5_13 : IsMetanilpotent G5_13 :=
  isMetanilpotent_H200Group.prod isMetanilpotent_F78Group

lemma isUniformlySemiRational_G5_13 : IsUniformlySemiRational G5_13 :=
  isRational_H200Group.prod_isUniformlySemiRational 11
    h200_exp_coprime_11 f78_exp_coprime_11 f78_semiRational_11

lemma dvd_five_and_thirteen_G5_13 :
    5 ∣ Fintype.card G5_13 ∧ 13 ∣ Fintype.card G5_13 := by
  rw [Fintype.card_prod, card_H200Group, card_F78Group]
  exact ⟨dvd_mul_of_dvd_left ⟨40, rfl⟩ 78, dvd_mul_of_dvd_right ⟨6, rfl⟩ 200⟩

/-! ## The Groups `C546Group` and `C14Group × F78Group`: Dropping `IsSemiRational` -/

def c546_elem2 : C546Group := ⟨273⟩
def c546_elem3 : C546Group := ⟨182⟩
def c546_elem7 : C546Group := ⟨78⟩
def c546_elem13 : C546Group := ⟨42⟩

lemma orderOf_c546_elem2 : orderOf c546_elem2 = 2 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_c546_elem3 : orderOf c546_elem3 = 3 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_c546_elem7 : orderOf c546_elem7 = 7 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_c546_elem13 : orderOf c546_elem13 = 13 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma primeSpectrum_C546Group : PrimeSpectrum C546Group = {2, 3, 7, 13} := by
  ext p
  change (p.Prime ∧ p ∣ Fintype.card C546Group) ↔ (p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 13)
  rw [card_C546Group]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hd : p ∣ 2 * (3 * (7 * 13)) := hdvd
    rcases hp.dvd_mul.mp hd with h2 | h273
    · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
    · rcases hp.dvd_mul.mp h273 with h3 | h91
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
      · rcases hp.dvd_mul.mp h91 with h7 | h13
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
        · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13
  · rintro (rfl | rfl | rfl | rfl) <;> decide

lemma hasGKGraph_yStar_C546Group : HasGKGraph_yStar C546Group := by
  have h23 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem3 (Commute.all _ _)
  have h27 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem7 (Commute.all _ _)
  have h2_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem13 (Commute.all _ _)
  have h37 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem3 orderOf_c546_elem7 (Commute.all _ _)
  have h3_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem3 orderOf_c546_elem13 (Commute.all _ _)
  have h7_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem7 orderOf_c546_elem13 (Commute.all _ _)
  exact ⟨primeSpectrum_C546Group, h23.1, h27.1, h2_13.1, h37.1, h3_13.1, h7_13.1⟩

lemma hasNPrimeGraph_yStar_complete_C546Group : HasNPrimeGraph_yStar_complete C546Group := by
  have h23 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem3 (Commute.all _ _)
  have h27 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem7 (Commute.all _ _)
  have h2_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem2 orderOf_c546_elem13 (Commute.all _ _)
  have h37 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem3 orderOf_c546_elem7 (Commute.all _ _)
  have h3_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem3 orderOf_c546_elem13 (Commute.all _ _)
  have h7_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide)
    orderOf_c546_elem7 orderOf_c546_elem13 (Commute.all _ _)
  exact ⟨primeSpectrum_C546Group, h23.2.2, h23.2.1, h27.2.2, h27.2.1, h2_13.2.2, h2_13.2.1,
    h37.2.2, h37.2.1, h3_13.2.2, h3_13.2.1, h7_13.2.2, h7_13.2.1⟩

def c14_elem2 : C14Group := ⟨7⟩
def c14_elem7 : C14Group := ⟨2⟩

lemma orderOf_c14_elem2 : orderOf c14_elem2 = 2 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_c14_elem7 : orderOf c14_elem7 = 7 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

abbrev G1092 : Type := C14Group × F78Group

lemma isMetanilpotent_G1092 : IsMetanilpotent G1092 :=
  isMetanilpotent_C14Group.prod isMetanilpotent_F78Group

lemma hasNPrimeGraph_yStar_figure_G1092 : HasNPrimeGraph_yStar_figure G1092 := by
  have hspec : PrimeSpectrum G1092 = {2, 3, 7, 13} := by
    ext p
    change (p.Prime ∧ p ∣ Fintype.card G1092) ↔ (p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 13)
    rw [Fintype.card_prod, card_C14Group, card_F78Group]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hd : p ∣ 2 * (2 * (3 * (7 * 13))) := hdvd
      rcases hp.dvd_mul.mp hd with h2 | h546
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
      · rcases hp.dvd_mul.mp h546 with h2' | h273
        · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2'
        · rcases hp.dvd_mul.mp h273 with h3 | h91
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
          · rcases hp.dvd_mul.mp h91 with h7 | h13
            · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
            · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  let e2c : G1092 := (c14_elem2, 1)
  let e7c : G1092 := (c14_elem7, 1)
  let e3f : G1092 := (1, f78_elem3)
  let e13f : G1092 := (1, f78_elem13)
  have ho_e2c : orderOf e2c = 2 := by
    dsimp [e2c]; rw [Prod.orderOf, orderOf_c14_elem2, orderOf_one]; rfl
  have ho_e7c : orderOf e7c = 7 := by
    dsimp [e7c]; rw [Prod.orderOf, orderOf_c14_elem7, orderOf_one]; rfl
  have ho_e3f : orderOf e3f = 3 := by
    dsimp [e3f]; rw [Prod.orderOf, orderOf_one, orderOf_f78_elem3]; rfl
  have ho_e13f : orderOf e13f = 13 := by
    dsimp [e13f]; rw [Prod.orderOf, orderOf_one, orderOf_f78_elem13]; rfl
  have hc_23 : Commute e2c e3f := by
    rw [commute_iff_eq]; dsimp [e2c, e3f]; apply Prod.ext <;> simp
  have hc_27 : Commute e2c e7c := by
    rw [commute_iff_eq]; dsimp [e2c, e7c]; apply Prod.ext; exact mul_comm _ _; simp
  have hc_2_13 : Commute e2c e13f := by
    rw [commute_iff_eq]; dsimp [e2c, e13f]; apply Prod.ext <;> simp
  have hc_37 : Commute e3f e7c := by
    rw [commute_iff_eq]; dsimp [e3f, e7c]; apply Prod.ext <;> simp
  have hc_7_13 : Commute e7c e13f := by
    rw [commute_iff_eq]; dsimp [e7c, e13f]; apply Prod.ext <;> simp
  have h23 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) ho_e2c ho_e3f hc_23
  have h27 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) ho_e2c ho_e7c hc_27
  have h2_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) ho_e2c ho_e13f hc_2_13
  have h37 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) ho_e3f ho_e7c hc_37
  have h7_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) ho_e7c ho_e13f hc_7_13
  have harc_3_13 : HasNPrimeArc G1092 3 13 := by
    have hconj3 : e3f * e13f * e3f⁻¹ = e13f ^ (3 : ℕ) := by
      dsimp [e3f, e13f]; apply Prod.ext; rfl; decide
    have he3_pow3 : e3f ^ 3 = 1 := ho_e3f ▸ pow_orderOf_eq_one e3f
    have he3_3 : e3f * (e3f * e3f) = 1 := by
      have hp3 : e3f ^ 3 = e3f * (e3f * e3f) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [← hp3, he3_pow3]
    have hconj3_zpow : ∀ m : ℤ, e3f * e13f ^ m * e3f⁻¹ = e13f ^ (3 * m) := by
      intro m
      have hp : e3f * e13f ^ m * e3f⁻¹ = (e3f * e13f * e3f⁻¹) ^ m :=
        map_zpow (MulAut.conj e3f) e13f m
      rw [hp, hconj3, ← zpow_natCast e13f 3, ← zpow_mul]
      norm_cast
    refine ⟨by omega, e13f, e3f, ho_e13f, ho_e3f, ?_⟩
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
      exact Subgroup.mem_zpowers_iff.mpr ⟨3 * m, (hconj3_zpow m).symm⟩
    · intro hn
      rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, hm⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨9 * m, ?_⟩
      have h1 : e3f * (e3f * n * e3f⁻¹) * e3f⁻¹ = e13f ^ (3 * m) := by
        rw [← hm, hconj3_zpow m]
      have h2 : e3f * (e3f * (e3f * n * e3f⁻¹) * e3f⁻¹) * e3f⁻¹ = e13f ^ (9 * m) := by
        rw [h1, hconj3_zpow (3 * m), ← mul_assoc]
        rfl
      have h3 : e3f * (e3f * (e3f * n * e3f⁻¹) * e3f⁻¹) * e3f⁻¹ = n := by
        have hassoc1 : e3f * (e3f * (e3f * n * e3f⁻¹) * e3f⁻¹) * e3f⁻¹ =
            (e3f * (e3f * e3f)) * n * (e3f * (e3f * e3f))⁻¹ := by group
        rw [hassoc1, he3_3, one_mul, inv_one, mul_one]
      rw [h3] at h2
      exact h2.symm
  have hno_13_3 : ¬ HasNPrimeArc G1092 13 3 := by
    rintro ⟨_, x, y, hx, hy, hnorm⟩
    have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
    have hy13 : y ^ 13 = 1 := hy ▸ pow_orderOf_eq_one y
    have hx1 : x.1 = 1 := by
      have h3 : x.1 ^ 3 = 1 := congrArg Prod.fst hx3
      have h14 : x.1 ^ 14 = 1 := c14Group_pow14 x.1
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 14)
        (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h14))
    have hy1 : y.1 = 1 := by
      have h13 : y.1 ^ 13 = 1 := congrArg Prod.fst hy13
      have h14 : y.1 ^ 14 = 1 := c14Group_pow14 y.1
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 13 14)
        (orderOf_dvd_of_pow_eq_one h13) (orderOf_dvd_of_pow_eq_one h14))
    have hconj_mem : y * x * y⁻¹ ∈ Subgroup.zpowers x :=
      (Subgroup.mem_normalizer_iff.mp hnorm x).mp (Subgroup.mem_zpowers x)
    rcases Subgroup.mem_zpowers_iff.mp hconj_mem with ⟨k, hk⟩
    have hk_mod : x ^ k = x ^ (k % 3) := by
      rw [← zpow_mod_orderOf, hx]; rfl
    rw [hk_mod] at hk
    have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by omega)
    have hge : 0 ≤ k % 3 := Int.emod_nonneg k (by omega)
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hyx : y * x * y⁻¹ = x := by
      rcases hcases with h0 | h1 | h2
      · exfalso
        rw [h0, zpow_zero] at hk
        have hx_eq1 : x = 1 := by
          calc x = y⁻¹ * (y * x * y⁻¹) * y := by group
          _ = 1 := by rw [← hk]; group
        rw [hx_eq1, orderOf_one] at hx; omega
      · rw [h1, zpow_one] at hk; exact hk.symm
      · exfalso
        rw [h2] at hk
        have hsq : y * x * y⁻¹ = x ^ 2 := by simpa using hk.symm
        have hi13 := conj_pow_iterate hsq 13
        rw [hy13, one_mul, inv_one, mul_one] at hi13
        have hm := pow_inj_mod.mp ((pow_one x).trans hi13)
        rw [hx] at hm
        exact absurd hm (by decide)
    have hcomm : Commute x.2 y.2 := by
      have hcommG : Commute x y := by
        rw [commute_iff_eq]
        calc x * y = (y * x * y⁻¹) * y := by rw [hyx]
        _ = y * x := by group
      exact congrArg Prod.snd hcommG.eq
    have hx2_ord : orderOf x.2 = 3 := by
      have hp := Prod.orderOf x
      rw [hx1, orderOf_one, Nat.lcm_one_left, hx] at hp
      exact hp.symm
    have hy2_ord : orderOf y.2 = 13 := by
      have hp := Prod.orderOf y
      rw [hy1, orderOf_one, Nat.lcm_one_left, hy] at hp
      exact hp.symm
    have h39 : orderOf (x.2 * y.2) = 39 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx2_ord, hy2_ord]; decide),
        hx2_ord, hy2_ord]
    rcases f78_pow_six_or_thirteen (x.2 * y.2) with ⟨_, hp13, _⟩ | ⟨_, hp6, _⟩
    · have hd13 : orderOf (x.2 * y.2) ∣ 13 := orderOf_dvd_of_pow_eq_one hp13
      rw [h39] at hd13; exact absurd hd13 (by decide)
    · have hd6 : orderOf (x.2 * y.2) ∣ 6 := orderOf_dvd_of_pow_eq_one hp6
      rw [h39] at hd6; exact absurd hd6 (by decide)
  exact ⟨hspec, h23.2.2, h23.2.1, h27.2.2, h27.2.1, h2_13.2.2, h2_13.2.1,
    h37.2.2, h37.2.1, h7_13.2.2, h7_13.2.1, harc_3_13, hno_13_3⟩

/-! ## Part 4: Explicit Prime-Order Elements in `Equiv.Perm (Fin 7)` -/

def perm7_elem2 : Equiv.Perm (Fin 7) := Equiv.swap 0 1

def perm7_elem3 : Equiv.Perm (Fin 7) := Equiv.swap 0 1 * Equiv.swap 1 2

def perm7_elem7 : Equiv.Perm (Fin 7) where
  toFun i := ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

lemma orderOf_perm7_elem2 : orderOf perm7_elem2 = 2 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_perm7_elem3 : orderOf perm7_elem3 = 3 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

lemma orderOf_perm7_elem7 : orderOf perm7_elem7 = 7 :=
  orderOf_eq_prime_of_pow_eq_one (by decide) (by decide) (by decide)

/-! ## Part 5: Rationality of `Equiv.Perm (Fin n)` and the Group `GNonMeta` -/

section PermRational

open scoped Classical

/-- Every symmetric group `Equiv.Perm (Fin n)` is rational (`IsRational (Equiv.Perm (Fin n))`),
proved by canonical orbit-minimum phase conjugation. -/
lemma isRational_perm (n : ℕ) : IsRational (Equiv.Perm (Fin n)) := by
  intro σ k hk
  let π : Equiv.Perm (Fin n) := σ ^ k
  obtain ⟨k', hπ_k'⟩ := exists_pow_eq_self_of_coprime hk
  let orb : Equiv.Perm (Fin n) → Fin n → Finset (Fin n) :=
    fun ρ x => Finset.univ.filter (fun y => ∃ m : ℕ, (ρ ^ m) x = y)
  have horb_self : ∀ (ρ : Equiv.Perm (Fin n)) (x : Fin n), x ∈ orb ρ x :=
    fun ρ x => Finset.mem_filter.mpr ⟨Finset.mem_univ x, 0, rfl⟩
  have horb_eq : ∀ x : Fin n, orb π x = orb σ x := by
    intro x
    ext y
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨k * m, by dsimp [π]; rw [pow_mul]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨k' * m, by rw [pow_mul, hπ_k']⟩
  have horb_trans : ∀ (ρ : Equiv.Perm (Fin n)) {x y : Fin n},
      y ∈ orb ρ x → orb ρ y = orb ρ x := by
    intro ρ x y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨m0, rfl⟩
    ext z
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m1, rfl⟩
      exact ⟨m1 + m0, by rw [pow_add, Equiv.Perm.mul_apply]⟩
    · rintro ⟨m1, rfl⟩
      have hpos : 0 < orderOf ρ := orderOf_pos ρ
      have hle : m0 ≤ orderOf ρ * (m0 + 1) := by nlinarith
      refine ⟨m1 + (orderOf ρ * (m0 + 1) - m0), ?_⟩
      calc (ρ ^ (m1 + (orderOf ρ * (m0 + 1) - m0))) ((ρ ^ m0) x)
          = (ρ ^ ((m1 + (orderOf ρ * (m0 + 1) - m0)) + m0)) x := by
              rw [pow_add ρ (m1 + (orderOf ρ * (m0 + 1) - m0)) m0, Equiv.Perm.mul_apply]
      _ = (ρ ^ (m1 + orderOf ρ * (m0 + 1))) x := by
              have hsum : (m1 + (orderOf ρ * (m0 + 1) - m0)) + m0 =
                  m1 + orderOf ρ * (m0 + 1) := by omega
              rw [hsum]
      _ = (ρ ^ m1) (((ρ ^ orderOf ρ) ^ (m0 + 1)) x) := by
              rw [pow_add, pow_mul, Equiv.Perm.mul_apply]
      _ = (ρ ^ m1) x := by rw [pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
  let base : Fin n → Fin n := fun x => (orb σ x).min' ⟨x, horb_self σ x⟩
  have hbase_mem : ∀ x : Fin n, base x ∈ orb σ x :=
    fun x => Finset.min'_mem (orb σ x) ⟨x, horb_self σ x⟩
  have hbase_eq_of_mem : ∀ {x y : Fin n}, y ∈ orb σ x → base y = base x := by
    intro x y hy
    have heq := horb_trans σ hy
    apply le_antisymm
    · apply Finset.min'_le
      rw [heq]; exact hbase_mem x
    · apply Finset.min'_le
      rw [← heq]; exact hbase_mem y
  have hx_mem_base_σ : ∀ x : Fin n, ∃ m : ℕ, (σ ^ m) (base x) = x := by
    intro x
    have hm : x ∈ orb σ (base x) := by
      rw [horb_trans σ (hbase_mem x)]
      exact horb_self σ x
    exact (Finset.mem_filter.mp hm).2
  have hx_mem_base_π : ∀ x : Fin n, ∃ m : ℕ, (π ^ m) (base x) = x := by
    intro x
    have hm : x ∈ orb π (base x) := by
      rw [horb_eq (base x), horb_trans σ (hbase_mem x)]
      exact horb_self σ x
    exact (Finset.mem_filter.mp hm).2
  -- Minimal positive return period `per ρ b` and its equality with `(orb ρ b).card`:
  have hex_per : ∀ (ρ : Equiv.Perm (Fin n)) (b : Fin n), ∃ L : ℕ, 0 < L ∧ (ρ ^ L) b = b :=
    fun ρ b => ⟨orderOf ρ, orderOf_pos ρ, by rw [pow_orderOf_eq_one]; rfl⟩
  let per : Equiv.Perm (Fin n) → Fin n → ℕ := fun ρ b => Nat.find (hex_per ρ b)
  have hper_spec : ∀ (ρ : Equiv.Perm (Fin n)) (b : Fin n),
      0 < per ρ b ∧ (ρ ^ per ρ b) b = b :=
    fun ρ b => Nat.find_spec (hex_per ρ b)
  have hpow_mod_per : ∀ (ρ : Equiv.Perm (Fin n)) (b : Fin n) (m : ℕ),
      (ρ ^ m) b = (ρ ^ (m % per ρ b)) b := by
    intro ρ b m
    have hmul : ∀ q : ℕ, (ρ ^ (per ρ b * q)) b = b := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, (hper_spec ρ b).2, ih]
    conv_lhs => rw [← Nat.div_add_mod m (per ρ b), add_comm, pow_add, Equiv.Perm.mul_apply,
      hmul (m / per ρ b)]
  have hinj_lt_per : ∀ (ρ : Equiv.Perm (Fin n)) (b : Fin n) {m1 m2 : ℕ},
      m1 < per ρ b → m2 < per ρ b → (ρ ^ m1) b = (ρ ^ m2) b → m1 = m2 := by
    intro ρ b m1 m2 h1 h2 heq
    rcases lt_trichotomy m1 m2 with hlt | hsame | hgt
    · exfalso
      have hdiff_lt : m2 - m1 < per ρ b := by omega
      have hdiff_pos : 0 < m2 - m1 := by omega
      have hfix : (ρ ^ (m2 - m1)) b = b := by
        apply (ρ ^ m1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show m1 + (m2 - m1) = m2 by omega]
        exact heq.symm
      exact Nat.find_min (hex_per ρ b) hdiff_lt ⟨hdiff_pos, hfix⟩
    · exact hsame
    · exfalso
      have hdiff_lt : m1 - m2 < per ρ b := by omega
      have hdiff_pos : 0 < m1 - m2 := by omega
      have hfix : (ρ ^ (m1 - m2)) b = b := by
        apply (ρ ^ m2).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show m2 + (m1 - m2) = m1 by omega]
        exact heq
      exact Nat.find_min (hex_per ρ b) hdiff_lt ⟨hdiff_pos, hfix⟩
  have hcard_orb_eq_per : ∀ (ρ : Equiv.Perm (Fin n)) (b : Fin n),
      (orb ρ b).card = per ρ b := by
    intro ρ b
    let f : Fin (per ρ b) → {y : Fin n // y ∈ orb ρ b} :=
      fun i => ⟨(ρ ^ i.1) b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.1, rfl⟩⟩
    have hf_inj : Function.Injective f := fun i j hij =>
      Fin.ext (hinj_lt_per ρ b i.2 j.2 (congrArg Subtype.val hij))
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨m, rfl⟩
      refine ⟨⟨m % per ρ b, Nat.mod_lt m (hper_spec ρ b).1⟩, Subtype.ext ?_⟩
      exact (hpow_mod_per ρ b m).symm
    have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  have hper_eq : ∀ b : Fin n, per π b = per σ b := fun b =>
    (hcard_orb_eq_per π b).symm.trans
      ((congrArg Finset.card (horb_eq b)).trans (hcard_orb_eq_per σ b))
  have hfind_lt_per : ∀ (ρ : Equiv.Perm (Fin n)) (b x : Fin n) (hx : ∃ m : ℕ, (ρ ^ m) b = x),
      Nat.find hx < per ρ b := by
    intro ρ b x hx
    by_contra hge
    have hlt : Nat.find hx % per ρ b < Nat.find hx :=
      lt_of_lt_of_le (Nat.mod_lt _ (hper_spec ρ b).1) (by omega)
    have hhit : (ρ ^ (Nat.find hx % per ρ b)) b = x :=
      (hpow_mod_per ρ b (Nat.find hx)).symm.trans (Nat.find_spec hx)
    exact Nat.find_min hx hlt hhit
  have hfind_eq_of_lt : ∀ (ρ : Equiv.Perm (Fin n)) (b x : Fin n)
      (hx : ∃ m : ℕ, (ρ ^ m) b = x) {m : ℕ},
      m < per ρ b → (ρ ^ m) b = x → Nat.find hx = m := by
    intro ρ b x hx m hm hmx
    exact hinj_lt_per ρ b (hfind_lt_per ρ b x hx) hm ((Nat.find_spec hx).trans hmx.symm)
  -- Construct the conjugating permutation `τ : Equiv.Perm (Fin n)`:
  let τFun : Fin n → Fin n := fun x => (π ^ Nat.find (hx_mem_base_σ x)) (base x)
  let τInv : Fin n → Fin n := fun y => (σ ^ Nat.find (hx_mem_base_π y)) (base y)
  have hbase_τFun : ∀ x : Fin n, base (τFun x) = base x := by
    intro x
    have hmem_π : τFun x ∈ orb π (base x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.find (hx_mem_base_σ x), rfl⟩
    rw [horb_eq (base x)] at hmem_π
    exact (hbase_eq_of_mem hmem_π).trans (hbase_eq_of_mem (hbase_mem x))
  have hbase_τInv : ∀ y : Fin n, base (τInv y) = base y := by
    intro y
    have hmem_σ : τInv y ∈ orb σ (base y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.find (hx_mem_base_π y), rfl⟩
    exact (hbase_eq_of_mem hmem_σ).trans (hbase_eq_of_mem (hbase_mem y))
  let τ : Equiv.Perm (Fin n) :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun x => by
        dsimp only [τInv]
        have hb : base (τFun x) = base x := hbase_τFun x
        have hm_lt : Nat.find (hx_mem_base_σ x) < per π (base (τFun x)) := by
          rw [hb, hper_eq (base x)]
          exact hfind_lt_per σ (base x) x (hx_mem_base_σ x)
        have hm_hit : (π ^ Nat.find (hx_mem_base_σ x)) (base (τFun x)) = τFun x := by
          rw [hb]
        have hfind_eq := hfind_eq_of_lt π (base (τFun x)) (τFun x)
          (hx_mem_base_π (τFun x)) hm_lt hm_hit
        rw [hfind_eq, hb]
        exact Nat.find_spec (hx_mem_base_σ x)
      right_inv := fun y => by
        dsimp only [τFun]
        have hb : base (τInv y) = base y := hbase_τInv y
        have hm_lt : Nat.find (hx_mem_base_π y) < per σ (base (τInv y)) := by
          rw [hb, ← hper_eq (base y)]
          exact hfind_lt_per π (base y) y (hx_mem_base_π y)
        have hm_hit : (σ ^ Nat.find (hx_mem_base_π y)) (base (τInv y)) = τInv y := by
          rw [hb]
        have hfind_eq := hfind_eq_of_lt σ (base (τInv y)) (τInv y)
          (hx_mem_base_σ (τInv y)) hm_lt hm_hit
        rw [hfind_eq, hb]
        exact Nat.find_spec (hx_mem_base_π y) }
  have hτ_comm : ∀ x : Fin n, τ (σ x) = π (τ x) := by
    intro x
    change τFun (σ x) = π (τFun x)
    have hb_σx : base (σ x) = base x :=
      hbase_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by rw [pow_one]⟩)
    let m : ℕ := Nat.find (hx_mem_base_σ x)
    have hm_lt : m < per σ (base x) := hfind_lt_per σ (base x) x (hx_mem_base_σ x)
    have hm_hit : (σ ^ m) (base x) = x := Nat.find_spec (hx_mem_base_σ x)
    have hsucc_hit : (σ ^ (m + 1)) (base (σ x)) = σ x := by
      rw [hb_σx, pow_succ', Equiv.Perm.mul_apply, hm_hit]
    have hm_le : m + 1 ≤ per σ (base x) := hm_lt
    rcases lt_or_eq_of_le hm_le with hlt_succ | heq_per
    · have hlt' : m + 1 < per σ (base (σ x)) := by rwa [hb_σx]
      have hf_eq := hfind_eq_of_lt σ (base (σ x)) (σ x) (hx_mem_base_σ (σ x)) hlt' hsucc_hit
      dsimp only [τFun]
      rw [hf_eq, hb_σx, pow_succ', Equiv.Perm.mul_apply]
    · have h0_lt : 0 < per σ (base (σ x)) := (hper_spec σ (base (σ x))).1
      have h0_hit : (σ ^ 0) (base (σ x)) = σ x := by
        calc (σ ^ 0) (base (σ x)) = base x := by rw [pow_zero, Equiv.Perm.one_apply, hb_σx]
        _ = (σ ^ per σ (base x)) (base x) := ((hper_spec σ (base x)).2).symm
        _ = (σ ^ (m + 1)) (base (σ x)) := by rw [← heq_per, hb_σx]
        _ = σ x := hsucc_hit
      have hf_eq := hfind_eq_of_lt σ (base (σ x)) (σ x) (hx_mem_base_σ (σ x)) h0_lt h0_hit
      dsimp only [τFun]
      rw [hf_eq, hb_σx, pow_zero, Equiv.Perm.one_apply]
      calc base x = (π ^ per π (base x)) (base x) := ((hper_spec π (base x)).2).symm
      _ = (π ^ per σ (base x)) (base x) := by rw [hper_eq (base x)]
      _ = (π ^ (m + 1)) (base x) := by rw [← heq_per]
      _ = π ((π ^ m) (base x)) := by rw [pow_succ', Equiv.Perm.mul_apply]
  refine isConj_iff.mpr ⟨τ, ?_⟩
  apply Equiv.ext
  intro y
  change τ (σ (τ.symm y)) = π y
  rw [hτ_comm (τ.symm y), τ.apply_symm_apply]

end PermRational

@[ext]
structure S7Group where
  perm : Equiv.Perm (Fin 7)

instance : Group S7Group where
  one := ⟨1⟩
  mul a b := ⟨a.perm * b.perm⟩
  inv a := ⟨a.perm⁻¹⟩
  mul_assoc a b c := by apply S7Group.ext; exact mul_assoc a.perm b.perm c.perm
  one_mul a := by apply S7Group.ext; exact one_mul a.perm
  mul_one a := by apply S7Group.ext; exact mul_one a.perm
  inv_mul_cancel a := by apply S7Group.ext; exact inv_mul_cancel a.perm

def s7GroupMulEquiv : Equiv.Perm (Fin 7) ≃* S7Group where
  toFun σ := ⟨σ⟩
  invFun g := g.perm
  left_inv _ := rfl
  right_inv g := by cases g; rfl
  map_mul' _ _ := rfl

instance : Finite S7Group :=
  Finite.of_equiv (Equiv.Perm (Fin 7)) s7GroupMulEquiv.toEquiv

noncomputable instance instFintypeS7Group : Fintype S7Group :=
  Fintype.ofFinite S7Group

lemma natCard_perm_fin (d : ℕ) : Nat.card (Equiv.Perm (Fin d)) = d.factorial := by
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card (Equiv.Perm (Fin d)) = (Fintype.card (Fin d)).factorial := by
    convert @Fintype.card_perm (Fin d) _ _
  rw [h, Fintype.card_fin]

lemma fact7_prod : Nat.factorial 7 = 7 * (6 * (5 * (4 * (3 * 2)))) := by
  simp only [Nat.factorial, mul_one]

lemma coprime_11_fact7 : Nat.Coprime 11 (Nat.factorial 7) := by
  rw [fact7_prod]
  exact Nat.Coprime.mul_right (by decide)
    (Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.mul_right (by decide)
        (Nat.Coprime.mul_right (by decide)
          (Nat.Coprime.mul_right (by decide) (by decide)))))

lemma card_S7Group :
    Fintype.card S7Group = 7 * (6 * (5 * (4 * (3 * 2)))) := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr s7GroupMulEquiv.symm.toEquiv,
    natCard_perm_fin 7, fact7_prod]

lemma isRational_S7Group : IsRational S7Group := by
  intro g k hk
  have hord : orderOf g.perm = orderOf g :=
    (orderOf_injective s7GroupMulEquiv.toMonoidHom s7GroupMulEquiv.injective g.perm).symm
  have hk' : Nat.Coprime k (orderOf g.perm) := hord ▸ hk
  have hc : IsConj g.perm (g.perm ^ k) := isRational_perm 7 g.perm k hk'
  have hm := isConj_map s7GroupMulEquiv.toMonoidHom hc
  rwa [map_pow] at hm

def s7_elem2 : S7Group := ⟨perm7_elem2⟩
def s7_elem3 : S7Group := ⟨perm7_elem3⟩
def s7_elem7 : S7Group := ⟨perm7_elem7⟩

lemma orderOf_s7_elem2 : orderOf s7_elem2 = 2 :=
  (orderOf_injective s7GroupMulEquiv.toMonoidHom s7GroupMulEquiv.injective perm7_elem2).trans
    orderOf_perm7_elem2

lemma orderOf_s7_elem3 : orderOf s7_elem3 = 3 :=
  (orderOf_injective s7GroupMulEquiv.toMonoidHom s7GroupMulEquiv.injective perm7_elem3).trans
    orderOf_perm7_elem3

lemma orderOf_s7_elem7 : orderOf s7_elem7 = 7 :=
  (orderOf_injective s7GroupMulEquiv.toMonoidHom s7GroupMulEquiv.injective perm7_elem7).trans
    orderOf_perm7_elem7

lemma prod_pow_eq {A B : Type*} [Group A] [Group B] (p : A × B) (n : ℕ) :
    p ^ n = (p.1 ^ n, p.2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih]; rfl

lemma isConj_prod_mk {A B : Type*} [Group A] [Group B] {a1 a2 : A} {b1 b2 : B}
    (ha : IsConj a1 a2) (hb : IsConj b1 b2) : IsConj (a1, b1) (a2, b2) := by
  rcases isConj_iff.mp ha with ⟨r, hr⟩
  rcases isConj_iff.mp hb with ⟨s, hs⟩
  exact isConj_iff.mpr ⟨(r, s), Prod.ext hr hs⟩

/-- The group `GNonMeta = S7Group × G5_13`: `11`-USR group with `{7, 13}`
simultaneously dividing `|GNonMeta|`, realizing `(z*)` and `[z*]`. -/
abbrev GNonMeta : Type := S7Group × G5_13

lemma isUniformlySemiRational_GNonMeta : IsUniformlySemiRational GNonMeta := by
  have h11_S7 : Nat.Coprime 11 (Monoid.exponent S7Group) := by
    have hexp_dvd : Monoid.exponent S7Group ∣ Fintype.card S7Group :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun _ => pow_card_eq_one
    rw [card_S7Group, ← fact7_prod] at hexp_dvd
    exact coprime_11_fact7.coprime_dvd_right hexp_dvd
  have h11_G513 : Nat.Coprime 11 (Monoid.exponent G5_13) := by
    have hexp_dvd : Monoid.exponent G5_13 ∣
        Monoid.exponent H200Group * Monoid.exponent F78Group := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro p
      apply Prod.ext
      · change p.1 ^ (Monoid.exponent H200Group * Monoid.exponent F78Group) = 1
        rw [pow_mul, Monoid.pow_exponent_eq_one, one_pow]
      · change p.2 ^ (Monoid.exponent H200Group * Monoid.exponent F78Group) = 1
        rw [mul_comm, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    exact (h200_exp_coprime_11.mul_right f78_exp_coprime_11).coprime_dvd_right hexp_dvd
  have hG513_11 : ∀ y : G5_13, ∀ k : ℕ, Nat.Coprime k (orderOf y) →
      IsConj y (y ^ k) ∨ IsConj (y ^ 11) (y ^ k) := by
    intro y k hk
    have hkx : Nat.Coprime k (orderOf y.1) :=
      hk.coprime_dvd_right (by rw [Prod.orderOf]; exact Nat.dvd_lcm_left _ _)
    have hky : Nat.Coprime k (orderOf y.2) :=
      hk.coprime_dvd_right (by rw [Prod.orderOf]; exact Nat.dvd_lcm_right _ _)
    have h11x : Nat.Coprime 11 (orderOf y.1) :=
      h200_exp_coprime_11.coprime_dvd_right (Monoid.order_dvd_exponent y.1)
    rcases f78_semiRational_11 y.2 k hky with hy1 | hy11
    · left
      rw [prod_pow_eq y k]
      exact isConj_prod_mk (isRational_H200Group y.1 k hkx) hy1
    · right
      rw [prod_pow_eq y 11, prod_pow_eq y k]
      have hx_11k : IsConj (y.1 ^ 11) (y.1 ^ k) :=
        (isRational_H200Group y.1 11 h11x).symm.trans (isRational_H200Group y.1 k hkx)
      exact isConj_prod_mk hx_11k hy11
  exact isRational_S7Group.prod_isUniformlySemiRational 11 h11_S7 h11_G513 hG513_11

lemma primeSpectrum_GNonMeta : PrimeSpectrum GNonMeta = {2, 3, 5, 7, 13} := by
  ext p
  change (p.Prime ∧ p ∣ Fintype.card GNonMeta) ↔
    (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)
  have hcard : Fintype.card GNonMeta =
      (7 * (6 * (5 * (4 * (3 * 2))))) * (200 * 78) := by
    rw [Fintype.card_prod, card_S7Group,
      Fintype.card_prod, card_H200Group, card_F78Group]
  rw [hcard]
  have hp_le7 : ∀ {q : ℕ}, q.Prime → q ∣ 7 * (6 * (5 * (4 * (3 * 2)))) →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h7 | hd6
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7)))
    · rcases hq.dvd_mul.mp hd6 with h6 | hd5
      · have h23 : 6 = 2 * 3 := rfl
        rw [h23] at h6
        rcases hq.dvd_mul.mp h6 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
      · rcases hq.dvd_mul.mp hd5 with h5 | hd4
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5)))
        · rcases hq.dvd_mul.mp hd4 with h4 | hd3
          · have h22 : 4 = 2 * 2 := rfl
            rw [h22] at h4
            rcases hq.dvd_mul.mp h4 with h2 | h2
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
          · rcases hq.dvd_mul.mp hd3 with h3 | h2
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h2)
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases hp.dvd_mul.mp hdvd with hfact | hprod
    · rcases hp_le7 hp hfact with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rcases hp.dvd_mul.mp hprod with h200 | h78
      · have hf200 : 200 = (2 * (2 * 2)) * (5 * 5) := rfl
        rw [hf200] at h200
        rcases hp.dvd_mul.mp h200 with h8 | h25
        · rcases hp.dvd_mul.mp h8 with h2 | h4
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
          · rcases hp.dvd_mul.mp h4 with h2 | h2
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
        · rcases hp.dvd_mul.mp h25 with h5 | h5
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)))
      · have hf78 : 78 = 2 * (3 * 13) := rfl
        rw [hf78] at h78
        rcases hp.dvd_mul.mp h78 with h2 | h39
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
        · rcases hp.dvd_mul.mp h39 with h3 | h13
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨39, rfl⟩ 200) _⟩
    · exact ⟨by decide, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨26, rfl⟩ 200) _⟩
    · exact ⟨by decide, dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨40, rfl⟩ 78) _⟩
    · exact ⟨by decide, dvd_mul_of_dvd_left (dvd_mul_right 7 _) _⟩
    · exact ⟨by decide, dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨6, rfl⟩ 200) _⟩

lemma hasGKGraph_and_NPrimeGraph_zStar_GNonMeta :
    HasGKGraph_zStar GNonMeta ∧ HasNPrimeGraph_zStar GNonMeta := by
  let a2 : GNonMeta := (s7_elem2, (1, 1))
  let a3 : GNonMeta := (s7_elem3, (1, 1))
  let a7 : GNonMeta := (s7_elem7, (1, 1))
  let b5 : GNonMeta := (1, (h200_elem5, 1))
  let c2 : GNonMeta := (1, (1, f78_elem2))
  let c3 : GNonMeta := (1, (1, f78_elem3))
  let c13 : GNonMeta := (1, (1, f78_elem13))
  have hoa2 : orderOf a2 = 2 := by
    dsimp [a2]; rw [Prod.orderOf, orderOf_s7_elem2]
    change Nat.lcm 2 (orderOf (1 : G5_13)) = 2; rw [orderOf_one]; rfl
  have hoa3 : orderOf a3 = 3 := by
    dsimp [a3]; rw [Prod.orderOf, orderOf_s7_elem3]
    change Nat.lcm 3 (orderOf (1 : G5_13)) = 3; rw [orderOf_one]; rfl
  have hoa7 : orderOf a7 = 7 := by
    dsimp [a7]; rw [Prod.orderOf, orderOf_s7_elem7]
    change Nat.lcm 7 (orderOf (1 : G5_13)) = 7; rw [orderOf_one]; rfl
  have hob5 : orderOf b5 = 5 := by
    dsimp [b5]; rw [Prod.orderOf, orderOf_one, Prod.orderOf, orderOf_h200_elem5, orderOf_one]; rfl
  have hoc2 : orderOf c2 = 2 := by
    dsimp [c2]; rw [Prod.orderOf, orderOf_one, Prod.orderOf, orderOf_one, orderOf_f78_elem2]; rfl
  have hoc3 : orderOf c3 = 3 := by
    dsimp [c3]; rw [Prod.orderOf, orderOf_one, Prod.orderOf, orderOf_one, orderOf_f78_elem3]; rfl
  have hoc13 : orderOf c13 = 13 := by
    dsimp [c13]; rw [Prod.orderOf, orderOf_one, Prod.orderOf, orderOf_one, orderOf_f78_elem13]; rfl
  have h23 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa2 hoc3
    (by rw [commute_iff_eq]; dsimp [a2, c3]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h25 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa2 hob5
    (by rw [commute_iff_eq]; dsimp [a2, b5]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h27 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoc2 hoa7
    (by rw [commute_iff_eq]; dsimp [c2, a7]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h2_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa2 hoc13
    (by rw [commute_iff_eq]; dsimp [a2, c13]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h35 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa3 hob5
    (by rw [commute_iff_eq]; dsimp [a3, b5]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h37 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoc3 hoa7
    (by rw [commute_iff_eq]; dsimp [c3, a7]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h3_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa3 hoc13
    (by rw [commute_iff_eq]; dsimp [a3, c13]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h57 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hob5 hoa7
    (by rw [commute_iff_eq]; dsimp [b5, a7]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h5_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hob5 hoc13
    (by rw [commute_iff_eq]; dsimp [b5, c13]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  have h7_13 := hasGKEdge_and_arcs_of_commute (by omega) (by decide) hoa7 hoc13
    (by rw [commute_iff_eq]; dsimp [a7, c13]; apply Prod.ext; simp; apply Prod.ext <;> simp)
  refine ⟨⟨primeSpectrum_GNonMeta, h23.1, h25.1, h27.1, h2_13.1, h35.1, h37.1, h3_13.1,
    h57.1, h5_13.1, h7_13.1⟩,
    ⟨primeSpectrum_GNonMeta, h23.2.2, h23.2.1, h25.2.2, h25.2.1, h27.2.2, h27.2.1,
     h2_13.2.2, h2_13.2.1, h35.2.2, h35.2.1, h37.2.2, h37.2.1, h3_13.2.2, h3_13.2.1,
     h57.2.2, h57.2.1, h5_13.2.2, h5_13.2.1, h7_13.2.2, h7_13.2.1⟩⟩

end Meta713SR
