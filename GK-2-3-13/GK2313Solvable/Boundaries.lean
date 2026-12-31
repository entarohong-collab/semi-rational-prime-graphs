import GK2313Solvable.Defs

set_option maxHeartbeats 400000

/-!
# Two Examples (`G126` at `p = 7` and `G234` Without Semi-Rationality)

Two finite solvable groups showing that the prime `13` and semi-rationality are needed in the main
theorem:
1. **`G126 = (C_7 ⋊_{Fr} C_6) × C_3`** (order `126`): `Group.IsSolvable G126`,
   `IsUniformlySemiRational G126`, `HasGKGraph_2_3_7 G126`.
2. **`G234 = C_39 ⋊_{17} C_6`** (order `234`): `Group.IsSolvable G234`,
   `HasGKGraph_2_3_13 G234`.
-/

namespace GK2313Solvable

open Subgroup

/-! ## Part 1: `G126 = (C_7 ⋊_{Fr} C_6) × C_3` -/

def act7 (b : ZMod 6) : ZMod 7 := (3 : ZMod 7) ^ b.val

lemma act7_zero : act7 0 = 1 := rfl

lemma act7_add (b1 b2 : ZMod 6) : act7 (b1 + b2) = act7 b1 * act7 b2 := by
  revert b1 b2; decide

@[ext]
structure Frobenius7_6 where
  a : ZMod 7
  b : ZMod 6
  deriving DecidableEq

instance : One Frobenius7_6 where one := ⟨0, 0⟩
instance : Mul Frobenius7_6 where mul x y := ⟨x.a + act7 x.b * y.a, x.b + y.b⟩
instance : Inv Frobenius7_6 where inv x := ⟨-(act7 (-x.b) * x.a), -x.b⟩

instance : Group Frobenius7_6 where
  mul_assoc x y z := by
    ext
    · change (x.a + act7 x.b * y.a) + act7 (x.b + y.b) * z.a =
        x.a + act7 x.b * (y.a + act7 y.b * z.a)
      rw [act7_add]; ring
    · exact add_assoc x.b y.b z.b
  one_mul x := by
    ext
    · change (0 : ZMod 7) + act7 0 * x.a = x.a
      rw [act7_zero, one_mul, zero_add]
    · exact zero_add x.b
  mul_one x := by
    ext
    · change x.a + act7 x.b * 0 = x.a; rw [mul_zero, add_zero]
    · exact add_zero x.b
  inv_mul_cancel x := by
    ext
    · change -(act7 (-x.b) * x.a) + act7 (-x.b) * x.a = 0; exact neg_add_cancel _
    · exact neg_add_cancel x.b

def frobenius7_6Equiv : Frobenius7_6 ≃ ZMod 7 × ZMod 6 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype Frobenius7_6 := Fintype.ofEquiv (ZMod 7 × ZMod 6) frobenius7_6Equiv.symm

lemma card_frobenius7_6 : Fintype.card Frobenius7_6 = 42 := by
  rw [Fintype.card_congr frobenius7_6Equiv, Fintype.card_prod]; decide

@[ext]
structure C3Group where
  val : ZMod 3
  deriving DecidableEq

instance : One C3Group where one := ⟨0⟩
instance : Mul C3Group where mul x y := ⟨x.val + y.val⟩
instance : Inv C3Group where inv x := ⟨-x.val⟩

instance : CommGroup C3Group where
  mul_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  one_mul x := by ext; exact zero_add x.val
  mul_one x := by ext; exact add_zero x.val
  inv_mul_cancel x := by ext; exact neg_add_cancel x.val
  mul_comm x y := by ext; exact add_comm x.val y.val

def c3GroupEquiv : C3Group ≃ ZMod 3 where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype C3Group := Fintype.ofEquiv (ZMod 3) c3GroupEquiv.symm

lemma card_c3Group : Fintype.card C3Group = 3 := by
  rw [Fintype.card_congr c3GroupEquiv]; decide

lemma c3Group_pow3 (z : C3Group) : z ^ 3 = 1 := by revert z; decide

abbrev G126 : Type := Frobenius7_6 × C3Group

lemma card_G126 : Fintype.card G126 = 126 := by
  rw [Fintype.card_prod, card_frobenius7_6, card_c3Group]

def projG126 : G126 →* Multiplicative (ZMod 6) where
  toFun g := Multiplicative.ofAdd g.1.b
  map_one' := rfl
  map_mul' _ _ := rfl

lemma isSolvable_G126 : Group.IsSolvable G126 := by
  let fN : Multiplicative (ZMod 7) × C3Group →* G126 :=
    { toFun := fun p => (⟨Multiplicative.toAdd p.1, 0⟩, p.2)
      map_one' := by ext <;> rfl
      map_mul' := fun p1 p2 => by
        apply Prod.ext
        · ext
          · change Multiplicative.toAdd (p1.1 * p2.1) =
              Multiplicative.toAdd p1.1 + act7 0 * Multiplicative.toAdd p2.1
            rw [act7_zero, one_mul]; rfl
          · change (0 : ZMod 6) = 0 + 0; simp
        · rfl }
  have hker : projG126.ker ≤ fN.range := by
    intro g hg
    have hgb : g.1.b = 0 := Multiplicative.ofAdd.injective hg
    refine ⟨(Multiplicative.ofAdd g.1.a, g.2), ?_⟩
    apply Prod.ext
    · ext; rfl; exact hgb.symm
    · rfl
  exact Group.isSolvable_of_ker_le_range fN projG126 hker

lemma frobenius7_6_pow_six_or_seven (x : Frobenius7_6) :
    (x.b = 0 ∧ x ^ 7 = 1 ∧ (x.a ≠ 0 → orderOf x = 7)) ∨
    (x.b ≠ 0 ∧ x ^ 6 = 1 ∧ IsConj (⟨0, x.b⟩ : Frobenius7_6) x) := by
  by_cases hb0 : x.b = 0
  · left
    have hpow : ∀ n : ℕ, (x ^ n).a = (n : ZMod 7) * x.a ∧ (x ^ n).b = 0 := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact ⟨by change (0 : ZMod 7) = (0 : ZMod 7) * x.a; simp, rfl⟩
      | succ n ih =>
        rw [pow_succ]
        refine ⟨?_, ?_⟩
        · change (x ^ n).a + act7 (x ^ n).b * x.a = ((n + 1 : ℕ) : ZMod 7) * x.a
          rw [ih.1, ih.2, act7_zero, one_mul]; push_cast; ring
        · change (x ^ n).b + x.b = 0; rw [ih.2, hb0, add_zero]
    have hx7 : x ^ 7 = 1 := by
      ext
      · rw [(hpow 7).1]; change (7 : ZMod 7) * x.a = 0
        have h7 : (7 : ZMod 7) = 0 := rfl; rw [h7, zero_mul]
      · rw [(hpow 7).2]; rfl
    refine ⟨hb0, hx7, fun ha0 => ?_⟩
    have hd7 : orderOf x ∣ 7 := orderOf_dvd_of_pow_eq_one hx7
    refine ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd7).resolve_left ?_
    intro ho1; exact ha0 (congrArg Frobenius7_6.a (orderOf_eq_one_iff.mp ho1))
  · right
    have hex_inv : ∀ b : ZMod 6, b ≠ 0 → ∃ v : ZMod 7, (1 - act7 b) * v = 1 := by decide
    obtain ⟨v, hv⟩ := hex_inv x.b hb0
    let u : ZMod 7 := x.a * v
    have hconj_u : (⟨u, 0⟩ : Frobenius7_6) * ⟨0, x.b⟩ * (⟨u, 0⟩ : Frobenius7_6)⁻¹ = x := by
      ext
      · change (u + act7 0 * 0) + act7 (0 + x.b) * (-(act7 (-0) * u)) = x.a
        rw [act7_zero, zero_add, neg_zero, act7_zero]
        calc (u + 1 * 0) + act7 x.b * (-(1 * u)) = (1 - act7 x.b) * u := by ring
        _ = x.a * ((1 - act7 x.b) * v) := by dsimp [u]; ring
        _ = x.a := by rw [hv, mul_one]
      · change (0 + x.b) + (-0) = x.b; simp
    have h0b_pow6 : (⟨0, x.b⟩ : Frobenius7_6) ^ 6 = 1 := by
      have h0b : ∀ n : ℕ, ((⟨0, x.b⟩ : Frobenius7_6) ^ n) = ⟨0, (n : ZMod 6) * x.b⟩ := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]; ext; rfl
          change (0 : ZMod 6) = (0 : ZMod 6) * x.b; simp
        | succ n ih =>
          rw [pow_succ, ih]; ext
          · change (0 : ZMod 7) + act7 ((n : ZMod 6) * x.b) * 0 = 0; simp
          · change (n : ZMod 6) * x.b + x.b = ((n + 1 : ℕ) : ZMod 6) * x.b; push_cast; ring
      rw [h0b 6]; ext; rfl
      change (6 : ZMod 6) * x.b = 0; have h6 : (6 : ZMod 6) = 0 := rfl; rw [h6, zero_mul]
    have hx6 : x ^ 6 = 1 := by
      rw [← hconj_u]
      calc ((⟨u, 0⟩ : Frobenius7_6) * ⟨0, x.b⟩ * (⟨u, 0⟩ : Frobenius7_6)⁻¹) ^ 6
          = (⟨u, 0⟩ : Frobenius7_6) * (⟨0, x.b⟩ ^ 6) * (⟨u, 0⟩ : Frobenius7_6)⁻¹ := by simp
      _ = 1 := by rw [h0b_pow6]; group
    exact ⟨hb0, hx6, isConj_iff.mpr ⟨⟨u, 0⟩, hconj_u⟩⟩

lemma hasGKGraph_2_3_7_G126 : HasGKGraph_2_3_7 G126 := by
  have hspec : PrimeSpectrum G126 = {2, 3, 7} := by
    ext p
    change (p.Prime ∧ p ∣ Fintype.card G126) ↔ (p = 2 ∨ p = 3 ∨ p = 7)
    rw [card_G126]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hd126 : p ∣ 2 * (3 * (3 * 7)) := hdvd
      rcases hp.dvd_mul.mp hd126 with h2 | h63
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
      · rcases hp.dvd_mul.mp h63 with h3 | h21
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
        · rcases hp.dvd_mul.mp h21 with h3' | h7
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3'
          · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
    · rintro (rfl | rfl | rfl) <;> decide
  have hedge23 : HasGKEdge G126 2 3 := by
    let g6 : G126 := (⟨0, 1⟩, 1)
    refine ⟨by omega, g6, ?_⟩
    have hg6_pow : g6 ^ 6 = 1 := by
      rcases frobenius7_6_pow_six_or_seven ⟨0, 1⟩ with ⟨hb, _, _⟩ | ⟨_, hx6, _⟩
      · exfalso; exact absurd hb (by decide)
      · exact Prod.ext hx6 (one_pow 6)
    have hd6 : orderOf g6 ∣ 6 := orderOf_dvd_of_pow_eq_one hg6_pow
    have hne2 : ¬ (orderOf g6 ∣ 2) := by
      intro hd2
      have hb2 : (g6 ^ 2).1.b = 2 := rfl
      rw [orderOf_dvd_iff_pow_eq_one.mp hd2] at hb2; exact absurd hb2 (by decide)
    have hne3 : ¬ (orderOf g6 ∣ 3) := by
      intro hd3
      have hb3 : (g6 ^ 3).1.b = 3 := rfl
      rw [orderOf_dvd_iff_pow_eq_one.mp hd3] at hb3; exact absurd hb3 (by decide)
    have hle6 : orderOf g6 ≤ 6 := Nat.le_of_dvd (by omega) hd6
    have hpos : 0 < orderOf g6 := orderOf_pos g6
    by_contra hne6
    rcases (show orderOf g6 = 1 ∨ orderOf g6 = 2 ∨ orderOf g6 = 3 ∨
        orderOf g6 = 4 ∨ orderOf g6 = 5 by omega) with h1 | h2 | h3 | h4 | h5
    · exact hne2 ⟨2, by omega⟩
    · exact hne2 ⟨1, by omega⟩
    · exact hne3 ⟨1, by omega⟩
    · rw [h4] at hd6; exact absurd hd6 (by decide)
    · rw [h5] at hd6; exact absurd hd6 (by decide)
  have hedge37 : HasGKEdge G126 3 7 := by
    let x7 : Frobenius7_6 := ⟨1, 0⟩
    let c3 : C3Group := ⟨1⟩
    have hx7 : orderOf x7 = 7 := by
      rcases frobenius7_6_pow_six_or_seven x7 with ⟨_, _, ho7⟩ | ⟨hb, _, _⟩
      · exact ho7 (by decide)
      · exact (hb rfl).elim
    have hc3 : orderOf c3 = 3 := by
      have hd3 : orderOf c3 ∣ 3 := orderOf_dvd_of_pow_eq_one (c3Group_pow3 c3)
      refine ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3).resolve_left ?_
      intro ho1; exact absurd (orderOf_eq_one_iff.mp ho1) (by decide)
    refine ⟨by omega, (x7, c3), ?_⟩
    rw [Prod.orderOf, hx7, hc3]; rfl
  have hno27 : ¬ HasGKEdge G126 2 7 := by
    rintro ⟨_, g, hg⟩
    have hc_pow3 : g.2 ^ 3 = 1 := c3Group_pow3 g.2
    rcases frobenius7_6_pow_six_or_seven g.1 with ⟨_, hx7, _⟩ | ⟨_, hx6, _⟩
    · have hg21 : g ^ 21 = 1 := Prod.ext
        (by change g.1 ^ 21 = 1; rw [show (21 : ℕ) = 7 * 3 by rfl, pow_mul, hx7, one_pow])
        (by change g.2 ^ 21 = 1; rw [show (21 : ℕ) = 3 * 7 by rfl, pow_mul, hc_pow3, one_pow])
      have hd21 : orderOf g ∣ 21 := orderOf_dvd_of_pow_eq_one hg21
      rw [hg] at hd21; exact absurd hd21 (by decide)
    · have hg6 : g ^ 6 = 1 := Prod.ext hx6
        (by change g.2 ^ 6 = 1; rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc_pow3, one_pow])
      have hd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
      rw [hg] at hd6; exact absurd hd6 (by decide)
  exact ⟨hspec, hedge23, hedge37, hno27⟩

lemma isUniformlySemiRational_G126 : IsUniformlySemiRational G126 := by
  refine ⟨5, ?_, ?_⟩
  · have hexp42 : Monoid.exponent G126 ∣ 42 := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro g
      have hc3 : g.2 ^ 3 = 1 := c3Group_pow3 g.2
      rcases frobenius7_6_pow_six_or_seven g.1 with ⟨_, hx7, _⟩ | ⟨_, hx6, _⟩
      · exact Prod.ext
          (by change g.1 ^ 42 = 1; rw [show (42 : ℕ) = 7 * 6 by rfl, pow_mul, hx7, one_pow])
          (by change g.2 ^ 42 = 1; rw [show (42 : ℕ) = 3 * 14 by rfl, pow_mul, hc3, one_pow])
      · exact Prod.ext
          (by change g.1 ^ 42 = 1; rw [show (42 : ℕ) = 6 * 7 by rfl, pow_mul, hx6, one_pow])
          (by change g.2 ^ 42 = 1; rw [show (42 : ℕ) = 3 * 14 by rfl, pow_mul, hc3, one_pow])
    change Nat.gcd 5 (Monoid.exponent G126) = 1
    exact ((by decide : Nat.Coprime 5 42).coprime_dvd_right hexp42).gcd_eq_one
  · intro g k hk
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hc3_pow : g.2 ^ 3 = 1 := c3Group_pow3 g.2
    have h_of_pow6 : g ^ 6 = 1 → g ^ k = g ∨ g ^ k = g ^ 5 := by
      intro hg6
      have hd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
      have hle6 : orderOf g ≤ 6 := Nat.le_of_dvd (by omega) hd6
      have hpos : 0 < orderOf g := orderOf_pos g
      have hod : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 6 := by
        rcases (show orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨
            orderOf g = 4 ∨ orderOf g = 5 ∨ orderOf g = 6 by omega) with h | h | h | h4 | h5 | h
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
        have hnc : ¬ (2 ∣ k) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm
        rw [← pow_mod_orderOf g k, ho2, show k % 2 = 1 by omega, pow_one]
      · rw [ho3] at hk
        have hnc : ¬ (3 ∣ k) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk.symm
        rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with hm1 | hm2
        · left; rw [← pow_mod_orderOf g k, ho3, hm1, pow_one]
        · right; rw [← pow_mod_orderOf g k, ← pow_mod_orderOf g 5, ho3, hm2]
      · rw [ho6] at hk
        have hnc2 : ¬ (2 ∣ k) :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right (by decide : 2 ∣ 6)).symm
        have hnc3 : ¬ (3 ∣ k) :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right (by decide : 3 ∣ 6)).symm
        rcases (show k % 6 = 1 ∨ k % 6 = 5 by omega) with hm1 | hm5
        · left; rw [← pow_mod_orderOf g k, ho6, hm1, pow_one]
        · right; rw [← pow_mod_orderOf g k, ← pow_mod_orderOf g 5, ho6, hm5]
    rcases frobenius7_6_pow_six_or_seven g.1 with ⟨hb0, hx7, hord7⟩ | ⟨_, hx6, _⟩
    · by_cases ha0 : g.1.a = 0
      · have hg1_one : g.1 = 1 := by ext; exact ha0; exact hb0
        have hg6 : g ^ 6 = 1 := Prod.ext
          (by change g.1 ^ 6 = 1; rw [hg1_one, one_pow])
          (by change g.2 ^ 6 = 1; rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc3_pow, one_pow])
        rcases h_of_pow6 hg6 with h1 | h5
        · left; rw [h1]; exact IsConj.refl g
        · right; rw [h5]; exact IsConj.refl (g ^ 5)
      · have ho1_7 : orderOf g.1 = 7 := hord7 ha0
        have h7_dvd : 7 ∣ orderOf g := by rw [Prod.orderOf, ho1_7]; exact Nat.dvd_lcm_left 7 _
        have hk7_cop : Nat.Coprime k 7 := hk.coprime_dvd_right h7_dvd
        have hk7_nz : (k : ZMod 7) ≠ 0 := by
          intro hz
          exact absurd ((ZMod.natCast_eq_zero_iff k 7).mp hz)
            ((Nat.Prime.coprime_iff_not_dvd (by decide)).mp hk7_cop.symm)
        have hact7_surj : ∀ u : ZMod 7, u ≠ 0 → ∃ s : ZMod 6, act7 s = u := by decide
        have hg1_pow : ∀ n : ℕ, g.1 ^ n = ⟨(n : ZMod 7) * g.1.a, 0⟩ := by
          intro n
          induction n with
          | zero => rw [pow_zero]; ext; change (0 : ZMod 7) = (0 : ZMod 7) * g.1.a; simp; rfl
          | succ n ih =>
            rw [pow_succ, ih]; ext
            · change (n : ZMod 7) * g.1.a + act7 0 * g.1.a = ((n + 1 : ℕ) : ZMod 7) * g.1.a
              rw [act7_zero, one_mul]; push_cast; ring
            · change (0 : ZMod 6) + g.1.b = 0; rw [hb0, add_zero]
        have hconj_scale : ∀ (s : ZMod 6) (a0 : ZMod 7) (c : C3Group),
            ((⟨0, s⟩, (1 : C3Group)) : G126) * (⟨a0, 0⟩, c) *
              ((⟨0, s⟩, (1 : C3Group)) : G126)⁻¹ = (⟨act7 s * a0, 0⟩, c) := by
          intro s a0 c
          apply Prod.ext
          · ext
            · change ((0 : ZMod 7) + act7 s * a0) + act7 (s + 0) * (-(act7 (-s) * 0)) = act7 s * a0; simp
            · change (s + 0) + (-s) = 0; simp
          · change (1 : C3Group) * c * (1 : C3Group)⁻¹ = c; group
        have hc_cases : g.2 ^ k = g.2 ∨ g.2 ^ k = g.2 ^ 5 := by
          by_cases hc1 : g.2 = 1
          · left; rw [hc1, one_pow]
          · have hco3 : orderOf g.2 = 3 :=
              ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hc3_pow)).resolve_left
                (fun ho1 => hc1 (orderOf_eq_one_iff.mp ho1))
            have h3_dvd : 3 ∣ orderOf g := by rw [Prod.orderOf, hco3]; exact Nat.dvd_lcm_right _ 3
            have hnc3 : ¬ (3 ∣ k) :=
              (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hk.coprime_dvd_right h3_dvd).symm
            rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with hm1 | hm2
            · left; rw [← pow_mod_orderOf g.2 k, hco3, hm1, pow_one]
            · right; rw [← pow_mod_orderOf g.2 k, ← pow_mod_orderOf g.2 5, hco3, hm2]
        have hg_eta : g = (⟨g.1.a, 0⟩, g.2) := Prod.ext (by ext; rfl; exact hb0) rfl
        rcases hc_cases with hck1 | hck5
        · left
          obtain ⟨s, hs⟩ := hact7_surj (k : ZMod 7) hk7_nz
          refine isConj_iff.mpr ⟨(⟨0, s⟩, 1), ?_⟩
          calc ((⟨0, s⟩, (1 : C3Group)) : G126) * g * ((⟨0, s⟩, (1 : C3Group)) : G126)⁻¹
              = ((⟨0, s⟩, (1 : C3Group)) : G126) * (⟨g.1.a, 0⟩, g.2) *
                ((⟨0, s⟩, (1 : C3Group)) : G126)⁻¹ := by nth_rw 1 [hg_eta]
          _ = (⟨act7 s * g.1.a, 0⟩, g.2) := hconj_scale s g.1.a g.2
          _ = (g.1 ^ k, g.2 ^ k) := by rw [hs, ← hg1_pow k, hck1]
          _ = g ^ k := rfl
        · right
          have hmul3 : ∀ u : ZMod 7, u ≠ 0 → u * 3 ≠ 0 := by decide
          obtain ⟨s, hs⟩ := hact7_surj ((k : ZMod 7) * 3) (hmul3 _ hk7_nz)
          refine isConj_iff.mpr ⟨(⟨0, s⟩, 1), ?_⟩
          have hg5_eq : g ^ 5 = (⟨(5 : ZMod 7) * g.1.a, 0⟩, g.2 ^ 5) := Prod.ext (hg1_pow 5) rfl
          calc ((⟨0, s⟩, (1 : C3Group)) : G126) * (g ^ 5) * ((⟨0, s⟩, (1 : C3Group)) : G126)⁻¹
              = (⟨act7 s * ((5 : ZMod 7) * g.1.a), 0⟩, g.2 ^ 5) := by
                  rw [hg5_eq]; exact hconj_scale s ((5 : ZMod 7) * g.1.a) (g.2 ^ 5)
          _ = (⟨(k : ZMod 7) * g.1.a, 0⟩, g.2 ^ k) := by
                rw [hs, ← hck5]
                have h35 : ((3 : ZMod 7) * (5 : ZMod 7)) = 1 := rfl
                congr 2
                calc ((k : ZMod 7) * (3 : ZMod 7)) * ((5 : ZMod 7) * g.1.a)
                    = (k : ZMod 7) * ((3 : ZMod 7) * (5 : ZMod 7)) * g.1.a := by ring
                _ = (k : ZMod 7) * g.1.a := by rw [h35, mul_one]
          _ = g ^ k := Prod.ext (hg1_pow k).symm rfl
    · have hg6 : g ^ 6 = 1 := Prod.ext hx6
        (by change g.2 ^ 6 = 1; rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc3_pow, one_pow])
      rcases h_of_pow6 hg6 with h1 | h5
      · left; rw [h1]; exact IsConj.refl g
      · right; rw [h5]; exact IsConj.refl (g ^ 5)

/-! ## Part 2: `G234 = C_39 ⋊_{17} C_6` -/

def act39 (b : ZMod 6) : ZMod 39 := (17 : ZMod 39) ^ b.val

lemma act39_zero : act39 0 = 1 := rfl

lemma act39_add (b1 b2 : ZMod 6) : act39 (b1 + b2) = act39 b1 * act39 b2 := by
  revert b1 b2; decide

@[ext]
structure G234 where
  a : ZMod 39
  b : ZMod 6
  deriving DecidableEq

instance : One G234 where one := ⟨0, 0⟩
instance : Mul G234 where mul x y := ⟨x.a + act39 x.b * y.a, x.b + y.b⟩
instance : Inv G234 where inv x := ⟨-(act39 (-x.b) * x.a), -x.b⟩

instance : Group G234 where
  mul_assoc x y z := by
    ext
    · change (x.a + act39 x.b * y.a) + act39 (x.b + y.b) * z.a =
        x.a + act39 x.b * (y.a + act39 y.b * z.a)
      rw [act39_add]; ring
    · exact add_assoc x.b y.b z.b
  one_mul x := by
    ext
    · change (0 : ZMod 39) + act39 0 * x.a = x.a; rw [act39_zero, one_mul, zero_add]
    · exact zero_add x.b
  mul_one x := by
    ext
    · change x.a + act39 x.b * 0 = x.a; rw [mul_zero, add_zero]
    · exact add_zero x.b
  inv_mul_cancel x := by
    ext
    · change -(act39 (-x.b) * x.a) + act39 (-x.b) * x.a = 0; exact neg_add_cancel _
    · exact neg_add_cancel x.b

def g234Equiv : G234 ≃ ZMod 39 × ZMod 6 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype G234 := Fintype.ofEquiv (ZMod 39 × ZMod 6) g234Equiv.symm

lemma card_G234 : Fintype.card G234 = 234 := by
  rw [Fintype.card_congr g234Equiv, Fintype.card_prod]; decide

def projG234 : G234 →* Multiplicative (ZMod 6) where
  toFun g := Multiplicative.ofAdd g.b
  map_one' := rfl
  map_mul' _ _ := rfl

lemma isSolvable_G234 : Group.IsSolvable G234 := by
  let fN : Multiplicative (ZMod 39) →* G234 :=
    { toFun := fun a => ⟨Multiplicative.toAdd a, 0⟩
      map_one' := by ext <;> rfl
      map_mul' := fun a1 a2 => by
        ext
        · change Multiplicative.toAdd (a1 * a2) =
            Multiplicative.toAdd a1 + act39 0 * Multiplicative.toAdd a2
          rw [act39_zero, one_mul]; rfl
        · change (0 : ZMod 6) = 0 + 0; simp }
  have hker : projG234.ker ≤ fN.range := by
    intro g hg
    have hgb : g.b = 0 := Multiplicative.ofAdd.injective hg
    refine ⟨Multiplicative.ofAdd g.a, ?_⟩
    ext; rfl; exact hgb.symm
  exact Group.isSolvable_of_ker_le_range fN projG234 hker

lemma g234_pow39_or_pow6 (g : G234) : g ^ 39 = 1 ∨ g ^ 6 = 1 := by
  by_cases hb0 : g.b = 0
  · left
    have hpow : ∀ n : ℕ, (g ^ n) = ⟨(n : ZMod 39) * g.a, 0⟩ := by
      intro n
      induction n with
      | zero => rw [pow_zero]; ext; change (0 : ZMod 39) = (0 : ZMod 39) * g.a; simp; rfl
      | succ n ih =>
        rw [pow_succ, ih]; ext
        · change (n : ZMod 39) * g.a + act39 0 * g.a = ((n + 1 : ℕ) : ZMod 39) * g.a
          rw [act39_zero, one_mul]; push_cast; ring
        · change (0 : ZMod 6) + g.b = 0; rw [hb0, add_zero]
    rw [hpow 39]; ext
    · change (39 : ZMod 39) * g.a = 0; have h39 : (39 : ZMod 39) = 0 := rfl; rw [h39, zero_mul]
    · rfl
  · right
    have hgeom : ∀ b : ZMod 6, b ≠ 0 →
        (1 + act39 b + act39 (b + b) + act39 (b + b + b) +
          act39 (b + b + b + b) + act39 (b + b + b + b + b) : ZMod 39) = 0 := by decide
    have h6b : ∀ b : ZMod 6, b + b + b + b + b + b = 0 := by decide
    have hg6_expand : g ^ 6 =
        ⟨(1 + act39 g.b + act39 (g.b + g.b) + act39 (g.b + g.b + g.b) +
            act39 (g.b + g.b + g.b + g.b) + act39 (g.b + g.b + g.b + g.b + g.b)) * g.a,
          g.b + g.b + g.b + g.b + g.b + g.b⟩ := by
      have hp1 : g ^ 1 = ⟨g.a, g.b⟩ := pow_one g
      have hp2 : g ^ 2 = ⟨g.a + act39 g.b * g.a, g.b + g.b⟩ := by rw [pow_succ, hp1]; rfl
      have hp3 : g ^ 3 = ⟨(g.a + act39 g.b * g.a) + act39 (g.b + g.b) * g.a, g.b + g.b + g.b⟩ := by
        rw [pow_succ, hp2]; rfl
      have hp4 : g ^ 4 = ⟨((g.a + act39 g.b * g.a) + act39 (g.b + g.b) * g.a) +
          act39 (g.b + g.b + g.b) * g.a, g.b + g.b + g.b + g.b⟩ := by rw [pow_succ, hp3]; rfl
      have hp5 : g ^ 5 = ⟨(((g.a + act39 g.b * g.a) + act39 (g.b + g.b) * g.a) +
          act39 (g.b + g.b + g.b) * g.a) + act39 (g.b + g.b + g.b + g.b) * g.a,
          g.b + g.b + g.b + g.b + g.b⟩ := by rw [pow_succ, hp4]; rfl
      have hp6 : g ^ 6 = ⟨((((g.a + act39 g.b * g.a) + act39 (g.b + g.b) * g.a) +
          act39 (g.b + g.b + g.b) * g.a) + act39 (g.b + g.b + g.b + g.b) * g.a) +
          act39 (g.b + g.b + g.b + g.b + g.b) * g.a,
          g.b + g.b + g.b + g.b + g.b + g.b⟩ := by rw [pow_succ, hp5]; rfl
      rw [hp6]; ext; ring; rfl
    rw [hg6_expand, hgeom g.b hb0, zero_mul, h6b g.b]; rfl

lemma hasGKGraph_2_3_13_G234 : HasGKGraph_2_3_13 G234 := by
  have hspec : PrimeSpectrum G234 = {2, 3, 13} := by
    ext p
    change (p.Prime ∧ p ∣ Fintype.card G234) ↔ (p = 2 ∨ p = 3 ∨ p = 13)
    rw [card_G234]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hd234 : p ∣ 2 * (3 * (3 * 13)) := hdvd
      rcases hp.dvd_mul.mp hd234 with h2 | h117
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
      · rcases hp.dvd_mul.mp h117 with h3 | h39
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
        · rcases hp.dvd_mul.mp h39 with h3' | h13
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3'
          · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h13
    · rintro (rfl | rfl | rfl) <;> decide
  have hedge23 : HasGKEdge G234 2 3 := by
    let g6 : G234 := ⟨0, 1⟩
    refine ⟨by omega, g6, ?_⟩
    have hg6 : g6 ^ 6 = 1 := (g234_pow39_or_pow6 g6).resolve_left (by
      intro h39
      have hb39 : (g6 ^ 39).b = 0 := congrArg G234.b h39
      have hproj : ∀ n : ℕ, (g6 ^ n).b = (n : ZMod 6) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ]; change (g6 ^ n).b + 1 = ((n + 1 : ℕ) : ZMod 6); rw [ih]; push_cast; rfl
      rw [hproj 39] at hb39; exact absurd hb39 (by decide))
    have hd6 : orderOf g6 ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hne2 : ¬ (orderOf g6 ∣ 2) := by
      intro hd2; have hb2 : (g6 ^ 2).b = 2 := rfl
      rw [orderOf_dvd_iff_pow_eq_one.mp hd2] at hb2; exact absurd hb2 (by decide)
    have hne3 : ¬ (orderOf g6 ∣ 3) := by
      intro hd3; have hb3 : (g6 ^ 3).b = 3 := rfl
      rw [orderOf_dvd_iff_pow_eq_one.mp hd3] at hb3; exact absurd hb3 (by decide)
    have hle6 : orderOf g6 ≤ 6 := Nat.le_of_dvd (by omega) hd6
    have hpos : 0 < orderOf g6 := orderOf_pos g6
    by_contra hne6
    rcases (show orderOf g6 = 1 ∨ orderOf g6 = 2 ∨ orderOf g6 = 3 ∨
        orderOf g6 = 4 ∨ orderOf g6 = 5 by omega) with h1 | h2 | h3 | h4 | h5
    · exact hne2 ⟨2, by omega⟩
    · exact hne2 ⟨1, by omega⟩
    · exact hne3 ⟨1, by omega⟩
    · rw [h4] at hd6; exact absurd hd6 (by decide)
    · rw [h5] at hd6; exact absurd hd6 (by decide)
  have hedge3_13 : HasGKEdge G234 3 13 := by
    let z39 : G234 := ⟨1, 0⟩
    refine ⟨by omega, z39, ?_⟩
    have hpow : ∀ n : ℕ, z39 ^ n = ⟨(n : ZMod 39), 0⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ih]; ext
        · change (n : ZMod 39) + act39 0 * 1 = ((n + 1 : ℕ) : ZMod 39)
          rw [act39_zero, mul_one]; push_cast; rfl
        · change (0 : ZMod 6) + 0 = 0; rfl
    have hd39 : orderOf z39 ∣ 39 := orderOf_dvd_of_pow_eq_one (by rw [hpow 39]; rfl)
    have hne13 : ¬ (orderOf z39 ∣ 13) := by
      intro hd13
      have h13 := orderOf_dvd_iff_pow_eq_one.mp hd13
      rw [hpow 13] at h13; exact absurd (congrArg G234.a h13) (by decide)
    have hne3 : ¬ (orderOf z39 ∣ 3) := by
      intro hd3
      have h3 := orderOf_dvd_iff_pow_eq_one.mp hd3
      rw [hpow 3] at h3; exact absurd (congrArg G234.a h3) (by decide)
    have hle39 : orderOf z39 ≤ 39 := Nat.le_of_dvd (by omega) hd39
    have hpos : 0 < orderOf z39 := orderOf_pos z39
    by_contra hne39
    have h39_div : ∀ d : Fin 39, 0 < d.1 → d.1 ∣ 39 → d.1 = 1 ∨ d.1 = 3 ∨ d.1 = 13 := by decide
    have hdiv : orderOf z39 = 1 ∨ orderOf z39 = 3 ∨ orderOf z39 = 13 :=
      h39_div ⟨orderOf z39, by omega⟩ hpos hd39
    rcases hdiv with h1 | h3 | h13
    · exact hne3 ⟨3, by omega⟩
    · exact hne3 ⟨1, by omega⟩
    · exact hne13 ⟨1, by omega⟩
  have hno2_13 : ¬ HasGKEdge G234 2 13 := by
    rintro ⟨_, g, hg⟩
    rcases g234_pow39_or_pow6 g with h39 | h6
    · have hd39 : orderOf g ∣ 39 := orderOf_dvd_of_pow_eq_one h39
      rw [hg] at hd39; exact absurd hd39 (by decide)
    · have hd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one h6
      rw [hg] at hd6; exact absurd hd6 (by decide)
  exact ⟨hspec, hedge23, hedge3_13, hno2_13⟩

end GK2313Solvable
