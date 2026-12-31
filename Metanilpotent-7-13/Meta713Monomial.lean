import Meta713Defs

set_option maxHeartbeats 600000

/-!
# Monomial Actions of `2`-Groups over `ZMod 13` and the Vector `(2, 1, ..., 1)`

This module contains the second step of the proof. It applies to finite `2`-groups `H` in which every
element is conjugate to its inverse and to all dimensions `d ≥ 1`:

1. **`MonomialFrame`**: a `ZMod 13`-independent frame `basis : Fin n → E` (`n ≥ 1`) of a
   commutative exponent-`13` group `E` on which every `h : H` acts monomially with `4`-th root of
   unity exponents `c ∈ {1, 5, 8, 12} ⊂ ZMod 13`.
2. **The vector `(2, 1, ..., 1)` (`not_forall_exists_pow5_of_monomialFrame`)**: if every
   `u : H` is conjugate in `H` to `u⁻¹` and `Φ : H →* MulAut E` admits a `MonomialFrame`, then
   no `u : H` can map the asymmetric vector `v* = (2, 1, ..., 1)` to `(v*) ^ 5`:
   - `Φ u v* = (v*) ^ 5` forces the induced permutation `σ_u` of `Fin n` to fix coordinate `0`
     (`(2 * c) ^ 4 = 3 ≠ 1 = 5 ^ 4` in `ZMod 13`) and forces every monomial multiplier `d_u i`
     to equal `5`.
   - Inverse conjugacy `g * u * g⁻¹ = u⁻¹` injects `Fix(σ_u)` into `AntiFix(σ_u)`, whereas the
     canonical orbit-minimum map `Ψ(f)(i) = f(min orb(i))` injects `AntiFix(σ_u)` strictly into
     `Fix(σ_u)` (missing `(1, 1, ..., 1)` since `f(0) = -f(0) ⟹ f(0) = 0`).
3. **Monomiality (`exists_monomialFrame`)**: for every nontrivial finite
   commutative exponent-`13` group `E` and every finite `2`-group `H` acting via
   `Φ : H →* MulAut E`, `(H, E, Φ)` admits a `MonomialFrame`, proved by establishing
   `v_2(|AddAut(Fin d → ZMod 13)|) = 2 * d + v_2(d!) = v_2(|U_4 ≀ S_d|)` and applying Sylow
   conjugacy in `AddAut(Fin d → ZMod 13)`.
-/

namespace Meta713SR

/-! ## Section 1: Fourth Roots of Unity `U4Sub ≤ (ZMod 13)ˣ` (Computable Enumeration) -/

/-- The subgroup `{u ∈ (ZMod 13)ˣ | u ^ 4 = 1} = {1, 5, 8, 12}` of cardinality `4`. -/
def U4Sub : Subgroup (ZMod 13)ˣ where
  carrier := {u : (ZMod 13)ˣ | u ^ 4 = 1}
  one_mem' := one_pow 4
  mul_mem' := fun {a b} ha hb => by
    change (a * b) ^ 4 = 1
    have ha' : a ^ 4 = 1 := ha
    have hb' : b ^ 4 = 1 := hb
    rw [mul_pow, ha', hb', mul_one]
  inv_mem' := fun {a} ha => by
    change a⁻¹ ^ 4 = 1
    have ha' : a ^ 4 = 1 := ha
    rw [inv_pow, ha', inv_one]

def u4Elem : Fin 4 → (ZMod 13)ˣ
  | ⟨0, _⟩ => ZMod.unitOfCoprime 1 (by decide)
  | ⟨1, _⟩ => ZMod.unitOfCoprime 5 (by decide)
  | ⟨2, _⟩ => ZMod.unitOfCoprime 8 (by decide)
  | ⟨3, _⟩ => ZMod.unitOfCoprime 12 (by decide)

lemma u4Elem_pow4 (i : Fin 4) : (u4Elem i) ^ 4 = 1 := by
  revert i; decide

lemma u4Elem_injective : Function.Injective u4Elem := by
  intro i j h; revert i j h; decide

lemma u4Elem_surjective (u : (ZMod 13)ˣ) (hu : u ^ 4 = 1) : ∃ i : Fin 4, u4Elem i = u := by
  revert u hu; decide

noncomputable def u4SubEquiv : Fin 4 ≃ U4Sub :=
  Equiv.ofBijective (fun i : Fin 4 => (⟨u4Elem i, u4Elem_pow4 i⟩ : U4Sub))
    ⟨fun i j h => u4Elem_injective (congrArg Subtype.val h),
     fun ⟨u, hu⟩ => by
       obtain ⟨i, rfl⟩ := u4Elem_surjective u hu
       exact ⟨i, rfl⟩⟩

noncomputable instance : Fintype U4Sub := Fintype.ofEquiv (Fin 4) u4SubEquiv

section MonomialTheory

open scoped Classical
open Subgroup QuotientGroup

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

lemma natCard_U4Sub : Nat.card U4Sub = 4 := by
  rw [← Nat.card_congr u4SubEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## Section 2: `MonomialFrame` and the `(2, 1, ..., 1)` Orbit-Minimum Argument -/

/-- A basis of `E` over `ZMod 13` (written multiplicatively) with respect to which the action
`Φ : H →* MulAut E` is monomial with coefficients in the fourth roots of unity. -/
structure MonomialFrame {H E : Type*} [Group H] [CommGroup E] (Φ : H →* MulAut E) where
  n : ℕ
  hn : 0 < n
  basis : Fin n → E
  basis_exp13 : ∀ i : Fin n, (basis i) ^ 13 = 1
  basis_indep : Function.Injective (fun f : Fin n → ZMod 13 => ∏ i : Fin n, (basis i) ^ (f i).val)
  basis_span : Function.Surjective (fun f : Fin n → ZMod 13 => ∏ i : Fin n, (basis i) ^ (f i).val)
  act : ∀ (h : H) (i : Fin n),
    ∃ (j : Fin n) (c : ZMod 13), c ^ 4 = 1 ∧ Φ h (basis i) = (basis j) ^ c.val

lemma pow_mod13_of_pow13_eq_one {E : Type*} [Monoid E] {x : E} (hx : x ^ 13 = 1) (m : ℕ) :
    x ^ (m % 13) = x ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 13, pow_add, pow_mul, hx, one_pow, one_mul]

lemma pow_zmod13_add {E : Type*} [Monoid E] {x : E} (hx : x ^ 13 = 1) (a b : ZMod 13) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod13_of_pow13_eq_one hx, pow_add]

lemma pow_zmod13_mul {E : Type*} [Monoid E] {x : E} (hx : x ^ 13 = 1) (a b : ZMod 13) :
    x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, pow_mod13_of_pow13_eq_one hx, pow_mul]

lemma pow_zmod13_natCast_mul {E : Type*} [Monoid E] {x : E} (hx : x ^ 13 = 1)
    (k : ℕ) (a : ZMod 13) :
    (x ^ a.val) ^ k = x ^ (((k : ZMod 13) * a).val) := by
  rw [mul_comm (k : ZMod 13) a, pow_zmod13_mul hx a (k : ZMod 13), ZMod.val_natCast,
    pow_mod13_of_pow13_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow])]

/-- Evaluation map `(Fin F.n → ZMod 13) → E` associated with a `MonomialFrame`. -/
def MonomialFrame.eval {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (f : Fin F.n → ZMod 13) : E :=
  ∏ i : Fin F.n, (F.basis i) ^ (f i).val

lemma MonomialFrame.eval_zero {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) : F.eval 0 = 1 := by
  dsimp [MonomialFrame.eval]
  apply Finset.prod_eq_one
  intro i _
  change (F.basis i) ^ (0 : ZMod 13).val = 1
  simp

lemma MonomialFrame.eval_add {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (f g : Fin F.n → ZMod 13) :
    F.eval (f + g) = F.eval f * F.eval g := by
  dsimp [MonomialFrame.eval]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact pow_zmod13_add (F.basis_exp13 i) (f i) (g i)

lemma MonomialFrame.eval_pow {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (f : Fin F.n → ZMod 13) (k : ℕ) :
    (F.eval f) ^ k = F.eval (fun i => (k : ZMod 13) * f i) := by
  dsimp [MonomialFrame.eval]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact pow_zmod13_natCast_mul (F.basis_exp13 i) k (f i)

lemma MonomialFrame.eval_pow13 {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (f : Fin F.n → ZMod 13) :
    (F.eval f) ^ 13 = 1 := by
  rw [F.eval_pow f 13]
  have h0 : (fun i : Fin F.n => ((13 : ℕ) : ZMod 13) * f i) = 0 := by
    funext i
    have h13 : ((13 : ℕ) : ZMod 13) = 0 := rfl
    rw [h13, zero_mul]; rfl
  rw [h0, F.eval_zero]

/-- Standard basis vector `e_i` scaled by `c` in `Fin m → ZMod 13`. -/
def stdVec (m : ℕ) (i : Fin m) (c : ZMod 13) : Fin m → ZMod 13 :=
  fun j => if j = i then c else 0

@[simp]
lemma stdVec_same (m : ℕ) (i : Fin m) (c : ZMod 13) : stdVec m i c i = c := by
  simp [stdVec]

lemma stdVec_of_ne (m : ℕ) {i j : Fin m} (c : ZMod 13) (hji : j ≠ i) :
    stdVec m i c j = 0 := by
  simp [stdVec, hji]

lemma MonomialFrame.eval_single {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (i : Fin F.n) (c : ZMod 13) :
    F.eval (stdVec F.n i c) = (F.basis i) ^ c.val := by
  dsimp [MonomialFrame.eval]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    rw [stdVec_of_ne F.n c hji]
    simp
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every `h : H` induces a unique permutation `σ : Equiv.Perm (Fin F.n)` and 4th-root weights
`d : Fin F.n → ZMod 13` transporting `F.eval`. -/
lemma MonomialFrame.action_perm {H E : Type*} [Group H] [CommGroup E] {Φ : H →* MulAut E}
    (F : MonomialFrame Φ) (h : H) :
    ∃ (σ : Equiv.Perm (Fin F.n)) (d : Fin F.n → ZMod 13),
      (∀ i : Fin F.n, (d i) ^ 4 = 1) ∧
      (∀ f : Fin F.n → ZMod 13,
        Φ h (F.eval f) = F.eval (fun j => d (σ.symm j) * f (σ.symm j))) := by
  choose idx coeff hcoeff4 hact using F.act h
  have hcoeff_ne0 : ∀ i : Fin F.n, coeff i ≠ 0 := by
    intro i hz
    have h4 := hcoeff4 i
    rw [hz] at h4
    exact absurd h4 (by decide)
  have hidx_inj : Function.Injective idx := by
    intro i1 i2 heq
    by_contra hne
    let f1 : Fin F.n → ZMod 13 := stdVec F.n i1 (coeff i2)
    let f2 : Fin F.n → ZMod 13 := stdVec F.n i2 (coeff i1)
    have hev1 : Φ h (F.eval f1) = (F.basis (idx i1)) ^ (coeff i1 * coeff i2).val := by
      dsimp [f1]
      rw [F.eval_single, map_pow, hact i1, ← pow_zmod13_mul (F.basis_exp13 (idx i1))]
    have hev2 : Φ h (F.eval f2) = (F.basis (idx i2)) ^ (coeff i2 * coeff i1).val := by
      dsimp [f2]
      rw [F.eval_single, map_pow, hact i2, ← pow_zmod13_mul (F.basis_exp13 (idx i2))]
    have hsame : Φ h (F.eval f1) = Φ h (F.eval f2) := by
      rw [hev1, hev2, heq, mul_comm (coeff i1) (coeff i2)]
    have hf12 : f1 = f2 := F.basis_indep ((Φ h).injective hsame)
    have hval := congrFun hf12 i1
    dsimp [f1, f2] at hval
    rw [stdVec_same, stdVec_of_ne F.n (coeff i1) hne] at hval
    exact hcoeff_ne0 i2 hval
  have hidx_bij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩
  let σ : Equiv.Perm (Fin F.n) := Equiv.ofBijective idx hidx_bij
  have hσ_apply : ∀ i : Fin F.n, σ i = idx i := fun _ => rfl
  refine ⟨σ, coeff, hcoeff4, fun f => ?_⟩
  dsimp [MonomialFrame.eval]
  rw [map_prod]
  have hstep : (∏ x : Fin F.n, Φ h ((F.basis x) ^ (f x).val)) =
      ∏ x : Fin F.n, (F.basis (σ x)) ^ (coeff x * f x).val := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow, hact x, ← hσ_apply x, ← pow_zmod13_mul (F.basis_exp13 (σ x))]
  rw [hstep, ← Equiv.prod_comp σ.symm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [σ.apply_symm_apply]

/-- **Main statement of the second step (`not_forall_exists_pow5_of_monomialFrame`)**:
If every element of `H` is conjugate in `H` to its inverse and `Φ : H →* MulAut E` admits a
`MonomialFrame`, then it is impossible for every nontrivial `w : E` to lie in `{w | Φ u w = w ^ 5}`
for some `u : H`. -/
lemma not_forall_exists_pow5_of_monomialFrame {H E : Type*} [Group H] [CommGroup E]
    {Φ : H →* MulAut E} (F : MonomialFrame Φ)
    (hinv_conj : ∀ u : H, ∃ g : H, g * u * g⁻¹ = u⁻¹) :
    ¬ (∀ w : E, w ≠ 1 → ∃ u : H, Φ u w = w ^ 5) := by
  intro hall
  let i0 : Fin F.n := ⟨0, F.hn⟩
  let fStar : Fin F.n → ZMod 13 := fun i => if i = i0 then 2 else 1
  let vStar : E := F.eval fStar
  have hvStar_ne1 : vStar ≠ 1 := by
    intro h1
    rw [← F.eval_zero] at h1
    have hf0 : fStar = 0 := F.basis_indep h1
    have hv0 := congrFun hf0 i0
    have h2 : fStar i0 = 2 := by simp [fStar]
    have h0 : (0 : Fin F.n → ZMod 13) i0 = 0 := rfl
    rw [h2, h0] at hv0
    exact absurd hv0 (by decide)
  obtain ⟨u, hu5⟩ := hall vStar hvStar_ne1
  obtain ⟨σ_u, d_u, hd_u4, hu_eval⟩ := F.action_perm u
  -- Deduce `σ_u i0 = i0` and `∀ i, d_u i = 5` from `Φ u vStar = vStar ^ 5`:
  have hcoord : ∀ i : Fin F.n, d_u i * fStar i = (5 : ZMod 13) * fStar (σ_u i) := by
    have heq_ev : F.eval (fun j => d_u (σ_u.symm j) * fStar (σ_u.symm j)) =
        F.eval (fun j => ((5 : ℕ) : ZMod 13) * fStar j) := by
      rw [← hu_eval fStar, ← F.eval_pow fStar 5]
      exact hu5
    have hfun := F.basis_indep heq_ev
    intro i
    have hj := congrFun hfun (σ_u i)
    rw [σ_u.symm_apply_apply] at hj
    exact hj
  have hfix0 : σ_u i0 = i0 := by
    by_contra hne0
    have hc0 := hcoord i0
    have hf0 : fStar i0 = 2 := by simp [fStar]
    have hfs : fStar (σ_u i0) = 1 := by simp [fStar, hne0]
    rw [hf0, hfs, mul_one] at hc0
    have hp4 := congrArg (fun z : ZMod 13 => z ^ 4) hc0
    rw [mul_pow, hd_u4 i0, one_mul] at hp4
    exact absurd hp4 (by decide)
  have hd_eq5 : ∀ i : Fin F.n, d_u i = 5 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have hc0 := hcoord i0
      have hf0 : fStar i0 = 2 := by simp [fStar]
      rw [hfix0, hf0] at hc0
      have hm := congrArg (fun z : ZMod 13 => z * 7) hc0
      have h27 : ((2 : ZMod 13) * 7) = 1 := by decide
      have hl : (d_u i0 * 2) * 7 = d_u i0 := by rw [mul_assoc, h27, mul_one]
      have hr : ((5 : ZMod 13) * 2) * 7 = 5 := by rw [mul_assoc, h27, mul_one]
      rwa [hl, hr] at hm
    · have hσ_ne : σ_u i ≠ i0 := fun h => hi (σ_u.injective (h.trans hfix0.symm))
      have hci := hcoord i
      have hfi : fStar i = 1 := by simp [fStar, hi]
      have hfs : fStar (σ_u i) = 1 := by simp [fStar, hσ_ne]
      rw [hfi, hfs, mul_one, mul_one] at hci
      exact hci
  -- Characterize `5`-eigenvectors (`FixSet`) and `8`-eigenvectors (`AntiFixSet`):
  let FixSet : Type := {f : Fin F.n → ZMod 13 // ∀ i : Fin F.n, f (σ_u i) = f i}
  let AntiFixSet : Type := {f : Fin F.n → ZMod 13 // ∀ i : Fin F.n, f (σ_u i) = - f i}
  have h_eval_pow5_iff : ∀ f : Fin F.n → ZMod 13,
      Φ u (F.eval f) = (F.eval f) ^ 5 ↔ ∀ i : Fin F.n, f (σ_u i) = f i := by
    intro f
    rw [hu_eval f, F.eval_pow f 5]
    constructor
    · intro hev i
      have hfun := F.basis_indep hev
      have hj := congrFun hfun (σ_u i)
      rw [σ_u.symm_apply_apply, hd_eq5 i] at hj
      have hm := congrArg (fun z : ZMod 13 => (8 : ZMod 13) * z) hj
      have h85 : ((8 : ZMod 13) * 5) = 1 := by decide
      have hl : (8 : ZMod 13) * (5 * f i) = f i := by rw [← mul_assoc, h85, one_mul]
      have hr : (8 : ZMod 13) * (((5 : ℕ) : ZMod 13) * f (σ_u i)) = f (σ_u i) := by
        change (8 : ZMod 13) * (5 * f (σ_u i)) = f (σ_u i)
        rw [← mul_assoc, h85, one_mul]
      rw [hl, hr] at hm
      exact hm.symm
    · intro hfix
      congr 1
      funext j
      rw [hd_eq5 (σ_u.symm j)]
      have hj := hfix (σ_u.symm j)
      rw [σ_u.apply_symm_apply] at hj
      rw [← hj]
      rfl
  have h_eval_pow8_iff : ∀ f : Fin F.n → ZMod 13,
      Φ u (F.eval f) = (F.eval f) ^ 8 ↔ ∀ i : Fin F.n, f (σ_u i) = - f i := by
    intro f
    rw [hu_eval f, F.eval_pow f 8]
    constructor
    · intro hev i
      have hfun := F.basis_indep hev
      have hj := congrFun hfun (σ_u i)
      rw [σ_u.symm_apply_apply, hd_eq5 i] at hj
      have hm := congrArg (fun z : ZMod 13 => (8 : ZMod 13) * z) hj
      have h85 : ((8 : ZMod 13) * 5) = 1 := by decide
      have h88 : ((8 : ZMod 13) * ((8 : ℕ) : ZMod 13)) = -1 := by decide
      have hl : (8 : ZMod 13) * (5 * f i) = f i := by rw [← mul_assoc, h85, one_mul]
      have hr : (8 : ZMod 13) * (((8 : ℕ) : ZMod 13) * f (σ_u i)) = - f (σ_u i) := by
        rw [← mul_assoc, h88, neg_one_mul]
      rw [hl, hr] at hm
      calc f (σ_u i) = - (- f (σ_u i)) := (neg_neg _).symm
      _ = - f i := by rw [← hm]
    · intro hanti
      congr 1
      funext j
      rw [hd_eq5 (σ_u.symm j)]
      have hj := hanti (σ_u.symm j)
      rw [σ_u.apply_symm_apply] at hj
      have hneg : - f (σ_u.symm j) = f j := hj.symm
      have h58 : ((5 : ZMod 13) * (-1 : ZMod 13)) = ((8 : ℕ) : ZMod 13) := by decide
      calc (5 : ZMod 13) * f (σ_u.symm j)
          = ((5 : ZMod 13) * (-1 : ZMod 13)) * (- f (σ_u.symm j)) := by ring
      _ = ((8 : ℕ) : ZMod 13) * f j := by rw [h58, hneg]
  -- Use `g * u * g⁻¹ = u⁻¹` to inject `FixSet` into `AntiFixSet`:
  obtain ⟨g, hgu⟩ := hinv_conj u
  obtain ⟨σ_g, d_g, _, hg_eval⟩ := F.action_perm g
  have hug_eq : u * g = g * u⁻¹ := by
    have hinv := congrArg Inv.inv hgu
    have hl : (g * u * g⁻¹)⁻¹ = g * u⁻¹ * g⁻¹ := by group
    rw [hl, inv_inv] at hinv
    calc u * g = (g * u⁻¹ * g⁻¹) * g := by rw [hinv]
    _ = g * u⁻¹ := by group
  let Tg : (Fin F.n → ZMod 13) → (Fin F.n → ZMod 13) :=
    fun f j => d_g (σ_g.symm j) * f (σ_g.symm j)
  have hTg_inj : Function.Injective Tg := by
    intro f1 f2 h12
    have hev : Φ g (F.eval f1) = Φ g (F.eval f2) := by
      rw [hg_eval f1, hg_eval f2]
      exact congrArg F.eval h12
    exact F.basis_indep ((Φ g).injective hev)
  have hTg_maps : ∀ f : FixSet, ∀ i : Fin F.n, Tg f.1 (σ_u i) = - Tg f.1 i := by
    intro f
    rw [← h_eval_pow8_iff (Tg f.1)]
    have hge : F.eval (Tg f.1) = Φ g (F.eval f.1) := (hg_eval f.1).symm
    rw [hge]
    have hw5 : Φ u (F.eval f.1) = (F.eval f.1) ^ 5 := (h_eval_pow5_iff f.1).mpr f.2
    have hw13 : (F.eval f.1) ^ 13 = 1 := F.eval_pow13 f.1
    have hu_inv_w : Φ (u⁻¹) (F.eval f.1) = (F.eval f.1) ^ 8 := by
      have hw40 : (Φ u (F.eval f.1)) ^ 8 = F.eval f.1 := by
        rw [hw5, ← pow_mul, show (5 * 8 : ℕ) = 13 * 3 + 1 by rfl,
          pow_add, pow_mul, hw13, one_pow, one_mul, pow_one]
      have hap := congrArg (Φ (u⁻¹)) hw40
      rw [map_pow] at hap
      have hcancel : Φ (u⁻¹) (Φ u (F.eval f.1)) = F.eval f.1 := by
        change ((Φ (u⁻¹) * Φ u) (F.eval f.1)) = F.eval f.1
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hcancel] at hap
      exact hap.symm
    calc Φ u (Φ g (F.eval f.1)) = (Φ (u * g)) (F.eval f.1) := by rw [map_mul]; rfl
    _ = (Φ (g * u⁻¹)) (F.eval f.1) := by rw [hug_eq]
    _ = Φ g (Φ (u⁻¹) (F.eval f.1)) := by rw [map_mul]; rfl
    _ = Φ g ((F.eval f.1) ^ 8) := by rw [hu_inv_w]
    _ = (Φ g (F.eval f.1)) ^ 8 := map_pow (Φ g) (F.eval f.1) 8
  have hcard_le : Fintype.card FixSet ≤ Fintype.card AntiFixSet := by
    let inclFix : FixSet → AntiFixSet := fun f => ⟨Tg f.1, hTg_maps f⟩
    have hinj : Function.Injective inclFix := fun a b h =>
      Subtype.ext (hTg_inj (congrArg Subtype.val h))
    exact Fintype.card_le_of_injective inclFix hinj
  -- Build the strict orbit-minimum injection `Ψ : AntiFixSet → FixSet`:
  let orb : Fin F.n → Finset (Fin F.n) :=
    fun i => Finset.univ.filter (fun j => ∃ m : ℕ, (σ_u ^ m) i = j)
  have horb_ne : ∀ i : Fin F.n, (orb i).Nonempty :=
    fun i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, 0, rfl⟩⟩
  have horb_step : ∀ i : Fin F.n, orb (σ_u i) = orb i := by
    intro i
    ext j
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
    · rintro ⟨m, rfl⟩
      have hpos : 0 < orderOf σ_u := orderOf_pos σ_u
      refine ⟨m + (orderOf σ_u - 1), ?_⟩
      calc (σ_u ^ (m + (orderOf σ_u - 1))) (σ_u i)
          = (σ_u ^ (m + (orderOf σ_u - 1) + 1)) i := by rw [pow_succ, Equiv.Perm.mul_apply]
      _ = (σ_u ^ (m + orderOf σ_u)) i := by
            congr 2; omega
      _ = (σ_u ^ m) ((σ_u ^ orderOf σ_u) i) := by
            rw [pow_add, Equiv.Perm.mul_apply]
      _ = (σ_u ^ m) i := by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  let μ : Fin F.n → Fin F.n := fun i => (orb i).min' (horb_ne i)
  have hμ_step : ∀ i : Fin F.n, μ (σ_u i) = μ i := by
    intro i
    apply le_antisymm
    · apply Finset.min'_le
      rw [horb_step i]
      exact Finset.min'_mem (orb i) (horb_ne i)
    · apply Finset.min'_le
      rw [← horb_step i]
      exact Finset.min'_mem (orb (σ_u i)) (horb_ne (σ_u i))
  have hanti_pow : ∀ (f : AntiFixSet) (m : ℕ) (i : Fin F.n),
      f.1 ((σ_u ^ m) i) = (-1 : ZMod 13) ^ m * f.1 i := by
    intro f m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, f.2 ((σ_u ^ m) i), ih i, pow_succ']
      ring
  let Ψ : AntiFixSet → FixSet :=
    fun f => ⟨fun i => f.1 (μ i), fun i => congrArg f.1 (hμ_step i)⟩
  have hΨ_inj : Function.Injective Ψ := by
    intro f1 f2 h12
    apply Subtype.ext
    funext i
    have hmem : μ i ∈ orb i := Finset.min'_mem (orb i) (horb_ne i)
    rcases (Finset.mem_filter.mp hmem).2 with ⟨m, hm⟩
    have heq_μ : f1.1 (μ i) = f2.1 (μ i) := congrFun (congrArg Subtype.val h12) i
    rw [← hm, hanti_pow f1 m i, hanti_pow f2 m i] at heq_μ
    have hmul := congrArg (fun z : ZMod 13 => (-1 : ZMod 13) ^ m * z) heq_μ
    have hsq : ((-1 : ZMod 13) ^ m * (-1 : ZMod 13) ^ m) = 1 := by
      rw [← mul_pow, show ((-1 : ZMod 13) * (-1 : ZMod 13)) = 1 by decide, one_pow]
    simpa [← mul_assoc, hsq] using hmul
  let constOne : FixSet := ⟨fun _ => 1, fun _ => rfl⟩
  have hnot_mem : constOne ∉ Set.range Ψ := by
    rintro ⟨f, hf⟩
    have hpow_i0 : ∀ m : ℕ, (σ_u ^ m) i0 = i0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix0]
    have hμ0 : μ i0 = i0 := by
      have hmem : μ i0 ∈ orb i0 := Finset.min'_mem (orb i0) (horb_ne i0)
      rcases (Finset.mem_filter.mp hmem).2 with ⟨m, hm⟩
      rw [← hm, hpow_i0 m]
    have hf_i0_zero : f.1 i0 = 0 := by
      have hneg : f.1 i0 = - f.1 i0 := by
        have h := f.2 i0
        rwa [hfix0] at h
      have h2z : (2 : ZMod 13) * f.1 i0 = 0 := by
        calc (2 : ZMod 13) * f.1 i0 = f.1 i0 + f.1 i0 := two_mul (f.1 i0)
        _ = f.1 i0 + (- f.1 i0) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel (f.1 i0)
      have hm7 := congrArg (fun z : ZMod 13 => (7 : ZMod 13) * z) h2z
      have h72 : ((7 : ZMod 13) * 2) = 1 := by decide
      simpa [← mul_assoc, h72] using hm7
    have hval := congrFun (congrArg Subtype.val hf) i0
    dsimp [Ψ, constOne] at hval
    rw [hμ0, hf_i0_zero] at hval
    exact absurd hval (by decide)
  have hcard_lt : Fintype.card AntiFixSet < Fintype.card FixSet := by
    have hsub : Finset.univ.image Ψ ⊂ (Finset.univ : Finset FixSet) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnot_mem ?_⟩
      have hm : constOne ∈ Finset.univ.image Ψ := by
        rw [heq]
        exact Finset.mem_univ constOne
      rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    have hlt := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ hΨ_inj, Finset.card_univ, Finset.card_univ] at hlt
  omega

/-! ## Section 3: Basis Isomorphism and Sylow-2 Monomiality of `AddAut (Fin d → ZMod 13)` -/

abbrev V13 (d : ℕ) : Type := Fin d → ZMod 13

/-- Every finite commutative group of exponent dividing `13` admits a `ZMod 13`-basis bijection. -/
lemma exists_basis_of_exp13 :
    ∀ (n_card : ℕ) (E : Type*) [CommGroup E] [Fintype E],
      Fintype.card E = n_card → (∀ w : E, w ^ 13 = 1) →
      ∃ (d : ℕ) (b : Fin d → E),
        Function.Bijective (fun f : V13 d => ∏ i : Fin d, (b i) ^ (f i).val) := by
  intro n_card
  induction n_card using Nat.strong_induction_on with
  | h n_card ih =>
    intro E _ _ hcard hexp13
    by_cases hgt1 : 1 < Fintype.card E
    · have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨w0, hw0_ne1⟩ := exists_ne (1 : E)
      have hw0_ord : orderOf w0 = 13 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp
          (orderOf_dvd_of_pow_eq_one (hexp13 w0))).resolve_left
          (fun ho1 => hw0_ne1 (orderOf_eq_one_iff.mp ho1))
      let E0 : Subgroup E := Subgroup.zpowers w0
      have hcard_E0 : Fintype.card E0 = 13 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hw0_ord]
      let E' := E ⧸ E0
      let pi : E →* E' := QuotientGroup.mk' E0
      have hcard_mul : Fintype.card E = Fintype.card E' * 13 := by
        have hm : Nat.card E' * Nat.card E0 = Nat.card E := E0.index_mul_card
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          hcard_E0] at hm
        exact hm.symm
      have hlt : Fintype.card E' < n_card := by
        rw [← hcard, hcard_mul]
        have hpos : 0 < Fintype.card E' := Fintype.card_pos
        omega
      have hexpE' : ∀ q : E', q ^ 13 = 1 := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective E0 q
        rw [← map_pow, hexp13 x, map_one]
      obtain ⟨d', b', hbij'⟩ := ih (Fintype.card E') hlt E' rfl hexpE'
      have hcardE'_eq : Fintype.card E' = 13 ^ d' := by
        rw [← Fintype.card_congr (Equiv.ofBijective _ hbij')]
        simp [V13]
      choose b_lift hb_lift using fun i : Fin d' => QuotientGroup.mk'_surjective E0 (b' i)
      let b : Fin (d' + 1) → E := Fin.cons w0 b_lift
      let ev : V13 (d' + 1) → E := fun f => ∏ i : Fin (d' + 1), (b i) ^ (f i).val
      have hev_add : ∀ f g : V13 (d' + 1), ev (f + g) = ev f * ev g := by
        intro f g
        dsimp [ev]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact pow_zmod13_add (hexp13 (b i)) (f i) (g i)
      have hev_zero : ev 0 = 1 := by
        dsimp [ev]
        apply Finset.prod_eq_one
        intro i _; change (b i) ^ (0 : ZMod 13).val = 1; simp
      have hev_inj : Function.Injective ev := by
        intro f1 f2 h12
        let f : V13 (d' + 1) := f1 - f2
        have hfeq : f1 = f + f2 := by dsimp [f]; abel
        have hev_f : ev f = 1 := by
          apply mul_right_cancel (b := ev f2)
          rw [← hev_add, ← hfeq, h12, one_mul]
        have hsplit : ev f = w0 ^ (f 0).val * ∏ i : Fin d', (b_lift i) ^ (f i.succ).val := by
          dsimp [ev, b]
          rw [Fin.prod_univ_succ]
          simp
        have hpi_w0 : pi w0 = 1 := (mk'_eq_one_iff E0 w0).mpr (Subgroup.mem_zpowers w0)
        have hpi_ev : (∏ i : Fin d', (b' i) ^ (f i.succ).val) = 1 := by
          have hp := congrArg pi (hsplit.symm.trans hev_f)
          rw [map_mul, map_one, map_pow, map_prod, hpi_w0, one_pow, one_mul] at hp
          have hcongr : (∏ i : Fin d', pi ((b_lift i) ^ (f i.succ).val)) =
              ∏ i : Fin d', (b' i) ^ (f i.succ).val := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_pow, hb_lift i]
          rwa [hcongr] at hp
        have hzero' : (∏ i : Fin d', (b' i) ^ ((0 : V13 d') i).val) = 1 := by
          apply Finset.prod_eq_one
          intro i _; change (b' i) ^ (0 : ZMod 13).val = 1; simp
        have htail0 : (fun i : Fin d' => f i.succ) = 0 :=
          hbij'.1 (hpi_ev.trans hzero'.symm)
        have hprod1 : (∏ i : Fin d', (b_lift i) ^ (f i.succ).val) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          have hi0 : f i.succ = 0 := congrFun htail0 i
          rw [hi0]; simp
        rw [hprod1, mul_one] at hsplit
        have hw0_pow1 : w0 ^ (f 0).val = 1 := hsplit.symm.trans hev_f
        have hdvd13 : 13 ∣ (f 0).val := by
          have hd := orderOf_dvd_of_pow_eq_one hw0_pow1
          rwa [hw0_ord] at hd
        have hf0_val : (f 0).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd13 (ZMod.val_lt (f 0))
        have hf0 : f 0 = 0 := (ZMod.val_eq_zero (f 0)).mp hf0_val
        have hf_all0 : f = 0 := by
          funext j
          refine Fin.cases hf0 (fun i => congrFun htail0 i) j
        dsimp [f] at hf_all0
        exact sub_eq_zero.mp hf_all0
      have hcard_dom : Fintype.card (V13 (d' + 1)) = Fintype.card E := by
        simp only [V13, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [hcard_mul, hcardE'_eq, pow_succ]
      exact ⟨d' + 1, b, (Fintype.bijective_iff_injective_and_card ev).mpr ⟨hev_inj, hcard_dom⟩⟩
    · have hcard1 : Fintype.card E = 1 := by
        have hpos : 0 < Fintype.card E := Fintype.card_pos
        omega
      let b0 : Fin 0 → E := Fin.elim0
      let ev0 : V13 0 → E := fun _ => 1
      have hcard_dom0 : Fintype.card (V13 0) = Fintype.card E := by
        rw [hcard1]; simp [V13]
      have hinj0 : Function.Injective (fun f : V13 0 => ∏ i : Fin 0, (b0 i) ^ (f i).val) := by
        intro f1 f2 _
        funext i
        exact Fin.elim0 i
      exact ⟨0, b0, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj0, hcard_dom0⟩⟩

/-- Helper for 2-adic valuation of `2 ^ k * u` with `u` odd. -/
lemma factorization_two_of_two_pow_mul_odd :
    ∀ (k : ℕ) {n u : ℕ}, Odd u → n = 2 ^ k * u → n.factorization 2 = k := by
  intro k
  induction k with
  | zero =>
    intro n u hodd hnu
    rw [pow_zero, one_mul] at hnu
    subst hnu
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    rcases hodd with ⟨q, rfl⟩
    omega
  | succ k ih =>
    intro n u hodd hnu
    have hu_ne0 : u ≠ 0 := by rcases hodd with ⟨q, rfl⟩; omega
    have h2k_ne0 : 2 ^ k * u ≠ 0 := mul_ne_zero (pow_ne_zero k (by omega)) hu_ne0
    have hsplit : n = 2 * (2 ^ k * u) := by rw [hnu, pow_succ']; ring
    rw [hsplit, Nat.factorization_mul (by omega : 2 ≠ 0) h2k_ne0,
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2),
      ih hodd rfl]
    omega

/-- Lifting-the-exponent formula at `p = 13`: `v_2(13 ^ m - 1) = 2 + v_2(m)` for all `1 ≤ m`. -/
lemma factorization_two_pow13_sub_one :
    ∀ m : ℕ, 1 ≤ m → (13 ^ m - 1).factorization 2 = 2 + m.factorization 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases heven : 2 ∣ m
    · rcases heven with ⟨k, rfl⟩
      have hk_ge1 : 1 ≤ k := by omega
      have hk_lt : k < 2 * k := by omega
      have h13k_ge1 : 1 ≤ 13 ^ k := Nat.one_le_pow k 13 (by omega)
      have hdiff_sq : 13 ^ (2 * k) - 1 = (13 ^ k - 1) * (13 ^ k + 1) := by
        have hsq : 13 ^ (2 * k) = 13 ^ k * 13 ^ k := by
          rw [mul_comm 2 k, pow_mul, sq]
        rw [hsq]
        rcases Nat.exists_eq_add_of_le' h13k_ge1 with ⟨t, ht⟩
        rw [ht]
        have hmul : (t + 1) * (t + 1) = t * (t + 2) + 1 := by ring
        rw [hmul, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have h13k_mod4 : ∀ s : ℕ, 13 ^ s % 4 = 1 := by
        intro s
        induction s with
        | zero => rfl
        | succ s ihs =>
          rw [pow_succ, Nat.mul_mod, ihs]
      have hplus_v2 : (13 ^ k + 1).factorization 2 = 1 := by
        let u : ℕ := 2 * (13 ^ k / 4) + 1
        have hmod := h13k_mod4 k
        have heq : 13 ^ k + 1 = 2 ^ 1 * u := by dsimp [u]; omega
        exact factorization_two_of_two_pow_mul_odd 1 ⟨13 ^ k / 4, rfl⟩ heq
      have hsub_ne0 : 13 ^ k - 1 ≠ 0 := by
        have h13_gt1 : 1 < 13 ^ k :=
          calc 1 = 13 ^ 0 := rfl
          _ < 13 ^ k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 13)).mpr (by omega)
        omega
      rw [hdiff_sq, Nat.factorization_mul hsub_ne0 (by omega),
        Finsupp.coe_add, Pi.add_apply, ih k hk_lt hk_ge1, hplus_v2,
        Nat.factorization_mul (by omega : 2 ≠ 0) (by omega : k ≠ 0),
        Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2)]
      omega
    · have hm_v2 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd heven
      have hm_odd : m = 2 * (m / 2) + 1 := by omega
      have h13odd_mod8 : ∀ q : ℕ, 13 ^ (2 * q + 1) % 8 = 5 := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq =>
          have hstep : 13 ^ (2 * (q + 1) + 1) % 8 =
              ((13 ^ 2 % 8) * (13 ^ (2 * q + 1) % 8)) % 8 := by
            rw [show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega, pow_add]
            exact Nat.mul_mod (13 ^ 2) (13 ^ (2 * q + 1)) 8
          rw [hstep, ihq]; rfl
      have hmod8 : 13 ^ m % 8 = 5 := by rw [hm_odd]; exact h13odd_mod8 (m / 2)
      let u : ℕ := 2 * (13 ^ m / 8) + 1
      have heq : 13 ^ m - 1 = 2 ^ 2 * u := by dsimp [u]; omega
      rw [hm_v2, add_zero]
      exact factorization_two_of_two_pow_mul_odd 2 ⟨13 ^ m / 8, rfl⟩ heq

local instance instGroupAddAutV13 (d : ℕ) : Group (AddAut (V13 d)) where
  one := AddEquiv.refl (V13 d)
  mul φ ψ := ψ.trans φ
  inv φ := φ.symm
  mul_assoc _ _ _ := by ext x i; rfl
  one_mul _ := by ext x i; rfl
  mul_one _ := by ext x i; rfl
  inv_mul_cancel φ := by
    ext x i
    change (φ.symm (φ x)) i = x i
    rw [φ.symm_apply_apply]

/-- Orbit-stabilizer cardinality recurrence for `AddAut (V13 d)`:
`|AddAut (V13 (d + 1))| = (13 ^ (d + 1) - 1) * (13 ^ d * |AddAut (V13 d)|)`. -/
lemma natCard_addAut_V13_succ (d : ℕ) :
    Nat.card (AddAut (V13 (d + 1))) =
      (13 ^ (d + 1) - 1) * (13 ^ d * Nat.card (AddAut (V13 d))) := by
  let e0 : V13 (d + 1) := stdVec (d + 1) 0 1
  let tail : V13 (d + 1) →+ V13 d :=
    { toFun := fun x i => x i.succ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let incl : V13 d →+ V13 (d + 1) :=
    { toFun := fun y => Fin.cons 0 y
      map_zero' := by funext j; refine Fin.cases rfl (fun _ => rfl) j
      map_add' := fun a b => by
        funext j; refine Fin.cases (by simp) (fun _ => rfl) j }
  have htail_e0 : tail e0 = 0 := by
    funext i; change stdVec (d + 1) 0 1 i.succ = 0
    exact stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)
  have htail_incl : ∀ y : V13 d, tail (incl y) = y := fun _ => rfl
  have h_decomp : ∀ x : V13 (d + 1), x = (x 0).val • e0 + incl (tail x) := by
    intro x
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change x 0 = (x 0).val • (1 : ZMod 13) + 0
      rw [add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change x i.succ = (x 0).val • (e0 i.succ) + x i.succ
      have he0s : e0 i.succ = 0 := stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)
      rw [he0s, smul_zero, zero_add]
  -- Transitivity of `AddAut (V13 (d + 1))` on nonzero vectors:
  have h_trans : ∀ v : V13 (d + 1), v ≠ 0 → ∃ φ : AddAut (V13 (d + 1)), φ e0 = v := by
    intro v hv
    have hex_i : ∃ i0 : Fin (d + 1), v i0 ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hv (funext hall0)
    rcases hex_i with ⟨i0, hvi0⟩
    let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i0
    let swapAut : AddAut (V13 (d + 1)) :=
      { toFun := fun x j => x (τ j)
        invFun := fun x j => x (τ j)
        left_inv := fun x => by funext j; dsimp [τ]; rw [Equiv.swap_apply_self]
        right_inv := fun x => by funext j; dsimp [τ]; rw [Equiv.swap_apply_self]
        map_add' := fun _ _ => rfl }
    let w : V13 (d + 1) := swapAut v
    have hw0 : w 0 ≠ 0 := by
      change v (Equiv.swap 0 i0 0) ≠ 0
      rw [Equiv.swap_apply_left]
      exact hvi0
    let shearAut : AddAut (V13 (d + 1)) :=
      { toFun := fun x => Fin.cons (w 0 * x 0) (fun i : Fin d => x i.succ + w i.succ * x 0)
        invFun := fun y =>
          Fin.cons ((w 0)⁻¹ * y 0) (fun i : Fin d => y i.succ - w i.succ * ((w 0)⁻¹ * y 0))
        left_inv := fun x => by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp only [Fin.cons_zero]
            rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
          · simp only [Fin.cons_zero, Fin.cons_succ]
            rw [← mul_assoc (w 0)⁻¹, inv_mul_cancel₀ hw0, one_mul]; ring
        right_inv := fun y => by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp only [Fin.cons_zero]
            rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
          · simp only [Fin.cons_zero, Fin.cons_succ]; ring
        map_add' := fun a b => by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp only [Pi.add_apply, Fin.cons_zero]; ring
          · simp only [Pi.add_apply, Fin.cons_succ]; ring }
    have hshear_e0 : shearAut e0 = w := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change w 0 * e0 0 = w 0
        have he00 : e0 0 = 1 := stdVec_same (d + 1) 0 1
        rw [he00, mul_one]
      · change e0 i.succ + w i.succ * e0 0 = w i.succ
        have he00 : e0 0 = 1 := stdVec_same (d + 1) 0 1
        have he0s : e0 i.succ = 0 := stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)
        rw [he00, he0s, mul_one, zero_add]
    refine ⟨swapAut * shearAut, ?_⟩
    change swapAut (shearAut e0) = v
    rw [hshear_e0]
    funext j
    change v (τ (τ j)) = v j
    dsimp [τ]
    rw [Equiv.swap_apply_self]
  -- Fiber decomposition `AddAut (V13 (d + 1)) ≃ {v // v ≠ 0} × Stab`:
  let NonzeroV := {v : V13 (d + 1) // v ≠ 0}
  let Stab := {φ : AddAut (V13 (d + 1)) // φ e0 = e0}
  choose ψ hψ using fun v : NonzeroV => h_trans v.1 v.2
  have he0_ne0 : e0 ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    change (1 : ZMod 13) = 0 at h00
    exact absurd h00 (by decide)
  have hφ_e0_ne0 : ∀ φ : AddAut (V13 (d + 1)), φ e0 ≠ 0 := by
    intro φ h0
    exact he0_ne0 (φ.injective (h0.trans (map_zero φ).symm))
  let fibEquiv : AddAut (V13 (d + 1)) ≃ NonzeroV × Stab :=
    { toFun := fun φ =>
        let v : NonzeroV := ⟨φ e0, hφ_e0_ne0 φ⟩
        (v, ⟨(ψ v)⁻¹ * φ, by
          change (ψ v).symm (φ e0) = e0
          have hv : φ e0 = (ψ v) e0 := (hψ v).symm
          rw [hv]
          exact (ψ v).symm_apply_apply e0⟩)
      invFun := fun p => (ψ p.1) * p.2.1
      left_inv := fun φ => by dsimp; exact mul_inv_cancel_left _ φ
      right_inv := fun ⟨v, σ⟩ => by
        have hv_eq : (⟨((ψ v) * σ.1) e0, hφ_e0_ne0 ((ψ v) * σ.1)⟩ : NonzeroV) = v := by
          apply Subtype.ext
          change (ψ v) (σ.1 e0) = v.1
          rw [σ.2, hψ v]
        apply Prod.ext
        · exact hv_eq
        · apply Subtype.ext
          change (ψ ⟨((ψ v) * σ.1) e0, hφ_e0_ne0 ((ψ v) * σ.1)⟩)⁻¹ * ((ψ v) * σ.1) = σ.1
          rw [hv_eq, inv_mul_cancel_left] }
  -- Stabilizer decomposition `Stab ≃ V13 d × AddAut (V13 d)`:
  have hinv_e0 : ∀ σ : Stab, (σ.1⁻¹) e0 = e0 := by
    intro σ
    change σ.1.symm e0 = e0
    calc σ.1.symm e0 = σ.1.symm (σ.1 e0) := by rw [σ.2]
    _ = e0 := σ.1.symm_apply_apply e0
  have h_sum_basis : ∀ y : V13 d, y = ∑ i : Fin d, (y i).val • stdVec d i 1 := by
    intro y
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij
      rw [Pi.smul_apply, stdVec_of_ne d 1 hij.symm, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  let stabEquiv : Stab ≃ V13 d × AddAut (V13 d) :=
    { toFun := fun σ =>
        (fun i : Fin d => (σ.1 (incl (stdVec d i 1))) 0,
         { toFun := fun y => tail (σ.1 (incl y))
           invFun := fun y => tail ((σ.1⁻¹) (incl y))
           left_inv := fun y => by
             let z : V13 (d + 1) := σ.1 (incl y)
             have hz := h_decomp z
             have hap := congrArg (fun u => (σ.1⁻¹) u) hz
             have hl : (σ.1⁻¹) z = incl y := σ.1.symm_apply_apply (incl y)
             rw [hl, map_add, map_nsmul, hinv_e0 σ] at hap
             have ht := congrArg tail hap
             rw [htail_incl, map_add, map_nsmul, htail_e0, smul_zero, zero_add] at ht
             exact ht.symm
           right_inv := fun y => by
             let z : V13 (d + 1) := (σ.1⁻¹) (incl y)
             have hz := h_decomp z
             have hap := congrArg (fun u => σ.1 u) hz
             have hl : σ.1 z = incl y := σ.1.apply_symm_apply (incl y)
             rw [hl, map_add, map_nsmul, σ.2] at hap
             have ht := congrArg tail hap
             rw [htail_incl, map_add, map_nsmul, htail_e0, smul_zero, zero_add] at ht
             exact ht.symm
           map_add' := fun a b => by simp })
      invFun := fun ⟨r, A⟩ =>
        ⟨{ toFun := fun x => Fin.cons (x 0 + ∑ i : Fin d, r i * x i.succ) (A (tail x))
           invFun := fun z =>
             Fin.cons (z 0 - ∑ i : Fin d, r i * ((A⁻¹) (tail z)) i) ((A⁻¹) (tail z))
           left_inv := fun x => by
             have hAx : A.symm (A (tail x)) = tail x := A.symm_apply_apply (tail x)
             funext j
             refine Fin.cases ?_ (fun i => ?_) j
             · have hsum : (∑ i : Fin d, r i * (A.symm (A (tail x))) i) =
                   ∑ i : Fin d, r i * x i.succ := by
                 rw [hAx]; rfl
               change (x 0 + ∑ i : Fin d, r i * x i.succ) -
                 ∑ i : Fin d, r i * (A.symm (A (tail x))) i = x 0
               rw [hsum]; ring
             · change (A.symm (A (tail x))) i = x i.succ
               rw [hAx]; rfl
           right_inv := fun z => by
             have hAz : A (A.symm (tail z)) = tail z := A.apply_symm_apply (tail z)
             funext j
             refine Fin.cases ?_ (fun i => ?_) j
             · change (z 0 - ∑ i : Fin d, r i * (A.symm (tail z)) i) +
                 ∑ i : Fin d, r i * (A.symm (tail z)) i = z 0
               ring
             · change (A (A.symm (tail z))) i = z i.succ
               rw [hAz]; rfl
           map_add' := fun a b => by
             funext j
             refine Fin.cases ?_ (fun i => ?_) j
             · change (a 0 + b 0) + ∑ i : Fin d, r i * (a i.succ + b i.succ) =
                 (a 0 + ∑ i : Fin d, r i * a i.succ) + (b 0 + ∑ i : Fin d, r i * b i.succ)
               have hdist : (∑ i : Fin d, r i * (a i.succ + b i.succ)) =
                   (∑ i : Fin d, r i * a i.succ) + (∑ i : Fin d, r i * b i.succ) := by
                 rw [← Finset.sum_add_distrib]
                 refine Finset.sum_congr rfl fun i _ => ?_
                 ring
               rw [hdist]; ring
             · change (A (tail (a + b))) i = (A (tail a)) i + (A (tail b)) i
               rw [map_add, map_add]; rfl },
         by
           funext j
           refine Fin.cases ?_ (fun i => ?_) j
           · have hsum0 : (∑ i : Fin d, r i * e0 i.succ) = 0 := by
               apply Finset.sum_eq_zero
               intro i _
               have hs : e0 i.succ = 0 := stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)
               rw [hs, mul_zero]
             change e0 0 + ∑ i : Fin d, r i * e0 i.succ = e0 0
             rw [hsum0, add_zero]
           · change (A (tail e0)) i = e0 i.succ
             rw [htail_e0, map_zero]
             exact (stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)).symm⟩
      left_inv := fun σ => by
        apply Subtype.ext
        ext x j
        have hx := h_decomp x
        have hap : σ.1 x = (x 0).val • e0 + σ.1 (incl (tail x)) := by
          conv_lhs => rw [hx]
          rw [map_add, map_nsmul, σ.2]
        refine Fin.cases ?_ (fun i => ?_) j
        · change x 0 + ∑ i : Fin d, (σ.1 (incl (stdVec d i 1))) 0 * x i.succ = (σ.1 x) 0
          rw [hap]
          have h0_lin : (σ.1 (incl (tail x))) 0 =
              ∑ i : Fin d, (σ.1 (incl (stdVec d i 1))) 0 * x i.succ := by
            conv_lhs => rw [h_sum_basis (tail x)]
            rw [map_sum, map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_nsmul, map_nsmul]
            change (x i.succ).val • ((σ.1 (incl (stdVec d i 1))) 0) =
              (σ.1 (incl (stdVec d i 1))) 0 * x i.succ
            rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
          have he0_0 : ((x 0).val • e0) 0 = x 0 := by
            change (x 0).val • (1 : ZMod 13) = x 0
            rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          change x 0 + ∑ i : Fin d, (σ.1 (incl (stdVec d i 1))) 0 * x i.succ =
            ((x 0).val • e0) 0 + (σ.1 (incl (tail x))) 0
          rw [he0_0, h0_lin]
        · change (tail (σ.1 (incl (tail x)))) i = (σ.1 x) i.succ
          rw [hap]
          change (σ.1 (incl (tail x))) i.succ =
            (x 0).val • (e0 i.succ) + (σ.1 (incl (tail x))) i.succ
          have hs : e0 i.succ = 0 := stdVec_of_ne (d + 1) 1 (Fin.succ_ne_zero i)
          rw [hs, smul_zero, zero_add]
      right_inv := fun ⟨r, A⟩ => by
        apply Prod.ext
        · funext i0
          change (0 : ZMod 13) + ∑ i : Fin d, r i * stdVec d i0 1 i = r i0
          rw [zero_add, Finset.sum_eq_single i0]
          · simp
          · intro i _ hii0
            rw [stdVec_of_ne d 1 hii0, mul_zero]
          · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
        · ext y i
          rfl }
  have hcard_nz : Nat.card NonzeroV = 13 ^ (d + 1) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : V13 (d + 1))]
    simp [V13]
  have hcard_Vd : Nat.card (V13 d) = 13 ^ d := by
    rw [Nat.card_eq_fintype_card]; simp [V13]
  rw [Nat.card_congr fibEquiv, Nat.card_prod, hcard_nz,
    Nat.card_congr stabEquiv, Nat.card_prod, hcard_Vd]

/-- The 2-adic valuation of `|AddAut (V13 d)|`:
`(Nat.card (AddAut (V13 d))).factorization 2 = 2 * d + (Nat.factorial d).factorization 2`. -/
lemma factorization_two_natCard_addAut_V13 :
    ∀ d : ℕ,
      (Nat.card (AddAut (V13 d))).factorization 2 = 2 * d + (Nat.factorial d).factorization 2
  | 0 => by
    have huniq : Unique (AddAut (V13 0)) :=
      { default := 1
        uniq := fun φ => by ext x i; exact Fin.elim0 i }
    rw [Nat.card_unique, Nat.factorial_zero]
    have h1 : (1 : ℕ).factorization 2 = 0 := by simp
    rw [h1]
  | d + 1 => by
    have : Finite (AddAut (V13 d)) :=
      Finite.of_injective (fun φ : AddAut (V13 d) => (φ : V13 d → V13 d)) DFunLike.coe_injective
    have h13_gt1 : 1 < 13 ^ (d + 1) :=
      calc 1 = 13 ^ 0 := rfl
      _ < 13 ^ (d + 1) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 13)).mpr (by omega)
    have hsub_ne0 : 13 ^ (d + 1) - 1 ≠ 0 := by omega
    have h13d_ne0 : 13 ^ d ≠ 0 := pow_ne_zero d (by omega)
    have hcard_ne0 : Nat.card (AddAut (V13 d)) ≠ 0 := Nat.card_pos.ne'
    have h13d_v2 : (13 ^ d).factorization 2 = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd ?_
      intro hd2
      have h2_13 : 2 ∣ 13 := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd2
      exact absurd h2_13 (by decide)
    rw [natCard_addAut_V13_succ d,
      Nat.factorization_mul hsub_ne0 (mul_ne_zero h13d_ne0 hcard_ne0),
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_mul h13d_ne0 hcard_ne0,
      Finsupp.coe_add, Pi.add_apply,
      factorization_two_pow13_sub_one (d + 1) (by omega),
      h13d_v2, zero_add,
      factorization_two_natCard_addAut_V13 d,
      Nat.factorial_succ,
      Nat.factorization_mul (by omega : d + 1 ≠ 0) (Nat.factorial_ne_zero d),
      Finsupp.coe_add, Pi.add_apply]
    omega

/-- Monomial additive automorphism of `V13 d` associated to `c : Fin d → U4Sub` and
`σ : Equiv.Perm (Fin d)`. -/
def monomialAutOf {d : ℕ} (c : Fin d → U4Sub) (σ : Equiv.Perm (Fin d)) : AddAut (V13 d) where
  toFun f j := ((c (σ.symm j)).1 : ZMod 13) * f (σ.symm j)
  invFun g i := ((((c i)⁻¹).1 : ZMod 13)) * g (σ i)
  left_inv f := by
    funext i
    dsimp
    rw [σ.symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv g := by
    funext j
    dsimp
    rw [σ.apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' a b := by
    funext j; dsimp; ring

/-- The subgroup `U_4 ≀ S_d ≤ AddAut (V13 d)` of all `U4Sub`-monomial automorphisms. -/
def MonomialSubgroup (d : ℕ) : Subgroup (AddAut (V13 d)) where
  carrier := {φ : AddAut (V13 d) |
    ∃ (c : Fin d → U4Sub) (σ : Equiv.Perm (Fin d)), φ = monomialAutOf c σ}
  one_mem' := by
    refine ⟨fun _ => 1, 1, ?_⟩
    ext f j
    change f j = ((1 : (ZMod 13)ˣ) : ZMod 13) * f j
    simp
  mul_mem' := by
    rintro _ _ ⟨c1, σ1, rfl⟩ ⟨c2, σ2, rfl⟩
    refine ⟨fun i => c1 (σ2 i) * c2 i, σ1 * σ2, ?_⟩
    ext f j
    change ((c1 (σ1.symm j)).1 : ZMod 13) *
        (((c2 (σ2.symm (σ1.symm j))).1 : ZMod 13) * f (σ2.symm (σ1.symm j))) =
      (((c1 (σ2 ((σ1 * σ2).symm j)) * c2 ((σ1 * σ2).symm j)).1 : ZMod 13)) *
        f ((σ1 * σ2).symm j)
    have hsymm : (σ1 * σ2).symm j = σ2.symm (σ1.symm j) := rfl
    rw [hsymm, σ2.apply_symm_apply, Submonoid.coe_mul, Units.val_mul, mul_assoc]
  inv_mem' := by
    rintro _ ⟨c, σ, rfl⟩
    refine ⟨fun j => (c (σ.symm j))⁻¹, σ.symm, ?_⟩
    ext g i
    change ((((c i)⁻¹).1 : ZMod 13)) * g (σ i) =
      ((((c (σ.symm (σ i)))⁻¹).1 : ZMod 13)) * g (σ i)
    rw [σ.symm_apply_apply]

lemma monomialAutOf_single {d : ℕ} (c : Fin d → U4Sub) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    monomialAutOf c σ (stdVec d i 1) = (((c i).1 : ZMod 13).val) • stdVec d (σ i) 1 := by
  funext j
  change ((c (σ.symm j)).1 : ZMod 13) * stdVec d i 1 (σ.symm j) =
    (((c i).1 : ZMod 13).val) • stdVec d (σ i) 1 j
  by_cases hj : j = σ i
  · subst hj
    rw [σ.symm_apply_apply, stdVec_same, stdVec_same, mul_one,
      nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · have hne : σ.symm j ≠ i := fun h => hj (by rw [← h, σ.apply_symm_apply])
    rw [stdVec_of_ne d 1 hne, stdVec_of_ne d 1 hj, mul_zero, smul_zero]

lemma factorization_two_natCard_monomialSubgroup (d : ℕ) :
    (Nat.card (MonomialSubgroup d)).factorization 2 =
      2 * d + (Nat.factorial d).factorization 2 := by
  have hinj : Function.Injective
      (fun p : (Fin d → U4Sub) × Equiv.Perm (Fin d) =>
        (⟨monomialAutOf p.1 p.2, p.1, p.2, rfl⟩ : MonomialSubgroup d)) := by
    rintro ⟨c1, σ1⟩ ⟨c2, σ2⟩ h
    have haut : monomialAutOf c1 σ1 = monomialAutOf c2 σ2 := congrArg Subtype.val h
    have hσ : σ1 = σ2 := by
      apply Equiv.ext
      intro i
      have hev := congrFun (congrArg (fun φ : AddAut (V13 d) => φ (stdVec d i 1)) haut) (σ1 i)
      dsimp [monomialAutOf] at hev
      rw [σ1.symm_apply_apply, stdVec_same, mul_one] at hev
      by_contra hne
      have hne' : σ2.symm (σ1 i) ≠ i := fun hs =>
        hne (calc σ1 i = σ2 (σ2.symm (σ1 i)) := (σ2.apply_symm_apply (σ1 i)).symm
          _ = σ2 i := congrArg σ2 hs)
      rw [stdVec_of_ne d 1 hne', mul_zero] at hev
      exact (c1 i).1.ne_zero hev
    subst hσ
    have hc : c1 = c2 := by
      funext i
      have hev := congrFun (congrArg (fun φ : AddAut (V13 d) => φ (stdVec d i 1)) haut) (σ1 i)
      dsimp [monomialAutOf] at hev
      rw [σ1.symm_apply_apply, stdVec_same, mul_one, mul_one] at hev
      exact Subtype.ext (Units.ext hev)
    subst hc
    rfl
  have hsurj : Function.Surjective
      (fun p : (Fin d → U4Sub) × Equiv.Perm (Fin d) =>
        (⟨monomialAutOf p.1 p.2, p.1, p.2, rfl⟩ : MonomialSubgroup d)) := by
    rintro ⟨_, c, σ, rfl⟩
    exact ⟨(c, σ), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_prod]
  have hcard_fun : Nat.card (Fin d → U4Sub) = 2 ^ (2 * d) := by
    have hu4 : Fintype.card U4Sub = 4 := by
      rw [← Nat.card_eq_fintype_card, natCard_U4Sub]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hu4,
      show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hcard_perm : Nat.card (Equiv.Perm (Fin d)) = Nat.factorial d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hv2_pow : (2 ^ (2 * d)).factorization 2 = 2 * d :=
    factorization_two_of_two_pow_mul_odd (2 * d) (n := 2 ^ (2 * d)) (u := 1) ⟨0, rfl⟩ (by ring)
  rw [hcard_fun, hcard_perm,
    Nat.factorization_mul (pow_ne_zero (2 * d) (by omega)) (Nat.factorial_ne_zero d),
    Finsupp.coe_add, Pi.add_apply, hv2_pow]

/-- **Monomiality of `2`-group actions (`exists_monomialFrame`)**:
Every action `Φ : H →* MulAut E` of a finite `2`-group `H` on a nontrivial finite commutative
exponent-`13` group `E` admits a `MonomialFrame`. -/
lemma exists_monomialFrame {H E : Type*} [Group H] [Fintype H] [CommGroup E] [Fintype E]
    (Φ : H →* MulAut E) (hH_pg : IsPGroup 2 H)
    (hE_gt1 : 1 < Fintype.card E) (hexp13 : ∀ w : E, w ^ 13 = 1) :
    Nonempty (MonomialFrame Φ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨d, b, hb_bij⟩ := exists_basis_of_exp13 (Fintype.card E) E rfl hexp13
  let e : V13 d ≃ E := Equiv.ofBijective _ hb_bij
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    subst hd_eq0
    have hc1 : Fintype.card E = 1 := by
      rw [← Fintype.card_congr e]
      simp [V13]
    omega
  have he_add : ∀ f g : V13 d, e (f + g) = e f * e g := by
    intro f g
    change (∏ i : Fin d, (b i) ^ (f i + g i).val) =
      (∏ i : Fin d, (b i) ^ (f i).val) * (∏ i : Fin d, (b i) ^ (g i).val)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact pow_zmod13_add (hexp13 (b i)) (f i) (g i)
  have he_zero : e 0 = 1 := by
    change (∏ i : Fin d, (b i) ^ (0 : ZMod 13).val) = 1
    apply Finset.prod_eq_one
    intro i _; simp
  have he_nsmul : ∀ (m : ℕ) (f : V13 d), e (m • f) = (e f) ^ m := by
    intro m f
    induction m with
    | zero => rw [zero_smul, he_zero, pow_zero]
    | succ m ih => rw [succ_nsmul, he_add, ih, pow_succ]
  have he_symm_mul : ∀ x y : E, e.symm (x * y) = e.symm x + e.symm y := by
    intro x y
    apply e.injective
    rw [e.apply_symm_apply, he_add, e.apply_symm_apply, e.apply_symm_apply]
  -- Transport `Φ : H →* MulAut E` to `ΦV : H →* AddAut (V13 d)`:
  let ΦV : H →* AddAut (V13 d) :=
    { toFun := fun h =>
        { toFun := fun f => e.symm (Φ h (e f))
          invFun := fun f => e.symm ((Φ h)⁻¹ (e f))
          left_inv := fun f => by
            dsimp
            rw [e.apply_symm_apply, (Φ h).symm_apply_apply, e.symm_apply_apply]
          right_inv := fun f => by
            dsimp
            rw [e.apply_symm_apply, (Φ h).apply_symm_apply, e.symm_apply_apply]
          map_add' := fun f1 f2 => by
            rw [he_add, map_mul, he_symm_mul] }
      map_one' := by
        ext f i
        change (e.symm (Φ 1 (e f))) i = f i
        rw [map_one]
        change (e.symm (e f)) i = f i
        rw [e.symm_apply_apply]
      map_mul' := fun h1 h2 => by
        ext f i
        change (e.symm (Φ (h1 * h2) (e f))) i = (e.symm (Φ h1 (e (e.symm (Φ h2 (e f)))))) i
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have : Finite (AddAut (V13 d)) :=
    Finite.of_injective (fun φ : AddAut (V13 d) => (φ : V13 d → V13 d)) DFunLike.coe_injective
  -- Build a Sylow 2-subgroup `P_syl` of `AddAut (V13 d)` contained inside `MonomialSubgroup d`:
  let SM : Sylow 2 (MonomialSubgroup d) := default
  let SV : Subgroup (AddAut (V13 d)) :=
    (SM : Subgroup (MonomialSubgroup d)).map (MonomialSubgroup d).subtype
  have hSV_le_M : SV ≤ MonomialSubgroup d := Subgroup.map_subtype_le _
  have hSV_pg : IsPGroup 2 SV := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨k, hk⟩ := SM.isPGroup' ⟨x, hx⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    have hv := congrArg (fun z : SM => (z.1 : AddAut (V13 d))) hk
    exact hv
  have hSV_card : Nat.card SV = 2 ^ (Nat.card (AddAut (V13 d))).factorization 2 := by
    dsimp [SV]
    rw [Subgroup.card_map_of_injective (MonomialSubgroup d).subtype_injective,
      SM.card_eq_multiplicity,
      factorization_two_natCard_monomialSubgroup d,
      ← factorization_two_natCard_addAut_V13 d]
  obtain ⟨P_syl, hSV_le_P⟩ := hSV_pg.exists_le_sylow
  have hP_eq_SV : (P_syl : Subgroup (AddAut (V13 d))) = SV := by
    apply (Subgroup.eq_of_le_of_card_ge hSV_le_P ?_).symm
    rw [hSV_card, P_syl.card_eq_multiplicity]
  have hP_le_M : (P_syl : Subgroup (AddAut (V13 d))) ≤ MonomialSubgroup d := by
    rw [hP_eq_SV]; exact hSV_le_M
  -- Conjugate `ΦV.range` into `P_syl` by some `α : AddAut (V13 d)`:
  have hRange_pg : IsPGroup 2 ΦV.range := by
    rintro ⟨_, h, rfl⟩
    obtain ⟨k, hk⟩ := hH_pg h
    refine ⟨k, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, ← map_pow, hk, map_one]
    rfl
  obtain ⟨Q_syl, hRange_le_Q⟩ := hRange_pg.exists_le_sylow
  obtain ⟨α, hα_conj⟩ := MulAction.exists_smul_eq (AddAut (V13 d)) Q_syl P_syl
  have hconj_in_M : ∀ h : H, α * ΦV h * α⁻¹ ∈ MonomialSubgroup d := by
    intro h
    apply hP_le_M
    rw [← hα_conj]
    exact ⟨ΦV h, hRange_le_Q ⟨h, rfl⟩, rfl⟩
  -- Transport the standard basis of `V13 d` via `e ∘ α⁻¹`:
  let b_new : Fin d → E := fun i => e ((α⁻¹) (stdVec d i 1))
  have h_sum_basis : ∀ f : V13 d, f = ∑ i : Fin d, (f i).val • stdVec d i 1 := by
    intro f
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij
      rw [Pi.smul_apply, stdVec_of_ne d 1 hij.symm, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have he_sum : ∀ (s : Finset (Fin d)) (g : Fin d → V13 d),
      e (∑ i ∈ s, g i) = ∏ i ∈ s, e (g i) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, he_zero]
    | cons a s has ih => rw [Finset.sum_cons, Finset.prod_cons, he_add, ih]
  have h_eval_new : ∀ f : V13 d,
      (∏ i : Fin d, (b_new i) ^ (f i).val) = e ((α⁻¹) f) := by
    intro f
    conv_rhs => rw [h_sum_basis f]
    rw [map_sum, he_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_nsmul, he_nsmul]
  refine ⟨{
    n := d
    hn := hd_pos
    basis := b_new
    basis_exp13 := fun i => hexp13 (b_new i)
    basis_indep := by
      intro f1 f2 h12
      dsimp only at h12
      rw [h_eval_new f1, h_eval_new f2] at h12
      exact (α⁻¹).injective (e.injective h12)
    basis_span := fun w => by
      refine ⟨α (e.symm w), ?_⟩
      dsimp only
      rw [h_eval_new]
      change e (α.symm (α (e.symm w))) = w
      rw [α.symm_apply_apply, e.apply_symm_apply]
    act := by
      intro h i
      rcases hconj_in_M h with ⟨c, σ, hcσ⟩
      refine ⟨σ i, ((c i).1 : ZMod 13), ?_, ?_⟩
      · have h4 : (c i).1 ^ 4 = 1 := (c i).2
        have hv := congrArg (fun u : (ZMod 13)ˣ => (u : ZMod 13)) h4
        simpa using hv
      · have hΦ_apply : ∀ v : V13 d, Φ h (e v) = e (ΦV h v) := by
          intro v
          change Φ h (e v) = e (e.symm (Φ h (e v)))
          rw [e.apply_symm_apply]
        dsimp [b_new]
        rw [hΦ_apply]
        have hstep : ΦV h ((α⁻¹) (stdVec d i 1)) =
            (α⁻¹) ((α * ΦV h * α⁻¹) (stdVec d i 1)) := by
          change ΦV h (α.symm (stdVec d i 1)) = α.symm (α (ΦV h (α.symm (stdVec d i 1))))
          rw [α.symm_apply_apply]
        rw [hstep, hcσ, monomialAutOf_single, map_nsmul, he_nsmul]
  }⟩

end MonomialTheory

end Meta713SR
