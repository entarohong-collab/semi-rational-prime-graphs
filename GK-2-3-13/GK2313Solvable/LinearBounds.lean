import GK2313Solvable.PGroupStructure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option maxHeartbeats 800000

/-!
# Linear Representation Bounds over `𝔽_13` and `𝔽_3`

This module contains the linear algebra used in the proof:
1. **Vector space structure and Maschke's theorem by averaging** (`elemAbelianModule`, `mulAutToLinearEquiv`,
   `card_eq_prime_pow_finrank`, `maschke_complement`, eigenspace decompositions over `𝔽_13`).
2. **The `3`-part of `|GL_d(𝔽_13)|` and Legendre bound** (`v3_13pow_sub_one_le`,
   `two_mul_v3_factorial_le`, `card_p3_le_gl_F13`).
3. **Regular orbits (`p3_regular_orbits_on_F13` & `scalar3_in_P_of_3eig_cover`)**:
   Every faithful finite `3`-group on `𝔽_13^d` (`d ≥ 1`) has at least `4 * |P|` nonzero regular
   vectors; consequently, if every nonzero vector is a `3`-eigenvector of some element of `P`,
   then `P` contains the scalar `3 • I`.
4. **Number of inverted elements (`universal_involution_index_le_3pow_sub1`)**:
   For every `d ≥ 1`, every faithful `3`-group `K ≤ GL_d(𝔽_13)`, and every `q ∈ GL_d(𝔽_13)`
   normalizing `K` with `q^2 = -1`, the involution-inverted set satisfies
   `|invSet σ| = [K : C_K(q)] ≤ 3 ^ (d - 1)`.
5. **Covering arguments** (`eigensubgroup_union_contradiction`,
   `half_dim_eigenspace_of_anti_comm`, `half_dim_eigenspace_on_E1_of_q_inverts_y`,
   `subcase_A2_involution_union_contradiction`).
-/

namespace GK2313Solvable

open scoped Classical
open Subgroup QuotientGroup

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable local instance instFintypeMonoidHom {A B : Type*} [Monoid A] [Monoid B] [Fintype A] [Fintype B] :
    Fintype (A →* B) :=
  @Fintype.ofFinite _ (Finite.of_injective DFunLike.coe DFunLike.coe_injective)

lemma card_filter_ne_zero {V : Type*} [AddCommGroup V] [Fintype V] :
    (Finset.univ.filter (fun v : V => v ≠ 0)).card = Fintype.card V - 1 := by
  have h1 := Fintype.card_subtype_compl (fun v : V => v = 0)
  have h0 : Fintype.card {v : V // v = 0} = 1 := Fintype.card_unique
  rw [← Fintype.card_subtype]
  change Fintype.card {v : V // ¬ v = 0} = Fintype.card V - 1
  omega

/-! ## Section 1: Elementary Abelian `ZMod p`-Modules, Cardinality, Maschke, and Eigenspaces -/

/-- Any multiplicative abelian group of prime exponent `p` is a `ZMod p`-vector space on `Additive V`. -/
@[instance_reducible]
noncomputable def elemAbelianModule {V : Type*} [CommGroup V] {p : ℕ} [hp : Fact p.Prime]
    (hexp : ∀ v : V, v ^ p = 1) : Module (ZMod p) (Additive V) where
  smul c v := Additive.ofMul ((Additive.toMul v) ^ c.val)
  one_smul v := by
    change Additive.ofMul ((Additive.toMul v) ^ (1 : ZMod p).val) = v
    rw [ZMod.val_one, pow_one]; rfl
  mul_smul c1 c2 v := by
    change Additive.ofMul ((Additive.toMul v) ^ (c1 * c2).val) =
      Additive.ofMul (((Additive.toMul v) ^ c2.val) ^ c1.val)
    rw [ZMod.val_mul, ← pow_mul, mul_comm c2.val c1.val]
    have hmod : ∀ n : ℕ, (Additive.toMul v) ^ (n % p) = (Additive.toMul v) ^ n := fun n => by
      have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, hexp _, one_pow, one_mul]
    exact congrArg Additive.ofMul (hmod (c1.val * c2.val))
  smul_zero c := by
    change Additive.ofMul ((1 : V) ^ c.val) = Additive.ofMul 1
    rw [one_pow]
  smul_add c v1 v2 := by
    change Additive.ofMul ((Additive.toMul v1 * Additive.toMul v2) ^ c.val) =
      Additive.ofMul ((Additive.toMul v1) ^ c.val * (Additive.toMul v2) ^ c.val)
    rw [mul_pow]
  add_smul c1 c2 v := by
    change Additive.ofMul ((Additive.toMul v) ^ (c1 + c2).val) =
      Additive.ofMul ((Additive.toMul v) ^ c1.val * (Additive.toMul v) ^ c2.val)
    rw [ZMod.val_add, ← pow_add]
    have hmod : ∀ n : ℕ, (Additive.toMul v) ^ (n % p) = (Additive.toMul v) ^ n := fun n => by
      have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, hexp _, one_pow, one_mul]
    exact congrArg Additive.ofMul (hmod (c1.val + c2.val))
  zero_smul v := by
    change Additive.ofMul ((Additive.toMul v) ^ (0 : ZMod p).val) = Additive.ofMul 1
    rw [ZMod.val_zero, pow_zero]

/-- Group automorphisms of an elementary abelian `p`-group lift to `ZMod p`-linear equivalences. -/
noncomputable def mulAutToLinearEquiv {V : Type*} [CommGroup V] {p : ℕ} [hp : Fact p.Prime]
    (hexp : ∀ v : V, v ^ p = 1) :
    letI : Module (ZMod p) (Additive V) := elemAbelianModule hexp
    MulAut V →* (Additive V ≃ₗ[ZMod p] Additive V) :=
  letI : Module (ZMod p) (Additive V) := elemAbelianModule hexp
  { toFun := fun φ =>
      { toFun := fun v => Additive.ofMul (φ (Additive.toMul v))
        invFun := fun v => Additive.ofMul (φ.symm (Additive.toMul v))
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        map_add' := fun v1 v2 => by
          change Additive.ofMul (φ (Additive.toMul v1 * Additive.toMul v2)) =
            Additive.ofMul (φ (Additive.toMul v1) * φ (Additive.toMul v2))
          rw [map_mul]
        map_smul' := fun c v => by
          change Additive.ofMul (φ ((Additive.toMul v) ^ c.val)) =
            Additive.ofMul ((φ (Additive.toMul v)) ^ c.val)
          rw [map_pow] }
    map_one' := by ext v; rfl
    map_mul' := fun φ1 φ2 => by ext v; rfl }

lemma mulAutToLinearEquiv_injective {V : Type*} [CommGroup V] {p : ℕ} [Fact p.Prime]
    (hexp : ∀ v : V, v ^ p = 1) :
    letI : Module (ZMod p) (Additive V) := elemAbelianModule hexp
    Function.Injective (mulAutToLinearEquiv hexp) := by
  let : Module (ZMod p) (Additive V) := elemAbelianModule hexp
  intro φ1 φ2 h
  ext v
  have hv := LinearEquiv.congr_fun h (Additive.ofMul v)
  exact congrArg Additive.toMul hv

/-- Cardinality of a finite `ZMod p`-vector space equals `p ^ finrank`. -/
lemma card_eq_prime_pow_finrank {V : Type*} [AddCommGroup V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] [Fintype V] :
    Fintype.card V = p ^ Module.finrank (ZMod p) V := by
  let b := Module.finBasis (ZMod p) V
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card p, Fintype.card_fin]

lemma finrank_pos_of_nontrivial {V : Type*} [AddCommGroup V] {p : ℕ} [hp : Fact p.Prime]
    [Module (ZMod p) V] [Fintype V] (hv : ∃ v : V, v ≠ 0) :
    1 ≤ Module.finrank (ZMod p) V := by
  by_contra h0
  have hd0 : Module.finrank (ZMod p) V = 0 := by omega
  have hcard : Fintype.card V = 1 := by rw [card_eq_prime_pow_finrank (p := p), hd0, pow_zero]
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  rcases hv with ⟨v, hv0⟩
  exact hv0 (Subsingleton.elim v 0)

/-- **Direct Averaging Maschke Theorem** over `ZMod p`: if `p ∤ |G|` and `U` is a `G`-invariant
subspace of `V`, then `U` has a `G`-invariant complement `W` (`U ⊔ W = ⊤`, `U ⊓ W = ⊥`). -/
theorem maschke_complement {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    {p : ℕ} [hp : Fact p.Prime] [Module (ZMod p) V] [Fintype V]
    (hcop : ¬ (p ∣ Fintype.card G)) (ρ : G →* (V ≃ₗ[ZMod p] V))
    (U : Submodule (ZMod p) V) (hU : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) :
    ∃ W : Submodule (ZMod p) V, (∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) ∧
      U ⊔ W = ⊤ ∧ U ⊓ W = ⊥ := by
  obtain ⟨W0, hW0⟩ := Submodule.exists_isCompl U
  let π0 : V →ₗ[ZMod p] V := U.subtype.comp (Submodule.projectionOnto U W0 hW0)
  have hπ0_mem : ∀ v : V, π0 v ∈ U := fun v => (Submodule.projectionOnto U W0 hW0 v).2
  have hπ0_fix : ∀ u ∈ U, π0 u = u := fun u hu => by
    change ((Submodule.projectionOnto U W0 hW0 u : U) : V) = u
    have h1 := Submodule.projectionOnto_apply_left hW0 ⟨u, hu⟩
    exact congrArg Subtype.val h1
  have hG_ne0 : (Fintype.card G : ZMod p) ≠ 0 := by
    intro h0; exact hcop ((ZMod.natCast_eq_zero_iff (Fintype.card G) p).mp h0)
  let c : ZMod p := (Fintype.card G : ZMod p)⁻¹
  let π : V →ₗ[ZMod p] V :=
    c • ∑ g : G, (ρ g).toLinearMap.comp (π0.comp (ρ g⁻¹).toLinearMap)
  have hπ_apply : ∀ v : V, π v = c • ∑ g : G, ρ g (π0 (ρ g⁻¹ v)) := fun v => by
    simp [π, LinearMap.smul_apply, LinearMap.sum_apply]
  have hπ_mem : ∀ v : V, π v ∈ U := fun v => by
    rw [hπ_apply]
    refine U.smul_mem c (U.sum_mem fun g _ => hU g _ (hπ0_mem _))
  have hπ_fix : ∀ u ∈ U, π u = u := fun u hu => by
    rw [hπ_apply]
    have hsum : ∑ g : G, ρ g (π0 (ρ g⁻¹ u)) = ∑ _g : G, u := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hπ0_fix _ (hU g⁻¹ u hu)]
      have hmul : (ρ g) (ρ g⁻¹ u) = ρ (g * g⁻¹) u := by rw [map_mul]; rfl
      rw [hmul, mul_inv_cancel, map_one]; rfl
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p),
      smul_smul, inv_mul_cancel₀ hG_ne0, one_smul]
  have hπ_comm : ∀ (h : G) (v : V), π (ρ h v) = ρ h (π v) := fun h v => by
    rw [hπ_apply, hπ_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change ρ g (π0 (ρ g⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * g) (π0 (ρ (h⁻¹ * g)⁻¹ v)))
    have h1 : ρ g⁻¹ (ρ h v) = ρ (h⁻¹ * g)⁻¹ v := by
      rw [mul_inv_rev, inv_inv, map_mul]; rfl
    have h2 : ρ h (ρ (h⁻¹ * g) (π0 (ρ (h⁻¹ * g)⁻¹ v))) = ρ (h * (h⁻¹ * g)) (π0 (ρ (h⁻¹ * g)⁻¹ v)) := by
      rw [← LinearEquiv.mul_apply, ← map_mul]
    rw [h1, h2, mul_inv_cancel_left]
  refine ⟨LinearMap.ker π, fun g v hv => ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hπ_comm g v, hv, map_zero]
  · rw [eq_top_iff]; intro v _
    have hv_decomp : v = π v + (v - π v) := (add_sub_cancel (π v) v).symm
    rw [hv_decomp]
    refine Submodule.add_mem_sup (hπ_mem v) ?_
    rw [LinearMap.mem_ker, map_sub, hπ_fix (π v) (hπ_mem v), sub_self]
  · rw [eq_bot_iff]; intro v ⟨hvU, hvK⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hvK
    rw [Submodule.mem_bot, ← hπ_fix v hvU, hvK]

/-- `q ^ 2 = -I` eigenspace decomposition over `ZMod 13` (`5^2 = 25 ≡ -1`, `8^2 = 64 ≡ -1`). -/
lemma eigenspace_decomp_of_sq_neg_one_ZMod13 {V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] (q : V ≃ₗ[ZMod 13] V) (hq2 : ∀ v : V, q (q v) = -v) :
    let E5 : Submodule (ZMod 13) V := LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)
    let E8 : Submodule (ZMod 13) V := LinearMap.ker (q.toLinearMap - (8 : ZMod 13) • LinearMap.id)
    E5 ⊔ E8 = ⊤ ∧ E5 ⊓ E8 = ⊥ ∧
      Module.finrank (ZMod 13) E5 + Module.finrank (ZMod 13) E8 = Module.finrank (ZMod 13) V := by
  intro E5 E8
  have hsup : E5 ⊔ E8 = ⊤ := by
    rw [eq_top_iff]; intro v _
    let v5 : V := (4 : ZMod 13) • (q v - (8 : ZMod 13) • v)
    let v8 : V := (9 : ZMod 13) • (q v - (5 : ZMod 13) • v)
    have hv5 : v5 ∈ E5 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      change q v5 = (5 : ZMod 13) • v5
      dsimp [v5]
      simp only [map_smul, map_sub, hq2 v, smul_sub, smul_neg, smul_smul]
      have h1 : (5 : ZMod 13) * (4 * 8) = 4 := by decide
      have h2 : (4 : ZMod 13) * 8 = -(5 * 4) := by decide
      rw [h1, h2, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hv8 : v8 ∈ E8 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      change q v8 = (8 : ZMod 13) • v8
      dsimp [v8]
      simp only [map_smul, map_sub, hq2 v, smul_sub, smul_neg, smul_smul]
      have h1 : (8 : ZMod 13) * (9 * 5) = 9 := by decide
      have h2 : (9 : ZMod 13) * 5 = -(8 * 9) := by decide
      rw [h1, h2, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hsum : v5 + v8 = v := by
      dsimp [v5, v8]
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      have h49 : (4 : ZMod 13) + 9 = 0 := by decide
      have h48 : (4 : ZMod 13) * 8 = 6 := by decide
      have h95 : (9 : ZMod 13) * 5 = 6 := by decide
      have h66 : -((6 : ZMod 13) + 6) = 1 := by decide
      rw [h48, h95]
      calc (4 : ZMod 13) • q v - (6 : ZMod 13) • v + ((9 : ZMod 13) • q v - (6 : ZMod 13) • v)
          = ((4 : ZMod 13) + 9) • q v + (-((6 : ZMod 13) + 6)) • v := by
            rw [add_smul, neg_smul, add_smul]; abel
      _ = v := by rw [h49, zero_smul, zero_add, h66, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hv5 hv8
  have hinf : E5 ⊓ E8 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨h5, h8⟩
    change v ∈ LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id) at h5
    change v ∈ LinearMap.ker (q.toLinearMap - (8 : ZMod 13) • LinearMap.id) at h8
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h5 h8
    have hdiff : ((5 : ZMod 13) - 8) • v = 0 := by
      rw [sub_smul]; exact (h5.symm.trans h8) |> fun h => sub_eq_zero.mpr h
    have hne : (5 : ZMod 13) - 8 ≠ 0 := by decide
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp hdiff).resolve_left hne
  have hdim : Module.finrank (ZMod 13) E5 + Module.finrank (ZMod 13) E8 = Module.finrank (ZMod 13) V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E5 E8
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  exact ⟨hsup, hinf, hdim⟩

/-- If `h` anti-commutes with `q` (`h (q v) = -q (h v)`), then `E_5(q)` and `E_8(q)` have equal
dimension (each equals half of `finrank V`). -/
lemma half_dim_eigenspace_of_anti_comm {V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] (q h : V ≃ₗ[ZMod 13] V)
    (hq2 : ∀ v : V, q (q v) = -v) (hanti : ∀ v : V, h (q v) = -(q (h v))) :
    2 * Module.finrank (ZMod 13) (LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)) =
      Module.finrank (ZMod 13) V := by
  let E5 := LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)
  let E8 := LinearMap.ker (q.toLinearMap - (8 : ZMod 13) • LinearMap.id)
  have hdim : Module.finrank (ZMod 13) E5 + Module.finrank (ZMod 13) E8 = Module.finrank (ZMod 13) V :=
    (eigenspace_decomp_of_sq_neg_one_ZMod13 q hq2).2.2
  have h58 : -(5 : ZMod 13) = 8 := by decide
  have h85 : -(8 : ZMod 13) = 5 := by decide
  have hmap5 : ∀ v ∈ E5, h v ∈ E8 := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change q v = (5 : ZMod 13) • v at hv
    change q (h v) = (8 : ZMod 13) • h v
    have h1 := hanti v
    have h2 : q (h v) = -(h (q v)) := by rw [h1, neg_neg]
    rw [h2, hv, map_smul, ← neg_smul, h58]
  have hmap8 : ∀ v ∈ E8, h.symm v ∈ E5 := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change q v = (8 : ZMod 13) • v at hv
    change q (h.symm v) = (5 : ZMod 13) • h.symm v
    apply h.injective
    rw [map_smul]
    have h1 : h (q (h.symm v)) = -(q (h (h.symm v))) := hanti (h.symm v)
    rw [h1, LinearEquiv.apply_symm_apply, hv, ← neg_smul, h85]
  let e : E5 ≃ₗ[ZMod 13] E8 :=
    { toFun := fun v => ⟨h v.1, hmap5 v.1 v.2⟩
      invFun := fun v => ⟨h.symm v.1, hmap8 v.1 v.2⟩
      left_inv := fun v => Subtype.ext (h.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (h.apply_symm_apply v.1)
      map_add' := fun u v => Subtype.ext (map_add h u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul h c v.1) }
  have heq : Module.finrank (ZMod 13) E5 = Module.finrank (ZMod 13) E8 := e.finrank_eq
  change 2 * Module.finrank (ZMod 13) E5 = Module.finrank (ZMod 13) V
  omega

/-- `y ^ 3 = I` three-eigenspace decomposition over `ZMod 13` (`1, 3, 9`). -/
lemma three_eigenspace_decomp_ZMod13 {V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] (y : V ≃ₗ[ZMod 13] V) (hy3 : ∀ v : V, y (y (y v)) = v) :
    let E1 : Submodule (ZMod 13) V := LinearMap.ker (y.toLinearMap - LinearMap.id)
    let E3 : Submodule (ZMod 13) V := LinearMap.ker (y.toLinearMap - (3 : ZMod 13) • LinearMap.id)
    let E9 : Submodule (ZMod 13) V := LinearMap.ker (y.toLinearMap - (9 : ZMod 13) • LinearMap.id)
    (E1 ⊔ (E3 ⊔ E9) = ⊤) ∧ (E1 ⊓ (E3 ⊔ E9) = ⊥) ∧ (E3 ⊓ E9 = ⊥) ∧
    (Module.finrank (ZMod 13) E1 + Module.finrank (ZMod 13) E3 + Module.finrank (ZMod 13) E9 =
      Module.finrank (ZMod 13) V) := by
  intro E1 E3 E9
  have hsup : E1 ⊔ (E3 ⊔ E9) = ⊤ := by
    rw [eq_top_iff]; intro v _
    let v1 : V := (9 : ZMod 13) • (v + y v + y (y v))
    let v3 : V := (9 : ZMod 13) • (v + (9 : ZMod 13) • y v + (3 : ZMod 13) • y (y v))
    let v9 : V := (9 : ZMod 13) • (v + (3 : ZMod 13) • y v + (9 : ZMod 13) • y (y v))
    have hv1 : v1 ∈ E1 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      change y v1 = v1; dsimp [v1]
      rw [map_smul, map_add, map_add, hy3 v]; congr 1; abel
    have hv3 : v3 ∈ E3 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      change y v3 = (3 : ZMod 13) • v3; dsimp [v3]
      rw [map_smul, map_add, map_add, map_smul, map_smul, hy3 v, smul_comm (3 : ZMod 13) (9 : ZMod 13)]
      congr 1
      rw [smul_add, smul_add, smul_smul, smul_smul]
      have h1 : (3 : ZMod 13) * 9 = 1 := by decide
      have h2 : (3 : ZMod 13) * 3 = 9 := by decide
      rw [h1, h2, one_smul]; abel
    have hv9 : v9 ∈ E9 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      change y v9 = (9 : ZMod 13) • v9; dsimp [v9]
      rw [map_smul, map_add, map_add, map_smul, map_smul, hy3 v, smul_comm (9 : ZMod 13) (9 : ZMod 13)]
      congr 1
      rw [smul_add, smul_add, smul_smul, smul_smul]
      have h1 : (9 : ZMod 13) * 3 = 1 := by decide
      have h2 : (9 : ZMod 13) * 9 = 3 := by decide
      rw [h1, h2, one_smul]; abel
    have hsum : v1 + (v3 + v9) = v := by
      dsimp [v1, v3, v9]
      rw [← smul_add, ← smul_add]
      have h3 : (1 : ZMod 13) + 1 + 1 = 3 := by decide
      have h0 : (1 : ZMod 13) + 9 + 3 = 0 := by decide
      have h0' : (1 : ZMod 13) + 3 + 9 = 0 := by decide
      have h93 : (9 : ZMod 13) * 3 = 1 := by decide
      have hcomb : v + y v + y (y v) + (v + (9 : ZMod 13) • y v + (3 : ZMod 13) • y (y v) +
          (v + (3 : ZMod 13) • y v + (9 : ZMod 13) • y (y v))) = (3 : ZMod 13) • v := by
        calc _ = ((1 : ZMod 13) + 1 + 1) • v + ((1 : ZMod 13) + 9 + 3) • y v +
              ((1 : ZMod 13) + 3 + 9) • y (y v) := by
                simp only [add_smul, one_smul]; abel
        _ = (3 : ZMod 13) • v := by rw [h3, h0, h0', zero_smul, zero_smul, add_zero, add_zero]
      rw [hcomb, smul_smul, h93, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hv1 (Submodule.add_mem_sup hv3 hv9)
  have hinf39 : E3 ⊓ E9 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨h3, h9⟩
    change v ∈ LinearMap.ker (y.toLinearMap - (3 : ZMod 13) • LinearMap.id) at h3
    change v ∈ LinearMap.ker (y.toLinearMap - (9 : ZMod 13) • LinearMap.id) at h9
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h3 h9
    have hd : ((3 : ZMod 13) - 9) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (h3.symm.trans h9)
    have hne : (3 : ZMod 13) - 9 ≠ 0 := by decide
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.mp hd).resolve_left hne
  have hinf1 : E1 ⊓ (E3 ⊔ E9) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨h1, h39⟩
    rcases Submodule.mem_sup.mp h39 with ⟨v3, hv3, v9, hv9, rfl⟩
    change v3 + v9 ∈ LinearMap.ker (y.toLinearMap - LinearMap.id) at h1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv3 hv9
    change y (v3 + v9) = v3 + v9 at h1
    change y v3 = (3 : ZMod 13) • v3 at hv3
    change y v9 = (9 : ZMod 13) • v9 at hv9
    rw [map_add, hv3, hv9] at h1
    have h2 : ((3 : ZMod 13) - 1) • v3 = (1 - (9 : ZMod 13)) • v9 := by
      rw [sub_smul, sub_smul, one_smul, one_smul]
      calc (3 : ZMod 13) • v3 - v3 = ((3 : ZMod 13) • v3 + (9 : ZMod 13) • v9) - v3 - (9 : ZMod 13) • v9 := by abel
      _ = (v3 + v9) - v3 - (9 : ZMod 13) • v9 := by rw [h1]
      _ = v9 - (9 : ZMod 13) • v9 := by abel
    have hmem_inf : ((3 : ZMod 13) - 1) • v3 ∈ E3 ⊓ E9 := by
      constructor
      · exact E3.smul_mem _ (by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]; exact hv3)
      · rw [h2]; exact E9.smul_mem _ (by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]; exact hv9)
    rw [hinf39, Submodule.mem_bot] at hmem_inf
    have hv3_0 : v3 = 0 := (smul_eq_zero.mp hmem_inf).resolve_left (by decide)
    rw [hv3_0, smul_zero] at h2
    have hv9_0 : v9 = 0 := (smul_eq_zero.mp h2.symm).resolve_left (by decide)
    rw [Submodule.mem_bot, hv3_0, hv9_0, add_zero]
  have hdim1 := Submodule.finrank_sup_add_finrank_inf_eq E1 (E3 ⊔ E9)
  have hdim2 := Submodule.finrank_sup_add_finrank_inf_eq E3 E9
  rw [hsup, hinf1, finrank_top, finrank_bot, add_zero] at hdim1
  rw [hinf39, finrank_bot, add_zero] at hdim2
  exact ⟨hsup, hinf1, hinf39, by omega⟩

/-- If `q ^ 2 = -I` has balanced `5`- and `8`-eigenspaces on `V` (`2 * dim E5(V) = dim V`) and
`q` inverts an order-`3` element `y` (`q (y v) = y (y (q v))`), then `q` also has balanced
`5`- and `8`-eigenspaces on `E_1(y) = ker(y - I)`. -/
lemma half_dim_eigenspace_on_E1_of_q_inverts_y {V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] (q y : V ≃ₗ[ZMod 13] V)
    (hq2 : ∀ v : V, q (q v) = -v) (hy3 : ∀ v : V, y (y (y v)) = v)
    (hqy : ∀ v : V, q (y v) = y (y (q v)))
    (hbalV : 2 * Module.finrank (ZMod 13) (LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)) =
      Module.finrank (ZMod 13) V) :
    let E1 := LinearMap.ker (y.toLinearMap - LinearMap.id)
    let E5 := LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)
    2 * Module.finrank (ZMod 13) (E1 ⊓ E5 : Submodule (ZMod 13) V) = Module.finrank (ZMod 13) E1 := by
  intro E1 E5
  let E3 := LinearMap.ker (y.toLinearMap - (3 : ZMod 13) • LinearMap.id)
  let E9 := LinearMap.ker (y.toLinearMap - (9 : ZMod 13) • LinearMap.id)
  let E8 := LinearMap.ker (q.toLinearMap - (8 : ZMod 13) • LinearMap.id)
  let W := E3 ⊔ E9
  obtain ⟨hsupW, hinfW, hinf39, hdimV⟩ := three_eigenspace_decomp_ZMod13 y hy3
  have hq_E1 : ∀ v ∈ E1, q v ∈ E1 := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change y v = v at hv
    change y (q v) = q v
    have h1 := hqy v; rw [hv] at h1
    have h2 := congrArg y h1; rw [hy3] at h2; exact h2
  have hq_39 : ∀ v ∈ E3, q v ∈ E9 := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change y v = (3 : ZMod 13) • v at hv
    change y (q v) = (9 : ZMod 13) • q v
    have h1 := hqy v; rw [hv, map_smul] at h1
    have h2 := congrArg y h1; rw [hy3, map_smul] at h2
    have h93 : (9 : ZMod 13) * 3 = 1 := by decide
    calc y (q v) = ((9 : ZMod 13) * 3) • y (q v) := by rw [h93, one_smul]
    _ = (9 : ZMod 13) • ((3 : ZMod 13) • y (q v)) := mul_smul 9 3 _
    _ = (9 : ZMod 13) • q v := by rw [h2]
  have hq_93 : ∀ v ∈ E9, q v ∈ E3 := fun v hv => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change y v = (9 : ZMod 13) • v at hv
    change y (q v) = (3 : ZMod 13) • q v
    have h1 := hqy v; rw [hv, map_smul] at h1
    have h2 := congrArg y h1; rw [hy3, map_smul] at h2
    have h39 : (3 : ZMod 13) * 9 = 1 := by decide
    calc y (q v) = ((3 : ZMod 13) * 9) • y (q v) := by rw [h39, one_smul]
    _ = (3 : ZMod 13) • ((9 : ZMod 13) • y (q v)) := mul_smul 3 9 _
    _ = (3 : ZMod 13) • q v := by rw [h2]
  have hq_W : ∀ v ∈ W, q v ∈ W := fun v hv => by
    rcases Submodule.mem_sup.mp hv with ⟨v3, hv3, v9, hv9, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hq_93 v9 hv9) (hq_39 v3 hv3) |> fun h => by
      rwa [add_comm] at h
  have hdim_W5 : Module.finrank (ZMod 13) (W ⊓ E5 : Submodule (ZMod 13) V) = Module.finrank (ZMod 13) E3 := by
    have hmem : ∀ w : E3, w.1 + (8 : ZMod 13) • q w.1 ∈ (W ⊓ E5 : Submodule (ZMod 13) V) := fun w => by
      constructor
      · exact Submodule.add_mem_sup w.2 (E9.smul_mem 8 (hq_39 w.1 w.2))
      · change w.1 + (8 : ZMod 13) • q w.1 ∈ LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        change q (w.1 + (8 : ZMod 13) • q w.1) = (5 : ZMod 13) • (w.1 + (8 : ZMod 13) • q w.1)
        rw [map_add, map_smul, hq2 w.1, smul_add, smul_smul, smul_neg]
        have h1 : (5 : ZMod 13) * 8 = 1 := by decide
        have h2 : -(8 : ZMod 13) = 5 := by decide
        rw [h1, one_smul, ← neg_smul, h2, add_comm]
    let f : E3 →ₗ[ZMod 13] (W ⊓ E5 : Submodule (ZMod 13) V) :=
      { toFun := fun w => ⟨w.1 + (8 : ZMod 13) • q w.1, hmem w⟩
        map_add' := fun u v => Subtype.ext (by
          change (u.1 + v.1) + (8 : ZMod 13) • q (u.1 + v.1) =
            (u.1 + (8 : ZMod 13) • q u.1) + (v.1 + (8 : ZMod 13) • q v.1)
          rw [map_add, smul_add]; abel)
        map_smul' := fun c v => Subtype.ext (by
          change c • v.1 + (8 : ZMod 13) • q (c • v.1) = c • (v.1 + (8 : ZMod 13) • q v.1)
          rw [map_smul, smul_add, smul_comm (8 : ZMod 13) c]) }
    have hf_inj : Function.Injective f := fun u v huv => Subtype.ext (by
      have heq : u.1 + (8 : ZMod 13) • q u.1 = v.1 + (8 : ZMod 13) • q v.1 := congrArg Subtype.val huv
      have hdiff : u.1 - v.1 = (8 : ZMod 13) • q (v.1 - u.1) := by
        rw [map_sub, smul_sub]; calc u.1 - v.1 = (u.1 + (8 : ZMod 13) • q u.1) - (v.1 + (8 : ZMod 13) • q v.1) +
            ((8 : ZMod 13) • q v.1 - (8 : ZMod 13) • q u.1) := by abel
        _ = (8 : ZMod 13) • q v.1 - (8 : ZMod 13) • q u.1 := by rw [heq, sub_self, zero_add]
      have hmem_inf : u.1 - v.1 ∈ E3 ⊓ E9 :=
        ⟨E3.sub_mem u.2 v.2, hdiff.symm ▸ E9.smul_mem 8 (hq_39 _ (E3.sub_mem v.2 u.2))⟩
      rw [hinf39, Submodule.mem_bot] at hmem_inf
      exact sub_eq_zero.mp hmem_inf)
    have hf_surj : Function.Surjective f := fun ⟨u, huW, hu5⟩ => by
      rcases Submodule.mem_sup.mp huW with ⟨u3, hu3, u9, hu9, rfl⟩
      change u3 + u9 ∈ LinearMap.ker (q.toLinearMap - (5 : ZMod 13) • LinearMap.id) at hu5
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hu5
      change q (u3 + u9) = (5 : ZMod 13) • (u3 + u9) at hu5
      rw [map_add, smul_add] at hu5
      have hdiff : q u3 - (5 : ZMod 13) • u9 = (5 : ZMod 13) • u3 - q u9 := by
        calc q u3 - (5 : ZMod 13) • u9 = (q u3 + q u9) - (5 : ZMod 13) • u9 - q u9 := by abel
        _ = ((5 : ZMod 13) • u3 + (5 : ZMod 13) • u9) - (5 : ZMod 13) • u9 - q u9 := by rw [hu5]
        _ = (5 : ZMod 13) • u3 - q u9 := by abel
      have hinf0 : q u3 - (5 : ZMod 13) • u9 ∈ E3 ⊓ E9 :=
        ⟨hdiff.symm ▸ E3.sub_mem (E3.smul_mem 5 hu3) (hq_93 u9 hu9), E9.sub_mem (hq_39 u3 hu3) (E9.smul_mem 5 hu9)⟩
      rw [hinf39, Submodule.mem_bot] at hinf0
      have hu9_eq : u9 = (8 : ZMod 13) • q u3 := by
        have hq3 : q u3 = (5 : ZMod 13) • u9 := sub_eq_zero.mp hinf0
        have h85 : (8 : ZMod 13) * 5 = 1 := by decide
        calc u9 = ((8 : ZMod 13) * 5) • u9 := by rw [h85, one_smul]
        _ = (8 : ZMod 13) • q u3 := by rw [mul_smul, hq3]
      exact ⟨⟨u3, hu3⟩, Subtype.ext (by simp [f, hu9_eq])⟩
    exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq.symm
  have hE5_split : (E1 ⊓ E5) ⊔ (W ⊓ E5) = E5 := by
    apply le_antisymm (sup_le inf_le_right inf_le_right)
    intro v hv5
    have hv_top : v ∈ E1 ⊔ W := by rw [hsupW]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨v1, hv1, vW, hvW, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv5
    change q (v1 + vW) = (5 : ZMod 13) • (v1 + vW) at hv5
    rw [map_add, smul_add] at hv5
    have hdiff : q v1 - (5 : ZMod 13) • v1 = (5 : ZMod 13) • vW - q vW := by
      calc q v1 - (5 : ZMod 13) • v1 = (q v1 + q vW) - (5 : ZMod 13) • v1 - q vW := by abel
      _ = ((5 : ZMod 13) • v1 + (5 : ZMod 13) • vW) - (5 : ZMod 13) • v1 - q vW := by rw [hv5]
      _ = (5 : ZMod 13) • vW - q vW := by abel
    have hinf0 : q v1 - (5 : ZMod 13) • v1 ∈ E1 ⊓ W :=
      ⟨E1.sub_mem (hq_E1 v1 hv1) (E1.smul_mem 5 hv1), hdiff.symm ▸ W.sub_mem (W.smul_mem 5 hvW) (hq_W vW hvW)⟩
    rw [hinfW, Submodule.mem_bot] at hinf0
    have hv1_5 : v1 ∈ E5 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]; exact hinf0
    have hvW_5 : vW ∈ E5 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      exact (sub_eq_zero.mp (hdiff.symm.trans hinf0)).symm
    exact Submodule.add_mem_sup ⟨hv1, hv1_5⟩ ⟨hvW, hvW_5⟩
  have hE5_inf : (E1 ⊓ E5) ⊓ (W ⊓ E5) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨⟨hv1, _⟩, ⟨hvW, _⟩⟩
    have : v ∈ E1 ⊓ W := ⟨hv1, hvW⟩
    rwa [hinfW] at this
  have hdim_E5 := Submodule.finrank_sup_add_finrank_inf_eq (E1 ⊓ E5) (W ⊓ E5)
  rw [hE5_split, hE5_inf, finrank_bot, add_zero] at hdim_E5
  change Module.finrank (ZMod 13) E1 + Module.finrank (ZMod 13) E3 + Module.finrank (ZMod 13) E9 =
    Module.finrank (ZMod 13) V at hdimV
  change 2 * Module.finrank (ZMod 13) E5 = Module.finrank (ZMod 13) V at hbalV
  have h39_eq : Module.finrank (ZMod 13) E3 = Module.finrank (ZMod 13) E9 := by
    let e : E3 ≃ₗ[ZMod 13] E9 :=
      { toFun := fun w => ⟨q w.1, hq_39 w.1 w.2⟩
        invFun := fun w => ⟨-(q w.1), E3.neg_mem (hq_93 w.1 w.2)⟩
        left_inv := fun w => Subtype.ext (by simp [hq2 w.1])
        right_inv := fun w => Subtype.ext (by simp [map_neg, hq2 w.1])
        map_add' := fun u v => Subtype.ext (map_add q u.1 v.1)
        map_smul' := fun c v => Subtype.ext (map_smul q c v.1) }
    exact e.finrank_eq
  omega

/-! ## Section 2: `3`-Adic Valuation of `13^d - 1`, `d!`, and `|GL_d(𝔽_13)|` -/

/-- `3`-adic valuation upper bound: `v_3(13^d - 1) ≤ 1 + v_3(d)` for every `d ≥ 1`. -/
lemma v3_13pow_sub_one_le {d : ℕ} (hd : 1 ≤ d) :
    (13 ^ d - 1).factorization 3 ≤ 1 + d.factorization 3 := by
  by_contra hgt
  let a := d.factorization 3
  have ha_ge : a + 2 ≤ (13 ^ d - 1).factorization 3 := by omega
  have h13_ne : 13 ^ d - 1 ≠ 0 := by
    have : 13 ≤ 13 ^ d := calc 13 = 13 ^ 1 := (pow_one 13).symm
      _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hdvd : 3 ^ (a + 2) ∣ 13 ^ d - 1 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h13_ne).mpr ha_ge
  have hmod : 13 ^ d ≡ 1 [MOD 3 ^ (a + 2)] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow d 13 (by omega))).mpr hdvd).symm
  let m : ℕ := d / 3 ^ a
  have hd_eq : 3 ^ a * m = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d 3)
  have hm_not3 : ¬ (3 ∣ m) := by
    intro h3m
    have hpow : 3 ^ (a + 1) ∣ d := by
      rcases h3m with ⟨m', hm'⟩; exact ⟨m', by rw [← hd_eq, hm', pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hpow
    omega
  -- Drop exponent `a` times using `mod_pow_pred_of_pow_prime_modEq_one`:
  have hdrop : ∀ k : ℕ, (13 ^ m) ^ (3 ^ k) ≡ 1 [MOD 3 ^ (k + 2)] → 13 ^ m ≡ 1 [MOD 9] := by
    intro k; induction k with
    | zero => intro h; simpa using h
    | succ k ihk =>
      intro hk
      have hk' : ((13 ^ m) ^ (3 ^ k)) ^ 3 ≡ 1 [MOD 3 ^ (k + 3)] := by
        rwa [← pow_mul, ← pow_succ]
      have hpred := mod_pow_pred_of_pow_prime_modEq_one Nat.prime_three (by omega) (k + 3)
        ((13 ^ m) ^ (3 ^ k)) (by omega) hk'
      exact ihk (by simpa using hpred)
  have hm_mod9 : 13 ^ m ≡ 1 [MOD 9] := by
    apply hdrop a
    rwa [← pow_mul, mul_comm m (3 ^ a), hd_eq]
  have h4m_mod9 : 4 ^ m % 9 = 1 := by
    have h134 : 13 ≡ 4 [MOD 9] := by decide
    have h1 : 4 ^ m ≡ 1 [MOD 9] := (h134.symm.pow m).trans hm_mod9
    exact h1
  have h4_pow3 : ∀ k : ℕ, 4 ^ (3 * k) % 9 = 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add, Nat.mul_mod, ih]; decide
  have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hrem_ne0 : m % 3 ≠ 0 := fun h => hm_not3 (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
  rw [hdiv, pow_add, Nat.mul_mod, h4_pow3 (m / 3)] at h4m_mod9
  interval_cases h : m % 3
  · omega
  · norm_num at h4m_mod9
  · norm_num at h4m_mod9

/-- Elementary Legendre bound: `2 * v_3(n!) ≤ n - 1` for every `n ≥ 1`. -/
lemma two_mul_v3_factorial_le : ∀ n : ℕ, 1 ≤ n → 2 * (Nat.factorial n).factorization 3 ≤ n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt3 : n < 3
    · interval_cases n
      · rw [Nat.factorial_one, Nat.factorization_one]; simp
      · rw [Nat.factorial_two, Nat.factorization_eq_zero_of_not_dvd (by decide)]; simp
    ·
      have hv_step : ∀ m : ℕ, (Nat.factorial m).factorization 3 = m / 3 + (Nat.factorial (m / 3)).factorization 3 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
            Finsupp.add_apply, ihm]
          by_cases h3 : 3 ∣ m + 1
          · rcases h3 with ⟨q, hq⟩
            have hdiv1 : (m + 1) / 3 = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
            have hdiv0 : m / 3 = q - 1 := by omega
            have hq_pos : 1 ≤ q := by omega
            have hfac_q : (Nat.factorial q).factorization 3 = q.factorization 3 + (Nat.factorial (q - 1)).factorization 3 := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ,
                Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
              rw [Nat.sub_add_cancel hq_pos]
            have h3q_fac : (m + 1).factorization 3 = 1 + q.factorization 3 := by
              rw [hq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                Nat.Prime.factorization_self Nat.prime_three]
            rw [hdiv1, hdiv0, h3q_fac, hfac_q]; omega
          · have hfac0 : (m + 1).factorization 3 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd h3
            have hdiv_eq : (m + 1) / 3 = m / 3 := by omega
            rw [hfac0, hdiv_eq, zero_add]
      have hq_pos : 1 ≤ n / 3 := by omega
      have hq_lt : n / 3 < n := by omega
      have ihq := ih (n / 3) hq_lt hq_pos
      rw [hv_step n]; omega

/-- Any finite `3`-group acting faithfully on `V` (`d = finrank (ZMod 13) V`) has order
`≤ 3 ^ (d + v_3(d!))`. -/
theorem card_p3_le_gl_F13 {P V : Type*} [Group P] [Fintype P] [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] (hP : IsPGroup 3 P)
    (ρ : P →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ) :
    Fintype.card P ≤ 3 ^ (Module.finrank (ZMod 13) V + (Nat.factorial (Module.finrank (ZMod 13) V)).factorization 3) := by
  let d := Module.finrank (ZMod 13) V
  -- Count linearly independent `k`-tuples in `V`:
  have hcard_indep : ∀ k : ℕ, k ≤ d →
      Fintype.card {f : Fin k → V // LinearIndependent (ZMod 13) f} =
        ∏ i ∈ Finset.range k, (13 ^ d - 13 ^ i) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.prod_range_zero]
      have : Unique {f : Fin 0 → V // LinearIndependent (ZMod 13) f} :=
        { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      exact Fintype.card_unique
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, ← ih (by omega)]
      let T := Σ g : {g : Fin k → V // LinearIndependent (ZMod 13) g},
        {v : V // v ∉ Submodule.span (ZMod 13) (Set.range g.1)}
      have hsnoc_iff : ∀ (g : Fin k → V), LinearIndependent (ZMod 13) g → ∀ v : V,
          LinearIndependent (ZMod 13) (Fin.snoc g v) ↔ v ∉ Submodule.span (ZMod 13) (Set.range g) := by
        intro g hg v
        constructor
        · intro hli hv_span
          rw [Fintype.linearIndependent_iff] at hli
          let bg := Module.Basis.span hg
          let c : Fin k → ZMod 13 := fun i => bg.repr ⟨v, hv_span⟩ i
          have hc : ∑ i : Fin k, c i • g i = v := by
            have h1 := congrArg Subtype.val (bg.sum_repr ⟨v, hv_span⟩)
            simpa [c, bg, Module.Basis.span_apply] using h1
          let c' : Fin (k + 1) → ZMod 13 := Fin.snoc c (-1)
          have hsum0 : ∑ i : Fin (k + 1), c' i • (Fin.snoc g v : Fin (k + 1) → V) i = 0 := by
            rw [Fin.sum_univ_castSucc]
            simp only [c', Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
            rw [hc, add_neg_cancel]
          have hlast := hli c' hsum0 (Fin.last k)
          simp [c'] at hlast
        · intro hv_not
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hclast : c (Fin.last k) = 0 := by
            by_contra hne
            apply hv_not
            have hv_eq : v = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • g i := by
              have h1 : c (Fin.last k) • v = -(∑ i : Fin k, c i.castSucc • g i) :=
                eq_neg_of_add_eq_zero_right hc
              calc v = ((c (Fin.last k))⁻¹ * c (Fin.last k)) • v := by rw [inv_mul_cancel₀ hne, one_smul]
              _ = (c (Fin.last k))⁻¹ • (-(∑ i : Fin k, c i.castSucc • g i)) := by rw [mul_smul, h1]
              _ = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • g i := by
                    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [neg_mul, neg_smul, mul_smul]
            rw [hv_eq]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          rw [hclast, zero_smul, add_zero] at hc
          have hprev := (Fintype.linearIndependent_iff.mp hg) (fun i => c i.castSucc) hc
          intro i
          refine Fin.lastCases hclast (fun j => hprev j) i
      let e : {f : Fin (k + 1) → V // LinearIndependent (ZMod 13) f} ≃ T :=
        { toFun := fun ⟨f, hf⟩ =>
            have hg : LinearIndependent (ZMod 13) (fun i : Fin k => f i.castSucc) :=
              hf.comp Fin.castSucc (Fin.castSucc_injective k)
            have hsn : Fin.snoc (fun i : Fin k => f i.castSucc) (f (Fin.last k)) = f := by
              ext i; refine Fin.lastCases (by simp) (fun j => by simp) i
            ⟨⟨fun i => f i.castSucc, hg⟩, ⟨f (Fin.last k), (hsnoc_iff _ hg _).mp (hsn.symm ▸ hf)⟩⟩
          invFun := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ => ⟨Fin.snoc g v, (hsnoc_iff g hg v).mpr hv⟩
          left_inv := fun ⟨f, _⟩ => Subtype.ext (by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i)
          right_inv := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ => by
            have hfun : (fun i : Fin k => (Fin.snoc g v : Fin (k + 1) → V) i.castSucc) = g :=
              funext fun i => by simp
            have h1 : (⟨fun i : Fin k => (Fin.snoc g v : Fin (k + 1) → V) i.castSucc,
                ((hsnoc_iff g hg v).mpr hv).comp Fin.castSucc (Fin.castSucc_injective k)⟩ :
                {g : Fin k → V // LinearIndependent (ZMod 13) g}) = ⟨g, hg⟩ :=
              Subtype.ext hfun
            refine Sigma.ext h1 ?_
            refine (Subtype.heq_iff_coe_eq (fun x => by dsimp only; rw [hfun])).mpr ?_
            simp }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hfiber : ∀ g : {g : Fin k → V // LinearIndependent (ZMod 13) g},
          Fintype.card {v : V // v ∉ Submodule.span (ZMod 13) (Set.range g.1)} = 13 ^ d - 13 ^ k := by
        intro ⟨g, hg⟩
        let S := Submodule.span (ZMod 13) (Set.range g)
        have hS_dim : Module.finrank (ZMod 13) S = k := by
          rw [finrank_span_eq_card hg, Fintype.card_fin]
        have hS_card : Fintype.card S = 13 ^ k := by
          rw [card_eq_prime_pow_finrank (p := 13), hS_dim]
        have hV_card : Fintype.card V = 13 ^ d := card_eq_prime_pow_finrank (p := 13)
        have hcompl := Fintype.card_subtype_compl (fun v : V => v ∈ S)
        have hsub : Fintype.card {v : V // v ∈ S} = Fintype.card S := rfl
        have hle : 13 ^ k ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        change Fintype.card {v : V // v ∉ S} = 13 ^ d - 13 ^ k
        omega
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let b := Module.finBasis (ZMod 13) V
  let eGL : (V ≃ₗ[ZMod 13] V) ≃ {f : Fin d → V // LinearIndependent (ZMod 13) f} :=
    { toFun := fun e => ⟨fun i => e (b i), b.linearIndependent.map' e.toLinearMap e.ker⟩
      invFun := fun ⟨f, hf⟩ =>
        have htop : Submodule.span (ZMod 13) (Set.range f) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hf, Fintype.card_fin])
        let bf : Module.Basis (Fin d) (ZMod 13) V := Module.Basis.mk hf htop.ge
        b.equiv bf (Equiv.refl (Fin d))
      left_inv := fun e => by
        apply LinearEquiv.toLinearMap_injective
        apply b.ext
        intro i
        simp [Module.Basis.equiv_apply, Module.Basis.mk_apply]; rfl
      right_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
        simp [Module.Basis.equiv_apply, Module.Basis.mk_apply]; rfl) }
  let : Fintype (V ≃ₗ[ZMod 13] V) := Fintype.ofEquiv _ eGL.symm
  have hgl_card : Fintype.card (V ≃ₗ[ZMod 13] V) = ∏ i ∈ Finset.range d, (13 ^ d - 13 ^ i) := by
    rw [Fintype.card_congr eGL, hcard_indep d le_rfl]
  -- `|P| = 3 ^ k` divides `|GL(V)| = ∏_{i=0}^{d-1} (13^d - 13^i)`:
  have hP_dvd_gl : Fintype.card P ∣ Fintype.card (V ≃ₗ[ZMod 13] V) := by
    have hcard_range : Nat.card ρ.range = Fintype.card P := by
      rw [Nat.card_congr (Equiv.ofBijective (fun x => (⟨ρ x, x, rfl⟩ : ρ.range))
        ⟨fun a b h => hfaith (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm,
        Nat.card_eq_fintype_card]
    have hd := Subgroup.card_subgroup_dvd_card ρ.range
    rwa [hcard_range, Nat.card_eq_fintype_card] at hd
  obtain ⟨kP, hkP⟩ := hP.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hkP
  rw [hkP, hgl_card] at hP_dvd_gl
  rw [hkP]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hprod_ne0 : (∏ i ∈ Finset.range d, (13 ^ d - 13 ^ i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hlt : 13 ^ i < 13 ^ d := (Nat.pow_lt_pow_iff_right (by omega)).mpr hi_lt
    omega
  have hkP_le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hprod_ne0).mp hP_dvd_gl
  refine hkP_le.trans ?_
  rw [Nat.factorization_prod (fun i hi => by
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hlt : 13 ^ i < 13 ^ d := (Nat.pow_lt_pow_iff_right (by omega)).mpr hi_lt; omega),
    Finsupp.finsetSum_apply]
  have hsum_le : ∑ i ∈ Finset.range d, (13 ^ d - 13 ^ i).factorization 3 ≤
      ∑ i ∈ Finset.range d, (1 + (d - i).factorization 3) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hfac : 13 ^ d - 13 ^ i = 13 ^ i * (13 ^ (d - i) - 1) := by
      have h1 : 13 ^ i * 13 ^ (d - i) = 13 ^ d := by rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
      rw [Nat.mul_sub_left_distrib, mul_one, h1]
    have h13i_not3 : ¬ (3 ∣ 13 ^ i) := fun h3 => by
      have := Nat.prime_three.dvd_of_dvd_pow h3; omega
    have h13di_ne0 : 13 ^ (d - i) - 1 ≠ 0 := by
      have : 13 ≤ 13 ^ (d - i) := calc 13 = 13 ^ 1 := (pow_one 13).symm
        _ ≤ 13 ^ (d - i) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hfac, Nat.factorization_mul (by positivity) h13di_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h13i_not3, zero_add]
    exact v3_13pow_sub_one_le (by omega)
  refine hsum_le.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine Nat.add_le_add_left ?_ d
  have hfact_sum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (m - i).factorization 3 = (Nat.factorial m).factorization 3 := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ', Nat.sub_zero, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m), Finsupp.add_apply, add_comm]
      congr 1
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ihm
      simp [Nat.succ_sub_succ]
  exact (hfact_sum d).le

/-! ## Section 3: Simultaneous Eigenspace Decomposition for Elementary Abelian `3`-Groups over `𝔽_13` -/

/-- Decomposing a finite `𝔽_13`-vector space into simultaneous eigenspaces of a finite
elementary abelian `3`-group `Ω` (`∀ a ∈ Ω, a ^ 3 = 1`). -/
lemma simultaneous_eigenspace_decomp_elem3.{u, v} {Ω : Type u} {V : Type v} [CommGroup Ω] [Fintype Ω]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hΩ_exp : ∀ a : Ω, a ^ 3 = 1) (ρ : Ω →* (V ≃ₗ[ZMod 13] V)) :
    let Eig : (Ω →* (ZMod 13)ˣ) → Submodule (ZMod 13) V := fun χ =>
      { carrier := {v : V | ∀ a : Ω, ρ a v = (χ a : ZMod 13) • v}
        zero_mem' := fun a => by simp
        add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
        smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm] }
    (⨆ χ : Ω →* (ZMod 13)ˣ, Eig χ) = ⊤ ∧
    (∀ χ : Ω →* (ZMod 13)ˣ, (Eig χ) ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') = ⊥) := by
  intro Eig
  have hchar_sum : ∀ ψ : Ω →* (ZMod 13)ˣ,
      (∑ a : Ω, (ψ a : ZMod 13)) = if ψ = 1 then (Fintype.card Ω : ZMod 13) else 0 := by
    intro ψ
    split_ifs with h1
    · subst h1; simp
    · obtain ⟨b, hb⟩ : ∃ b : Ω, ψ b ≠ 1 := by
        by_contra hall; push Not at hall; exact h1 (MonoidHom.ext hall)
      have hmul : (ψ b : ZMod 13) * ∑ a : Ω, (ψ a : ZMod 13) = ∑ a : Ω, (ψ a : ZMod 13) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
        simp [map_mul]
      have hne : (ψ b : ZMod 13) - 1 ≠ 0 := fun h => hb (Units.ext (sub_eq_zero.mp h))
      have h0 : ((ψ b : ZMod 13) - 1) * ∑ a : Ω, (ψ a : ZMod 13) = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left hne
  have hΩ_pg : IsPGroup 3 Ω := fun a => ⟨1, by simpa using hΩ_exp a⟩
  obtain ⟨kΩ, hkΩ⟩ := hΩ_pg.exists_card_eq
  have hΩ_ne0 : (Fintype.card Ω : ZMod 13) ≠ 0 := by
    intro h0
    have hd : 13 ∣ Fintype.card Ω := (ZMod.natCast_eq_zero_iff _ 13).mp h0
    rw [← Nat.card_eq_fintype_card, hkΩ] at hd
    have := (Nat.prime_iff.mp (by decide : Nat.Prime 13)).dvd_of_dvd_pow hd
    have h13 : Nat.Prime 13 := by decide
    have := h13.dvd_of_dvd_pow hd
    omega
  let P : (Ω →* (ZMod 13)ˣ) → V →ₗ[ZMod 13] V := fun χ =>
    (Fintype.card Ω : ZMod 13)⁻¹ • ∑ a : Ω, ((χ a)⁻¹ : ZMod 13) • (ρ a).toLinearMap
  have hP_mem : ∀ χ v, P χ v ∈ Eig χ := fun χ v b => by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm (χ b : ZMod 13)]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
    change ((χ a : ZMod 13)⁻¹) • ρ b (ρ a v) =
      (χ b : ZMod 13) • (((χ (b * a) : ZMod 13)⁻¹) • ρ (b * a) v)
    have hmul : ρ b (ρ a v) = ρ (b * a) v := by rw [map_mul]; rfl
    rw [hmul, smul_smul, map_mul χ, Units.val_mul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (χ b).ne_zero, one_mul]
  have hP_on_eig : ∀ χ χ' v, v ∈ Eig χ' → P χ v = if χ' = χ then v else 0 := fun χ χ' v hv => by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]
    have hu_inv : ∀ u : (ZMod 13)ˣ, ((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) = (u : ZMod 13)⁻¹ := fun u =>
      eq_inv_of_mul_eq_one_left (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have hterm : ∀ a : Ω, ((χ a : ZMod 13)⁻¹) • ρ a v = (((χ' * χ⁻¹) a : (ZMod 13)ˣ) : ZMod 13) • v := fun a => by
      rw [hv a, smul_smul, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, hu_inv, mul_comm]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_smul]
    rw [hchar_sum (χ' * χ⁻¹)]
    have hiff : χ' * χ⁻¹ = 1 ↔ χ' = χ := by
      constructor
      · intro h; refine MonoidHom.ext fun a => ?_
        have ha : (χ' * χ⁻¹) a = (1 : Ω →* (ZMod 13)ˣ) a := congrArg (fun f => f a) h
        simpa [mul_inv_eq_one] using ha
      · rintro rfl; exact MonoidHom.ext fun a => by simp
    by_cases heq : χ' = χ
    · subst heq
      have h1 : χ' * χ'⁻¹ = 1 := hiff.mpr rfl
      rw [h1]; simp [smul_smul, inv_mul_cancel₀ hΩ_ne0]
    · have hne : χ' * χ⁻¹ ≠ 1 := fun h => heq (hiff.mp h)
      simp [hne, heq]
  have hindep : ∀ χ, (Eig χ) ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') = ⊥ := by
    intro χ
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    have hP0 : ∀ w ∈ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ'), P χ w = 0 := by
      intro w hw
      have hle : (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') ≤ LinearMap.ker (P χ) :=
        iSup_le fun χ' => iSup_le fun hne => fun u hu => by
          rw [LinearMap.mem_ker, hP_on_eig χ χ' u hu, ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact LinearMap.mem_ker.mp (hle hw)
    have h1 := hP_on_eig χ χ v hv1
    simp only [↓reduceIte] at h1
    rw [Submodule.mem_bot, ← h1, hP0 v hv2]
  have hspan : (⨆ χ : Ω →* (ZMod 13)ˣ, Eig χ) = ⊤ := by
    suffices hgen : ∀ (n : ℕ) (A : Type u) [CommGroup A] [Fintype A], Fintype.card A = n →
        (∀ a : A, a ^ 3 = 1) → ∀ (φ : A →* (V ≃ₗ[ZMod 13] V)),
        (⨆ χ : A →* (ZMod 13)ˣ,
          ({ carrier := {v : V | ∀ a : A, φ a v = (χ a : ZMod 13) • v}
             zero_mem' := fun a => by simp
             add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
             smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm] } : Submodule (ZMod 13) V)) = ⊤ by
      exact hgen (Fintype.card Ω) Ω rfl hΩ_exp ρ
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A _ _ hn hA_exp φ
      by_cases hn1 : n ≤ 1
      · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        rw [eq_top_iff]; intro v _
        refine Submodule.mem_iSup_of_mem (1 : A →* (ZMod 13)ˣ) fun a => ?_
        rw [Subsingleton.elim a 1, map_one, map_one]; simp
      ·
        have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨a0, ha0_ne1⟩ := exists_ne (1 : A)
        let : Module (ZMod 3) (Additive A) := elemAbelianModule hA_exp
        let U0 : Submodule (ZMod 3) (Additive A) := Submodule.span (ZMod 3) {Additive.ofMul a0}
        obtain ⟨Bsub, hBcompl⟩ := Submodule.exists_isCompl U0
        let B : Subgroup A :=
          { carrier := {b : A | Additive.ofMul b ∈ Bsub}
            one_mem' := Bsub.zero_mem
            mul_mem' := fun ha hb => Bsub.add_mem ha hb
            inv_mem' := fun ha => Bsub.neg_mem ha }
        have hB_exp : ∀ b : B, b ^ 3 = 1 := fun b => Subtype.ext (hA_exp b.1)
        have ha0_notB : a0 ∉ B := fun hB => by
          have h0 : Additive.ofMul a0 ∈ U0 ⊓ Bsub := ⟨Submodule.subset_span rfl, hB⟩
          rw [hBcompl.inf_eq_bot, Submodule.mem_bot] at h0
          exact ha0_ne1 h0
        have hB_card_lt : Fintype.card B < n := by
          rw [← hn]
          have hlt : B < ⊤ := lt_of_le_of_ne le_top fun htop => ha0_notB (by rw [htop]; trivial)
          have hle : Nat.card B ≤ Nat.card A := Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
          have hne : Nat.card B ≠ Nat.card A := fun hc => hlt.ne (Subgroup.eq_top_of_card_eq B hc)
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle hne; omega
        have hA_decomp : ∀ a : A, ∃ (k : ZMod 3) (b : B), a = a0 ^ k.val * b.1 := by
          intro a
          have htop : Additive.ofMul a ∈ U0 ⊔ Bsub := by rw [hBcompl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp htop with ⟨u, hu, b, hb, hab⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨k, rfl⟩
          refine ⟨k, ⟨Additive.toMul b, hb⟩, ?_⟩
          exact (congrArg Additive.toMul hab).symm
        -- Apply IH to `B`:
        have hB_span := ih (Fintype.card B) hB_card_lt B rfl hB_exp (φ.comp B.subtype)
        have ha0_3 : ∀ v : V, φ a0 (φ a0 (φ a0 v)) = v := fun v => by
          have h1 : (φ a0) ((φ a0) ((φ a0) v)) = φ (a0 ^ 3) v := by
            rw [show a0 ^ 3 = a0 * (a0 * a0) by rw [pow_succ, pow_succ, pow_one, mul_assoc],
              map_mul, map_mul]; rfl
          rw [h1, hA_exp a0, map_one]; rfl
        obtain ⟨h3sup, _, _, _⟩ := three_eigenspace_decomp_ZMod13 (φ a0) ha0_3
        have hext_char : ∀ (ψ : B →* (ZMod 13)ˣ) (c : (ZMod 13)ˣ), c ^ 3 = 1 →
            ∃ χ : A →* (ZMod 13)ˣ, χ a0 = c ∧ ∀ b : B, χ b.1 = ψ b := by
          intro ψ c hc3
          have huniq_decomp : ∀ (k1 k2 : ZMod 3) (b1 b2 : B),
              a0 ^ k1.val * b1.1 = a0 ^ k2.val * b2.1 → k1 = k2 ∧ b1 = b2 := by
            intro k1 k2 b1 b2 heq
            have hadd : k1 • Additive.ofMul a0 + Additive.ofMul b1.1 = k2 • Additive.ofMul a0 + Additive.ofMul b2.1 :=
              congrArg Additive.ofMul heq
            have hdiff : (k1 - k2) • Additive.ofMul a0 = Additive.ofMul b2.1 - Additive.ofMul b1.1 := by
              rw [sub_smul]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hadd, add_comm])
            have hinf : (k1 - k2) • Additive.ofMul a0 ∈ U0 ⊓ Bsub :=
              ⟨U0.smul_mem _ (Submodule.subset_span rfl), hdiff.symm ▸ Bsub.sub_mem b2.2 b1.2⟩
            rw [hBcompl.inf_eq_bot, Submodule.mem_bot] at hinf
            have hk_eq : k1 = k2 := by
              have h0 := (smul_eq_zero.mp hinf).resolve_right (fun h => ha0_ne1 h)
              exact sub_eq_zero.mp h0
            subst hk_eq
            exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩
          let χfun : A → (ZMod 13)ˣ := fun a =>
            c ^ (hA_decomp a).choose.val * ψ (hA_decomp a).choose_spec.choose
          have hχ_eval : ∀ (k : ZMod 3) (b : B), χfun (a0 ^ k.val * b.1) = c ^ k.val * ψ b := by
            intro k b
            have hspec := (hA_decomp (a0 ^ k.val * b.1)).choose_spec.choose_spec
            obtain ⟨hk, hb⟩ := huniq_decomp _ _ _ _ hspec.symm
            dsimp [χfun]
            congr 1
            · rw [hk]
            · rw [hb]
          have hc_mod : ∀ n : ℕ, c ^ (n % 3) = c ^ n := fun n => by
            have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
            conv_rhs => rw [hdiv, pow_add, pow_mul, hc3, one_pow, one_mul]
          refine ⟨{ toFun := χfun
                    map_one' := by
                      have h := hχ_eval 0 1
                      simpa using h
                    map_mul' := fun x y => by
                      obtain ⟨kx, bx, rfl⟩ := hA_decomp x
                      obtain ⟨ky, by_, rfl⟩ := hA_decomp y
                      have hmul : a0 ^ kx.val * bx.1 * (a0 ^ ky.val * by_.1) =
                          a0 ^ (kx + ky).val * (bx * by_).1 := by
                        rw [ZMod.val_add]
                        have hpow_mod : a0 ^ ((kx.val + ky.val) % 3) = a0 ^ (kx.val + ky.val) := by
                          have hdiv := (Nat.div_add_mod (kx.val + ky.val) 3).symm
                          conv_rhs => rw [hdiv, pow_add, pow_mul, hA_exp a0, one_pow, one_mul]
                        rw [hpow_mod, pow_add]; change _ = a0 ^ kx.val * a0 ^ ky.val * (bx.1 * by_.1)
                        rw [mul_assoc (a0 ^ kx.val), mul_left_comm bx.1 (a0 ^ ky.val) by_.1, ← mul_assoc]
                      rw [hmul, hχ_eval, hχ_eval, hχ_eval, map_mul, ZMod.val_add, hc_mod, pow_add]
                      ac_rfl }, ?_, ?_⟩
          · have h := hχ_eval 1 1; simpa [ZMod.val_one] using h
          · intro b; have h := hχ_eval 0 b; simpa using h
        rw [eq_top_iff]; intro v _
        have hvB : v ∈ (⊤ : Submodule (ZMod 13) V) := trivial
        rw [← hB_span] at hvB
        have hstep_B : ∀ (ψ : B →* (ZMod 13)ˣ),
            ({ carrier := {v : V | ∀ b : B, φ b.1 v = (ψ b : ZMod 13) • v}
               zero_mem' := fun b => by simp
               add_mem' := fun hu hv b => by rw [map_add, hu b, hv b, smul_add]
               smul_mem' := fun c v hv b => by rw [map_smul, hv b, smul_comm] } : Submodule (ZMod 13) V) ≤
            (⨆ χ : A →* (ZMod 13)ˣ,
              ({ carrier := {v : V | ∀ a : A, φ a v = (χ a : ZMod 13) • v}
                 zero_mem' := fun a => by simp
                 add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
                 smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm] } : Submodule (ZMod 13) V)) := by
          intro ψ w hw
          have hcomm_a0 : ∀ (b : B) (u : V), φ b.1 (φ a0 u) = φ a0 (φ b.1 u) := fun b u => by
            have h1 : φ b.1 (φ a0 u) = φ (b.1 * a0) u := by rw [map_mul]; rfl
            have h2 : φ a0 (φ b.1 u) = φ (a0 * b.1) u := by rw [map_mul]; rfl
            rw [h1, h2, mul_comm]
          let w1 : V := (9 : ZMod 13) • (w + φ a0 w + φ a0 (φ a0 w))
          let w3 : V := (9 : ZMod 13) • (w + (9 : ZMod 13) • φ a0 w + (3 : ZMod 13) • φ a0 (φ a0 w))
          let w9 : V := (9 : ZMod 13) • (w + (3 : ZMod 13) • φ a0 w + (9 : ZMod 13) • φ a0 (φ a0 w))
          have hw_B_of : ∀ (c1 c2 c3 : ZMod 13) (b : B),
              φ b.1 (c1 • w + c2 • φ a0 w + c3 • φ a0 (φ a0 w)) =
                (ψ b : ZMod 13) • (c1 • w + c2 • φ a0 w + c3 • φ a0 (φ a0 w)) := fun c1 c2 c3 b => by
            rw [map_add, map_add, map_smul, map_smul, map_smul, hcomm_a0, hcomm_a0, hcomm_a0,
              hw b, map_smul, map_smul, smul_add, smul_add,
              smul_comm c1, smul_comm c2, smul_comm c3]
          have hw1_B : ∀ b : B, φ b.1 w1 = (ψ b : ZMod 13) • w1 := fun b => by
            dsimp [w1]; rw [map_smul]
            have h := hw_B_of 1 1 1 b; simp only [one_smul] at h
            rw [h, smul_comm]
          have hw3_B : ∀ b : B, φ b.1 w3 = (ψ b : ZMod 13) • w3 := fun b => by
            dsimp [w3]; rw [map_smul]
            have h := hw_B_of 1 9 3 b; simp only [one_smul] at h
            rw [h, smul_comm]
          have hw9_B : ∀ b : B, φ b.1 w9 = (ψ b : ZMod 13) • w9 := fun b => by
            dsimp [w9]; rw [map_smul]
            have h := hw_B_of 1 3 9 b; simp only [one_smul] at h
            rw [h, smul_comm]
          have hw1_a0 : φ a0 w1 = (1 : ZMod 13) • w1 := by
            dsimp [w1]; rw [one_smul, map_smul, map_add, map_add, ha0_3 w]; congr 1; abel
          have hw3_a0 : φ a0 w3 = (3 : ZMod 13) • w3 := by
            dsimp [w3]; rw [map_smul, map_add, map_add, map_smul, map_smul, ha0_3 w, smul_comm (3 : ZMod 13) (9 : ZMod 13)]
            congr 1; rw [smul_add, smul_add, smul_smul, smul_smul]
            have h1 : (3 : ZMod 13) * 9 = 1 := by decide
            have h2 : (3 : ZMod 13) * 3 = 9 := by decide
            rw [h1, h2, one_smul]; abel
          have hw9_a0 : φ a0 w9 = (9 : ZMod 13) • w9 := by
            dsimp [w9]; rw [map_smul, map_add, map_add, map_smul, map_smul, ha0_3 w, smul_comm (9 : ZMod 13) (9 : ZMod 13)]
            congr 1; rw [smul_add, smul_add, smul_smul, smul_smul]
            have h1 : (9 : ZMod 13) * 3 = 1 := by decide
            have h2 : (9 : ZMod 13) * 9 = 3 := by decide
            rw [h1, h2, one_smul]; abel
          have hmem_of : ∀ (u : V) (c : (ZMod 13)ˣ), c ^ 3 = 1 →
              φ a0 u = (c : ZMod 13) • u → (∀ b : B, φ b.1 u = (ψ b : ZMod 13) • u) →
              u ∈ (⨆ χ : A →* (ZMod 13)ˣ,
                ({ carrier := {v : V | ∀ a : A, φ a v = (χ a : ZMod 13) • v}
                   zero_mem' := fun a => by simp
                   add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
                   smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm] } : Submodule (ZMod 13) V)) := by
            intro u c hc3 hua hub
            obtain ⟨χ, hχa0, hχB⟩ := hext_char ψ c hc3
            refine Submodule.mem_iSup_of_mem χ fun a => ?_
            obtain ⟨k, b, rfl⟩ := hA_decomp a
            have hpow : ∀ m : ℕ, φ (a0 ^ m) u = ((c ^ m : (ZMod 13)ˣ) : ZMod 13) • u := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                rw [pow_succ', map_mul, LinearEquiv.mul_apply, ihm, map_smul, hua, smul_smul,
                  pow_succ', Units.val_mul, mul_comm]
            rw [map_mul, LinearEquiv.mul_apply, hub b, map_smul, hpow k.val, smul_smul,
              map_mul, map_pow, hχa0, hχB b, Units.val_mul, mul_comm]
          have hc1 : (1 : (ZMod 13)ˣ) ^ 3 = 1 := by decide
          let u3 : (ZMod 13)ˣ := Units.mkOfMulEqOne 3 9 (by decide)
          let u9 : (ZMod 13)ˣ := Units.mkOfMulEqOne 9 3 (by decide)
          have hc3 : u3 ^ 3 = 1 := by ext; decide
          have hc9 : u9 ^ 3 = 1 := by ext; decide
          have hsum_w : w1 + (w3 + w9) = w := by
            dsimp [w1, w3, w9]; rw [← smul_add, ← smul_add]
            have h3 : (1 : ZMod 13) + 1 + 1 = 3 := by decide
            have h0 : (1 : ZMod 13) + 9 + 3 = 0 := by decide
            have h0' : (1 : ZMod 13) + 3 + 9 = 0 := by decide
            have h93 : (9 : ZMod 13) * 3 = 1 := by decide
            have hcomb : w + φ a0 w + φ a0 (φ a0 w) + (w + (9 : ZMod 13) • φ a0 w + (3 : ZMod 13) • φ a0 (φ a0 w) +
                (w + (3 : ZMod 13) • φ a0 w + (9 : ZMod 13) • φ a0 (φ a0 w))) = (3 : ZMod 13) • w := by
              calc _ = ((1 : ZMod 13) + 1 + 1) • w + ((1 : ZMod 13) + 9 + 3) • φ a0 w +
                    ((1 : ZMod 13) + 3 + 9) • φ a0 (φ a0 w) := by simp only [add_smul, one_smul]; abel
              _ = (3 : ZMod 13) • w := by rw [h3, h0, h0', zero_smul, zero_smul, add_zero, add_zero]
            rw [hcomb, smul_smul, h93, one_smul]
          rw [← hsum_w]
          exact Submodule.add_mem _ (hmem_of w1 1 hc1 hw1_a0 hw1_B)
            (Submodule.add_mem _ (hmem_of w3 u3 hc3 hw3_a0 hw3_B) (hmem_of w9 u9 hc9 hw9_a0 hw9_B))
        exact (iSup_le hstep_B) hvB
  exact ⟨hspan, hindep⟩

/-- Cardinality of a finite direct sum of independent subspaces (by induction on `Finset`). -/
lemma finrank_iSup_eq_sum_of_indep {ι V : Type*} [Fintype ι] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype V]
    (W : ι → Submodule (ZMod p) V)
    (hind : ∀ i : ι, W i ⊓ (⨆ (j : ι) (_ : j ≠ i), W j) = ⊥) :
    ∀ s : Finset ι, Module.finrank (ZMod p) (⨆ i ∈ s, W i : Submodule (ZMod p) V) =
      ∑ i ∈ s, Module.finrank (ZMod p) (W i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, W i) = W a ⊔ (⨆ i ∈ s, W i) := by
      apply le_antisymm
      · refine iSup_le fun i => iSup_le fun hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_sup_left
        · exact le_trans (le_iSup₂_of_le i his le_rfl) le_sup_right
      · refine sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl) ?_
        exact iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl
    have hinf : W a ⊓ (⨆ i ∈ s, W i) = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hva, hvs⟩
      have hle : (⨆ i ∈ s, W i) ≤ (⨆ (j : ι) (_ : j ≠ a), W j) :=
        iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j (fun h => ha (h ▸ hj)) le_rfl
      have hmem : v ∈ W a ⊓ (⨆ (j : ι) (_ : j ≠ a), W j) := ⟨hva, hle hvs⟩
      rwa [hind a] at hmem
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    rw [← hsup, hinf, finrank_bot, add_zero, ih] at hdim
    exact hdim

/-! ## Section 4: Submodule Kernel Quotients, Imprimitive Decomposition, and InvSet Product Bounds -/

/-- Kernel of the restriction of a linear representation `ρ` to a `P`-invariant subspace `U`. -/
def subKer {P V : Type*} [Group P] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    (ρ : P →* (V ≃ₗ[ZMod p] V)) (U : Submodule (ZMod p) V) : Subgroup P where
  carrier := {g : P | ∀ u ∈ U, ρ g u = u}
  one_mem' := fun u _ => by simp
  mul_mem' := fun {a b} ha hb u hu => by
    rw [map_mul, LinearEquiv.mul_apply, hb u hu, ha u hu]
  inv_mem' := fun {a} ha u hu => by
    apply (ρ a).injective
    have hmul : ρ a (ρ a⁻¹ u) = ρ (a * a⁻¹) u := by rw [map_mul]; rfl
    rw [hmul, mul_inv_cancel, map_one, ha u hu]; rfl

lemma subKer_normal {P V : Type*} [Group P] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    (ρ : P →* (V ≃ₗ[ZMod p] V)) (U : Submodule (ZMod p) V)
    (hU : ∀ (g : P) (v : V), v ∈ U → ρ g v ∈ U) : (subKer ρ U).Normal where
  conj_mem := fun n hn g u hu => by
    have h1 : ρ (g * n * g⁻¹) u = ρ g (ρ n (ρ g⁻¹ u)) := by
      rw [map_mul, map_mul]; rfl
    rw [h1, hn (ρ g⁻¹ u) (hU g⁻¹ u hu)]
    have h2 : ρ g (ρ g⁻¹ u) = ρ (g * g⁻¹) u := by rw [map_mul]; rfl
    rw [h2, mul_inv_cancel, map_one]; rfl

/-- Faithful induced representation of `P ⧸ subKer ρ U` on a `P`-invariant subspace `U`. -/
noncomputable def subRep {P V : Type*} [Group P] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    (ρ : P →* (V ≃ₗ[ZMod p] V)) (U : Submodule (ZMod p) V)
    (hU : ∀ (g : P) (v : V), v ∈ U → ρ g v ∈ U) :
    letI : (subKer ρ U).Normal := subKer_normal ρ U hU
    (P ⧸ subKer ρ U) →* (U ≃ₗ[ZMod p] U) :=
  letI : (subKer ρ U).Normal := subKer_normal ρ U hU
  let restrictHom : P →* (U ≃ₗ[ZMod p] U) :=
    { toFun := fun g =>
        { toFun := fun u => ⟨ρ g u.1, hU g u.1 u.2⟩
          invFun := fun u => ⟨ρ g⁻¹ u.1, hU g⁻¹ u.1 u.2⟩
          left_inv := fun u => Subtype.ext (by
            dsimp only
            have h : ρ g⁻¹ (ρ g u.1) = ρ (g⁻¹ * g) u.1 := by rw [map_mul]; rfl
            rw [h, inv_mul_cancel, map_one]; rfl)
          right_inv := fun u => Subtype.ext (by
            dsimp only
            have h : ρ g (ρ g⁻¹ u.1) = ρ (g * g⁻¹) u.1 := by rw [map_mul]; rfl
            rw [h, mul_inv_cancel, map_one]; rfl)
          map_add' := fun u v => Subtype.ext (map_add (ρ g) u.1 v.1)
          map_smul' := fun c u => Subtype.ext (map_smul (ρ g) c u.1) }
      map_one' := by ext u; simp
      map_mul' := fun g1 g2 => by
        ext u; change ρ (g1 * g2) u.1 = ρ g1 (ρ g2 u.1); rw [map_mul]; rfl }
  QuotientGroup.lift (subKer ρ U) restrictHom (fun g hg => by
    ext u; exact hg u.1 u.2)

lemma subRep_apply {P V : Type*} [Group P] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    (ρ : P →* (V ≃ₗ[ZMod p] V)) (U : Submodule (ZMod p) V)
    (hU : ∀ (g : P) (v : V), v ∈ U → ρ g v ∈ U) (g : P) (u : U) :
    let : (subKer ρ U).Normal := subKer_normal ρ U hU
    ((subRep ρ U hU (QuotientGroup.mk' (subKer ρ U) g) u : U) : V) = ρ g u.1 := rfl

lemma subRep_injective {P V : Type*} [Group P] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
    (ρ : P →* (V ≃ₗ[ZMod p] V)) (U : Submodule (ZMod p) V)
    (hU : ∀ (g : P) (v : V), v ∈ U → ρ g v ∈ U) :
    let : (subKer ρ U).Normal := subKer_normal ρ U hU
    Function.Injective (subRep ρ U hU) := by
  let : (subKer ρ U).Normal := subKer_normal ρ U hU
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (subKer ρ U) q
  refine (mk'_eq_one_iff (subKer ρ U) g).mpr fun u hu => ?_
  have h1 := LinearEquiv.congr_fun hq ⟨u, hu⟩
  exact congrArg Subtype.val h1

/-- If a finite group `P` acts fixed-point-freely on `V \ {0}`, then `|P| ∣ |V| - 1`. -/
lemma fpf_card_dvd_card_sub_one {P V : Type*} [Group P] [Fintype P] [AddCommGroup V]
    {p : ℕ} [Module (ZMod p) V] [Fintype V]
    (ρ : P →* (V ≃ₗ[ZMod p] V))
    (hfpf : ∀ (g : P) (v : V), v ≠ 0 → ρ g v = v → g = 1) :
    Fintype.card P ∣ Fintype.card V - 1 := by
  let NZ := {v : V // v ≠ 0}
  have hNZ_card : Fintype.card NZ = Fintype.card V - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun v : V => v = 0)
    have h0 : Fintype.card {v : V // v = 0} = 1 := Fintype.card_unique
    change Fintype.card {v : V // ¬ v = 0} = Fintype.card V - 1
    omega
  let r : NZ → NZ → Prop := fun u v => ∃ g : P, ρ g u.1 = v.1
  have hr_eq : Equivalence r :=
    { refl := fun u => ⟨1, by simp⟩
      symm := fun {u v} ⟨g, hg⟩ => ⟨g⁻¹, by
        have h : ρ g⁻¹ (ρ g u.1) = ρ (g⁻¹ * g) u.1 := by rw [map_mul]; rfl
        rw [← hg, h, inv_mul_cancel, map_one]; rfl⟩
      trans := fun ⟨g1, h1⟩ ⟨g2, h2⟩ => ⟨g2 * g1, by rw [map_mul, LinearEquiv.mul_apply, h1, h2]⟩ }
  let s : Setoid NZ := ⟨r, hr_eq⟩
  let Q := Quotient s
  have hfiber : ∀ q : Q, Fintype.card {u : NZ // Quotient.mk s u = q} = Fintype.card P := by
    intro q
    obtain ⟨u0, rfl⟩ := Quotient.exists_rep q
    let f : P → {u : NZ // Quotient.mk s u = Quotient.mk s u0} := fun g =>
      ⟨⟨ρ g u0.1, fun h0 => u0.2 ((ρ g).injective (by rw [h0, map_zero]))⟩,
        Quotient.sound ⟨g⁻¹, by
          have h : ρ g⁻¹ (ρ g u0.1) = ρ (g⁻¹ * g) u0.1 := by rw [map_mul]; rfl
          rw [h, inv_mul_cancel, map_one]; rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro g1 g2 h
        have h1 : ρ g1 u0.1 = ρ g2 u0.1 := congrArg (fun x => x.1.1) h
        have h2 : ρ (g2⁻¹ * g1) u0.1 = u0.1 := by
          rw [map_mul, LinearEquiv.mul_apply, h1]
          have h3 : ρ g2⁻¹ (ρ g2 u0.1) = ρ (g2⁻¹ * g2) u0.1 := by rw [map_mul]; rfl
          rw [h3, inv_mul_cancel, map_one]; rfl
        have h3 := hfpf (g2⁻¹ * g1) u0.1 u0.2 h2
        exact inv_mul_eq_one.mp h3 |>.symm
      · rintro ⟨v, hv⟩
        obtain ⟨g, hg⟩ := Quotient.exact hv
        refine ⟨g⁻¹, Subtype.ext (Subtype.ext ?_)⟩
        dsimp only [f]
        have h : ρ g⁻¹ (ρ g v.1) = ρ (g⁻¹ * g) v.1 := by rw [map_mul]; rfl
        rw [← hg, h, inv_mul_cancel, map_one]; rfl
    exact (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
  let e : NZ ≃ Σ q : Q, {u : NZ // Quotient.mk s u = q} :=
    { toFun := fun u => ⟨Quotient.mk s u, ⟨u, rfl⟩⟩
      invFun := fun ⟨_, u⟩ => u.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨q, ⟨u, hu⟩⟩ => by subst hu; rfl }
  have hcard := Fintype.card_congr e
  rw [hNZ_card, Fintype.card_sigma] at hcard
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  exact ⟨Fintype.card Q, by rw [hcard, mul_comm]⟩

/-- Simultaneous eigenspace of `Ω ≤ P` for a character `χ : Ω →* (ZMod 13)ˣ`. -/
def eigSubmodule {P V : Type*} [Group P] [AddCommGroup V] [Module (ZMod 13) V]
    (ρ : P →* (V ≃ₗ[ZMod 13] V)) (Ω : Subgroup P) (χ : Ω →* (ZMod 13)ˣ) : Submodule (ZMod 13) V where
  carrier := {v : V | ∀ a : Ω, ρ a.1 v = (χ a : ZMod 13) • v}
  zero_mem' := fun a => by simp
  add_mem' := fun hu hv a => by rw [map_add, hu a, hv a, smul_add]
  smul_mem' := fun c v hv a => by rw [map_smul, hv a, smul_comm]

/-- Nonzero eigenspace support `Χ` of `Ω ≤ P` in `V`. -/
noncomputable def eigSupport {P V : Type*} [Group P] [Fintype P] [AddCommGroup V]
    [Module (ZMod 13) V] (ρ : P →* (V ≃ₗ[ZMod 13] V)) (Ω : Subgroup P) :
    Finset (Ω →* (ZMod 13)ˣ) :=
  Finset.univ.filter (fun χ => eigSubmodule ρ Ω χ ≠ ⊥)

/-- Conjugation action of `P` on characters `Ω →* (ZMod 13)ˣ` for `Ω ⊴ P`. -/
def eigConjAct {P : Type*} [Group P] (Ω : Subgroup P) [hΩ_norm : Ω.Normal]
    (g : P) (χ : Ω →* (ZMod 13)ˣ) : Ω →* (ZMod 13)ˣ where
  toFun a := χ ⟨g⁻¹ * a.1 * g, by have h := hΩ_norm.conj_mem a.1 a.2 g⁻¹; rwa [inv_inv] at h⟩
  map_one' := by
    have h1 : (⟨g⁻¹ * (1 : Ω).1 * g, by
        have h := hΩ_norm.conj_mem (1 : Ω).1 (1 : Ω).2 g⁻¹; rwa [inv_inv] at h⟩ : Ω) = 1 :=
      Subtype.ext (by change g⁻¹ * 1 * g = 1; group)
    exact (congrArg χ h1).trans (map_one χ)
  map_mul' a b := by
    have h2 : (⟨g⁻¹ * (a * b).1 * g, by
        have h := hΩ_norm.conj_mem (a * b).1 (a * b).2 g⁻¹; rwa [inv_inv] at h⟩ : Ω) =
      ⟨g⁻¹ * a.1 * g, by have h := hΩ_norm.conj_mem a.1 a.2 g⁻¹; rwa [inv_inv] at h⟩ *
      ⟨g⁻¹ * b.1 * g, by have h := hΩ_norm.conj_mem b.1 b.2 g⁻¹; rwa [inv_inv] at h⟩ :=
      Subtype.ext (by change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group)
    exact (congrArg χ h2).trans (map_mul χ _ _)

/-- Shared imprimitive decomposition of an irreducible `P`-module over `𝔽_13` with respect to
a normal elementary abelian `3`-subgroup `Ω ⊴ P` of cardinality `> 3`. -/
lemma imprimitive_decomp_of_noncyclic_elem3_normal {P V : Type*} [Group P] [Fintype P]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hP : IsPGroup 3 P) (ρ : P →* (V ≃ₗ[ZMod 13] V)) (hfaith : Function.Injective ρ)
    (hirred : ∀ U : Submodule (ZMod 13) V, (∀ g : P, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hV_nt : ∃ v : V, v ≠ 0)
    (Ω : Subgroup P) [hΩ_norm : Ω.Normal]
    (hΩ_comm : ∀ a ∈ Ω, ∀ b ∈ Ω, a * b = b * a)
    (hΩ_exp : ∀ a ∈ Ω, a ^ 3 = 1)
    (hΩ_gt3 : 3 < Fintype.card Ω) :
    (∀ χ : Ω →* (ZMod 13)ˣ,
      eigSubmodule ρ Ω χ ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), eigSubmodule ρ Ω χ') = ⊥) ∧
    (⨆ χ ∈ eigSupport ρ Ω, eigSubmodule ρ Ω χ) = ⊤ ∧
    (∀ (g : P) (χ : Ω →* (ZMod 13)ˣ) (v : V),
      v ∈ eigSubmodule ρ Ω χ → ρ g v ∈ eigSubmodule ρ Ω (eigConjAct Ω g χ)) ∧
    (∀ (g : P) (χ : Ω →* (ZMod 13)ˣ), χ ∈ eigSupport ρ Ω → eigConjAct Ω g χ ∈ eigSupport ρ Ω) ∧
    (∀ (g1 g2 : P) (χ : Ω →* (ZMod 13)ˣ), eigConjAct Ω (g1 * g2) χ = eigConjAct Ω g1 (eigConjAct Ω g2 χ)) ∧
    (∀ χ : Ω →* (ZMod 13)ˣ, eigConjAct Ω 1 χ = χ) ∧
    (∀ χ1 ∈ eigSupport ρ Ω, ∀ χ2 ∈ eigSupport ρ Ω, ∃ g : P, eigConjAct Ω g χ1 = χ2) ∧
    (∃ a : ℕ, 1 ≤ a ∧ (eigSupport ρ Ω).card = 3 ^ a) ∧
    (∀ χ ∈ eigSupport ρ Ω, Module.finrank (ZMod 13) V =
        (eigSupport ρ Ω).card * Module.finrank (ZMod 13) (eigSubmodule ρ Ω χ) ∧
      1 ≤ Module.finrank (ZMod 13) (eigSubmodule ρ Ω χ)) := by
  let Eig := eigSubmodule ρ Ω
  let Χ := eigSupport ρ Ω
  let act := eigConjAct Ω
  let : CommGroup Ω :=
    { (inferInstance : Group Ω) with
      mul_comm := fun a b => Subtype.ext (hΩ_comm a.1 a.2 b.1 b.2) }
  have hΩ_exp' : ∀ a : Ω, a ^ 3 = 1 := fun a => Subtype.ext (hΩ_exp a.1 a.2)
  obtain ⟨hspan_all, hindep⟩ := simultaneous_eigenspace_decomp_elem3 hΩ_exp' (ρ.comp Ω.subtype)
  change (⨆ χ : Ω →* (ZMod 13)ˣ, Eig χ) = ⊤ at hspan_all
  change ∀ χ : Ω →* (ZMod 13)ˣ, Eig χ ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') = ⊥ at hindep
  have hspan_Χ : (⨆ χ ∈ Χ, Eig χ) = ⊤ := by
    rw [← hspan_all]
    apply le_antisymm
    · exact iSup_le fun χ => iSup_le fun _ => le_iSup (fun χ' => Eig χ') χ
    · refine iSup_le fun χ => ?_
      by_cases hbot : Eig χ = ⊥
      · rw [hbot]; exact bot_le
      · exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hbot⟩) le_rfl
  have hact_map : ∀ (g : P) (χ : Ω →* (ZMod 13)ˣ) (v : V), v ∈ Eig χ → ρ g v ∈ Eig (act g χ) := by
    intro g χ v hv a
    have hconj : a.1 * g = g * (g⁻¹ * a.1 * g) := by group
    have h1 : ρ a.1 (ρ g v) = ρ (a.1 * g) v := by rw [map_mul]; rfl
    have h2 : ρ (g * (g⁻¹ * a.1 * g)) v = ρ g (ρ (g⁻¹ * a.1 * g) v) := by rw [map_mul]; rfl
    rw [h1, hconj, h2]
    let a' : Ω := ⟨g⁻¹ * a.1 * g, by have h := hΩ_norm.conj_mem a.1 a.2 g⁻¹; rwa [inv_inv] at h⟩
    have ha' : ρ a'.1 v = (χ a' : ZMod 13) • v := hv a'
    change ρ g (ρ a'.1 v) = (χ a' : ZMod 13) • ρ g v
    rw [ha', map_smul]
  have hact_mul : ∀ (g1 g2 : P) (χ : Ω →* (ZMod 13)ˣ), act (g1 * g2) χ = act g1 (act g2 χ) := by
    intro g1 g2 χ; refine MonoidHom.ext fun a => congrArg χ (Subtype.ext ?_)
    change (g1 * g2)⁻¹ * a.1 * (g1 * g2) = g2⁻¹ * (g1⁻¹ * a.1 * g1) * g2; group
  have hact_one : ∀ χ : Ω →* (ZMod 13)ˣ, act 1 χ = χ := by
    intro χ; refine MonoidHom.ext fun a => congrArg χ (Subtype.ext ?_)
    change 1⁻¹ * a.1 * 1 = a.1; group
  have hact_Χ : ∀ (g : P) (χ : Ω →* (ZMod 13)ˣ), χ ∈ Χ → act g χ ∈ Χ := by
    intro g χ hχ
    have hne : Eig χ ≠ ⊥ := (Finset.mem_filter.mp hχ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot => hne ?_⟩
    rw [eq_bot_iff]; intro v hv
    have hmem : ρ g v ∈ Eig (act g χ) := hact_map g χ v hv
    change ρ g v ∈ eigSubmodule ρ Ω (act g χ) at hmem
    rw [hbot, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]; exact (ρ g).injective (by rw [hmem, map_zero])
  have hΧ_ne : Χ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hspan_Χ
    have hbot : (⨆ χ ∈ (∅ : Finset (Ω →* (ZMod 13)ˣ)), Eig χ) = ⊥ := by simp
    rw [hbot] at hspan_Χ
    rcases hV_nt with ⟨v, hv0⟩
    have hv_bot : v ∈ (⊥ : Submodule (ZMod 13) V) := by rw [hspan_Χ]; trivial
    rw [Submodule.mem_bot] at hv_bot
    exact hv0 hv_bot
  have htrans : ∀ χ1 ∈ Χ, ∀ χ2 ∈ Χ, ∃ g : P, act g χ1 = χ2 := by
    intro χ1 hχ1 χ2 hχ2
    let U : Submodule (ZMod 13) V := ⨆ g : P, Eig (act g χ1)
    have hU_inv : ∀ (h : P) (v : V), v ∈ U → ρ h v ∈ U := by
      intro h v hv
      have hle : U ≤ Submodule.comap (ρ h).toLinearMap U :=
        iSup_le fun g => fun u hu => by
          change ρ h u ∈ U
          exact Submodule.mem_iSup_of_mem (h * g) (by rw [hact_mul]; exact hact_map h _ u hu)
      exact hle hv
    have hU_ne : U ≠ ⊥ := fun hbot => (Finset.mem_filter.mp hχ1).2 (by
      rw [eq_bot_iff]; intro v hv
      have : v ∈ U := Submodule.mem_iSup_of_mem 1 (by rw [hact_one]; exact hv)
      rwa [hbot] at this)
    have hU_top : U = ⊤ := (hirred U hU_inv).resolve_left hU_ne
    by_contra hnot
    push Not at hnot
    have hle : U ≤ ⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ2), Eig χ' :=
      iSup_le fun g => le_iSup₂_of_le (act g χ1) (hnot g) le_rfl
    have hbot2 : Eig χ2 = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hvU : v ∈ U := by rw [hU_top]; trivial
      have hmem : v ∈ Eig χ2 ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ2), Eig χ') := ⟨hv, hle hvU⟩
      rwa [hindep χ2] at hmem
    exact (Finset.mem_filter.mp hχ2).2 hbot2
  -- Prove `Χ.card = 3 ^ a` with `a ≥ 1`:
  obtain ⟨χ0, hχ0⟩ := hΧ_ne
  let S : Subgroup P :=
    { carrier := {g : P | act g χ0 = χ0}
      one_mem' := hact_one χ0
      mul_mem' := fun {a b} ha hb => by change act (a * b) χ0 = χ0; rw [hact_mul, hb, ha]
      inv_mem' := fun {a} ha => by
        change act a⁻¹ χ0 = χ0
        calc act a⁻¹ χ0 = act a⁻¹ (act a χ0) := by rw [ha]
        _ = act (a⁻¹ * a) χ0 := (hact_mul a⁻¹ a χ0).symm
        _ = χ0 := by rw [inv_mul_cancel, hact_one] }
  have hΧ_dvd : Χ.card ∣ Fintype.card P := by
    let f : P ⧸ S → Χ := Quotient.lift (fun g => ⟨act g χ0, hact_Χ g χ0 hχ0⟩) (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ S := (QuotientGroup.leftRel_apply (s := S)).mp hab
      apply Subtype.ext
      calc act a χ0 = act a (act (a⁻¹ * b) χ0) := by rw [hmem]
      _ = act (a * (a⁻¹ * b)) χ0 := (hact_mul a (a⁻¹ * b) χ0).symm
      _ = act b χ0 := by rw [mul_inv_cancel_left])
    have hbij : Function.Bijective f := by
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        obtain ⟨b, rfl⟩ := Quotient.exists_rep y
        have heq : act a χ0 = act b χ0 := congrArg Subtype.val hxy
        apply Quotient.sound
        change QuotientGroup.leftRel S a b
        rw [QuotientGroup.leftRel_apply (s := S)]
        change act (a⁻¹ * b) χ0 = χ0
        rw [hact_mul, ← heq, ← hact_mul, inv_mul_cancel, hact_one]
      · rintro ⟨χ, hχ⟩
        obtain ⟨g, hg⟩ := htrans χ0 hχ0 χ hχ
        exact ⟨Quotient.mk'' g, Subtype.ext hg⟩
    have hcard_eq : Fintype.card (P ⧸ S) = Χ.card := by
      rw [Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_coe]
    have hlag : Nat.card (P ⧸ S) * Nat.card S = Nat.card P := S.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq] at hlag
    exact ⟨Fintype.card S, hlag.symm⟩
  obtain ⟨kP, hkP⟩ := hP.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hkP
  rw [hkP] at hΧ_dvd
  obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hΧ_dvd
  have ha_ge1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha_eq
    have hΧ_sing : Χ = {χ0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hχ0, fun χ hχ => by
      by_contra hne
      have h2 : 2 ≤ Χ.card := Finset.one_lt_card.mpr ⟨χ0, hχ0, χ, hχ, fun h => hne h.symm⟩
      omega⟩
    have hEig0_top : Eig χ0 = ⊤ := by
      rw [← hspan_Χ, hΧ_sing]; simp
    have hχ0_inj : Function.Injective χ0 := by
      intro a1 a2 h
      apply Subtype.ext; apply hfaith; ext v
      have hv0 : v ∈ Eig χ0 := by rw [hEig0_top]; trivial
      rw [hv0 a1, hv0 a2, h]
    let C3 := {c : (ZMod 13)ˣ // c ^ 3 = 1}
    let f3 : Ω → C3 := fun x => ⟨χ0 x, by rw [← map_pow, hΩ_exp' x, map_one]⟩
    have hf3_inj : Function.Injective f3 := fun x1 x2 h => hχ0_inj (congrArg Subtype.val h)
    have hle3 : Fintype.card Ω ≤ Fintype.card C3 := Fintype.card_le_of_injective f3 hf3_inj
    have hC3_card : Fintype.card C3 = 3 := by decide
    omega
  have hdim_eq : ∀ χ1 ∈ Χ, ∀ χ2 ∈ Χ, Module.finrank (ZMod 13) (Eig χ1) = Module.finrank (ZMod 13) (Eig χ2) := by
    intro χ1 hχ1 χ2 hχ2
    obtain ⟨g, rfl⟩ := htrans χ1 hχ1 χ2 hχ2
    have hinv_map : ∀ v ∈ Eig (act g χ1), ρ g⁻¹ v ∈ Eig χ1 := fun v hv => by
      have h1 := hact_map g⁻¹ (act g χ1) v hv
      rwa [← hact_mul, inv_mul_cancel, hact_one] at h1
    let e : Eig χ1 ≃ₗ[ZMod 13] Eig (act g χ1) :=
      { toFun := fun v => ⟨ρ g v.1, hact_map g χ1 v.1 v.2⟩
        invFun := fun v => ⟨ρ g⁻¹ v.1, hinv_map v.1 v.2⟩
        left_inv := fun v => Subtype.ext (by
          dsimp only
          have h : ρ g⁻¹ (ρ g v.1) = ρ (g⁻¹ * g) v.1 := by rw [map_mul]; rfl
          rw [h, inv_mul_cancel, map_one]; rfl)
        right_inv := fun v => Subtype.ext (by
          dsimp only
          have h : ρ g (ρ g⁻¹ v.1) = ρ (g * g⁻¹) v.1 := by rw [map_mul]; rfl
          rw [h, mul_inv_cancel, map_one]; rfl)
        map_add' := fun u v => Subtype.ext (map_add (ρ g) u.1 v.1)
        map_smul' := fun c v => Subtype.ext (map_smul (ρ g) c v.1) }
    exact e.finrank_eq
  have hdim_all : ∀ χ ∈ Χ, Module.finrank (ZMod 13) V = Χ.card * Module.finrank (ZMod 13) (Eig χ) ∧
      1 ≤ Module.finrank (ZMod 13) (Eig χ) := by
    intro χ hχ
    have hsum := finrank_iSup_eq_sum_of_indep Eig hindep Χ
    rw [hspan_Χ, finrank_top] at hsum
    have hconst : ∑ χ' ∈ Χ, Module.finrank (ZMod 13) (Eig χ') = Χ.card * Module.finrank (ZMod 13) (Eig χ) := by
      rw [Finset.sum_congr rfl (fun χ' hχ' => hdim_eq χ' hχ' χ hχ), Finset.sum_const, smul_eq_mul]
    have hpos : 1 ≤ Module.finrank (ZMod 13) (Eig χ) := by
      apply finrank_pos_of_nontrivial (p := 13)
      have hne : Eig χ ≠ ⊥ := (Finset.mem_filter.mp hχ).2
      by_contra hall; push Not at hall
      exact hne ((Submodule.eq_bot_iff _).mpr fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩))
    exact ⟨hsum.trans hconst, hpos⟩
  exact ⟨hindep, hspan_Χ, hact_map, hact_Χ, hact_mul, hact_one, htrans, ⟨a, ha_ge1, ha_eq⟩, hdim_all⟩

/-- Direct injection bound on `|invSet σ|` across any family of `σ`-invariant normal subgroups
with trivial intersection (`⨅ i ∈ s, N i = ⊥`). -/
lemma card_invSet_le_prod_quotients {K ι : Type*} [Group K] [Fintype K]
    (σ : MulAut K) (s : Finset ι)
    (N : ι → Subgroup K) [∀ i, (N i).Normal]
    (hinf : (⨅ i ∈ s, N i) = ⊥)
    (σQ : ∀ i : ι, MulAut (K ⧸ N i))
    (hσQ : ∀ i ∈ s, ∀ k : K, σQ i (QuotientGroup.mk' (N i) k) = QuotientGroup.mk' (N i) (σ k)) :
    (invSet σ).card ≤ ∏ i ∈ s, (invSet (σQ i)).card := by
  let f : invSet σ → (∀ i : s, invSet (σQ i.1)) := fun ⟨k, hk⟩ i =>
    ⟨QuotientGroup.mk' (N i.1) k, by
      have hσk : σ k = k⁻¹ := (Finset.mem_filter.mp hk).2
      rw [invSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hσQ i.1 i.2 k, hσk, map_inv]⟩
  have hf_inj : Function.Injective f := by
    intro ⟨k1, _⟩ ⟨k2, _⟩ h
    apply Subtype.ext
    have hmem : k1⁻¹ * k2 ∈ (⨅ i ∈ s, N i) := by
      rw [Subgroup.mem_iInf]
      intro i; rw [Subgroup.mem_iInf]; intro hi
      have hq : QuotientGroup.mk' (N i) k1 = QuotientGroup.mk' (N i) k2 :=
        congrArg Subtype.val (congrFun h ⟨i, hi⟩)
      exact (QuotientGroup.eq (s := N i)).mp hq
    rw [hinf, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_pi] at hle
  simp only [Fintype.card_coe] at hle
  rwa [Finset.prod_coe_sort s (fun i => (invSet (σQ i)).card)] at hle

/-- If `K` has odd order, `σ² = 1`, and `K1 ⊴ K` satisfies `K1 ⊓ σ(K1) = ⊥`, then
`(invSet σ).card ≤ |K ⧸ K1|`. -/
lemma card_invSet_le_card_quotient_of_swapped_kernels {K : Type*} [Group K] [Fintype K]
    (hodd : Odd (Fintype.card K)) (σ : MulAut K) (hσ2 : ∀ k : K, σ (σ k) = k)
    (K1 : Subgroup K) [hK1 : K1.Normal]
    (hinf : K1 ⊓ K1.map σ.toMonoidHom = ⊥) :
    (invSet σ).card ≤ Fintype.card (K ⧸ K1) := by
  let K2 : Subgroup K := K1.map σ.toMonoidHom
  have hK2_norm : K2.Normal :=
    { conj_mem := fun n hn g => by
        rcases hn with ⟨a, ha, rfl⟩
        refine ⟨σ g * a * (σ g)⁻¹, hK1.conj_mem a ha (σ g), ?_⟩
        change σ (σ g * a * (σ g)⁻¹) = g * σ a * g⁻¹
        rw [map_mul, map_mul, map_inv, hσ2] }
  have hcomm : ∀ a ∈ K1, ∀ b ∈ K2, a * b = b * a := by
    intro a ha b hb
    have hc : a * b * a⁻¹ * b⁻¹ ∈ K1 ⊓ K2 := by
      refine ⟨?_, ?_⟩
      · have h1 : b * a⁻¹ * b⁻¹ ∈ K1 := hK1.conj_mem a⁻¹ (K1.inv_mem ha) b
        simpa [mul_assoc] using K1.mul_mem ha h1
      · have h2 : a * b * a⁻¹ ∈ K2 := hK2_norm.conj_mem b hb a
        exact K2.mul_mem h2 (K2.inv_mem hb)
    rw [hinf, Subgroup.mem_bot] at hc
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [hc, one_mul]
  let f : K1 → fixSubgroup σ := fun a =>
    ⟨a.1 * σ a.1, by
      change σ (a.1 * σ a.1) = a.1 * σ a.1
      rw [map_mul, hσ2, hcomm a.1 a.2 (σ a.1) ⟨a.1, a.2, rfl⟩]⟩
  have hf_inj : Function.Injective f := by
    intro a b h
    have heq : a.1 * σ a.1 = b.1 * σ b.1 := congrArg Subtype.val h
    have hmem : b.1⁻¹ * a.1 ∈ K1 ⊓ K2 := by
      refine ⟨K1.mul_mem (K1.inv_mem b.2) a.2, ?_⟩
      have h2 : b.1⁻¹ * a.1 = σ (b.1 * a.1⁻¹) := by
        rw [map_mul, map_inv]
        calc b.1⁻¹ * a.1 = b.1⁻¹ * (a.1 * σ a.1) * (σ a.1)⁻¹ := by group
        _ = b.1⁻¹ * (b.1 * σ b.1) * (σ a.1)⁻¹ := by rw [heq]
        _ = σ b.1 * (σ a.1)⁻¹ := by group
      rw [h2]; exact ⟨b.1 * a.1⁻¹, K1.mul_mem b.2 (K1.inv_mem a.2), rfl⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    exact Subtype.ext (inv_mul_eq_one.mp hmem).symm
  have hle_fix : Fintype.card K1 ≤ Fintype.card (fixSubgroup σ) :=
    Fintype.card_le_of_injective f hf_inj
  have hprod := card_invSet_mul_card_fixSubgroup hodd σ hσ2
  have hlag : Nat.card (K ⧸ K1) * Nat.card K1 = Nat.card K := K1.index_mul_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  have hmul_le : (invSet σ).card * Fintype.card K1 ≤ Fintype.card (K ⧸ K1) * Fintype.card K1 := by
    calc (invSet σ).card * Fintype.card K1
        ≤ (invSet σ).card * Fintype.card (fixSubgroup σ) := Nat.mul_le_mul_left _ hle_fix
    _ = Fintype.card K := hprod
    _ = Fintype.card (K ⧸ K1) * Fintype.card K1 := hlag.symm
  exact Nat.le_of_mul_le_mul_right hmul_le Fintype.card_pos

/-! ## Section 5: Regular Orbits of `3`-Groups and Scalars -/

/-- **Regular orbits over `𝔽_13`**:
Every finite `3`-group `P` acting faithfully on a nonzero finite `𝔽_13`-vector space `V`
(`d = finrank V ≥ 1`) has at least `4 * |P|` nonzero regular vectors. -/
theorem p3_regular_orbits_on_F13.{u, v} :
    ∀ (d : ℕ) (P : Type u) [Group P] [Fintype P] (V : Type v) [AddCommGroup V]
      [Module (ZMod 13) V] [Fintype V],
      Module.finrank (ZMod 13) V = d → 1 ≤ d →
      IsPGroup 3 P → ∀ (ρ : P →* (V ≃ₗ[ZMod 13] V)), Function.Injective ρ →
      4 * Fintype.card P ≤
        (Finset.univ.filter (fun v : V => v ≠ 0 ∧ ∀ g : P, ρ g v = v → g = 1)).card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P _ _ V _ _ _ hd hd_pos hP ρ hfaith
    let Reg : Finset V := Finset.univ.filter (fun v : V => v ≠ 0 ∧ ∀ g : P, ρ g v = v → g = 1)
    change 4 * Fintype.card P ≤ Reg.card
    -- Case 0: `|P| = 1`:
    by_cases hP1 : Fintype.card P ≤ 1
    · have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hP1
      have hReg_eq : Reg = Finset.univ.filter (fun v : V => v ≠ 0) := by
        ext v; simp [Reg, Subsingleton.elim _ (1 : P)]
      have hcardV : Fintype.card V = 13 ^ d := by rw [card_eq_prime_pow_finrank (p := 13), hd]
      have hcard_reg : Reg.card = 13 ^ d - 1 := by
        rw [hReg_eq, card_filter_ne_zero, hcardV]
      have h13 : 13 ≤ 13 ^ d := calc 13 = 13 ^ 1 := (pow_one 13).symm
        _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
      omega
    -- `13 ∤ |P|` since `P` is a `3`-group:
    obtain ⟨kP, hkP⟩ := hP.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hkP
    have hP_cop13 : ¬ (13 ∣ Fintype.card P) := by
      rw [hkP]; intro h13
      have := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13; omega
    have hV_nt : ∃ v : V, v ≠ 0 := by
      have hcardV : 1 < Fintype.card V := by
        rw [card_eq_prime_pow_finrank (p := 13), hd]
        calc 1 < 13 := by omega
        _ = 13 ^ 1 := (pow_one 13).symm
        _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcardV
      exact exists_ne 0
    -- Case 1: Reducible `V`:
    by_cases hred : ∃ U : Submodule (ZMod 13) V, (∀ g : P, ∀ v ∈ U, ρ g v ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤
    · rcases hred with ⟨U, hU_inv, hU_ne_bot, hU_ne_top⟩
      obtain ⟨W, hW_inv, hUW_sup, hUW_inf⟩ := maschke_complement hP_cop13 ρ U hU_inv
      have hdim_add : Module.finrank (ZMod 13) U + Module.finrank (ZMod 13) W = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U W
        rw [hUW_sup, hUW_inf, finrank_top, finrank_bot, add_zero, hd] at h; exact h.symm
      have hU_pos : 1 ≤ Module.finrank (ZMod 13) U := by
        apply finrank_pos_of_nontrivial (p := 13)
        by_contra hall; push Not at hall
        exact hU_ne_bot ((Submodule.eq_bot_iff _).mpr fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩))
      have hW_pos : 1 ≤ Module.finrank (ZMod 13) W := by
        apply finrank_pos_of_nontrivial (p := 13)
        by_contra hall; push Not at hall
        have hW_bot : W = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩)
        rw [hW_bot, sup_bot_eq] at hUW_sup; exact hU_ne_top hUW_sup
      let K1 := subKer ρ U; let K2 := subKer ρ W
      let : K1.Normal := subKer_normal ρ U hU_inv
      let : K2.Normal := subKer_normal ρ W hW_inv
      have hP1_pg : IsPGroup 3 (P ⧸ K1) := hP.to_quotient K1
      have hP2_pg : IsPGroup 3 (P ⧸ K2) := hP.to_quotient K2
      have ih1 := ih (Module.finrank (ZMod 13) U) (by omega) (P ⧸ K1) U rfl hU_pos hP1_pg
        (subRep ρ U hU_inv) (subRep_injective ρ U hU_inv)
      have ih2 := ih (Module.finrank (ZMod 13) W) (by omega) (P ⧸ K2) W rfl hW_pos hP2_pg
        (subRep ρ W hW_inv) (subRep_injective ρ W hW_inv)
      -- `K1 ⊓ K2 = ⊥` ⇒ `|P| ≤ |P ⧸ K1| * |P ⧸ K2|`:
      have hK_inf : K1 ⊓ K2 = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]; intro g ⟨hg1, hg2⟩
        apply hfaith; ext v
        have hv_top : v ∈ U ⊔ W := by rw [hUW_sup]; trivial
        rcases Submodule.mem_sup.mp hv_top with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, hg1 u hu, hg2 w hw, map_one]; rfl
      have hP_le_prod : Fintype.card P ≤ Fintype.card (P ⧸ K1) * Fintype.card (P ⧸ K2) := by
        let φ : P → (P ⧸ K1) × (P ⧸ K2) := fun g => (QuotientGroup.mk' K1 g, QuotientGroup.mk' K2 g)
        have hφ_inj : Function.Injective φ := fun g1 g2 h => by
          have h1 : g1⁻¹ * g2 ∈ K1 := (QuotientGroup.eq (s := K1)).mp (congrArg Prod.fst h)
          have h2 : g1⁻¹ * g2 ∈ K2 := (QuotientGroup.eq (s := K2)).mp (congrArg Prod.snd h)
          have hb : g1⁻¹ * g2 ∈ K1 ⊓ K2 := ⟨h1, h2⟩
          rw [hK_inf, Subgroup.mem_bot] at hb
          exact inv_mul_eq_one.mp hb
        simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj
      -- Map `Reg1 × Reg2 ↪ Reg` via `(u, w) ↦ u.1 + w.1`:
      let Reg1 := Finset.univ.filter (fun u : U => u ≠ 0 ∧ ∀ q : P ⧸ K1, subRep ρ U hU_inv q u = u → q = 1)
      let Reg2 := Finset.univ.filter (fun w : W => w ≠ 0 ∧ ∀ q : P ⧸ K2, subRep ρ W hW_inv q w = w → q = 1)
      let addMap : Reg1 × Reg2 → Reg := fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ =>
        ⟨u.1 + w.1, by
          rcases (Finset.mem_filter.mp hu).2 with ⟨hu0, hureg⟩
          rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwreg⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro hsum0
            have hmem : u.1 ∈ U ⊓ W := ⟨u.2, by
              have : u.1 = -w.1 := eq_neg_of_add_eq_zero_left hsum0
              rw [this]; exact W.neg_mem w.2⟩
            rw [hUW_inf, Submodule.mem_bot] at hmem
            exact hu0 (Subtype.ext hmem)
          · intro g hfix
            rw [map_add] at hfix
            have hdiff : ρ g u.1 - u.1 = w.1 - ρ g w.1 := by
              calc ρ g u.1 - u.1 = (ρ g u.1 + ρ g w.1) - u.1 - ρ g w.1 := by abel
              _ = (u.1 + w.1) - u.1 - ρ g w.1 := by rw [hfix]
              _ = w.1 - ρ g w.1 := by abel
            have hmem : ρ g u.1 - u.1 ∈ U ⊓ W :=
              ⟨U.sub_mem (hU_inv g u.1 u.2) u.2, hdiff.symm ▸ W.sub_mem w.2 (hW_inv g w.1 w.2)⟩
            rw [hUW_inf, Submodule.mem_bot] at hmem
            have hgu : ρ g u.1 = u.1 := sub_eq_zero.mp hmem
            have hgw : ρ g w.1 = w.1 := (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
            have hq1 : QuotientGroup.mk' K1 g = 1 :=
              hureg (QuotientGroup.mk' K1 g) (Subtype.ext (by rw [subRep_apply]; exact hgu))
            have hq2 : QuotientGroup.mk' K2 g = 1 :=
              hwreg (QuotientGroup.mk' K2 g) (Subtype.ext (by rw [subRep_apply]; exact hgw))
            have hg1 : g ∈ K1 := (mk'_eq_one_iff K1 g).mp hq1
            have hg2 : g ∈ K2 := (mk'_eq_one_iff K2 g).mp hq2
            have hb : g ∈ K1 ⊓ K2 := ⟨hg1, hg2⟩
            rwa [hK_inf, Subgroup.mem_bot] at hb⟩
      have hadd_inj : Function.Injective addMap := by
        rintro ⟨⟨u1, _⟩, ⟨w1, _⟩⟩ ⟨⟨u2, _⟩, ⟨w2, _⟩⟩ h
        have heq : u1.1 + w1.1 = u2.1 + w2.1 := congrArg Subtype.val h
        have hdiff : u1.1 - u2.1 = w2.1 - w1.1 := by
          calc u1.1 - u2.1 = (u1.1 + w1.1) - u2.1 - w1.1 := by abel
          _ = (u2.1 + w2.1) - u2.1 - w1.1 := by rw [heq]
          _ = w2.1 - w1.1 := by abel
        have hmem : u1.1 - u2.1 ∈ U ⊓ W :=
          ⟨U.sub_mem u1.2 u2.2, hdiff.symm ▸ W.sub_mem w2.2 w1.2⟩
        rw [hUW_inf, Submodule.mem_bot] at hmem
        have hu : u1 = u2 := Subtype.ext (sub_eq_zero.mp hmem)
        have hw : w1 = w2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
        exact Prod.ext (Subtype.ext hu) (Subtype.ext hw)
      have hcard_le := Fintype.card_le_of_injective addMap hadd_inj
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard_le
      have ih1' : 4 * Fintype.card (P ⧸ K1) ≤ Reg1.card :=
        ih1.trans_eq (congrArg Finset.card (by ext u; simp [Reg1]))
      have ih2' : 4 * Fintype.card (P ⧸ K2) ≤ Reg2.card :=
        ih2.trans_eq (congrArg Finset.card (by ext w; simp [Reg2]))
      calc 4 * Fintype.card P
          ≤ 16 * (Fintype.card (P ⧸ K1) * Fintype.card (P ⧸ K2)) := by
            have := Nat.mul_le_mul_left 4 hP_le_prod; omega
      _ = (4 * Fintype.card (P ⧸ K1)) * (4 * Fintype.card (P ⧸ K2)) := by ring
      _ ≤ Reg1.card * Reg2.card := Nat.mul_le_mul ih1' ih2'
      _ ≤ Reg.card := hcard_le
    -- Irreducible `V`:
    have hirred : ∀ U : Submodule (ZMod 13) V, (∀ g : P, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
      intro U hU; by_contra h; push Not at h; exact hred ⟨U, hU, h.1, h.2⟩
    -- Apply `noncyclic_abelian_normal_of_odd_pgroup` with `σ = 1`:
    rcases noncyclic_abelian_normal_of_odd_pgroup (p := 3) (by decide) hP 1 (fun _ => rfl) with
      ⟨g0, hg0_top⟩ | ⟨A, hA_norm, _, hA_comm, E, hEA, hE_card, hE_exp⟩
    ·
      have hP_comm : ∀ x y : P, x * y = y * x := by
        intro x y
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hg0_top]; trivial : x ∈ Subgroup.zpowers g0) with ⟨mx, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hg0_top]; trivial : y ∈ Subgroup.zpowers g0) with ⟨my, rfl⟩
        rw [← zpow_add, add_comm, zpow_add]
      have hfpf : ∀ (g : P) (v : V), v ≠ 0 → ρ g v = v → g = 1 := by
        intro g v hv0 hgv
        let FixG : Submodule (ZMod 13) V := LinearMap.ker ((ρ g).toLinearMap - LinearMap.id)
        have hFix_inv : ∀ (h : P) (u : V), u ∈ FixG → ρ h u ∈ FixG := fun h u hu => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
          change ρ g u = u at hu
          change ρ g (ρ h u) = ρ h u
          have h1 : ρ g (ρ h u) = ρ (g * h) u := by rw [map_mul]; rfl
          have h2 : ρ h (ρ g u) = ρ (h * g) u := by rw [map_mul]; rfl
          rw [h1, hP_comm g h, ← h2, hu]
        have hFix_ne : FixG ≠ ⊥ := fun hbot => hv0 (by
          have hv_mem : v ∈ FixG := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact hgv
          rw [hbot, Submodule.mem_bot] at hv_mem; exact hv_mem)
        have hFix_top : FixG = ⊤ := (hirred FixG hFix_inv).resolve_left hFix_ne
        apply hfaith; ext u
        have hu : u ∈ FixG := by rw [hFix_top]; trivial
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu
        change ρ g u = (ρ 1) u; rw [map_one]; exact hu
      have hReg_eq : Reg = Finset.univ.filter (fun v : V => v ≠ 0) := by
        ext v; simp only [Reg, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact fun hv0 g hg => hfpf g v hv0 hg
      have hcardV : Fintype.card V = 13 ^ d := by rw [card_eq_prime_pow_finrank (p := 13), hd]
      have hcard_reg : Reg.card = 13 ^ d - 1 := by
        rw [hReg_eq, card_filter_ne_zero, hcardV]
      rw [hcard_reg, hkP]
      by_cases hk1 : kP ≤ 1
      · have h3le : 3 ^ kP ≤ 3 := calc 3 ^ kP ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) hk1
          _ = 3 := pow_one 3
        have h13 : 13 ≤ 13 ^ d := calc 13 = 13 ^ 1 := (pow_one 13).symm
          _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
        omega
      ·
        have hdvd := fpf_card_dvd_card_sub_one ρ hfpf
        rw [hkP, hcardV] at hdvd
        have h13_ne : 13 ^ d - 1 ≠ 0 := by
          have : 13 ≤ 13 ^ d := calc 13 = 13 ^ 1 := (pow_one 13).symm
            _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
          omega
        have hkP_le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h13_ne).mp hdvd
        have hv3 := v3_13pow_sub_one_le hd_pos
        have hv3_d : kP - 1 ≤ d.factorization 3 := by omega
        have hd_ge : 3 ^ (kP - 1) ≤ d := by
          have h3dvd : 3 ^ (kP - 1) ∣ d :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr hv3_d
          exact Nat.le_of_dvd (by omega) h3dvd
        have hpow_ineq : ∀ e : ℕ, 2 ≤ e → 4 * 3 ^ e + 1 ≤ 13 ^ (3 ^ (e - 1)) := by
          intro e; induction e with
          | zero => omega
          | succ e ihe =>
            intro he
            by_cases he2 : e + 1 = 2
            · rw [he2]; decide
            · have he_ge2 : 2 ≤ e := by omega
              have ih_e := ihe he_ge2
              have hsub : e + 1 - 1 = (e - 1) + 1 := by omega
              conv_rhs => rw [hsub, pow_succ, pow_mul]
              have hcube : ∀ m : ℕ, 2 ≤ m → 3 * m ≤ m ^ 3 := fun m hm => by
                calc 3 * m ≤ 4 * m := by omega
                _ = 2 * 2 * m := by ring
                _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul hm hm) le_rfl
                _ = m ^ 3 := by ring
              calc 4 * 3 ^ (e + 1) + 1 ≤ 3 * (4 * 3 ^ e + 1) := by rw [pow_succ]; omega
              _ ≤ (4 * 3 ^ e + 1) ^ 3 := hcube _ (by
                    have : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by omega); omega)
              _ ≤ (13 ^ (3 ^ (e - 1))) ^ 3 := Nat.pow_le_pow_left ih_e 3
        have hineq := hpow_ineq kP (by omega)
        have hmono := Nat.pow_le_pow_right (n := 13) (by omega) hd_ge
        omega
    ·
      let : A.Normal := hA_norm
      let Ω : Subgroup P :=
        { carrier := {x : P | x ∈ A ∧ x ^ 3 = 1}
          one_mem' := ⟨A.one_mem, one_pow 3⟩
          mul_mem' := fun {a b} ⟨haA, ha3⟩ ⟨hbA, hb3⟩ =>
            ⟨A.mul_mem haA hbA, by rw [(show Commute a b from hA_comm a haA b hbA).mul_pow 3, ha3, hb3, one_mul]⟩
          inv_mem' := fun {a} ⟨haA, ha3⟩ =>
            ⟨A.inv_mem haA, by rw [inv_pow, ha3, inv_one]⟩ }
      have hΩ_norm : Ω.Normal :=
        { conj_mem := fun n ⟨hnA, hn3⟩ g =>
            ⟨hA_norm.conj_mem n hnA g, by rw [conj_pow, hn3, mul_one, mul_inv_cancel]⟩ }
      have hΩ_comm : ∀ a ∈ Ω, ∀ b ∈ Ω, a * b = b * a := fun a ha b hb => hA_comm a ha.1 b hb.1
      have hΩ_exp : ∀ a ∈ Ω, a ^ 3 = 1 := fun _ ha => ha.2
      have hE_le_Ω : E ≤ Ω := fun x hx => ⟨hEA hx, hE_exp x hx⟩
      have hΩ_gt3 : 3 < Fintype.card Ω := by
        let emb : E → Ω := fun x => ⟨x.1, hE_le_Ω x.2⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Subtype.ext (show a.1 = b.1 from congrArg (fun z : Ω => z.1) h)
        have hle : Fintype.card E ≤ Fintype.card Ω := Fintype.card_le_of_injective emb hemb_inj
        omega
      obtain ⟨hindep, hspan_Χ, hact_map, hact_Χ, hact_mul, hact_one, htrans, ⟨a, ha_ge1, hΧ_card⟩, hdim_all⟩ :=
        imprimitive_decomp_of_noncyclic_elem3_normal hP ρ hfaith hirred hV_nt Ω hΩ_comm hΩ_exp hΩ_gt3
      let Eig := eigSubmodule ρ Ω
      let Χ := eigSupport ρ Ω
      let act := eigConjAct Ω
      change ∀ χ, Eig χ ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') = ⊥ at hindep
      change (⨆ χ ∈ Χ, Eig χ) = ⊤ at hspan_Χ
      change ∀ g χ v, v ∈ Eig χ → ρ g v ∈ Eig (act g χ) at hact_map
      change ∀ g χ, χ ∈ Χ → act g χ ∈ Χ at hact_Χ
      change ∀ g1 g2 χ, act (g1 * g2) χ = act g1 (act g2 χ) at hact_mul
      change ∀ χ, act 1 χ = χ at hact_one
      change ∀ χ1 ∈ Χ, ∀ χ2 ∈ Χ, ∃ g : P, act g χ1 = χ2 at htrans
      change Χ.card = 3 ^ a at hΧ_card
      change ∀ χ ∈ Χ, Module.finrank (ZMod 13) V = Χ.card * Module.finrank (ZMod 13) (Eig χ) ∧
        1 ≤ Module.finrank (ZMod 13) (Eig χ) at hdim_all
      have hΧ_pos : 0 < Χ.card := by
        rw [hΧ_card]; exact Nat.pow_pos (by omega)
      obtain ⟨χ0, hχ0⟩ := Finset.card_pos.mp hΧ_pos
      let Stab : Subgroup P :=
        { carrier := {g : P | act g χ0 = χ0}
          one_mem' := hact_one χ0
          mul_mem' := fun {g1 g2} h1 h2 => by change act (g1 * g2) χ0 = χ0; rw [hact_mul, h2, h1]
          inv_mem' := fun {g1} h1 => by
            change act g1⁻¹ χ0 = χ0
            calc act g1⁻¹ χ0 = act g1⁻¹ (act g1 χ0) := by rw [h1]
            _ = act (g1⁻¹ * g1) χ0 := (hact_mul g1⁻¹ g1 χ0).symm
            _ = χ0 := by rw [inv_mul_cancel, hact_one] }
      have hStab_ne_top : Stab ≠ ⊤ := by
        intro htop
        have h3 : 3 ≤ Χ.card := by
          rw [hΧ_card]; calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha_ge1
        obtain ⟨χ1, hχ1, hne1⟩ : ∃ χ1 ∈ Χ, χ1 ≠ χ0 := by
          obtain ⟨χ1, hχ1, χ2, hχ2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Χ.card)
          by_cases h1 : χ1 = χ0
          · exact ⟨χ2, hχ2, fun h => h12 (h1.trans h.symm)⟩
          · exact ⟨χ1, hχ1, h1⟩
        obtain ⟨g, hg⟩ := htrans χ0 hχ0 χ1 hχ1
        have hgS : g ∈ Stab := by rw [htop]; trivial
        exact hne1 (hg.symm.trans hgS)
      let Cand : Finset (Subgroup P) := Finset.univ.filter (fun H : Subgroup P => Stab ≤ H ∧ H ≠ ⊤)
      have hStab_Cand : Stab ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hStab_ne_top⟩
      obtain ⟨M, hMC, hM_max⟩ := Finset.exists_max_image Cand (fun H => Fintype.card H) ⟨Stab, hStab_Cand⟩
      rcases (Finset.mem_filter.mp hMC).2 with ⟨hStab_M, hM_ne_top⟩
      have hM_norm : M.Normal := by
        have hlt := lt_normalizer_of_isPGroup hP (H := M) hM_ne_top
        have hnorm_top : Subgroup.normalizer (M : Set P) = ⊤ := by
          by_contra hne
          have hmem : Subgroup.normalizer (M : Set P) ∈ Cand :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hStab_M Subgroup.le_normalizer, hne⟩
          have hle := hM_max (Subgroup.normalizer (M : Set P)) hmem
          have hcard_lt : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set P)) := by
            let embN : M → Subgroup.normalizer (M : Set P) := fun x => ⟨x.1, Subgroup.le_normalizer x.2⟩
            have h1 : Nat.card M ≤ Nat.card (Subgroup.normalizer (M : Set P)) :=
              Nat.card_le_card_of_injective embN (fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun z => z.1) h))
            have hne_card : Nat.card M ≠ Nat.card (Subgroup.normalizer (M : Set P)) := fun hc => by
              have heq := Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer hc.ge
              exact hlt.ne heq
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 hne_card; omega
          omega
        exact Subgroup.normalizer_eq_top_iff.mp hnorm_top
      have hPM_card : Fintype.card (P ⧸ M) = 3 := by
        have hPM_pg : IsPGroup 3 (P ⧸ M) := hP.to_quotient M
        obtain ⟨r, hr⟩ := hPM_pg.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hr
        have hr_pos : 1 ≤ r := by
          by_contra h0; have hr0 : r = 0 := by omega
          rw [hr0, pow_zero] at hr
          have hlag : Nat.card (P ⧸ M) * Nat.card M = Nat.card P := M.index_mul_card
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hr, one_mul] at hlag
          exact hM_ne_top (Subgroup.eq_top_of_card_eq M (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact hlag))
        have hr1 : r = 1 := by
          by_contra hne1
          have hr2 : 2 ≤ r := by omega
          have hZ := inf_center_ne_bot_of_isPGroup hPM_pg (N := ⊤) (by
            intro hbot
            have h1 : Fintype.card (P ⧸ M) = 1 := by
              rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, hbot, Subgroup.card_bot]
            rw [hr] at h1
            have : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
            omega)
          rw [top_inf_eq] at hZ
          obtain ⟨q0, hq0_Z, hq0_ne1⟩ : ∃ q0 : P ⧸ M, q0 ∈ Subgroup.center (P ⧸ M) ∧ q0 ≠ 1 := by
            by_contra hall; push Not at hall
            exact hZ ((Subgroup.eq_bot_iff_forall _).mpr hall)
          obtain ⟨s, hs⟩ := hPM_pg q0
          have hs_pos : 1 ≤ s := by
            by_contra h0; have hs0 : s = 0 := by omega
            rw [hs0, pow_zero, pow_one] at hs; exact hq0_ne1 hs
          have hord_dvd : orderOf q0 ∣ 3 ^ s := orderOf_dvd_of_pow_eq_one hs
          obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd
          have ht_pos : 1 ≤ t := by
            by_contra h0; have ht0 : t = 0 := by omega
            rw [ht0, pow_zero] at ht; exact hq0_ne1 (orderOf_eq_one_iff.mp ht)
          let q3 : P ⧸ M := q0 ^ (3 ^ (t - 1))
          have hq3_ord : orderOf q3 = 3 := by
            dsimp [q3]
            rw [orderOf_pow' q0 (by positivity), ht,
              Nat.gcd_eq_right (Nat.pow_dvd_pow 3 (by omega : t - 1 ≤ t))]
            have : 3 ^ t = 3 ^ (t - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel ht_pos]
            rw [this, Nat.mul_div_cancel_left _ (by positivity)]
          let Hbar : Subgroup (P ⧸ M) := Subgroup.zpowers q3
          have hHbar_card : Fintype.card Hbar = 3 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hq3_ord]
          let H : Subgroup P := Hbar.comap (QuotientGroup.mk' M)
          have hM_le_H : M ≤ H := fun m hm => by
            change QuotientGroup.mk' M m ∈ Hbar
            rw [(mk'_eq_one_iff M m).mpr hm]; exact Hbar.one_mem
          have hH_ne_top : H ≠ ⊤ := by
            intro htop
            have hHbar_top : Hbar = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
              have : g ∈ H := by rw [htop]; trivial
              exact this
            have hcard_eq : Fintype.card Hbar = Fintype.card (P ⧸ M) := by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hHbar_top, Subgroup.card_top]
            rw [hHbar_card, hr] at hcard_eq
            have : 9 ≤ 3 ^ r := calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr2
            omega
          have hH_gt_M : Fintype.card M < Fintype.card H := by
            obtain ⟨x3, hx3⟩ := QuotientGroup.mk'_surjective M q3
            have hx3_H : x3 ∈ H := by change QuotientGroup.mk' M x3 ∈ Hbar; rw [hx3]; exact Subgroup.mem_zpowers q3
            have hx3_notM : x3 ∉ M := fun hm => by
              have h1 := (mk'_eq_one_iff M x3).mpr hm
              rw [hx3] at h1; rw [h1, orderOf_one] at hq3_ord; omega
            have hlt : M < H := lt_of_le_of_ne hM_le_H fun heq => hx3_notM (heq ▸ hx3_H)
            let embH : M → H := fun x => ⟨x.1, hM_le_H x.2⟩
            have hle : Nat.card M ≤ Nat.card H :=
              Nat.card_le_card_of_injective embH (fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun z => z.1) h))
            have hne : Nat.card M ≠ Nat.card H := fun hc => hlt.ne (Subgroup.eq_of_le_of_card_ge hM_le_H hc.ge)
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle hne; omega
          have hHC : H ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hStab_M hM_le_H, hH_ne_top⟩
          have := hM_max H hHC; omega
        rw [hr, hr1, pow_one]
      obtain ⟨x, hx_notM⟩ : ∃ x : P, x ∉ M := by
        by_contra hall; push Not at hall
        exact hM_ne_top (eq_top_iff.mpr fun g _ => hall g)
      have hx_ord3 : orderOf (QuotientGroup.mk' M x) = 3 := by
        have hdvd : orderOf (QuotientGroup.mk' M x) ∣ 3 := by
          rw [← hPM_card]; exact orderOf_dvd_card
        have hne1 : QuotientGroup.mk' M x ≠ 1 := fun h => hx_notM ((mk'_eq_one_iff M x).mp h)
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact absurd (orderOf_eq_one_iff.mp h1) hne1
        · exact h3
      have hx3_M : x ^ 3 ∈ M := by
        rw [← mk'_eq_one_iff M (x ^ 3), map_pow, ← hx_ord3, pow_orderOf_eq_one]
      have hcosets : ∀ g : P, (∃ m : M, g = m.1) ∨ (∃ m : M, g = x * m.1) ∨ (∃ m : M, g = x ^ 2 * m.1) := by
        intro g
        let q := QuotientGroup.mk' M x
        have hzp : Subgroup.zpowers q = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, hx_ord3, Nat.card_eq_fintype_card, hPM_card])
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hzp]; trivial : QuotientGroup.mk' M g ∈ Subgroup.zpowers q) with ⟨t, ht⟩
        have ht_mod : q ^ ((t % 3).toNat) = QuotientGroup.mk' M g := by
          have h1 : t = 3 * (t / 3) + t % 3 := (Int.mul_ediv_add_emod t 3).symm
          have hnn : 0 ≤ t % 3 := Int.emod_nonneg t (by omega)
          rw [← ht]
          conv_rhs => rw [h1, zpow_add, zpow_mul, show q ^ (3 : ℤ) = 1 by
            rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← hx_ord3, pow_orderOf_eq_one],
            one_zpow, one_mul, ← Int.toNat_of_nonneg hnn, zpow_natCast]
        have hlt3 : (t % 3).toNat < 3 := by
          have h1 := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < 3); omega
        interval_cases r : (t % 3).toNat
        · left
          rw [pow_zero] at ht_mod
          have hgM : g ∈ M := (mk'_eq_one_iff M g).mp ht_mod.symm
          exact ⟨⟨g, hgM⟩, rfl⟩
        · right; left
          rw [pow_one] at ht_mod
          have hm : x⁻¹ * g ∈ M := (QuotientGroup.eq (s := M)).mp ht_mod
          exact ⟨⟨x⁻¹ * g, hm⟩, by group⟩
        · right; right
          have hm : (x ^ 2)⁻¹ * g ∈ M := (QuotientGroup.eq (s := M)).mp (by
            simpa [q, map_pow] using ht_mod)
          exact ⟨⟨(x ^ 2)⁻¹ * g, hm⟩, by group⟩
      -- Split `Χ` into 3 disjoint `M`-orbits `Χ0, Χ1, Χ2`:
      let Χ0 : Finset (Ω →* (ZMod 13)ˣ) := Χ.filter (fun χ => ∃ m : M, act m.1 χ0 = χ)
      let Χ1 : Finset (Ω →* (ZMod 13)ˣ) := Χ.filter (fun χ => ∃ m : M, act (x * m.1) χ0 = χ)
      let Χ2 : Finset (Ω →* (ZMod 13)ˣ) := Χ.filter (fun χ => ∃ m : M, act (x ^ 2 * m.1) χ0 = χ)
      have hΧ_disj : ∀ (k1 k2 : Fin 3) (m1 m2 : M),
          act (x ^ k1.val * m1.1) χ0 = act (x ^ k2.val * m2.1) χ0 → k1 = k2 := by
        intro k1 k2 m1 m2 heq
        have hmemS : (x ^ k2.val * m2.1)⁻¹ * (x ^ k1.val * m1.1) ∈ Stab := by
          change act ((x ^ k2.val * m2.1)⁻¹ * (x ^ k1.val * m1.1)) χ0 = χ0
          rw [hact_mul, heq, ← hact_mul, inv_mul_cancel, hact_one]
        have hmemM : (x ^ k2.val * m2.1)⁻¹ * (x ^ k1.val * m1.1) ∈ M := hStab_M hmemS
        have hqeq : QuotientGroup.mk' M (x ^ k2.val * m2.1) = QuotientGroup.mk' M (x ^ k1.val * m1.1) :=
          (QuotientGroup.eq (s := M)).mpr hmemM
        rw [map_mul, map_mul, (mk'_eq_one_iff M m2.1).mpr m2.2, (mk'_eq_one_iff M m1.1).mpr m1.2,
          mul_one, mul_one, map_pow, map_pow] at hqeq
        have hmod := pow_inj_mod.mp hqeq
        rw [hx_ord3, Nat.mod_eq_of_lt k2.2, Nat.mod_eq_of_lt k1.2] at hmod
        exact Fin.ext hmod.symm
      let W0 : Submodule (ZMod 13) V := ⨆ χ ∈ Χ0, Eig χ
      let W1 : Submodule (ZMod 13) V := ⨆ χ ∈ Χ1, Eig χ
      let W2 : Submodule (ZMod 13) V := ⨆ χ ∈ Χ2, Eig χ
      have hW0_M : ∀ (m : M) (v : V), v ∈ W0 → ρ m.1 v ∈ W0 := by
        intro m v hv
        have hle : W0 ≤ Submodule.comap (ρ m.1).toLinearMap W0 :=
          iSup_le fun χ => iSup_le fun hχ => fun u hu => by
            rcases (Finset.mem_filter.mp hχ).2 with ⟨m', hm'⟩
            have hχ' : act m.1 χ ∈ Χ0 := Finset.mem_filter.mpr
              ⟨hact_Χ m.1 χ (Finset.mem_filter.mp hχ).1, ⟨m * m', by rw [← hm', ← hact_mul]; rfl⟩⟩
            exact Submodule.mem_iSup_of_mem (act m.1 χ) (Submodule.mem_iSup_of_mem hχ' (hact_map m.1 χ u hu))
        exact hle hv
      have hW1_eq : W1 = W0.map (ρ x).toLinearMap := by
        apply le_antisymm
        · refine iSup_le fun χ => iSup_le fun hχ => fun u hu => ?_
          rcases (Finset.mem_filter.mp hχ).2 with ⟨m', hm'⟩
          have hmem0 : ρ x⁻¹ u ∈ Eig (act m'.1 χ0) := by
            have h1 := hact_map x⁻¹ χ u hu
            rw [← hm', ← hact_mul, inv_mul_cancel_left] at h1; exact h1
          have hχ0' : act m'.1 χ0 ∈ Χ0 := Finset.mem_filter.mpr ⟨hact_Χ m'.1 χ0 hχ0, ⟨m', rfl⟩⟩
          exact ⟨ρ x⁻¹ u, Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ0' hmem0), by
            change ρ x (ρ x⁻¹ u) = u
            have h : ρ x (ρ x⁻¹ u) = ρ (x * x⁻¹) u := by rw [map_mul]; rfl
            rw [h, mul_inv_cancel, map_one]; rfl⟩
        · rintro _ ⟨u, hu, rfl⟩
          have hle : W0 ≤ Submodule.comap (ρ x).toLinearMap W1 :=
            iSup_le fun χ => iSup_le fun hχ => fun w hw => by
              rcases (Finset.mem_filter.mp hχ).2 with ⟨m', hm'⟩
              have hχ1' : act x χ ∈ Χ1 := Finset.mem_filter.mpr
                ⟨hact_Χ x χ (Finset.mem_filter.mp hχ).1, ⟨m', by rw [← hm', ← hact_mul]⟩⟩
              exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ1' (hact_map x χ w hw))
          exact hle hu
      have hW2_eq : W2 = W0.map (ρ (x ^ 2)).toLinearMap := by
        apply le_antisymm
        · refine iSup_le fun χ => iSup_le fun hχ => fun u hu => ?_
          rcases (Finset.mem_filter.mp hχ).2 with ⟨m', hm'⟩
          have hmem0 : ρ (x ^ 2)⁻¹ u ∈ Eig (act m'.1 χ0) := by
            have h1 := hact_map (x ^ 2)⁻¹ χ u hu
            rw [← hm', ← hact_mul, inv_mul_cancel_left] at h1; exact h1
          have hχ0' : act m'.1 χ0 ∈ Χ0 := Finset.mem_filter.mpr ⟨hact_Χ m'.1 χ0 hχ0, ⟨m', rfl⟩⟩
          exact ⟨ρ (x ^ 2)⁻¹ u, Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ0' hmem0), by
            change ρ (x ^ 2) (ρ (x ^ 2)⁻¹ u) = u
            have h : ρ (x ^ 2) (ρ (x ^ 2)⁻¹ u) = ρ ((x ^ 2) * (x ^ 2)⁻¹) u := by rw [map_mul]; rfl
            rw [h, mul_inv_cancel, map_one]; rfl⟩
        · rintro _ ⟨u, hu, rfl⟩
          have hle : W0 ≤ Submodule.comap (ρ (x ^ 2)).toLinearMap W2 :=
            iSup_le fun χ => iSup_le fun hχ => fun w hw => by
              rcases (Finset.mem_filter.mp hχ).2 with ⟨m', hm'⟩
              have hχ2' : act (x ^ 2) χ ∈ Χ2 := Finset.mem_filter.mpr
                ⟨hact_Χ (x ^ 2) χ (Finset.mem_filter.mp hχ).1, ⟨m', by rw [← hm', ← hact_mul]⟩⟩
              exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ2' (hact_map (x ^ 2) χ w hw))
          exact hle hu
      -- Direct sum `V = W0 ⊕ W1 ⊕ W2`:
      have hW_sup : W0 ⊔ (W1 ⊔ W2) = ⊤ := by
        rw [← hspan_Χ]
        apply le_antisymm
        · exact sup_le (iSup_le fun χ => iSup_le fun hχ => le_iSup₂_of_le χ (Finset.mem_filter.mp hχ).1 le_rfl)
            (sup_le (iSup_le fun χ => iSup_le fun hχ => le_iSup₂_of_le χ (Finset.mem_filter.mp hχ).1 le_rfl)
              (iSup_le fun χ => iSup_le fun hχ => le_iSup₂_of_le χ (Finset.mem_filter.mp hχ).1 le_rfl))
        · refine iSup_le fun χ => iSup_le fun hχ => ?_
          obtain ⟨g, hg⟩ := htrans χ0 hχ0 χ hχ
          rcases hcosets g with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact le_trans (le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, ⟨m, hg⟩⟩) le_rfl) le_sup_left
          · exact le_trans (le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, ⟨m, hg⟩⟩) le_rfl) (le_trans le_sup_left le_sup_right)
          · exact le_trans (le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, ⟨m, hg⟩⟩) le_rfl) (le_trans le_sup_right le_sup_right)
      have hW_disj_sub : ∀ (s1 s2 : Finset (Ω →* (ZMod 13)ˣ)), Disjoint s1 s2 →
          (⨆ χ ∈ s1, Eig χ) ⊓ (⨆ χ ∈ s2, Eig χ) = ⊥ := by
        intro s1 s2 hdisj
        -- Induction on `s1`:
        induction s1 using Finset.induction_on with
        | empty => simp
        | insert c s1' hc ihs =>
          have hdisj' : Disjoint s1' s2 := Finset.disjoint_of_subset_left (Finset.subset_insert c s1') hdisj
          have hc_not_s2 : c ∉ s2 := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self c s1')
          have hsup_ins : (⨆ χ ∈ insert c s1', Eig χ) = Eig c ⊔ (⨆ χ ∈ s1', Eig χ) := by
            apply le_antisymm
            · refine iSup_le fun i => iSup_le fun hi => ?_
              rcases Finset.mem_insert.mp hi with rfl | h'
              · exact le_sup_left
              · exact le_trans (le_iSup₂_of_le i h' le_rfl) le_sup_right
            · exact sup_le (le_iSup₂_of_le c (Finset.mem_insert_self c s1') le_rfl)
                (iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl)
          rw [hsup_ins, eq_bot_iff]
          intro v ⟨hv1, hv2⟩
          rcases Submodule.mem_sup.mp hv1 with ⟨vc, hvc, vs1, hvs1, rfl⟩
          have hvc_other : vc ∈ ⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ c), Eig χ' := by
            have hle1 : (⨆ χ ∈ s1', Eig χ) ≤ ⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ c), Eig χ' :=
              iSup_le fun χ => iSup_le fun hχ => le_iSup₂_of_le χ (fun h => hc (h ▸ hχ)) le_rfl
            have hle2 : (⨆ χ ∈ s2, Eig χ) ≤ ⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ c), Eig χ' :=
              iSup_le fun χ => iSup_le fun hχ => le_iSup₂_of_le χ (fun h => hc_not_s2 (h ▸ hχ)) le_rfl
            have hsub := Submodule.sub_mem _ (hle2 hv2) (hle1 hvs1)
            simpa [add_sub_cancel_right] using hsub
          have hvc0 : vc = 0 := by
            have hmem0 : vc ∈ (⊥ : Submodule (ZMod 13) V) := hindep c ▸ ⟨hvc, hvc_other⟩
            rwa [Submodule.mem_bot] at hmem0
          rw [hvc0, zero_add] at hv2 ⊢
          have hmem' : vs1 ∈ (⨆ χ ∈ s1', Eig χ) ⊓ (⨆ χ ∈ s2, Eig χ) := ⟨hvs1, hv2⟩
          rwa [ihs hdisj'] at hmem'
      have hdisj01 : Disjoint Χ0 Χ1 := Finset.disjoint_left.mpr fun χ h0 h1 => by
        rcases (Finset.mem_filter.mp h0).2 with ⟨m0, hm0⟩
        rcases (Finset.mem_filter.mp h1).2 with ⟨m1, hm1⟩
        have h := hΧ_disj ⟨0, by omega⟩ ⟨1, by omega⟩ m0 m1 (by simp [hm0, hm1])
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      have hdisj02 : Disjoint Χ0 Χ2 := Finset.disjoint_left.mpr fun χ h0 h2 => by
        rcases (Finset.mem_filter.mp h0).2 with ⟨m0, hm0⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨m2, hm2⟩
        have h := hΧ_disj ⟨0, by omega⟩ ⟨2, by omega⟩ m0 m2 (by simp [hm0, hm2])
        have hv : (0 : ℕ) = 2 := congrArg Fin.val h; omega
      have hdisj12 : Disjoint Χ1 Χ2 := Finset.disjoint_left.mpr fun χ h1 h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨m1, hm1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨m2, hm2⟩
        have h := hΧ_disj ⟨1, by omega⟩ ⟨2, by omega⟩ m1 m2 (by simp [hm1, hm2])
        have hv : (1 : ℕ) = 2 := congrArg Fin.val h; omega
      have hW_inf0 : W0 ⊓ (W1 ⊔ W2) = ⊥ := by
        have h12 : W1 ⊔ W2 = ⨆ χ ∈ Χ1 ∪ Χ2, Eig χ := by
          apply le_antisymm
          · exact sup_le (iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (Finset.mem_union_left _ hi) le_rfl)
              (iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (Finset.mem_union_right _ hi) le_rfl)
          · refine iSup_le fun i => iSup_le fun hi => ?_
            rcases Finset.mem_union.mp hi with h1 | h2
            · exact le_trans (le_iSup₂_of_le i h1 le_rfl) le_sup_left
            · exact le_trans (le_iSup₂_of_le i h2 le_rfl) le_sup_right
        rw [h12]; exact hW_disj_sub Χ0 (Χ1 ∪ Χ2) (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩)
      have hW_inf12 : W1 ⊓ W2 = ⊥ := hW_disj_sub Χ1 Χ2 hdisj12
      -- Dimension `finrank W0 = d / 3`, `1 ≤ finrank W0 < d`:
      have hdim_W1 : Module.finrank (ZMod 13) W1 = Module.finrank (ZMod 13) W0 := by
        rw [hW1_eq]; exact ((ρ x).submoduleMap W0).finrank_eq.symm
      have hdim_W2 : Module.finrank (ZMod 13) W2 = Module.finrank (ZMod 13) W0 := by
        rw [hW2_eq]; exact ((ρ (x ^ 2)).submoduleMap W0).finrank_eq.symm
      have hdim_3 : 3 * Module.finrank (ZMod 13) W0 = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W0 (W1 ⊔ W2)
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
        rw [hW_sup, hW_inf0, finrank_top, finrank_bot, add_zero, hd] at h1
        rw [hW_inf12, finrank_bot, add_zero, hdim_W1, hdim_W2] at h2
        omega
      have hW0_pos : 1 ≤ Module.finrank (ZMod 13) W0 := by omega
      have hW0_lt : Module.finrank (ZMod 13) W0 < d := by omega
      let ρM : M →* (V ≃ₗ[ZMod 13] V) := ρ.comp M.subtype
      let KM : Subgroup M := subKer ρM W0
      let : KM.Normal := subKer_normal ρM W0 hW0_M
      have hM_pg : IsPGroup 3 M := hP.to_subgroup M
      have hMK_pg : IsPGroup 3 (M ⧸ KM) := hM_pg.to_quotient KM
      have ihW := ih (Module.finrank (ZMod 13) W0) hW0_lt (M ⧸ KM) W0 rfl hW0_pos hMK_pg
        (subRep ρM W0 hW0_M) (subRep_injective ρM W0 hW0_M)
      let RegW : Finset W0 :=
        Finset.univ.filter (fun u : W0 => u ≠ 0 ∧ ∀ q : M ⧸ KM, subRep ρM W0 hW0_M q u = u → q = 1)
      let qM := Fintype.card (M ⧸ KM)
      have hRegW_ge : 4 * qM ≤ RegW.card :=
        ihW.trans_eq (congrArg Finset.card (by ext u; simp [RegW]))
      let conjM : P → MulAut M := fun g =>
        { toFun := fun m => ⟨g * m.1 * g⁻¹, hM_norm.conj_mem m.1 m.2 g⟩
          invFun := fun m => ⟨g⁻¹ * m.1 * g, by have h := hM_norm.conj_mem m.1 m.2 g⁻¹; rwa [inv_inv] at h⟩
          left_inv := fun m => Subtype.ext (by change g⁻¹ * (g * m.1 * g⁻¹) * g = m.1; group)
          right_inv := fun m => Subtype.ext (by change g * (g⁻¹ * m.1 * g) * g⁻¹ = m.1; group)
          map_mul' := fun m1 m2 => Subtype.ext (by change g * (m1.1 * m2.1) * g⁻¹ = (g * m1.1 * g⁻¹) * (g * m2.1 * g⁻¹); group) }
      have hconjM_val : ∀ (g : P) (m : M), (conjM g m).1 = g * m.1 * g⁻¹ := fun _ _ => rfl
      have hconjM_inv : ∀ (g : P) (m : M), (conjM g⁻¹ m).1 = g⁻¹ * m.1 * g := fun g m => by
        rw [hconjM_val, inv_inv]
      have hM_le_q3 : Fintype.card M ≤ qM ^ 3 := by
        let φ : M → (M ⧸ KM) × (M ⧸ KM) × (M ⧸ KM) := fun m =>
          (QuotientGroup.mk' KM m, QuotientGroup.mk' KM (conjM x⁻¹ m), QuotientGroup.mk' KM (conjM (x ^ 2)⁻¹ m))
        have hφ_inj : Function.Injective φ := fun m1 m2 h => by
          let m := m1⁻¹ * m2
          have hm0 : m ∈ KM := (QuotientGroup.eq (s := KM)).mp (congrArg Prod.fst h)
          have hm1 : conjM x⁻¹ m ∈ KM := by
            have h1 := (QuotientGroup.eq (s := KM)).mp (congrArg (fun p => p.2.1) h)
            rwa [← map_inv (conjM x⁻¹), ← map_mul (conjM x⁻¹)] at h1
          have hm2 : conjM (x ^ 2)⁻¹ m ∈ KM := by
            have h2 := (QuotientGroup.eq (s := KM)).mp (congrArg (fun p => p.2.2) h)
            rwa [← map_inv (conjM (x ^ 2)⁻¹), ← map_mul (conjM (x ^ 2)⁻¹)] at h2
          have hm_eq1 : m = 1 := by
            apply Subtype.ext; apply hfaith; ext v
            have hv : v ∈ W0 ⊔ (W1 ⊔ W2) := by rw [hW_sup]; trivial
            rcases Submodule.mem_sup.mp hv with ⟨w0, hw0, w12, hw12, rfl⟩
            rcases Submodule.mem_sup.mp hw12 with ⟨w1, hw1, w2, hw2, rfl⟩
            rw [hW1_eq] at hw1; rcases hw1 with ⟨u1, hu1, rfl⟩
            rw [hW2_eq] at hw2; rcases hw2 with ⟨u2, hu2, rfl⟩
            have hf0 : ρ m.1 w0 = w0 := hm0 w0 hw0
            have hf1 : ρ m.1 (ρ x u1) = ρ x u1 := by
              have hc : m.1 * x = x * (conjM x⁻¹ m).1 := by rw [hconjM_inv]; group
              have h1 : ρ m.1 (ρ x u1) = ρ (m.1 * x) u1 := by rw [← LinearEquiv.mul_apply, ← map_mul]
              have h2 : ρ (x * (conjM x⁻¹ m).1) u1 = ρ x (ρ (conjM x⁻¹ m).1 u1) := by rw [map_mul]; rfl
              rw [h1, hc, h2]; exact congrArg (ρ x) (hm1 u1 hu1)
            have hf2 : ρ m.1 (ρ (x ^ 2) u2) = ρ (x ^ 2) u2 := by
              have hc : m.1 * x ^ 2 = x ^ 2 * (conjM (x ^ 2)⁻¹ m).1 := by rw [hconjM_inv]; group
              have h1 : ρ m.1 (ρ (x ^ 2) u2) = ρ (m.1 * x ^ 2) u2 := by rw [← LinearEquiv.mul_apply, ← map_mul]
              have h2 : ρ (x ^ 2 * (conjM (x ^ 2)⁻¹ m).1) u2 = ρ (x ^ 2) (ρ (conjM (x ^ 2)⁻¹ m).1 u2) := by
                rw [map_mul]; rfl
              rw [h1, hc, h2]; exact congrArg (ρ (x ^ 2)) (hm2 u2 hu2)
            change ρ m.1 (w0 + (ρ x u1 + ρ (x ^ 2) u2)) = (ρ 1) (w0 + (ρ x u1 + ρ (x ^ 2) u2))
            rw [map_add, map_add, hf0, hf1, hf2, map_one]; rfl
          exact inv_mul_eq_one.mp hm_eq1
        have hle := Fintype.card_le_of_injective φ hφ_inj
        simpa [Fintype.card_prod, qM, pow_succ, mul_assoc] using hle
      have hP_le_3q3 : Fintype.card P ≤ 3 * qM ^ 3 := by
        have hlag : Nat.card (P ⧸ M) * Nat.card M = Nat.card P := M.index_mul_card
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hPM_card] at hlag
        rw [← hlag]; exact Nat.mul_le_mul_left 3 hM_le_q3
      let orb : W0 → Finset W0 := fun u => Finset.univ.image (fun q : M ⧸ KM => subRep ρM W0 hW0_M q u)
      have horb_card : ∀ u ∈ RegW, (orb u).card = qM := fun u hu => by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_univ
        · intro q1 q2 heq
          dsimp only at heq
          have h1 : subRep ρM W0 hW0_M (q2⁻¹ * q1) u = u := by
            rw [map_mul, LinearEquiv.mul_apply, heq]
            have h2 := (subRep ρM W0 hW0_M).map_mul q2⁻¹ q2
            have h3 : subRep ρM W0 hW0_M q2⁻¹ (subRep ρM W0 hW0_M q2 u) =
                subRep ρM W0 hW0_M (q2⁻¹ * q2) u := by rw [h2]; rfl
            rw [h3, inv_mul_cancel, map_one]; rfl
          have hq := (Finset.mem_filter.mp hu).2.2 (q2⁻¹ * q1) h1
          exact (inv_mul_eq_one.mp hq).symm
      let Triples := Σ u0 : RegW, Σ u1 : {u : W0 // u ∈ RegW \ orb u0.1},
        {u : W0 // u ∈ RegW \ (orb u0.1 ∪ orb u1.1)}
      have hTriples_ge : 24 * qM ^ 3 ≤ Fintype.card Triples := by
        rw [Fintype.card_sigma]
        have hstep1 : ∀ u0 : RegW,
            2 * qM * (3 * qM) ≤ Fintype.card (Σ u1 : {u : W0 // u ∈ RegW \ orb u0.1},
              {u : W0 // u ∈ RegW \ (orb u0.1 ∪ orb u1.1)}) := by
          intro u0
          rw [Fintype.card_sigma]
          have hu1_card : 3 * qM ≤ Fintype.card {u : W0 // u ∈ RegW \ orb u0.1} := by
            rw [Fintype.card_coe]
            have hs := Finset.card_sdiff_add_card_inter RegW (orb u0.1)
            have hi : (RegW ∩ orb u0.1).card ≤ (orb u0.1).card := Finset.card_le_card Finset.inter_subset_right
            rw [horb_card u0.1 u0.2] at hi; omega
          have hstep2 : ∀ u1 : {u : W0 // u ∈ RegW \ orb u0.1},
              2 * qM ≤ Fintype.card {u : W0 // u ∈ RegW \ (orb u0.1 ∪ orb u1.1)} := by
            intro u1
            rw [Fintype.card_coe]
            have hu1_reg : u1.1 ∈ RegW := (Finset.mem_sdiff.mp u1.2).1
            have hs := Finset.card_sdiff_add_card_inter RegW (orb u0.1 ∪ orb u1.1)
            have hi : (RegW ∩ (orb u0.1 ∪ orb u1.1)).card ≤ (orb u0.1 ∪ orb u1.1).card :=
              Finset.card_le_card Finset.inter_subset_right
            have hun : (orb u0.1 ∪ orb u1.1).card ≤ (orb u0.1).card + (orb u1.1).card :=
              Finset.card_union_le _ _
            rw [horb_card u0.1 u0.2, horb_card u1.1 hu1_reg] at hun; omega
          calc 2 * qM * (3 * qM)
              ≤ 2 * qM * Fintype.card {u : W0 // u ∈ RegW \ orb u0.1} := Nat.mul_le_mul_left _ hu1_card
          _ = ∑ _u1 : {u : W0 // u ∈ RegW \ orb u0.1}, (2 * qM) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ ≤ ∑ u1 : {u : W0 // u ∈ RegW \ orb u0.1},
                Fintype.card {u : W0 // u ∈ RegW \ (orb u0.1 ∪ orb u1.1)} :=
                Finset.sum_le_sum fun u1 _ => hstep2 u1
        calc 24 * qM ^ 3 = (4 * qM) * (2 * qM * (3 * qM)) := by ring
        _ ≤ RegW.card * (2 * qM * (3 * qM)) := Nat.mul_le_mul_right _ hRegW_ge
        _ = ∑ _u0 : RegW, (2 * qM * (3 * qM)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ ≤ ∑ u0 : RegW, Fintype.card (Σ u1 : {u : W0 // u ∈ RegW \ orb u0.1},
              {u : W0 // u ∈ RegW \ (orb u0.1 ∪ orb u1.1)}) :=
              Finset.sum_le_sum fun u0 _ => hstep1 u0
      -- Helper: unique decomposition in `W0 ⊕ W1 ⊕ W2`:
      have huniq3 : ∀ (a0 b0 a1 b1 a2 b2 : W0),
          a0.1 + (ρ x a1.1 + ρ (x ^ 2) a2.1) = b0.1 + (ρ x b1.1 + ρ (x ^ 2) b2.1) →
          a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
        intro a0 b0 a1 b1 a2 b2 heq
        have hdiff0 : a0.1 - b0.1 = (ρ x b1.1 - ρ x a1.1) + (ρ (x ^ 2) b2.1 - ρ (x ^ 2) a2.1) := by
          calc a0.1 - b0.1 = (a0.1 + (ρ x a1.1 + ρ (x ^ 2) a2.1)) - b0.1 - (ρ x a1.1 + ρ (x ^ 2) a2.1) := by abel
          _ = (b0.1 + (ρ x b1.1 + ρ (x ^ 2) b2.1)) - b0.1 - (ρ x a1.1 + ρ (x ^ 2) a2.1) := by rw [heq]
          _ = (ρ x b1.1 - ρ x a1.1) + (ρ (x ^ 2) b2.1 - ρ (x ^ 2) a2.1) := by abel
        have hmem0 : a0.1 - b0.1 ∈ W0 ⊓ (W1 ⊔ W2) :=
          ⟨W0.sub_mem a0.2 b0.2, hdiff0.symm ▸ Submodule.add_mem_sup
            (by rw [hW1_eq, ← map_sub]; exact ⟨b1.1 - a1.1, W0.sub_mem b1.2 a1.2, rfl⟩)
            (by rw [hW2_eq, ← map_sub]; exact ⟨b2.1 - a2.1, W0.sub_mem b2.2 a2.2, rfl⟩)⟩
        rw [hW_inf0, Submodule.mem_bot] at hmem0
        have ha0b0 : a0 = b0 := Subtype.ext (sub_eq_zero.mp hmem0)
        have h12 : ρ x (b1.1 - a1.1) = ρ (x ^ 2) (a2.1 - b2.1) := by
          rw [map_sub, map_sub]
          have h0 := hdiff0.symm.trans hmem0
          calc ρ x b1.1 - ρ x a1.1 = ((ρ x b1.1 - ρ x a1.1) + (ρ (x ^ 2) b2.1 - ρ (x ^ 2) a2.1)) +
              (ρ (x ^ 2) a2.1 - ρ (x ^ 2) b2.1) := by abel
          _ = ρ (x ^ 2) a2.1 - ρ (x ^ 2) b2.1 := by rw [h0, zero_add]
        have hmem1 : ρ x (b1.1 - a1.1) ∈ W1 ⊓ W2 :=
          ⟨by rw [hW1_eq]; exact ⟨b1.1 - a1.1, W0.sub_mem b1.2 a1.2, rfl⟩,
            by rw [h12, hW2_eq]; exact ⟨a2.1 - b2.1, W0.sub_mem a2.2 b2.2, rfl⟩⟩
        rw [hW_inf12, Submodule.mem_bot] at hmem1
        have ha1b1 : a1 = b1 := Subtype.ext (sub_eq_zero.mp ((ρ x).injective (by rw [hmem1, map_zero]))).symm
        have ha2b2 : a2 = b2 := Subtype.ext (sub_eq_zero.mp ((ρ (x ^ 2)).injective (by rw [← h12, hmem1, map_zero])))
        exact ⟨ha0b0, ha1b1, ha2b2⟩
      let embed : Triples → Reg := fun ⟨u0, u1, u2⟩ =>
        ⟨u0.1.1 + (ρ x u1.1.1 + ρ (x ^ 2) u2.1.1), by
          have hu0_reg := (Finset.mem_filter.mp u0.2).2
          have hu1_sdiff := Finset.mem_sdiff.mp u1.2
          have hu1_reg := (Finset.mem_filter.mp hu1_sdiff.1).2
          have hu2_sdiff := Finset.mem_sdiff.mp u2.2
          have hu2_reg := (Finset.mem_filter.mp hu2_sdiff.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro h0
            have h := huniq3 u0.1 0 u1.1 0 u2.1 0 (by simpa using h0)
            exact hu0_reg.1 h.1
          · intro g hg
            rcases hcosets g with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
            ·
              have h1 : ρ m.1 (u0.1.1 + (ρ x u1.1.1 + ρ (x ^ 2) u2.1.1)) =
                  (ρ m.1 u0.1.1) + (ρ x (ρ (conjM x⁻¹ m).1 u1.1.1) + ρ (x ^ 2) (ρ (conjM (x ^ 2)⁻¹ m).1 u2.1.1)) := by
                rw [map_add, map_add]; congr 1; congr 1
                · have hc : m.1 * x = x * (conjM x⁻¹ m).1 := by rw [hconjM_inv]; group
                  have ha : ρ m.1 (ρ x u1.1.1) = ρ (m.1 * x) u1.1.1 := by rw [← LinearEquiv.mul_apply, ← map_mul]
                  have hb : ρ (x * (conjM x⁻¹ m).1) u1.1.1 = ρ x (ρ (conjM x⁻¹ m).1 u1.1.1) := by rw [map_mul]; rfl
                  rw [ha, hc, hb]
                · have hc : m.1 * x ^ 2 = x ^ 2 * (conjM (x ^ 2)⁻¹ m).1 := by rw [hconjM_inv]; group
                  have ha : ρ m.1 (ρ (x ^ 2) u2.1.1) = ρ (m.1 * x ^ 2) u2.1.1 := by rw [← LinearEquiv.mul_apply, ← map_mul]
                  have hb : ρ (x ^ 2 * (conjM (x ^ 2)⁻¹ m).1) u2.1.1 =
                      ρ (x ^ 2) (ρ (conjM (x ^ 2)⁻¹ m).1 u2.1.1) := by rw [map_mul]; rfl
                  rw [ha, hc, hb]
              rw [h1] at hg
              obtain ⟨he0, he1, he2⟩ := huniq3 ⟨ρ m.1 u0.1.1, hW0_M m u0.1.1 u0.1.2⟩ u0.1
                ⟨ρ (conjM x⁻¹ m).1 u1.1.1, hW0_M _ u1.1.1 u1.1.2⟩ u1.1
                ⟨ρ (conjM (x ^ 2)⁻¹ m).1 u2.1.1, hW0_M _ u2.1.1 u2.1.2⟩ u2.1 hg
              have hm0 : m ∈ KM := (mk'_eq_one_iff KM m).mp (hu0_reg.2 _ he0)
              have hm1 : conjM x⁻¹ m ∈ KM := (mk'_eq_one_iff KM _).mp (hu1_reg.2 _ he1)
              have hm2 : conjM (x ^ 2)⁻¹ m ∈ KM := (mk'_eq_one_iff KM _).mp (hu2_reg.2 _ he2)
              apply hfaith; ext v
              have hv : v ∈ W0 ⊔ (W1 ⊔ W2) := by rw [hW_sup]; trivial
              rcases Submodule.mem_sup.mp hv with ⟨w0, hw0, w12, hw12, rfl⟩
              rcases Submodule.mem_sup.mp hw12 with ⟨w1, hw1, w2, hw2, rfl⟩
              rw [hW1_eq] at hw1; rcases hw1 with ⟨v1, hv1, rfl⟩
              rw [hW2_eq] at hw2; rcases hw2 with ⟨v2, hv2, rfl⟩
              have hf1 : ρ m.1 (ρ x v1) = ρ x v1 := by
                have hc : m.1 * x = x * (conjM x⁻¹ m).1 := by rw [hconjM_inv]; group
                have ha : ρ m.1 (ρ x v1) = ρ (m.1 * x) v1 := by rw [← LinearEquiv.mul_apply, ← map_mul]
                have hb : ρ (x * (conjM x⁻¹ m).1) v1 = ρ x (ρ (conjM x⁻¹ m).1 v1) := by rw [map_mul]; rfl
                rw [ha, hc, hb]; exact congrArg (ρ x) (hm1 v1 hv1)
              have hf2 : ρ m.1 (ρ (x ^ 2) v2) = ρ (x ^ 2) v2 := by
                have hc : m.1 * x ^ 2 = x ^ 2 * (conjM (x ^ 2)⁻¹ m).1 := by rw [hconjM_inv]; group
                have ha : ρ m.1 (ρ (x ^ 2) v2) = ρ (m.1 * x ^ 2) v2 := by rw [← LinearEquiv.mul_apply, ← map_mul]
                have hb : ρ (x ^ 2 * (conjM (x ^ 2)⁻¹ m).1) v2 = ρ (x ^ 2) (ρ (conjM (x ^ 2)⁻¹ m).1 v2) := by
                  rw [map_mul]; rfl
                rw [ha, hc, hb]; exact congrArg (ρ (x ^ 2)) (hm2 v2 hv2)
              have hf0 : ρ m.1 w0 = w0 := hm0 w0 hw0
              change ρ m.1 (w0 + (ρ x v1 + ρ (x ^ 2) v2)) = (ρ 1) (w0 + (ρ x v1 + ρ (x ^ 2) v2))
              rw [map_add, map_add, hf0, hf1, hf2, map_one]; rfl
            ·
              exfalso
              let m' : M := ⟨x ^ 3, hx3_M⟩ * conjM (x ^ 2)⁻¹ m
              have h1 : ρ (x * m.1) (u0.1.1 + (ρ x u1.1.1 + ρ (x ^ 2) u2.1.1)) =
                  ρ m'.1 u2.1.1 + (ρ x (ρ m.1 u0.1.1) + ρ (x ^ 2) (ρ (conjM x⁻¹ m).1 u1.1.1)) := by
                rw [map_add, map_add]
                have ha : ρ (x * m.1) u0.1.1 = ρ x (ρ m.1 u0.1.1) := by rw [map_mul]; rfl
                have hb : ρ (x * m.1) (ρ x u1.1.1) = ρ (x ^ 2) (ρ (conjM x⁻¹ m).1 u1.1.1) := by
                  have hc : x * m.1 * x = x ^ 2 * (conjM x⁻¹ m).1 := by rw [hconjM_inv]; group
                  have h1' : ρ (x * m.1) (ρ x u1.1.1) = ρ (x * m.1 * x) u1.1.1 := by rw [← LinearEquiv.mul_apply, ← map_mul]
                  have h2' : ρ (x ^ 2 * (conjM x⁻¹ m).1) u1.1.1 = ρ (x ^ 2) (ρ (conjM x⁻¹ m).1 u1.1.1) := by
                    rw [map_mul]; rfl
                  rw [h1', hc, h2']
                have hc : ρ (x * m.1) (ρ (x ^ 2) u2.1.1) = ρ m'.1 u2.1.1 := by
                  have he : x * m.1 * x ^ 2 = m'.1 := by
                    change x * m.1 * x ^ 2 = x ^ 3 * (conjM (x ^ 2)⁻¹ m).1; rw [hconjM_inv]; group
                  have h1' : ρ (x * m.1) (ρ (x ^ 2) u2.1.1) = ρ (x * m.1 * x ^ 2) u2.1.1 := by
                    rw [← LinearEquiv.mul_apply, ← map_mul]
                  rw [h1', he]
                rw [ha, hb, hc]; abel
              rw [h1] at hg
              have he1 := (huniq3 ⟨ρ m'.1 u2.1.1, hW0_M m' u2.1.1 u2.1.2⟩ u0.1
                ⟨ρ m.1 u0.1.1, hW0_M m u0.1.1 u0.1.2⟩ u1.1
                ⟨ρ (conjM x⁻¹ m).1 u1.1.1, hW0_M _ u1.1.1 u1.1.2⟩ u2.1 hg).2.1
              exact hu1_sdiff.2 (Finset.mem_image.mpr ⟨QuotientGroup.mk' KM m, Finset.mem_univ _, he1⟩)
            ·
              exfalso
              let m1' : M := ⟨x ^ 3, hx3_M⟩ * conjM x⁻¹ m
              let m2' : M := ⟨x ^ 3, hx3_M⟩ * conjM (x ^ 2)⁻¹ m
              have h1 : ρ (x ^ 2 * m.1) (u0.1.1 + (ρ x u1.1.1 + ρ (x ^ 2) u2.1.1)) =
                  ρ m1'.1 u1.1.1 + (ρ x (ρ m2'.1 u2.1.1) + ρ (x ^ 2) (ρ m.1 u0.1.1)) := by
                rw [map_add, map_add]
                have ha : ρ (x ^ 2 * m.1) u0.1.1 = ρ (x ^ 2) (ρ m.1 u0.1.1) := by rw [map_mul]; rfl
                have hb : ρ (x ^ 2 * m.1) (ρ x u1.1.1) = ρ m1'.1 u1.1.1 := by
                  have he : x ^ 2 * m.1 * x = m1'.1 := by
                    change x ^ 2 * m.1 * x = x ^ 3 * (conjM x⁻¹ m).1; rw [hconjM_inv]; group
                  have h1' : ρ (x ^ 2 * m.1) (ρ x u1.1.1) = ρ (x ^ 2 * m.1 * x) u1.1.1 := by
                    rw [← LinearEquiv.mul_apply, ← map_mul]
                  rw [h1', he]
                have hc : ρ (x ^ 2 * m.1) (ρ (x ^ 2) u2.1.1) = ρ x (ρ m2'.1 u2.1.1) := by
                  have he : x ^ 2 * m.1 * x ^ 2 = x * m2'.1 := by
                    change x ^ 2 * m.1 * x ^ 2 = x * (x ^ 3 * (conjM (x ^ 2)⁻¹ m).1); rw [hconjM_inv]; group
                  have h1' : ρ (x ^ 2 * m.1) (ρ (x ^ 2) u2.1.1) = ρ (x ^ 2 * m.1 * x ^ 2) u2.1.1 := by
                    rw [← LinearEquiv.mul_apply, ← map_mul]
                  have h2' : ρ (x * m2'.1) u2.1.1 = ρ x (ρ m2'.1 u2.1.1) := by rw [map_mul]; rfl
                  rw [h1', he, h2']
                rw [ha, hb, hc]; abel
              rw [h1] at hg
              have he2 := (huniq3 ⟨ρ m1'.1 u1.1.1, hW0_M m1' u1.1.1 u1.1.2⟩ u0.1
                ⟨ρ m2'.1 u2.1.1, hW0_M m2' u2.1.1 u2.1.2⟩ u1.1
                ⟨ρ m.1 u0.1.1, hW0_M m u0.1.1 u0.1.2⟩ u2.1 hg).2.2
              exact hu2_sdiff.2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨QuotientGroup.mk' KM m, Finset.mem_univ _, he2⟩))⟩
      have hembed_inj : Function.Injective embed := by
        rintro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ h
        have heq := huniq3 u0.1 v0.1 u1.1 v1.1 u2.1 v2.1 (congrArg Subtype.val h)
        rcases heq with ⟨h0, h1, h2⟩
        have hu0 : u0 = v0 := Subtype.ext h0
        subst hu0
        have hu1 : u1 = v1 := Subtype.ext h1
        subst hu1
        have hu2 : u2 = v2 := Subtype.ext h2
        subst hu2
        rfl
      have hcard_le := Fintype.card_le_of_injective embed hembed_inj
      rw [Fintype.card_coe] at hcard_le
      calc 4 * Fintype.card P ≤ 4 * (3 * qM ^ 3) := Nat.mul_le_mul_left 4 hP_le_3q3
      _ ≤ 24 * qM ^ 3 := by omega
      _ ≤ Fintype.card Triples := hTriples_ge
      _ ≤ Reg.card := hcard_le

/-- **Corollary (`scalar3_in_P_of_3eig_cover`)**:
If a finite `3`-group `P` acts on a nonzero finite `𝔽_13`-vector space `V` such that every
nonzero vector `v ∈ V` is a `3`-eigenvector of some element of `P`, then `P` contains an
element acting as the global scalar `3 • I` on `V`. -/
theorem scalar3_in_P_of_3eig_cover {P V : Type*} [Group P] [Fintype P]
    [AddCommGroup V] [Module (ZMod 13) V] [Fintype V]
    (hV_nt : ∃ v : V, v ≠ 0) (hP : IsPGroup 3 P)
    (ρ : P →* (V ≃ₗ[ZMod 13] V))
    (hcover : ∀ v : V, v ≠ 0 → ∃ g : P, ρ g v = (3 : ZMod 13) • v) :
    ∃ g : P, ∀ v : V, ρ g v = (3 : ZMod 13) • v := by
  by_contra hno
  push Not at hno
  let K := ρ.ker
  let Pbar := P ⧸ K
  let ρbar : Pbar →* (V ≃ₗ[ZMod 13] V) := QuotientGroup.lift K ρ (fun _ h => h)
  have hρbar_inj : Function.Injective ρbar := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    exact (mk'_eq_one_iff K g).mpr hq
  have hno_bar : ∀ q : Pbar, ¬ (∀ v : V, ρbar q v = (3 : ZMod 13) • v) := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    obtain ⟨v, hv⟩ := hno g
    exact hv (hq v)
  -- Build faithful `3`-group `Pbar × Multiplicative (ZMod 3)` acting via `(q, t) ↦ (3 ^ t.val • I) ∘ ρbar q`:
  let s3 : Multiplicative (ZMod 3) →* (V ≃ₗ[ZMod 13] V) :=
    { toFun := fun t =>
        let c : ZMod 13 := (3 : ZMod 13) ^ (Multiplicative.toAdd t).val
        let ci : ZMod 13 := (9 : ZMod 13) ^ (Multiplicative.toAdd t).val
        have hci : c * ci = 1 := by
          dsimp [c, ci]; rw [← mul_pow]; have : (3 : ZMod 13) * 9 = 1 := by decide
          rw [this, one_pow]
        { toFun := fun v => c • v
          invFun := fun v => ci • v
          left_inv := fun v => by dsimp only; rw [smul_smul, mul_comm, hci, one_smul]
          right_inv := fun v => by dsimp only; rw [smul_smul, hci, one_smul]
          map_add' := fun u v => smul_add c u v
          map_smul' := fun r v => smul_comm c r v }
      map_one' := by ext v; change ((3 : ZMod 13) ^ (0 : ZMod 3).val) • v = v; simp
      map_mul' := fun t1 t2 => by
        ext v
        change ((3 : ZMod 13) ^ (Multiplicative.toAdd t1 + Multiplicative.toAdd t2).val) • v =
          ((3 : ZMod 13) ^ (Multiplicative.toAdd t1).val) • (((3 : ZMod 13) ^ (Multiplicative.toAdd t2).val) • v)
        rw [smul_smul, ← pow_add, ZMod.val_add]
        have h3mod : ∀ n : ℕ, (3 : ZMod 13) ^ (n % 3) = (3 : ZMod 13) ^ n := fun n => by
          have hdiv := (Nat.div_add_mod n 3).symm
          have h33 : (3 : ZMod 13) ^ 3 = 1 := by decide
          conv_rhs => rw [hdiv, pow_add, pow_mul, h33, one_pow, one_mul]
        rw [h3mod] }
  let ρ' : Pbar × Multiplicative (ZMod 3) →* (V ≃ₗ[ZMod 13] V) :=
    { toFun := fun x => s3 x.2 * ρbar x.1
      map_one' := by simp
      map_mul' := fun x y => by
        ext v
        change (s3 (x.2 * y.2)) (ρbar (x.1 * y.1) v) = s3 x.2 (ρbar x.1 (s3 y.2 (ρbar y.1 v)))
        rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
        change ((3 : ZMod 13) ^ (Multiplicative.toAdd x.2).val) •
            (((3 : ZMod 13) ^ (Multiplicative.toAdd y.2).val) • ρbar x.1 (ρbar y.1 v)) =
          ((3 : ZMod 13) ^ (Multiplicative.toAdd x.2).val) •
            ρbar x.1 (((3 : ZMod 13) ^ (Multiplicative.toAdd y.2).val) • ρbar y.1 v)
        rw [map_smul] }
  have hρ'_inj : Function.Injective ρ' := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    rintro ⟨q, t⟩ hqt
    have hv_all : ∀ v : V, ((3 : ZMod 13) ^ (Multiplicative.toAdd t).val) • ρbar q v = v := fun v =>
      LinearEquiv.congr_fun hqt v
    have hlt3 : (Multiplicative.toAdd t).val < 3 := ZMod.val_lt _
    interval_cases ht : (Multiplicative.toAdd t).val
    · have hq1 : q = 1 := hρbar_inj (by ext v; simpa [ht] using hv_all v)
      have ht1 : t = 1 := by
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd t = 0
        exact ZMod.val_injective 3 (by simpa using ht)
      exact Prod.ext hq1 ht1
    · exfalso; apply hno_bar (q ^ 2); intro v
      have h1 : ∀ u : V, ρbar q u = (9 : ZMod 13) • u := fun u => by
        have hu := hv_all u; rw [pow_one] at hu
        have h93 : (9 : ZMod 13) * 3 = 1 := by decide
        calc ρbar q u = ((9 : ZMod 13) * 3) • ρbar q u := by rw [h93, one_smul]
        _ = (9 : ZMod 13) • ((3 : ZMod 13) • ρbar q u) := mul_smul 9 3 _
        _ = (9 : ZMod 13) • u := by rw [hu]
      rw [sq, map_mul, LinearEquiv.mul_apply, h1, h1, smul_smul]
      have : (9 : ZMod 13) * 9 = 3 := by decide
      rw [this]
    · exfalso; apply hno_bar q; intro v
      have hu := hv_all v
      have h39 : (3 : ZMod 13) * 3 ^ 2 = 1 := by decide
      calc ρbar q v = ((3 : ZMod 13) * 3 ^ 2) • ρbar q v := by rw [h39, one_smul]
      _ = (3 : ZMod 13) • ((3 : ZMod 13) ^ 2 • ρbar q v) := mul_smul 3 (3 ^ 2) _
      _ = (3 : ZMod 13) • v := by rw [hu]
  have hP'_pg : IsPGroup 3 (Pbar × Multiplicative (ZMod 3)) := by
    have h1 : IsPGroup 3 Pbar := hP.to_quotient K
    have h2 : IsPGroup 3 (Multiplicative (ZMod 3)) := fun t => ⟨1, by
      apply Multiplicative.toAdd.injective
      change (3 : ℕ) • Multiplicative.toAdd t = 0
      have : ∀ x : ZMod 3, (3 : ℕ) • x = 0 := by decide
      exact this (Multiplicative.toAdd t)⟩
    intro ⟨q, t⟩
    obtain ⟨a, ha⟩ := h1 q; obtain ⟨b, hb⟩ := h2 t
    refine ⟨max a b, Prod.ext ?_ ?_⟩
    · change q ^ (3 ^ max a b) = 1
      have : 3 ^ a ∣ 3 ^ max a b := Nat.pow_dvd_pow 3 (le_max_left a b)
      rcases this with ⟨c, hc⟩; rw [hc, pow_mul, ha, one_pow]
    · change t ^ (3 ^ max a b) = 1
      have : 3 ^ b ∣ 3 ^ max a b := Nat.pow_dvd_pow 3 (le_max_right a b)
      rcases this with ⟨c, hc⟩; rw [hc, pow_mul, hb, one_pow]
  have hd_pos := finrank_pos_of_nontrivial (p := 13) hV_nt
  have hreg := p3_regular_orbits_on_F13 (Module.finrank (ZMod 13) V)
    (Pbar × Multiplicative (ZMod 3)) V rfl hd_pos hP'_pg ρ' hρ'_inj
  have hpos_reg : 0 < (Finset.univ.filter (fun v : V => v ≠ 0 ∧
      ∀ x : Pbar × Multiplicative (ZMod 3), ρ' x v = v → x = 1)).card := by
    have hpos1 : 0 < 4 * Fintype.card (Pbar × Multiplicative (ZMod 3)) := by
      have : 0 < Fintype.card (Pbar × Multiplicative (ZMod 3)) := Fintype.card_pos; omega
    exact lt_of_lt_of_le hpos1 (hreg.trans_eq (congrArg Finset.card (by ext v; simp)))
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hpos_reg
  rcases (Finset.mem_filter.mp hv0).2 with ⟨hv0_ne, hv0_reg⟩
  obtain ⟨g0, hg0⟩ := hcover v0 hv0_ne
  let x0 : Pbar × Multiplicative (ZMod 3) := (QuotientGroup.mk' K g0, Multiplicative.ofAdd (2 : ZMod 3))
  have hx0_fix : ρ' x0 v0 = v0 := by
    change ((3 : ZMod 13) ^ (2 : ZMod 3).val) • ρ g0 v0 = v0
    rw [hg0, smul_smul]
    have : (3 : ZMod 13) ^ (2 : ZMod 3).val * 3 = 1 := by decide
    rw [this, one_smul]
  have hx0_eq1 := hv0_reg x0 hx0_fix
  have h20 : (2 : ZMod 3) = 0 := congrArg (fun p => Multiplicative.toAdd p.2) hx0_eq1
  exact absurd h20 (by decide)

/-! ## Section 6: The Bound `[K : C_K(q)] ≤ 3 ^ (d - 1)` -/

/-- **Number of inverted elements (`universal_involution_index_le_3pow_sub1`)**:
For every `d ≥ 1`, every finite `3`-group `K` acting faithfully on `V ≅ 𝔽_13^d`, and every
`q ∈ GL(V)` with `q² = -I` normalizing `ρ(K)` via an involution `σ : MulAut K` (`σ² = 1`),
the number of `σ`-inverted elements satisfies `(invSet σ).card ≤ 3 ^ (d - 1)`. -/
theorem universal_involution_index_le_3pow_sub1.{u, v} :
    ∀ (d : ℕ) (K : Type u) [Group K] [Fintype K] (V : Type v) [AddCommGroup V]
      [Module (ZMod 13) V] [Fintype V],
      Module.finrank (ZMod 13) V = d → 1 ≤ d →
      IsPGroup 3 K →
      ∀ (ρ : K →* (V ≃ₗ[ZMod 13] V)), Function.Injective ρ →
      ∀ (q : V ≃ₗ[ZMod 13] V) (σ : MulAut K),
        (∀ v : V, q (q v) = -v) →
        (∀ k : K, σ (σ k) = k) →
        (∀ (k : K) (v : V), q (ρ k v) = ρ (σ k) (q v)) →
        (invSet σ).card ≤ 3 ^ (d - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K _ _ V _ _ _ hd hd_pos hK ρ hfaith q σ hq2 hσ2 hq_conj
    obtain ⟨kK, hkK⟩ := hK.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hkK
    have hK_odd : Odd (Fintype.card K) := by rw [hkK]; exact Odd.pow (by decide : Odd 3)
    have hK_cop13 : ¬ (13 ∣ Fintype.card K) := by
      rw [hkK]; intro h13; have := (by decide : Nat.Prime 13).dvd_of_dvd_pow h13; omega
    have hV_nt : ∃ v : V, v ≠ 0 := by
      have hcardV : 1 < Fintype.card V := by
        rw [card_eq_prime_pow_finrank (p := 13), hd]
        calc 1 < 13 := by omega
        _ = 13 ^ 1 := (pow_one 13).symm
        _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcardV
      exact exists_ne 0
    -- Helper: `q.symm v = -(q v)`:
    have hq_symm : ∀ v : V, q.symm v = -(q v) := fun v => by
      apply q.injective; rw [LinearEquiv.apply_symm_apply, map_neg, hq2 v, neg_neg]
    -- Helper: `q`-conjugation induces `σ` on any `⟨K, q⟩`-invariant subspace `U`:
    have hsub_σ : ∀ (U : Submodule (ZMod 13) V)
        (hUK : ∀ k : K, ∀ v ∈ U, ρ k v ∈ U) (hUq : ∀ v ∈ U, q v ∈ U),
        let : (subKer ρ U).Normal := subKer_normal ρ U hUK
        ∃ (qU : U ≃ₗ[ZMod 13] U) (σU : MulAut (K ⧸ subKer ρ U)),
          (∀ u : U, (qU u : V) = q u.1) ∧
          (∀ k : K, σU (QuotientGroup.mk' (subKer ρ U) k) = QuotientGroup.mk' (subKer ρ U) (σ k)) ∧
          (∀ u : U, qU (qU u) = -u) ∧
          (∀ x : K ⧸ subKer ρ U, σU (σU x) = x) ∧
          (∀ (x : K ⧸ subKer ρ U) (u : U), qU (subRep ρ U hUK x u) = subRep ρ U hUK (σU x) (qU u)) := by
      intro U hUK hUq
      let : (subKer ρ U).Normal := subKer_normal ρ U hUK
      have hK_inv : ∀ n ∈ subKer ρ U, σ n ∈ subKer ρ U := fun n hn u hu => by
        have h1 : q (ρ n (-(q u))) = ρ (σ n) (q (-(q u))) := hq_conj n (-(q u))
        rw [hn (-(q u)) (U.neg_mem (hUq u hu)), map_neg, hq2 u, neg_neg] at h1
        exact h1.symm
      let qU : U ≃ₗ[ZMod 13] U :=
        { toFun := fun u => ⟨q u.1, hUq u.1 u.2⟩
          invFun := fun u => ⟨-(q u.1), U.neg_mem (hUq u.1 u.2)⟩
          left_inv := fun u => Subtype.ext (by simp [hq2 u.1])
          right_inv := fun u => Subtype.ext (by simp [map_neg, hq2 u.1])
          map_add' := fun u v => Subtype.ext (map_add q u.1 v.1)
          map_smul' := fun c u => Subtype.ext (map_smul q c u.1) }
      let σU_hom : (K ⧸ subKer ρ U) →* (K ⧸ subKer ρ U) :=
        QuotientGroup.lift (subKer ρ U) ((QuotientGroup.mk' (subKer ρ U)).comp σ.toMonoidHom)
          (fun n hn => (mk'_eq_one_iff (subKer ρ U) (σ n)).mpr (hK_inv n hn))
      have hσU2 : ∀ x : K ⧸ subKer ρ U, σU_hom (σU_hom x) = x := fun x => by
        obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (subKer ρ U) x
        change QuotientGroup.mk' (subKer ρ U) (σ (σ k)) = QuotientGroup.mk' (subKer ρ U) k
        rw [hσ2 k]
      let σU : MulAut (K ⧸ subKer ρ U) :=
        { toFun := σU_hom, invFun := σU_hom, left_inv := hσU2, right_inv := hσU2, map_mul' := σU_hom.map_mul' }
      refine ⟨qU, σU, fun _ => rfl, fun _ => rfl, fun u => Subtype.ext (hq2 u.1), hσU2, fun x u => ?_⟩
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (subKer ρ U) x
      exact Subtype.ext (hq_conj k u.1)
    by_cases hred_Kq : ∃ U : Submodule (ZMod 13) V,
        (∀ k : K, ∀ v ∈ U, ρ k v ∈ U) ∧ (∀ v ∈ U, q v ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤
    · rcases hred_Kq with ⟨U, hUK, hUq, hU_ne_bot, hU_ne_top⟩
      -- Construct a `⟨K, q⟩`-invariant complement `W` via double averaging (`K` then `{1, q}`):
      obtain ⟨W0, hW0⟩ := Submodule.exists_isCompl U
      let π0 : V →ₗ[ZMod 13] V := U.subtype.comp (Submodule.projectionOnto U W0 hW0)
      have hπ0_mem : ∀ v : V, π0 v ∈ U := fun v => (Submodule.projectionOnto U W0 hW0 v).2
      have hπ0_fix : ∀ u ∈ U, π0 u = u := fun u hu => by
        change ((Submodule.projectionOnto U W0 hW0 u : U) : V) = u
        exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW0 ⟨u, hu⟩)
      have hK_ne0 : (Fintype.card K : ZMod 13) ≠ 0 := fun h0 =>
        hK_cop13 ((ZMod.natCast_eq_zero_iff (Fintype.card K) 13).mp h0)
      let πK : V →ₗ[ZMod 13] V :=
        (Fintype.card K : ZMod 13)⁻¹ • ∑ k : K, (ρ k).toLinearMap.comp (π0.comp (ρ k⁻¹).toLinearMap)
      have hπK_apply : ∀ v : V, πK v = (Fintype.card K : ZMod 13)⁻¹ • ∑ k : K, ρ k (π0 (ρ k⁻¹ v)) := fun v => by
        simp [πK, LinearMap.smul_apply, LinearMap.sum_apply]
      have hπK_mem : ∀ v : V, πK v ∈ U := fun v => by
        rw [hπK_apply]; exact U.smul_mem _ (U.sum_mem fun k _ => hUK k _ (hπ0_mem _))
      have hπK_fix : ∀ u ∈ U, πK u = u := fun u hu => by
        rw [hπK_apply]
        have hsum : ∑ k : K, ρ k (π0 (ρ k⁻¹ u)) = ∑ _k : K, u := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hπ0_fix _ (hUK k⁻¹ u hu)]
          have h1 : ρ k (ρ k⁻¹ u) = ρ (k * k⁻¹) u := by rw [map_mul]; rfl
          rw [h1, mul_inv_cancel, map_one]; rfl
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod 13),
          smul_smul, inv_mul_cancel₀ hK_ne0, one_smul]
      have hπK_comm : ∀ (h : K) (v : V), πK (ρ h v) = ρ h (πK v) := fun h v => by
        rw [hπK_apply, hπK_apply, map_smul, map_sum]; congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun k => ?_
        change ρ k (π0 (ρ k⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * k) (π0 (ρ (h⁻¹ * k)⁻¹ v)))
        have h1 : ρ k⁻¹ (ρ h v) = ρ (h⁻¹ * k)⁻¹ v := by rw [mul_inv_rev, inv_inv, map_mul]; rfl
        have h2 : ρ h (ρ (h⁻¹ * k) (π0 (ρ (h⁻¹ * k)⁻¹ v))) = ρ (h * (h⁻¹ * k)) (π0 (ρ (h⁻¹ * k)⁻¹ v)) := by
          rw [← LinearEquiv.mul_apply, ← map_mul]
        rw [h1, h2, mul_inv_cancel_left]
      let π : V →ₗ[ZMod 13] V := (7 : ZMod 13) • (πK + q.toLinearMap.comp (πK.comp q.symm.toLinearMap))
      have hπ_apply : ∀ v : V, π v = (7 : ZMod 13) • (πK v + q (πK (q.symm v))) := fun v => rfl
      have hπ_mem : ∀ v : V, π v ∈ U := fun v => by
        rw [hπ_apply]; exact U.smul_mem 7 (U.add_mem (hπK_mem v) (hUq _ (hπK_mem _)))
      have hπ_fix : ∀ u ∈ U, π u = u := fun u hu => by
        rw [hπ_apply, hπK_fix u hu, hπK_fix (q.symm u) (by rw [hq_symm u]; exact U.neg_mem (hUq u hu)),
          LinearEquiv.apply_symm_apply]
        have h72 : (7 : ZMod 13) * 2 = 1 := by decide
        rw [← two_smul (ZMod 13) u, smul_smul, h72, one_smul]
      have hπ_q : ∀ v : V, π (q v) = q (π v) := fun v => by
        rw [hπ_apply, hπ_apply, map_smul, map_add, LinearEquiv.symm_apply_apply, hq2]
        congr 1; rw [hq_symm v, map_neg, neg_neg, add_comm]
      have hπ_K : ∀ (h : K) (v : V), π (ρ h v) = ρ h (π v) := fun h v => by
        rw [hπ_apply, hπ_apply, map_smul, map_add, hπK_comm h v]
        congr 2
        have hqsym_K : q.symm (ρ h v) = ρ (σ h) (q.symm v) := by
          apply q.injective; rw [LinearEquiv.apply_symm_apply, hq_conj, hσ2, LinearEquiv.apply_symm_apply]
        rw [hqsym_K, hπK_comm (σ h), hq_conj, hσ2]
      let W : Submodule (ZMod 13) V := LinearMap.ker π
      have hWK : ∀ k : K, ∀ v ∈ W, ρ k v ∈ W := fun k v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_K k v, hv, map_zero]
      have hWq : ∀ v ∈ W, q v ∈ W := fun v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_q v, hv, map_zero]
      have hUW_sup : U ⊔ W = ⊤ := by
        rw [eq_top_iff]; intro v _
        have : v = π v + (v - π v) := (add_sub_cancel (π v) v).symm
        rw [this]; refine Submodule.add_mem_sup (hπ_mem v) ?_
        rw [LinearMap.mem_ker, map_sub, hπ_fix (π v) (hπ_mem v), sub_self]
      have hUW_inf : U ⊓ W = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvU, hvW⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hvW
        rw [Submodule.mem_bot, ← hπ_fix v hvU, hvW]
      have hdim_add : Module.finrank (ZMod 13) U + Module.finrank (ZMod 13) W = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U W
        rw [hUW_sup, hUW_inf, finrank_top, finrank_bot, add_zero, hd] at h; exact h.symm
      have hU_pos : 1 ≤ Module.finrank (ZMod 13) U := by
        apply finrank_pos_of_nontrivial (p := 13)
        by_contra hall; push Not at hall
        exact hU_ne_bot ((Submodule.eq_bot_iff _).mpr fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩))
      have hW_pos : 1 ≤ Module.finrank (ZMod 13) W := by
        apply finrank_pos_of_nontrivial (p := 13)
        by_contra hall; push Not at hall
        have hWb : W = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => congrArg Subtype.val (hall ⟨v, hv⟩)
        rw [hWb, sup_bot_eq] at hUW_sup; exact hU_ne_top hUW_sup
      let : (subKer ρ U).Normal := subKer_normal ρ U hUK
      let : (subKer ρ W).Normal := subKer_normal ρ W hWK
      obtain ⟨qU, σU, _, hσU, hqU2, hσU2, hqU_conj⟩ := hsub_σ U hUK hUq
      obtain ⟨qW, σW, _, hσW, hqW2, hσW2, hqW_conj⟩ := hsub_σ W hWK hWq
      have ihU := ih (Module.finrank (ZMod 13) U) (by omega) (K ⧸ subKer ρ U) U rfl hU_pos
        (hK.to_quotient _) (subRep ρ U hUK) (subRep_injective ρ U hUK) qU σU hqU2 hσU2 hqU_conj
      have ihW := ih (Module.finrank (ZMod 13) W) (by omega) (K ⧸ subKer ρ W) W rfl hW_pos
        (hK.to_quotient _) (subRep ρ W hWK) (subRep_injective ρ W hWK) qW σW hqW2 hσW2 hqW_conj
      have hinf_K : subKer ρ U ⊓ subKer ρ W = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]; intro k ⟨hk1, hk2⟩
        apply hfaith; ext v
        have hv : v ∈ U ⊔ W := by rw [hUW_sup]; trivial
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, hk1 u hu, hk2 w hw, map_one]; rfl
      -- Product bound on `Bool`:
      let N2 : Bool → Subgroup K := fun b => if b then subKer ρ U else subKer ρ W
      have hN2_norm : ∀ b : Bool, (N2 b).Normal := fun b => by cases b <;> dsimp [N2] <;> infer_instance
      let σ2 : ∀ b : Bool, MulAut (K ⧸ N2 b) := fun b => match b with | true => σU | false => σW
      have hinf2 : (⨅ b ∈ (Finset.univ : Finset Bool), N2 b) = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]; intro k hk
        rw [Subgroup.mem_iInf] at hk
        have ht : k ∈ subKer ρ U := by simpa [N2] using hk true
        have hf : k ∈ subKer ρ W := by simpa [N2] using hk false
        have : k ∈ subKer ρ U ⊓ subKer ρ W := ⟨ht, hf⟩
        rwa [hinf_K, Subgroup.mem_bot] at this
      have hprod := card_invSet_le_prod_quotients σ (Finset.univ : Finset Bool) N2 hinf2 σ2 (fun b _ k => by
        cases b <;> [exact hσW k; exact hσU k])
      have hbp : (∏ b ∈ (Finset.univ : Finset Bool), (invSet (σ2 b)).card) =
          (invSet σU).card * (invSet σW).card := by
        rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
          Finset.prod_pair (by decide : (true : Bool) ≠ false)]
      rw [hbp] at hprod
      calc (invSet σ).card ≤ (invSet σU).card * (invSet σW).card := hprod
      _ ≤ 3 ^ (Module.finrank (ZMod 13) U - 1) * 3 ^ (Module.finrank (ZMod 13) W - 1) :=
            Nat.mul_le_mul ihU ihW
      _ = 3 ^ ((Module.finrank (ZMod 13) U - 1) + (Module.finrank (ZMod 13) W - 1)) := (pow_add 3 _ _).symm
      _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    -- `V` is irreducible under `⟨K, q⟩`:
    have hirred_Kq : ∀ U : Submodule (ZMod 13) V,
        (∀ k : K, ∀ v ∈ U, ρ k v ∈ U) → (∀ v ∈ U, q v ∈ U) → U = ⊥ ∨ U = ⊤ := by
      intro U hUK hUq; by_contra h; push Not at h; exact hred_Kq ⟨U, hUK, hUq, h.1, h.2⟩
    by_cases hred_K : ∃ U : Submodule (ZMod 13) V, (∀ k : K, ∀ v ∈ U, ρ k v ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤
    · rcases hred_K with ⟨U, hUK, hU_ne_bot, hU_ne_top⟩
      let qU : Submodule (ZMod 13) V := U.map q.toLinearMap
      have hqU_K : ∀ k : K, ∀ v ∈ qU, ρ k v ∈ qU := by
        rintro k _ ⟨u, hu, rfl⟩
        have h1 := hq_conj (σ k) u; rw [hσ2] at h1
        exact ⟨ρ (σ k) u, hUK (σ k) u hu, h1⟩
      have hqqU : ∀ v ∈ qU, q v ∈ U := by
        rintro _ ⟨u, hu, rfl⟩; change q (q u) ∈ U; rw [hq2 u]; exact U.neg_mem hu
      have hsup_top : U ⊔ qU = ⊤ := by
        refine (hirred_Kq (U ⊔ qU) (fun k v hv => ?_) (fun v hv => ?_)).resolve_left (fun hbot => hU_ne_bot (by
          exact le_bot_iff.mp (hbot ▸ le_sup_left)))
        · rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
          rw [map_add]; exact Submodule.add_mem_sup (hUK k u hu) (hqU_K k w hw)
        · rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
          rw [map_add, add_comm]; exact Submodule.add_mem_sup (hqqU w hw) ⟨u, hu, rfl⟩
      have hinf_bot : U ⊓ qU = ⊥ := by
        refine (hirred_Kq (U ⊓ qU) (fun k v ⟨hv1, hv2⟩ => ⟨hUK k v hv1, hqU_K k v hv2⟩)
          (fun v ⟨hv1, hv2⟩ => ⟨hqqU v hv2, ⟨v, hv1, rfl⟩⟩)).resolve_right (fun htop => hU_ne_top (by
          exact top_le_iff.mp (htop ▸ inf_le_left)))
      have hdim_qU : Module.finrank (ZMod 13) qU = Module.finrank (ZMod 13) U :=
        (q.submoduleMap U).finrank_eq.symm
      have h2r : 2 * Module.finrank (ZMod 13) U = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U qU
        rw [hsup_top, hinf_bot, finrank_top, finrank_bot, add_zero, hdim_qU, hd] at h; omega
      let r := Module.finrank (ZMod 13) U
      have hr_pos : 1 ≤ r := by omega
      let K1 := subKer ρ U
      let : K1.Normal := subKer_normal ρ U hUK
      have hK1_swap : K1 ⊓ K1.map σ.toMonoidHom = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]; intro k ⟨hk1, hk2⟩
        rcases hk2 with ⟨k', hk', rfl⟩
        apply hfaith; ext v
        have hv : v ∈ U ⊔ qU := by rw [hsup_top]; trivial
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, _, ⟨u', hu', rfl⟩, rfl⟩
        have h1 := hq_conj k' u'; rw [hk' u' hu'] at h1
        have hk1u : ρ (σ k') u = u := hk1 u hu
        change ρ (σ k') (u + q u') = (ρ 1) (u + q u')
        rw [map_add, hk1u, ← h1, map_one]; rfl
      have hle_q := card_invSet_le_card_quotient_of_swapped_kernels hK_odd σ hσ2 K1 hK1_swap
      have hgl := card_p3_le_gl_F13 (hK.to_quotient K1) (subRep ρ U hUK) (subRep_injective ρ U hUK)
      have hleg := two_mul_v3_factorial_le r hr_pos
      calc (invSet σ).card ≤ Fintype.card (K ⧸ K1) := hle_q
      _ ≤ 3 ^ (r + (Nat.factorial r).factorization 3) := hgl
      _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    -- `V` is irreducible under `K`:
    have hirred_K : ∀ U : Submodule (ZMod 13) V, (∀ k : K, ∀ v ∈ U, ρ k v ∈ U) → U = ⊥ ∨ U = ⊤ := by
      intro U hUK; by_contra h; push Not at h; exact hred_K ⟨U, hUK, h.1, h.2⟩
    rcases noncyclic_abelian_normal_of_odd_pgroup (p := 3) (by decide) hK σ hσ2 with
      ⟨g0, hg0_top⟩ | ⟨A, hA_norm, hA_σ, hA_comm, E, hEA, hE_card, hE_exp⟩
    ·
      have hK_comm : ∀ x y : K, x * y = y * x := by
        intro x y
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hg0_top]; trivial : x ∈ Subgroup.zpowers g0) with ⟨mx, rfl⟩
        rcases Subgroup.mem_zpowers_iff.mp (by rw [hg0_top]; trivial : y ∈ Subgroup.zpowers g0) with ⟨my, rfl⟩
        rw [← zpow_add, add_comm, zpow_add]
      have hfpf : ∀ (k : K) (v : V), v ≠ 0 → ρ k v = v → k = 1 := by
        intro k v hv0 hkv
        let FixK : Submodule (ZMod 13) V := LinearMap.ker ((ρ k).toLinearMap - LinearMap.id)
        have hFix_inv : ∀ (h : K) (u : V), u ∈ FixK → ρ h u ∈ FixK := fun h u hu => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu ⊢
          change ρ k u = u at hu; change ρ k (ρ h u) = ρ h u
          have h1 : ρ k (ρ h u) = ρ (k * h) u := by rw [map_mul]; rfl
          have h2 : ρ h (ρ k u) = ρ (h * k) u := by rw [map_mul]; rfl
          rw [h1, hK_comm k h, ← h2, hu]
        have hFix_ne : FixK ≠ ⊥ := fun hbot => hv0 (by
          have hv_mem : v ∈ FixK := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact hkv
          rw [hbot, Submodule.mem_bot] at hv_mem; exact hv_mem)
        have hFix_top : FixK = ⊤ := (hirred_K FixK hFix_inv).resolve_left hFix_ne
        apply hfaith; ext u
        have hu : u ∈ FixK := by rw [hFix_top]; trivial
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu
        change ρ k u = (ρ 1) u; rw [map_one]; exact hu
      have hinv_le_card : (invSet σ).card ≤ 3 ^ kK := by
        rw [← hkK]; exact Finset.card_le_univ _
      by_cases hk0 : kK = 0
      · rw [hk0, pow_zero] at hinv_le_card; exact hinv_le_card.trans (Nat.one_le_pow _ 3 (by omega))
      · by_cases hk1 : kK = 1
        · by_cases hd1 : d = 1
          ·
            obtain ⟨v0, hv0⟩ := hV_nt
            have hspan1 : Submodule.span (ZMod 13) {v0} = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by
                rw [finrank_span_singleton hv0, hd, hd1])
            have hσ_eq_id : ∀ k : K, σ k = k := by
              intro k
              have hscalar : ∀ f : V ≃ₗ[ZMod 13] V, ∃ c : ZMod 13, ∀ v : V, f v = c • v := fun f => by
                have hf0 : f v0 ∈ Submodule.span (ZMod 13) {v0} := by rw [hspan1]; trivial
                rcases Submodule.mem_span_singleton.mp hf0 with ⟨c, hc⟩
                refine ⟨c, fun v => ?_⟩
                have hv : v ∈ Submodule.span (ZMod 13) {v0} := by rw [hspan1]; trivial
                rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
                rw [map_smul, ← hc, smul_comm]
              obtain ⟨ck, hck⟩ := hscalar (ρ k)
              obtain ⟨cq, hcq⟩ := hscalar q
              apply hfaith; ext v
              have h1 := hq_conj k v
              rw [hcq, hck, hcq, smul_comm] at h1
              have hcq_ne : cq ≠ 0 := fun h0 => by
                have h2 := hq2 v0; rw [hcq, hcq, h0, zero_smul] at h2; exact hv0 (neg_eq_zero.mp h2.symm)
              have h2 : cq • (ρ (σ k) v - ρ k v) = 0 := by
                have hqσ : q (ρ (σ k) v) = cq • ρ k v := by
                  rw [hq_conj (σ k) v, hσ2 k, hcq v, map_smul]
                rw [smul_sub, ← hcq (ρ (σ k) v), hqσ, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left hcq_ne)
            have hinv1 : invSet σ = {1} := by
              ext k; simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro h; rw [hσ_eq_id k] at h
                have hk2 : k ^ 2 = 1 := by rw [sq, ← eq_inv_iff_mul_eq_one]; exact h
                have hdvd : orderOf k ∣ 2 := orderOf_dvd_of_pow_eq_one hk2
                have hodd_ord : Odd (orderOf k) := hK_odd.of_dvd_nat (orderOf_dvd_card (x := k))
                rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
                · exact orderOf_eq_one_iff.mp h1
                · rw [h2] at hodd_ord; exact absurd hodd_ord (by decide)
              · rintro rfl; simp
            rw [hinv1, Finset.card_singleton]; exact Nat.one_le_pow _ 3 (by omega)
          ·
            rw [hk1, pow_one] at hinv_le_card
            exact hinv_le_card.trans (calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega))
        ·
          have hdvd := fpf_card_dvd_card_sub_one ρ hfpf
          have hcardV : Fintype.card V = 13 ^ d := by rw [card_eq_prime_pow_finrank (p := 13), hd]
          rw [hkK, hcardV] at hdvd
          have h13_ne : 13 ^ d - 1 ≠ 0 := by
            have : 13 ≤ 13 ^ d := calc 13 = 13 ^ 1 := (pow_one 13).symm
              _ ≤ 13 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
            omega
          have hkK_le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h13_ne).mp hdvd
          have hv3 := v3_13pow_sub_one_le hd_pos
          have hd_ge : 3 ^ (kK - 1) ≤ d :=
            Nat.le_of_dvd (by omega) ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega))
          have h3ge : ∀ e : ℕ, 2 ≤ e → e + 1 ≤ 3 ^ (e - 1) := by
            intro e; induction e with
            | zero => omega
            | succ e ihe =>
              intro he; by_cases he2 : e + 1 = 2
              · rw [he2]; decide
              · have := ihe (by omega)
                rw [show e + 1 - 1 = (e - 1) + 1 by omega, pow_succ]; omega
          have hle_exp : kK ≤ d - 1 := by have := h3ge kK (by omega); omega
          exact hinv_le_card.trans (Nat.pow_le_pow_right (by omega) hle_exp)
    ·
      let : A.Normal := hA_norm
      let Ω : Subgroup K :=
        { carrier := {x : K | x ∈ A ∧ x ^ 3 = 1}
          one_mem' := ⟨A.one_mem, one_pow 3⟩
          mul_mem' := fun {a b} ⟨haA, ha3⟩ ⟨hbA, hb3⟩ =>
            ⟨A.mul_mem haA hbA, by rw [(show Commute a b from hA_comm a haA b hbA).mul_pow 3, ha3, hb3, one_mul]⟩
          inv_mem' := fun {a} ⟨haA, ha3⟩ =>
            ⟨A.inv_mem haA, by rw [inv_pow, ha3, inv_one]⟩ }
      have hΩ_norm : Ω.Normal :=
        { conj_mem := fun n ⟨hnA, hn3⟩ g =>
            ⟨hA_norm.conj_mem n hnA g, by rw [conj_pow, hn3, mul_one, mul_inv_cancel]⟩ }
      have hΩ_σ : ∀ x ∈ Ω, σ x ∈ Ω := fun x ⟨hxA, hx3⟩ => ⟨hA_σ x hxA, by rw [← map_pow, hx3, map_one]⟩
      have hΩ_comm : ∀ a ∈ Ω, ∀ b ∈ Ω, a * b = b * a := fun a ha b hb => hA_comm a ha.1 b hb.1
      have hΩ_exp : ∀ a ∈ Ω, a ^ 3 = 1 := fun _ ha => ha.2
      have hΩ_gt3 : 3 < Fintype.card Ω := by
        let emb : E → Ω := fun x => ⟨x.1, ⟨hEA x.2, hE_exp x.1 x.2⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Subtype.ext (show a.1 = b.1 from congrArg (fun z : Ω => z.1) h)
        have hle : Fintype.card E ≤ Fintype.card Ω := Fintype.card_le_of_injective emb hemb_inj
        omega
      obtain ⟨hindep, hspan_Χ, hact_map, hact_Χ, hact_mul, hact_one, htrans, ⟨a, ha_ge1, hΧ_card⟩, hdim_all⟩ :=
        imprimitive_decomp_of_noncyclic_elem3_normal hK ρ hfaith hirred_K hV_nt Ω hΩ_comm hΩ_exp hΩ_gt3
      let Eig := eigSubmodule ρ Ω
      let Χ := eigSupport ρ Ω
      let act := eigConjAct Ω
      change ∀ χ, Eig χ ⊓ (⨆ (χ' : Ω →* (ZMod 13)ˣ) (_ : χ' ≠ χ), Eig χ') = ⊥ at hindep
      change (⨆ χ ∈ Χ, Eig χ) = ⊤ at hspan_Χ
      change ∀ g χ v, v ∈ Eig χ → ρ g v ∈ Eig (act g χ) at hact_map
      change ∀ g χ, χ ∈ Χ → act g χ ∈ Χ at hact_Χ
      change ∀ g1 g2 χ, act (g1 * g2) χ = act g1 (act g2 χ) at hact_mul
      change ∀ χ, act 1 χ = χ at hact_one
      change ∀ χ1 ∈ Χ, ∀ χ2 ∈ Χ, ∃ g : K, act g χ1 = χ2 at htrans
      change Χ.card = 3 ^ a at hΧ_card
      change ∀ χ ∈ Χ, Module.finrank (ZMod 13) V = Χ.card * Module.finrank (ZMod 13) (Eig χ) ∧
        1 ≤ Module.finrank (ZMod 13) (Eig χ) at hdim_all
      let m := Χ.card
      have hm_ge3 : 3 ≤ m := by
        change 3 ≤ Χ.card; rw [hΧ_card]
        calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha_ge1
      obtain ⟨χ0, hχ0⟩ := Finset.card_pos.mp (by omega : 0 < Χ.card)
      let t := Module.finrank (ZMod 13) (Eig χ0)
      have ht_pos : 1 ≤ t := (hdim_all χ0 hχ0).2
      have hd_mt : d = m * t := by rw [← hd]; exact (hdim_all χ0 hχ0).1
      have ht_lt_d : t < d := by nlinarith
      have hdim_t : ∀ χ ∈ Χ, Module.finrank (ZMod 13) (Eig χ) = t := fun χ hχ => by
        have h1 := (hdim_all χ hχ).1; rw [hd] at h1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (h1.symm.trans hd_mt)
      -- Involution `τ` on `Χ` induced by `q`: `(τ χ)(x) = χ(σ x)`:
      let τ : (Ω →* (ZMod 13)ˣ) → (Ω →* (ZMod 13)ˣ) := fun χ =>
        { toFun := fun x => χ ⟨σ x.1, hΩ_σ x.1 x.2⟩
          map_one' := by
            have h1 : (⟨σ (1 : Ω).1, hΩ_σ (1 : Ω).1 (1 : Ω).2⟩ : Ω) = 1 := Subtype.ext (map_one σ)
            exact (congrArg χ h1).trans (map_one χ)
          map_mul' := fun x y => by
            have h2 : (⟨σ (x * y).1, hΩ_σ (x * y).1 (x * y).2⟩ : Ω) =
              ⟨σ x.1, hΩ_σ x.1 x.2⟩ * ⟨σ y.1, hΩ_σ y.1 y.2⟩ := Subtype.ext (map_mul σ x.1 y.1)
            exact (congrArg χ h2).trans (map_mul χ _ _) }
      have hτ2 : ∀ χ, τ (τ χ) = χ := fun χ =>
        MonoidHom.ext fun x => congrArg χ (Subtype.ext (hσ2 x.1))
      have hq_τ : ∀ (χ : Ω →* (ZMod 13)ˣ) (v : V), v ∈ Eig χ → q v ∈ Eig (τ χ) := by
        intro χ v hv x
        have h1 := hq_conj (σ x.1) v
        rw [hσ2] at h1
        rw [← h1, hv ⟨σ x.1, hΩ_σ x.1 x.2⟩, map_smul]; rfl
      have hτ_Χ : ∀ χ ∈ Χ, τ χ ∈ Χ := fun χ hχ => by
        have hne : Eig χ ≠ ⊥ := (Finset.mem_filter.mp hχ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot => hne ?_⟩
        rw [eq_bot_iff]; intro v hv
        have hmem : q v ∈ Eig (τ χ) := hq_τ χ v hv
        change q v ∈ eigSubmodule ρ Ω (τ χ) at hmem
        rw [hbot, Submodule.mem_bot] at hmem
        rw [Submodule.mem_bot]; exact q.injective (by rw [hmem, map_zero])
      have hact_τ : ∀ (k : K) (χ : Ω →* (ZMod 13)ˣ), act (σ k) (τ χ) = τ (act k χ) := by
        intro k χ; refine MonoidHom.ext fun x => congrArg χ (Subtype.ext ?_)
        change σ ((σ k)⁻¹ * x.1 * σ k) = k⁻¹ * σ x.1 * k
        rw [map_mul, map_mul, map_inv, hσ2]
      -- Kernel `N` of `K` permuting `Χ`:
      let N : Subgroup K :=
        { carrier := {k : K | ∀ χ ∈ Χ, act k χ = χ}
          one_mem' := fun χ _ => hact_one χ
          mul_mem' := fun {k1 k2} h1 h2 χ hχ => by
            rw [hact_mul, h2 χ hχ, h1 χ hχ]
          inv_mem' := fun {k} hk χ hχ => by
            calc act k⁻¹ χ = act k⁻¹ (act k χ) := by rw [hk χ hχ]
            _ = act (k⁻¹ * k) χ := (hact_mul k⁻¹ k χ).symm
            _ = χ := by rw [inv_mul_cancel, hact_one] }
      have hN_norm : N.Normal :=
        { conj_mem := fun n hn g χ hχ => by
            rw [hact_mul, hact_mul, hn (act g⁻¹ χ) (hact_Χ g⁻¹ χ hχ), ← hact_mul, mul_inv_cancel, hact_one] }
      have hN_σ : ∀ n ∈ N, σ n ∈ N := fun n hn χ hχ => by
        have h1 := hact_τ n (τ χ)
        rw [hτ2, hn (τ χ) (hτ_Χ χ hχ), hτ2] at h1; exact h1
      obtain ⟨σN, σQ, hσN, hσQ, hσN2, hσQ2, hsplit_N⟩ := card_invSet_le_mul_quotient hK_odd σ hσ2 N hN_σ
      have hQ_le_fac : (invSet σQ).card ≤ 3 ^ (Nat.factorial m).factorization 3 := by
        have h1 : (invSet σQ).card ≤ Fintype.card (K ⧸ N) := Finset.card_le_univ _
        let permHom : K →* Equiv.Perm Χ :=
          { toFun := fun k =>
              { toFun := fun χ => ⟨act k χ.1, hact_Χ k χ.1 χ.2⟩
                invFun := fun χ => ⟨act k⁻¹ χ.1, hact_Χ k⁻¹ χ.1 χ.2⟩
                left_inv := fun χ => Subtype.ext (by dsimp only; rw [← hact_mul, inv_mul_cancel, hact_one])
                right_inv := fun χ => Subtype.ext (by dsimp only; rw [← hact_mul, mul_inv_cancel, hact_one]) }
            map_one' := by apply Equiv.ext; intro χ; exact Subtype.ext (hact_one χ.1)
            map_mul' := fun k1 k2 => by apply Equiv.ext; intro χ; exact Subtype.ext (hact_mul k1 k2 χ.1) }
        let liftPerm : (K ⧸ N) →* Equiv.Perm Χ :=
          QuotientGroup.lift N permHom (fun n hn => by
            apply Equiv.ext; intro χ; exact Subtype.ext (hn χ.1 χ.2))
        have hlift_inj : Function.Injective liftPerm := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro q hq
          obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N q
          refine (mk'_eq_one_iff N k).mpr fun χ hχ => ?_
          exact congrArg Subtype.val (Equiv.congr_fun hq ⟨χ, hχ⟩)
        have hQ_dvd_perm : Fintype.card (K ⧸ N) ∣ Nat.factorial m := by
          have hcard_range : Nat.card liftPerm.range = Fintype.card (K ⧸ N) := by
            rw [Nat.card_congr (Equiv.ofBijective (fun x => (⟨liftPerm x, x, rfl⟩ : liftPerm.range))
              ⟨fun a b h => hlift_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm,
              Nat.card_eq_fintype_card]
          have hd0 := Subgroup.card_subgroup_dvd_card liftPerm.range
          rw [hcard_range, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe] at hd0
          exact hd0
        obtain ⟨rQ, hrQ⟩ := (hK.to_quotient N).exists_card_eq
        rw [Nat.card_eq_fintype_card] at hrQ
        rw [hrQ] at hQ_dvd_perm h1
        have hrQ_le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Nat.factorial_ne_zero m)).mp hQ_dvd_perm
        exact h1.trans (Nat.pow_le_pow_right (by omega) hrQ_le)
      let Fix : Finset (Ω →* (ZMod 13)ˣ) := Χ.filter (fun χ => τ χ = χ)
      let Moved : Finset (Ω →* (ZMod 13)ˣ) := Χ.filter (fun χ => τ χ ≠ χ)
      let Pairs : Finset (Finset (Ω →* (ZMod 13)ˣ)) := Moved.image (fun χ => ({χ, τ χ} : Finset _))
      let s := Fix.card
      let p := Pairs.card
      have hMoved_card : Moved.card = 2 * p := by
        have hbi : Moved = Pairs.biUnion id := by
          ext χ; simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · intro hχ; exact ⟨{χ, τ χ}, ⟨χ, hχ, rfl⟩, Finset.mem_insert_self _ _⟩
          · rintro ⟨P0, ⟨χ', hχ', rfl⟩, hmem⟩
            rcases Finset.mem_insert.mp hmem with rfl | hmem2
            · exact hχ'
            · rw [Finset.mem_singleton.mp hmem2]
              have hχ'm := Finset.mem_filter.mp hχ'
              exact Finset.mem_filter.mpr ⟨hτ_Χ χ' hχ'm.1, fun h => hχ'm.2 (by rw [← h, hτ2])⟩
        have hdisj_P : (Pairs : Set (Finset (Ω →* (ZMod 13)ˣ))).PairwiseDisjoint id := by
          intro P1 hP1 P2 hP2 hne
          rcases Finset.mem_image.mp hP1 with ⟨χ1, hχ1, rfl⟩
          rcases Finset.mem_image.mp hP2 with ⟨χ2, hχ2, rfl⟩
          change Disjoint ({χ1, τ χ1} : Finset _) ({χ2, τ χ2} : Finset _)
          rw [Finset.disjoint_left]
          intro χ h1 h2
          have hpair_eq : ({χ1, τ χ1} : Finset _) = {χ2, τ χ2} := by
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · rcases Finset.mem_insert.mp h2 with rfl | h2'
              · rfl
              · rw [Finset.mem_singleton.mp h2', hτ2]; exact Finset.pair_comm _ _
            · rw [Finset.mem_singleton.mp h1'] at h2
              rcases Finset.mem_insert.mp h2 with h21 | h22
              · rw [← h21, hτ2]; exact Finset.pair_comm _ _
              · rw [Finset.mem_singleton.mp h22] at h1'
                have : χ1 = χ2 := by
                  have hτeq := congrArg τ (Finset.mem_singleton.mp h22)
                  rw [hτ2, hτ2] at hτeq; exact hτeq
                rw [this]
          exact hne hpair_eq
        have hP_card2 : ∀ P0 ∈ Pairs, P0.card = 2 := by
          intro P0 hP0; rcases Finset.mem_image.mp hP0 with ⟨χ, hχ, rfl⟩
          exact Finset.card_pair (Ne.symm (Finset.mem_filter.mp hχ).2)
        rw [hbi, Finset.card_biUnion hdisj_P]
        calc ∑ P0 ∈ Pairs, P0.card = ∑ _P0 ∈ Pairs, 2 := Finset.sum_congr rfl hP_card2
        _ = 2 * p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsp_m : s + 2 * p = m := by
        have hun : Fix ∪ Moved = Χ := by
          ext χ; simp only [Fix, Moved, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro hχ
            by_cases hτ : τ χ = χ
            · exact Or.inl ⟨hχ, hτ⟩
            · exact Or.inr ⟨hχ, hτ⟩
        have hdisj : Disjoint Fix Moved := Finset.disjoint_left.mpr fun χ h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have h := Finset.card_union_of_disjoint hdisj
        rw [hun] at h; change m = s + Moved.card at h; omega
      have hs_pos : 1 ≤ s := by
        have hm_odd : Odd m := by change Odd Χ.card; rw [hΧ_card]; exact Odd.pow (by decide : Odd 3)
        rcases hm_odd with ⟨q0, hq0⟩; omega
      let ρN : N →* (V ≃ₗ[ZMod 13] V) := ρ.comp N.subtype
      have hN_pg : IsPGroup 3 N := hK.to_subgroup N
      have hN_odd : Odd (Fintype.card N) := by
        obtain ⟨kN, hkN⟩ := hN_pg.exists_card_eq
        rw [Nat.card_eq_fintype_card] at hkN; rw [hkN]; exact Odd.pow (by decide : Odd 3)
      have hN_eig : ∀ χ ∈ Χ, ∀ (n : N) (v : V), v ∈ Eig χ → ρN n v ∈ Eig χ := fun χ hχ n v hv => by
        have h1 := hact_map n.1 χ v hv
        rwa [n.2 χ hχ] at h1
      have hN_q_conj : ∀ (n : N) (v : V), q (ρN n v) = ρN (σN n) (q v) := fun n v => by
        change q (ρ n.1 v) = ρ (σN n).1 (q v); rw [hσN n]; exact hq_conj n.1 v
      -- Build the indexed family over `Fix ⊕ Pairs`:
      let orbSub : (Ω →* (ZMod 13)ˣ) ⊕ Finset (Ω →* (ZMod 13)ˣ) → Submodule (ZMod 13) V
        | Sum.inl χ => if χ ∈ Fix then Eig χ else ⊥
        | Sum.inr P0 => if hP0 : P0 ∈ Pairs then
            let χ := (Finset.mem_image.mp hP0).choose
            Eig χ ⊔ Eig (τ χ) else ⊥
      have horbSub_N : ∀ i, ∀ (n : N) (v : V), v ∈ orbSub i → ρN n v ∈ orbSub i := by
        rintro (χ | P0) n v hv
        · dsimp [orbSub] at hv ⊢
          split_ifs at hv ⊢ with hχ
          · exact hN_eig χ (Finset.mem_filter.mp hχ).1 n v hv
          · rw [Submodule.mem_bot] at hv; rw [hv, map_zero]; exact Submodule.zero_mem _
        · dsimp [orbSub] at hv ⊢
          split_ifs at hv ⊢ with hP0
          · have hχ_m := (Finset.mem_image.mp hP0).choose_spec.1
            have hχ_Χ := (Finset.mem_filter.mp hχ_m).1
            rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, v2, hv2, rfl⟩
            rw [map_add]
            exact Submodule.add_mem_sup (hN_eig _ hχ_Χ n v1 hv1) (hN_eig _ (hτ_Χ _ hχ_Χ) n v2 hv2)
          · rw [Submodule.mem_bot] at hv; rw [hv, map_zero]; exact Submodule.zero_mem _
      have horbSub_q : ∀ i, ∀ v ∈ orbSub i, q v ∈ orbSub i := by
        rintro (χ | P0) v hv
        · dsimp [orbSub] at hv ⊢
          split_ifs at hv ⊢ with hχ
          · have h1 := hq_τ χ v hv
            rwa [(Finset.mem_filter.mp hχ).2] at h1
          · rw [Submodule.mem_bot] at hv; rw [hv, map_zero]; exact Submodule.zero_mem _
        · dsimp [orbSub] at hv ⊢
          split_ifs at hv ⊢ with hP0
          · rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, v2, hv2, rfl⟩
            rw [map_add, add_comm]
            have h2 := hq_τ _ v2 hv2; rw [hτ2] at h2
            exact Submodule.add_mem_sup h2 (hq_τ _ v1 hv1)
          · rw [Submodule.mem_bot] at hv; rw [hv, map_zero]; exact Submodule.zero_mem _
      let sIdx : Finset ((Ω →* (ZMod 13)ˣ) ⊕ Finset (Ω →* (ZMod 13)ˣ)) := Fix.disjSum Pairs
      have hN_bound_all :
          ∀ (K_i : ((Ω →* (ZMod 13)ˣ) ⊕ Finset (Ω →* (ZMod 13)ˣ)) → Subgroup N)
            [∀ i, (K_i i).Normal],
            (∀ i, K_i i = subKer ρN (orbSub i)) →
            (invSet σN).card ≤ 3 ^ (s * (t - 1)) * 3 ^ (p * (t + (Nat.factorial t).factorization 3)) := by
        intro K_i _ hKi_eq
        have hKi_inf : (⨅ i ∈ sIdx, K_i i) = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]; intro n hn
          apply Subtype.ext; apply hfaith; ext v
          have htop : (⨆ χ ∈ Χ, Eig χ) = ⊤ := hspan_Χ
          have hfix_top : (⨆ χ ∈ Χ, Eig χ) ≤ LinearMap.ker ((ρ n.1).toLinearMap - LinearMap.id) := by
            refine iSup_le fun χ => iSup_le fun hχ => fun u hu => ?_
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
            by_cases hτ : τ χ = χ
            · have hχFix : χ ∈ Fix := Finset.mem_filter.mpr ⟨hχ, hτ⟩
              have hmem : Sum.inl χ ∈ sIdx := Finset.mem_disjSum.mpr (Or.inl ⟨χ, hχFix, rfl⟩)
              rw [Subgroup.mem_iInf] at hn
              have hn_i : n ∈ subKer ρN (orbSub (Sum.inl χ)) := by
                rw [← hKi_eq (Sum.inl χ)]
                have h1 := hn (Sum.inl χ); rw [Subgroup.mem_iInf] at h1; exact h1 hmem
              exact hn_i u (by dsimp [orbSub]; simp only [hχFix, ↓reduceIte]; exact hu)
            · have hχM : χ ∈ Moved := Finset.mem_filter.mpr ⟨hχ, hτ⟩
              let P0 : Finset (Ω →* (ZMod 13)ˣ) := {χ, τ χ}
              have hP0_mem : P0 ∈ Pairs := Finset.mem_image.mpr ⟨χ, hχM, rfl⟩
              have hmem : Sum.inr P0 ∈ sIdx := Finset.mem_disjSum.mpr (Or.inr ⟨P0, hP0_mem, rfl⟩)
              rw [Subgroup.mem_iInf] at hn
              have hn_i : n ∈ subKer ρN (orbSub (Sum.inr P0)) := by
                rw [← hKi_eq (Sum.inr P0)]
                have h1 := hn (Sum.inr P0); rw [Subgroup.mem_iInf] at h1; exact h1 hmem
              have hu_orb : u ∈ orbSub (Sum.inr P0) := by
                dsimp [orbSub]; simp only [hP0_mem, ↓reduceDIte]
                have hspec := (Finset.mem_image.mp hP0_mem).choose_spec.2
                have hχ_in : χ ∈ ({(Finset.mem_image.mp hP0_mem).choose, τ (Finset.mem_image.mp hP0_mem).choose} : Finset _) := by
                  rw [hspec]; exact Finset.mem_insert_self χ {τ χ}
                rcases Finset.mem_insert.mp hχ_in with heq | hmem2
                · rw [← heq]; exact Submodule.mem_sup_left hu
                · rw [← Finset.mem_singleton.mp hmem2]; exact Submodule.mem_sup_right hu
              exact hn_i u hu_orb
          have hv : v ∈ LinearMap.ker ((ρ n.1).toLinearMap - LinearMap.id) :=
            hfix_top (by rw [htop]; trivial)
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
          change ρ n.1 v = (ρ 1) v; rw [map_one]; exact hv
        have hKi_σ : ∀ i, ∀ n ∈ K_i i, σN n ∈ K_i i := fun i n hn => by
          rw [hKi_eq i] at hn ⊢
          intro u hu
          have h1 := hN_q_conj n (-(q u))
          rw [hn (-(q u)) ((orbSub i).neg_mem (horbSub_q i u hu)), map_neg, hq2 u, neg_neg] at h1
          exact h1.symm
        let σKi : ∀ i, MulAut (N ⧸ K_i i) := fun i =>
          let hom : (N ⧸ K_i i) →* (N ⧸ K_i i) :=
            QuotientGroup.lift (K_i i) ((QuotientGroup.mk' (K_i i)).comp σN.toMonoidHom)
              (fun n hn => (mk'_eq_one_iff (K_i i) (σN n)).mpr (hKi_σ i n hn))
          have h2 : ∀ x, hom (hom x) = x := fun x => by
            obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (K_i i) x
            change QuotientGroup.mk' (K_i i) (σN (σN n)) = QuotientGroup.mk' (K_i i) n
            rw [hσN2 n]
          { toFun := hom, invFun := hom, left_inv := h2, right_inv := h2, map_mul' := hom.map_mul' }
        have hN_prod := card_invSet_le_prod_quotients σN sIdx K_i hKi_inf σKi (fun _ _ _ => rfl)
        rw [Finset.prod_disjSum] at hN_prod
        have hFix_bd : ∀ χ ∈ Fix, (invSet (σKi (Sum.inl χ))).card ≤ 3 ^ (t - 1) := by
          intro χ hχ
          have hχ_Χ := (Finset.mem_filter.mp hχ).1
          have hU_eq : orbSub (Sum.inl χ) = Eig χ := by dsimp [orbSub]; simp only [hχ, ↓reduceIte]
          have hU_dim : Module.finrank (ZMod 13) (orbSub (Sum.inl χ)) = t := by
            rw [hU_eq]; exact hdim_t χ hχ_Χ
          let qU : orbSub (Sum.inl χ) ≃ₗ[ZMod 13] orbSub (Sum.inl χ) :=
            { toFun := fun u => ⟨q u.1, horbSub_q (Sum.inl χ) u.1 u.2⟩
              invFun := fun u => ⟨-(q u.1), (orbSub (Sum.inl χ)).neg_mem (horbSub_q (Sum.inl χ) u.1 u.2)⟩
              left_inv := fun u => Subtype.ext (by simp [hq2 u.1])
              right_inv := fun u => Subtype.ext (by simp [map_neg, hq2 u.1])
              map_add' := fun u v => Subtype.ext (map_add q u.1 v.1)
              map_smul' := fun c u => Subtype.ext (map_smul q c u.1) }
          -- Build faithful rep directly on `N ⧸ K_i (Sum.inl χ)` using `hKi_eq`:
          let restrictU : N →* (orbSub (Sum.inl χ) ≃ₗ[ZMod 13] orbSub (Sum.inl χ)) :=
            { toFun := fun n =>
                { toFun := fun u => ⟨ρN n u.1, horbSub_N (Sum.inl χ) n u.1 u.2⟩
                  invFun := fun u => ⟨ρN n⁻¹ u.1, horbSub_N (Sum.inl χ) n⁻¹ u.1 u.2⟩
                  left_inv := fun u => Subtype.ext (by
                    dsimp only; have h : ρN n⁻¹ (ρN n u.1) = ρN (n⁻¹ * n) u.1 := by rw [map_mul]; rfl
                    rw [h, inv_mul_cancel, map_one]; rfl)
                  right_inv := fun u => Subtype.ext (by
                    dsimp only; have h : ρN n (ρN n⁻¹ u.1) = ρN (n * n⁻¹) u.1 := by rw [map_mul]; rfl
                    rw [h, mul_inv_cancel, map_one]; rfl)
                  map_add' := fun u v => Subtype.ext (map_add (ρN n) u.1 v.1)
                  map_smul' := fun c u => Subtype.ext (map_smul (ρN n) c u.1) }
              map_one' := by ext u; simp
              map_mul' := fun n1 n2 => by ext u; change ρN (n1 * n2) u.1 = ρN n1 (ρN n2 u.1); rw [map_mul]; rfl }
          let repU : (N ⧸ K_i (Sum.inl χ)) →* (orbSub (Sum.inl χ) ≃ₗ[ZMod 13] orbSub (Sum.inl χ)) :=
            QuotientGroup.lift (K_i (Sum.inl χ)) restrictU (fun n hn => by
              rw [hKi_eq] at hn; ext u; exact hn u.1 u.2)
          have hrepU_inj : Function.Injective repU := by
            rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro q0 hq0
            obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ q0
            refine (mk'_eq_one_iff _ n).mpr ?_
            rw [hKi_eq]; intro u hu
            exact congrArg Subtype.val (LinearEquiv.congr_fun hq0 ⟨u, hu⟩)
          exact ih t ht_lt_d (N ⧸ K_i (Sum.inl χ)) (orbSub (Sum.inl χ)) hU_dim ht_pos
            (hN_pg.to_quotient _) repU hrepU_inj qU (σKi (Sum.inl χ))
            (fun u => Subtype.ext (hq2 u.1))
            (fun x => by
              obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ x
              change QuotientGroup.mk' _ (σN (σN n)) = QuotientGroup.mk' _ n; rw [hσN2])
            (fun x u => by
              obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ x
              exact Subtype.ext (hN_q_conj n u.1))
        have hPairs_bd : ∀ P0 ∈ Pairs, (invSet (σKi (Sum.inr P0))).card ≤ 3 ^ (t + (Nat.factorial t).factorization 3) := by
          intro P0 hP0
          let χ := (Finset.mem_image.mp hP0).choose
          have hχ_M : χ ∈ Moved := (Finset.mem_image.mp hP0).choose_spec.1
          have hχ_Χ : χ ∈ Χ := (Finset.mem_filter.mp hχ_M).1
          have hU_eq : orbSub (Sum.inr P0) = Eig χ ⊔ Eig (τ χ) := by
            dsimp [orbSub]; simp only [hP0, ↓reduceDIte]; rfl
          let K1 : Subgroup N := subKer ρN (Eig χ)
          let : K1.Normal := subKer_normal ρN (Eig χ) (hN_eig χ hχ_Χ)
          let K1bar : Subgroup (N ⧸ K_i (Sum.inr P0)) := K1.map (QuotientGroup.mk' (K_i (Sum.inr P0)))
          have hK1bar_norm : K1bar.Normal :=
            { conj_mem := fun y hy q0 => by
                rcases hy with ⟨n, hn, rfl⟩
                obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q0
                exact ⟨g * n * g⁻¹, (subKer_normal ρN (Eig χ) (hN_eig χ hχ_Χ)).conj_mem n hn g, by simp⟩ }
          have hK1bar_swap : K1bar ⊓ K1bar.map (σKi (Sum.inr P0)).toMonoidHom = ⊥ := by
            rw [Subgroup.eq_bot_iff_forall]; intro x ⟨hx1, hx2⟩
            rcases hx1 with ⟨n1, hn1, rfl⟩
            rcases hx2 with ⟨y, ⟨n2, hn2, rfl⟩, hy⟩
            refine (mk'_eq_one_iff (K_i (Sum.inr P0)) n1).mpr ?_
            rw [hKi_eq]; intro u hu
            rw [hU_eq] at hu
            rcases Submodule.mem_sup.mp hu with ⟨v1, hv1, v2, hv2, rfl⟩
            rw [map_add, hn1 v1 hv1]
            congr 1
            have heq_on : ∀ w ∈ orbSub (Sum.inr P0), ρN n1 w = ρN (σN n2) w := fun w hw => by
              have hdiff : (σN n2)⁻¹ * n1 ∈ K_i (Sum.inr P0) := (QuotientGroup.eq (s := K_i (Sum.inr P0))).mp hy
              rw [hKi_eq] at hdiff
              have h1 := hdiff w hw
              have h2 : ρN (σN n2) (ρN ((σN n2)⁻¹ * n1) w) = ρN n1 w := by
                rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
              rw [h1] at h2; exact h2.symm
            rw [heq_on v2 (by rw [hU_eq]; exact Submodule.mem_sup_right hv2)]
            have hqv2 : -(q v2) ∈ Eig χ := by
              have h1 := hq_τ (τ χ) v2 hv2; rw [hτ2] at h1; exact (Eig χ).neg_mem h1
            have h2 := hN_q_conj n2 (-(q v2))
            rw [hn2 (-(q v2)) hqv2, map_neg, hq2 v2, neg_neg] at h2
            exact h2.symm
          have hQ_odd : Odd (Fintype.card (N ⧸ K_i (Sum.inr P0))) := by
            obtain ⟨r, hr⟩ := (hN_pg.to_quotient (K_i (Sum.inr P0))).exists_card_eq
            rw [Nat.card_eq_fintype_card] at hr; rw [hr]; exact Odd.pow (by decide : Odd 3)
          have hσKi2 : ∀ x, σKi (Sum.inr P0) (σKi (Sum.inr P0) x) = x := fun x => by
            obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ x
            change QuotientGroup.mk' _ (σN (σN n)) = QuotientGroup.mk' _ n; rw [hσN2]
          have hle_q := card_invSet_le_card_quotient_of_swapped_kernels hQ_odd (σKi (Sum.inr P0)) hσKi2 K1bar hK1bar_swap
          let proj : N ⧸ K1 →* (N ⧸ K_i (Sum.inr P0)) ⧸ K1bar :=
            QuotientGroup.lift K1 ((QuotientGroup.mk' K1bar).comp (QuotientGroup.mk' (K_i (Sum.inr P0))))
              (fun n hn => (mk'_eq_one_iff K1bar _).mpr ⟨n, hn, rfl⟩)
          have hproj_surj : Function.Surjective proj := by
            intro z
            obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K1bar z
            obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (K_i (Sum.inr P0)) y
            exact ⟨QuotientGroup.mk' K1 n, rfl⟩
          have hcard_le : Fintype.card ((N ⧸ K_i (Sum.inr P0)) ⧸ K1bar) ≤ Fintype.card (N ⧸ K1) :=
            Fintype.card_le_of_surjective proj hproj_surj
          have hgl := card_p3_le_gl_F13 (hN_pg.to_quotient K1)
            (subRep ρN (Eig χ) (hN_eig χ hχ_Χ)) (subRep_injective ρN (Eig χ) (hN_eig χ hχ_Χ))
          rw [hdim_t χ hχ_Χ] at hgl
          exact hle_q.trans (hcard_le.trans hgl)
        have hFix_prod : ∏ χ ∈ Fix, (invSet (σKi (Sum.inl χ))).card ≤ 3 ^ (s * (t - 1)) := by
          calc ∏ χ ∈ Fix, (invSet (σKi (Sum.inl χ))).card
              ≤ ∏ _χ ∈ Fix, 3 ^ (t - 1) := Finset.prod_le_prod (fun χ hχ => hFix_bd χ hχ)
          _ = (3 ^ (t - 1)) ^ s := by rw [Finset.prod_const]
          _ = 3 ^ (s * (t - 1)) := by rw [← pow_mul, mul_comm]
        have hPairs_prod : ∏ P0 ∈ Pairs, (invSet (σKi (Sum.inr P0))).card ≤
            3 ^ (p * (t + (Nat.factorial t).factorization 3)) := by
          calc ∏ P0 ∈ Pairs, (invSet (σKi (Sum.inr P0))).card
              ≤ ∏ _P0 ∈ Pairs, 3 ^ (t + (Nat.factorial t).factorization 3) :=
                Finset.prod_le_prod (fun P0 hP0 => hPairs_bd P0 hP0)
          _ = (3 ^ (t + (Nat.factorial t).factorization 3)) ^ p := by rw [Finset.prod_const]
          _ = 3 ^ (p * (t + (Nat.factorial t).factorization 3)) := by rw [← pow_mul, mul_comm]
        exact hN_prod.trans (Nat.mul_le_mul hFix_prod hPairs_prod)
      have hN_bd := @hN_bound_all (fun i => subKer ρN (orbSub i))
        (fun i => subKer_normal ρN (orbSub i) (horbSub_N i)) (fun _ => rfl)
      have hleg_t := two_mul_v3_factorial_le t ht_pos
      have hleg_m := two_mul_v3_factorial_le m (by omega)
      have hexp_le : s * (t - 1) + p * (t + (Nat.factorial t).factorization 3) +
          (Nat.factorial m).factorization 3 ≤ d - 1 := by
        have h2 : 2 * (s * (t - 1) + p * (t + (Nat.factorial t).factorization 3) +
            (Nat.factorial m).factorization 3) ≤ 2 * (m * t - 1) := by
          zify [ht_pos, (by omega : 1 ≤ m), (by omega : 1 ≤ m * t)] at hleg_t hleg_m hsp_m hs_pos ht_pos ⊢
          nlinarith
        rw [hd_mt]; omega
      calc (invSet σ).card ≤ (invSet σN).card * (invSet σQ).card := hsplit_N
      _ ≤ (3 ^ (s * (t - 1)) * 3 ^ (p * (t + (Nat.factorial t).factorization 3))) *
            3 ^ (Nat.factorial m).factorization 3 :=
            Nat.mul_le_mul hN_bd hQ_le_fac
      _ = 3 ^ (s * (t - 1) + p * (t + (Nat.factorial t).factorization 3) +
            (Nat.factorial m).factorization 3) := by rw [← pow_add, ← pow_add]
      _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) hexp_le

/-! ## Section 7: Covering Arguments over `𝔽_13` and `𝔽_3` -/

/-- **Covering by eigenspaces (`eigensubgroup_union_contradiction`)**:
In `V ≅ 𝔽_13^d` (`d ≥ 1`), at most `3 ^ (d - 1)` subspaces each of dimension `≤ d / 2`
cannot cover `V \ {0}` (and in fact at most `2 * 9^r` subspaces of dim `r` cannot cover
`𝔽_13^(2r) \ {0}` for `r ≥ 2`). -/
lemma eigensubgroup_union_contradiction {ι V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V]
    (hV_nt : ∃ v : V, v ≠ 0) (s : Finset ι)
    (U : ι → Submodule (ZMod 13) V)
    (hcard_s : s.card ≤ 3 ^ (Module.finrank (ZMod 13) V - 1))
    (hdim_U : ∀ i ∈ s, 2 * Module.finrank (ZMod 13) (U i) ≤ Module.finrank (ZMod 13) V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ U i := by
  let d := Module.finrank (ZMod 13) V
  have hd_pos : 1 ≤ d := finrank_pos_of_nontrivial (p := 13) hV_nt
  let cov : Finset V := s.biUnion (fun i => Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i))
  have hcov_le : cov.card ≤ 3 ^ (d - 1) * (13 ^ (d / 2) - 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    have hterm : ∀ i ∈ s, (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card ≤ 13 ^ (d / 2) - 1 := by
      intro i hi
      have hUi_dim : Module.finrank (ZMod 13) (U i) ≤ d / 2 := by have := hdim_U i hi; omega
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
        change (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card = Fintype.card (U i) - 1
        have h1 : Fintype.card {u : U i // u ≠ 0} = Fintype.card (U i) - 1 := by
          change Fintype.card {u : U i // ¬ u = 0} = Fintype.card (U i) - 1; omega
        omega
      rw [hfilt, hUi_card]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hUi_dim) 1
    calc ∑ i ∈ s, (Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i)).card
        ≤ ∑ _i ∈ s, (13 ^ (d / 2) - 1) := Finset.sum_le_sum hterm
    _ = s.card * (13 ^ (d / 2) - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 ^ (d - 1) * (13 ^ (d / 2) - 1) := Nat.mul_le_mul_right _ hcard_s
  have hstrict : 3 ^ (d - 1) * (13 ^ (d / 2) - 1) < 13 ^ d - 1 := by
    by_cases hd1 : d = 1
    · rw [hd1]; decide
    · have hd2 : 2 ≤ d := by omega
      have hsq : (3 ^ (d - 1) * 13 ^ (d / 2)) ^ 2 < (13 ^ d) ^ 2 := by
        calc (3 ^ (d - 1) * 13 ^ (d / 2)) ^ 2
            = (3 ^ 2) ^ (d - 1) * 13 ^ (2 * (d / 2)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) 2, pow_mul, mul_comm (d / 2) 2]
        _ = 9 ^ (d - 1) * 13 ^ (2 * (d / 2)) := by norm_num
        _ ≤ 9 ^ (d - 1) * 13 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ < 13 ^ (d - 1) * 13 ^ d :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by omega)) (by positivity)
        _ < 13 ^ d * 13 ^ d :=
              Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) (by positivity)
        _ = (13 ^ d) ^ 2 := (sq (13 ^ d)).symm
      have hlt : 3 ^ (d - 1) * 13 ^ (d / 2) < 13 ^ d := by
        by_contra hge; push Not at hge
        have h2 := Nat.mul_le_mul hge hge; rw [← sq, ← sq] at h2; omega
      have h3ge : 3 ≤ 3 ^ (d - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h13ge : 1 ≤ 13 ^ (d / 2) := Nat.one_le_pow _ 13 (by omega)
      have hsub : 3 ^ (d - 1) * (13 ^ (d / 2) - 1) + 3 ^ (d - 1) = 3 ^ (d - 1) * 13 ^ (d / 2) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h13ge)]
      omega
  have hNZ : (Finset.univ.filter (fun v : V => v ≠ 0)).card = 13 ^ d - 1 := by
    rw [card_filter_ne_zero, card_eq_prime_pow_finrank (p := 13)]
  have hdiff : ((Finset.univ.filter (fun v : V => v ≠ 0)) \ cov).Nonempty := by
    apply Finset.card_pos.mp
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun v : V => v ≠ 0)) cov
    have hi : ((Finset.univ.filter (fun v : V => v ≠ 0)) ∩ cov).card ≤ cov.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨v, hv⟩ := hdiff
  rcases Finset.mem_sdiff.mp hv with ⟨hvNZ, hv_not⟩
  have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvNZ).2
  refine ⟨v, hv0, fun i hi hvU => hv_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0, hvU⟩⟩

/-- Twin covering lemma for `2 * 9^r < 13^r + 1` (`r ≥ 2`): in `V ≅ 𝔽_13^(2r)`, at most `2 * 9^r`
subspaces of dimension `r` cannot cover `V \ {0}`. -/
lemma eigensubgroup_union_contradiction_even {ι V : Type*} [AddCommGroup V]
    [Module (ZMod 13) V] [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    (hd : Module.finrank (ZMod 13) V = 2 * r) (s : Finset ι)
    (U : ι → Submodule (ZMod 13) V)
    (hcard_s : s.card ≤ 2 * 9 ^ r)
    (hdim_U : ∀ i ∈ s, Module.finrank (ZMod 13) (U i) ≤ r) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, v ∉ U i := by
  let cov : Finset V := s.biUnion (fun i => Finset.univ.filter (fun v : V => v ≠ 0 ∧ v ∈ U i))
  have hcov_le : cov.card ≤ (2 * 9 ^ r) * (13 ^ r - 1) := by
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
    _ ≤ (2 * 9 ^ r) * (13 ^ r - 1) := Nat.mul_le_mul_right _ hcard_s
  have h29_lt : 2 * 9 ^ r < 13 ^ r + 1 := by
    have hgen : ∀ n : ℕ, 2 ≤ n → 2 * 9 ^ n < 13 ^ n + 1 := by
      intro n; induction n with
      | zero => omega
      | succ n ihn =>
        intro hn; by_cases hn2 : n + 1 = 2
        · rw [hn2]; decide
        · have ih' := ihn (by omega)
          have h9 : 9 ^ (n + 1) = 9 * 9 ^ n := by rw [pow_succ, mul_comm]
          have h13 : 13 ^ (n + 1) = 13 * 13 ^ n := by rw [pow_succ, mul_comm]
          omega
    exact hgen r hr
  have hNZ : (Finset.univ.filter (fun v : V => v ≠ 0)).card = (13 ^ r + 1) * (13 ^ r - 1) := by
    rw [card_filter_ne_zero, card_eq_prime_pow_finrank (p := 13), hd]
    have hge1 : 1 ≤ 13 ^ r := Nat.one_le_pow r 13 (by omega)
    zify [hge1, Nat.one_le_pow (2 * r) 13 (by omega)]
    rw [mul_comm 2 r, pow_mul]; ring
  have h13_pos : 0 < 13 ^ r - 1 := by
    have : 13 ≤ 13 ^ r := calc 13 = 13 ^ 1 := (pow_one 13).symm
      _ ≤ 13 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hstrict : cov.card < (Finset.univ.filter (fun v : V => v ≠ 0)).card := by
    rw [hNZ]; exact hcov_le.trans_lt (Nat.mul_lt_mul_of_pos_right h29_lt h13_pos)
  have hdiff : ((Finset.univ.filter (fun v : V => v ≠ 0)) \ cov).Nonempty := by
    apply Finset.card_pos.mp
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun v : V => v ≠ 0)) cov
    have hi : ((Finset.univ.filter (fun v : V => v ≠ 0)) ∩ cov).card ≤ cov.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨v, hv⟩ := hdiff
  rcases Finset.mem_sdiff.mp hv with ⟨hvNZ, hv_not⟩
  have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvNZ).2
  refine ⟨v, hv0, fun i hi hvU => hv_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0, hvU⟩⟩

/-- `13`-adic valuation bound for `3^m - 1`: if `13 ^ e ∣ 3 ^ m - 1` (`e ≥ 1, m ≥ 1`), then
`3 * 13 ^ (e - 1) ∣ m` (and in particular `3 * 13 ^ (e - 1) ≤ m`). -/
lemma dvd_of_pow13_dvd_3pow_sub_one {e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m)
    (hdvd : 13 ^ e ∣ 3 ^ m - 1) : 3 * 13 ^ (e - 1) ∣ m := by
  have h13_prime : Nat.Prime 13 := by decide
  have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
  have h13_dvd : 13 ∣ 3 ^ m - 1 := dvd_trans (dvd_pow_self 13 (by omega)) hdvd
  have h3_dvd_m : 3 ∣ m := by
    have hmod13 : 3 ^ m % 13 = 1 :=
      ((Nat.modEq_iff_dvd' h3m_ge1).mpr h13_dvd).symm
    have h3pow : ∀ k : ℕ, 3 ^ (3 * k) % 13 = 1 := by
      intro k; induction k with
      | zero => decide
      | succ k ih => rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add, Nat.mul_mod, ih]; decide
    have hdiv := (Nat.div_add_mod m 3).symm
    rw [hdiv, pow_add, Nat.mul_mod, h3pow (m / 3)] at hmod13
    have hlt := Nat.mod_lt m (by omega : 0 < 3)
    interval_cases h : m % 3
    · exact Nat.dvd_of_mod_eq_zero h
    · norm_num at hmod13
    · norm_num at hmod13
  have h13e_dvd_m : 13 ^ (e - 1) ∣ m := by
    by_contra hnot
    let a := m.factorization 13
    have ha_lt : a + 1 < e := by
      by_contra hge
      exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization h13_prime (by omega)).mpr (by omega))
    have ha2_dvd : 13 ^ (a + 2) ∣ 3 ^ m - 1 := dvd_trans (Nat.pow_dvd_pow 13 (by omega)) hdvd
    have hmod : 3 ^ m ≡ 1 [MOD 13 ^ (a + 2)] := ((Nat.modEq_iff_dvd' h3m_ge1).mpr ha2_dvd).symm
    let q := m / 13 ^ a
    have hm_eq : 13 ^ a * q = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 13)
    have hq_not13 : ¬ (13 ∣ q) := fun h13q => by
      rcases h13q with ⟨q', hq'⟩
      have hpow : 13 ^ (a + 1) ∣ m := ⟨q', by rw [← hm_eq, hq', pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization h13_prime (by omega)).mp hpow
      omega
    have hdrop : ∀ k : ℕ, (3 ^ q) ^ (13 ^ k) ≡ 1 [MOD 13 ^ (k + 2)] → 3 ^ q ≡ 1 [MOD 169] := by
      intro k; induction k with
      | zero => intro h; simpa using h
      | succ k ihk =>
        intro hk
        have hk' : ((3 ^ q) ^ (13 ^ k)) ^ 13 ≡ 1 [MOD 13 ^ (k + 3)] := by
          rwa [← pow_mul, ← pow_succ]
        have hpred := mod_pow_pred_of_pow_prime_modEq_one h13_prime (by decide) (k + 3)
          ((3 ^ q) ^ (13 ^ k)) (by omega) hk'
        exact ihk (by simpa using hpred)
    have hq_mod169 : 3 ^ q ≡ 1 [MOD 169] := by
      apply hdrop a
      rwa [← pow_mul, mul_comm q (13 ^ a), hm_eq]
    have h3_dvd_q : 3 ∣ q := by
      have hcop : Nat.Coprime 3 (13 ^ a) := (by decide : Nat.Coprime 3 13).pow_right a
      exact hcop.dvd_of_dvd_mul_left (hm_eq.symm ▸ h3_dvd_m)
    rcases h3_dvd_q with ⟨r, hr⟩
    have h27_pow : ∀ k : ℕ, 27 ^ k ≡ 1 + 26 * k [MOD 169] := by
      intro k; induction k with
      | zero => decide
      | succ k ih =>
        have h1 : 27 ^ (k + 1) ≡ (1 + 26 * k) * 27 [MOD 169] := by
          rw [pow_succ]; exact ih.mul_right 27
        refine h1.trans ?_
        rw [Nat.ModEq]
        have heq : (1 + 26 * k) * 27 = (1 + 26 * (k + 1)) + 169 * (4 * k) := by ring
        rw [heq, Nat.add_mul_mod_self_left]
    have hr_mod : 1 + 26 * r ≡ 1 [MOD 169] := by
      have h27 : 27 ^ r = 3 ^ q := by rw [hr, pow_mul]; norm_num
      exact (h27_pow r).symm.trans (h27.symm ▸ hq_mod169)
    have h169_dvd : 169 ∣ 26 * r := by
      have := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 26 * r)).mp hr_mod.symm
      simpa using this
    rcases h169_dvd with ⟨t, ht⟩
    have h13_dvd_2r : 13 ∣ 2 * r := ⟨t, by omega⟩
    have h13_dvd_r : 13 ∣ r := (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left h13_dvd_2r
    exact hq_not13 (hr.symm ▸ dvd_mul_of_dvd_right h13_dvd_r 3)
  exact ((by decide : Nat.Coprime 3 13).pow_right (e - 1)).mul_dvd_of_dvd_of_dvd h3_dvd_m h13e_dvd_m

/-- **The case of characteristic `3`, over `𝔽_3` (`subcase_A2_involution_union_contradiction`)**:
Let `K` be any finite abelian `13`-group acting on a finite `ZMod 3`-vector space `U`, and
`z0 ∈ GL(U)` an involution (`z0² = I`) inverting `K`. For any `K`-irreducible submodule `U0 ≤ U`
on which `K` acts nontrivially, setting `W = U0 ⊔ z0(U0)`:
1. Every `k ∈ K` fixing `U0` pointwise also fixes `W` pointwise.
2. There exists a nonzero `w ∈ W` fixed by no involution `ρ k ∘ z0` (`∀ k : K, ρ k (z0 w) ≠ w`). -/
theorem subcase_A2_involution_union_contradiction {K U : Type*} [CommGroup K] [Fintype K]
    [AddCommGroup U] [Module (ZMod 3) U] [Fintype U]
    (hK : IsPGroup 13 K)
    (ρ : K →* (U ≃ₗ[ZMod 3] U))
    (z0 : U ≃ₗ[ZMod 3] U) (hz02 : ∀ u : U, z0 (z0 u) = u)
    (hz0_inv : ∀ (k : K) (u : U), z0 (ρ k u) = ρ k⁻¹ (z0 u))
    (U0 : Submodule (ZMod 3) U)
    (hU0_inv : ∀ (k : K) (u : U), u ∈ U0 → ρ k u ∈ U0)
    (hU0_irred : ∀ S : Submodule (ZMod 3) U, S ≤ U0 →
      (∀ (k : K) (u : U), u ∈ S → ρ k u ∈ S) → S = ⊥ ∨ S = U0)
    (hU0_nt : ∃ (k : K) (u : U), u ∈ U0 ∧ ρ k u ≠ u) :
    let W : Submodule (ZMod 3) U := U0 ⊔ U0.map z0.toLinearMap
    (∀ (k : K), (∀ u ∈ U0, ρ k u = u) → ∀ w ∈ W, ρ k w = w) ∧
    (∃ w ∈ W, w ≠ 0 ∧ ∀ k : K, ρ k (z0 w) ≠ w) := by
  intro W
  have hpart1 : ∀ (k : K), (∀ u ∈ U0, ρ k u = u) → ∀ w ∈ W, ρ k w = w := by
    intro k hk w hw
    rcases Submodule.mem_sup.mp hw with ⟨u1, hu1, _, ⟨u2, hu2, rfl⟩, rfl⟩
    rw [map_add, hk u1 hu1]
    congr 1
    have hk_inv : ρ k⁻¹ u2 = u2 := by
      apply (ρ k).injective
      have h : ρ k (ρ k⁻¹ u2) = ρ (k * k⁻¹) u2 := by rw [map_mul]; rfl
      rw [h, mul_inv_cancel, map_one, hk u2 hu2]; rfl
    have h1 := hz0_inv k⁻¹ u2
    rw [inv_inv, hk_inv] at h1; exact h1.symm
  -- Pass to faithful quotient `Kbar = K ⧸ subKer ρ U0` acting on `U0`:
  let K0 := subKer ρ U0
  let : K0.Normal := subKer_normal ρ U0 hU0_inv
  let Kbar := K ⧸ K0
  let ρbar := subRep ρ U0 hU0_inv
  have hρbar_inj : Function.Injective ρbar := subRep_injective ρ U0 hU0_inv
  have hKbar_pg : IsPGroup 13 Kbar := hK.to_quotient K0
  have hKbar_comm : ∀ x y : Kbar, x * y = y * x := fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K0 x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K0 y
    rw [← map_mul, mul_comm a b, map_mul]
  have hfpf : ∀ (x : Kbar) (u : U0), u ≠ 0 → ρbar x u = u → x = 1 := by
    intro x u hu0 hxu
    let S : Submodule (ZMod 3) U :=
      { carrier := {w : U | w ∈ U0 ∧ ∀ (k : K), QuotientGroup.mk' K0 k = x → ρ k w = w}
        zero_mem' := ⟨U0.zero_mem, fun _ _ => map_zero _⟩
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨U0.add_mem ha1 hb1, fun k hk => by rw [map_add, ha2 k hk, hb2 k hk]⟩
        smul_mem' := fun c _ ⟨ha1, ha2⟩ => ⟨U0.smul_mem c ha1, fun k hk => by rw [map_smul, ha2 k hk]⟩ }
    have hS_le : S ≤ U0 := fun _ h => h.1
    have hS_inv : ∀ (k : K) (w : U), w ∈ S → ρ k w ∈ S := fun k w ⟨hw1, hw2⟩ =>
      ⟨hU0_inv k w hw1, fun k' hk' => by
        have h1 : ρ k' (ρ k w) = ρ (k' * k) w := by rw [map_mul]; rfl
        have h2 : ρ k (ρ k' w) = ρ (k * k') w := by rw [map_mul]; rfl
        rw [h1, mul_comm k' k, ← h2, hw2 k' hk']⟩
    have hS_ne : S ≠ ⊥ := fun hbot => hu0 (Subtype.ext (by
      have hmem : u.1 ∈ S := ⟨u.2, fun k hk => by
        have h1 : ((ρbar (QuotientGroup.mk' K0 k) u : U0) : U) = ρ k u.1 := rfl
        rw [hk, hxu] at h1; exact h1.symm⟩
      rw [hbot, Submodule.mem_bot] at hmem; exact hmem))
    have hS_top : S = U0 := (hU0_irred S hS_le hS_inv).resolve_left hS_ne
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective K0 x
    refine (mk'_eq_one_iff K0 k).mpr fun w hw => ?_
    have hwS : w ∈ S := by rw [hS_top]; exact hw
    exact hwS.2 k rfl
  -- Hence `Kbar` is cyclic (`|Kbar| = 13 ^ e` with `e ≥ 1`):
  obtain ⟨e, he_card⟩ := hKbar_pg.exists_card_eq
  rw [Nat.card_eq_fintype_card] at he_card
  have he_pos : 1 ≤ e := by
    by_contra h0; have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he_card
    have hsub : Subsingleton Kbar := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases hU0_nt with ⟨k, u, hu, hne⟩
    have hk0 : k ∈ K0 := (mk'_eq_one_iff K0 k).mp (Subsingleton.elim _ 1)
    exact hne (hk0 u hu)
  have hU0_nt' : ∃ u : U0, u ≠ 0 := by
    rcases hU0_nt with ⟨k, u, hu, hne⟩
    exact ⟨⟨u, hu⟩, fun h0 => hne (by
      have hu0 : u = 0 := congrArg Subtype.val h0
      rw [hu0, map_zero])⟩
  let m := Module.finrank (ZMod 3) U0
  have hm_pos : 1 ≤ m := finrank_pos_of_nontrivial (p := 3) hU0_nt'
  have hU0_card : Fintype.card U0 = 3 ^ m := card_eq_prime_pow_finrank (p := 3)
  have hdvd_3m : 13 ^ e ∣ 3 ^ m - 1 := by
    have hd := fpf_card_dvd_card_sub_one ρbar hfpf
    rwa [he_card, hU0_card] at hd
  have hm_ge : 3 * 13 ^ (e - 1) ≤ m :=
    Nat.le_of_dvd (by omega) (dvd_of_pow13_dvd_3pow_sub_one he_pos hm_pos hdvd_3m)
  have hex_ord13 : ∃ a0 : K, (QuotientGroup.mk' K0 a0) ^ 13 = 1 ∧ QuotientGroup.mk' K0 a0 ≠ 1 := by
    have hgt1 : 1 < Fintype.card Kbar := by
      rw [he_card]; calc 1 < 13 := by omega
      _ = 13 ^ 1 := (pow_one 13).symm
      _ ≤ 13 ^ e := Nat.pow_le_pow_right (by omega) he_pos
    have : Nontrivial Kbar := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨x, hx_ne1⟩ := exists_ne (1 : Kbar)
    obtain ⟨r, hr⟩ := hKbar_pg x
    have hdvd : orderOf x ∣ 13 ^ r := orderOf_dvd_of_pow_eq_one hr
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hdvd
    have hs_pos : 1 ≤ s := by
      by_contra h0; have hs0 : s = 0 := by omega
      rw [hs0, pow_zero] at hs; exact hx_ne1 (orderOf_eq_one_iff.mp hs)
    let x13 : Kbar := x ^ (13 ^ (s - 1))
    obtain ⟨a0, ha0⟩ := QuotientGroup.mk'_surjective K0 x13
    refine ⟨a0, ?_, ?_⟩
    · rw [ha0]; dsimp [x13]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hs_pos, ← hs, pow_orderOf_eq_one]
    · rw [ha0]; intro h1
      have hd1 := orderOf_dvd_of_pow_eq_one h1
      rw [hs] at hd1
      have hle := Nat.le_of_dvd (by positivity) hd1
      have hlt : 13 ^ (s - 1) < 13 ^ s := (Nat.pow_lt_pow_iff_right (by omega)).mpr (by omega)
      omega
  obtain ⟨a0, ha0_13, ha0_ne1⟩ := hex_ord13
  have hinf_bot : U0 ⊓ U0.map z0.toLinearMap = ⊥ := by
    let A : U →ₗ[ZMod 3] U := (ρ a0).toLinearMap
    let I : U →ₗ[ZMod 3] U := LinearMap.id
    let A2 : U →ₗ[ZMod 3] U := A.comp A
    let A3 : U →ₗ[ZMod 3] U := A.comp A2
    -- Polynomial evaluation on `U`: `f1(A) = A^3 + 2A + 2I`, `f2(A) = A^3 + A^2 + 2I`,
    -- `f3(A) = A^3 + A^2 + A + 2I`, `f4(A) = A^3 + 2A^2 + 2A + 2I`:
    let F1 : U →ₗ[ZMod 3] U := A3 + (2 : ZMod 3) • A + (2 : ZMod 3) • I
    let F2 : U →ₗ[ZMod 3] U := A3 + A2 + (2 : ZMod 3) • I
    let F3 : U →ₗ[ZMod 3] U := A3 + A2 + A + (2 : ZMod 3) • I
    let F4 : U →ₗ[ZMod 3] U := A3 + (2 : ZMod 3) • A2 + (2 : ZMod 3) • A + (2 : ZMod 3) • I
    -- Helper: powers of `A` as `ρ (a0 ^ j)`:
    have hApow : ∀ (n : ℕ) (v : U), (A ^ n) v = ρ (a0 ^ n) v := by
      intro n; induction n with
      | zero => intro v; simp
      | succ n ihn =>
        intro v
        rw [pow_succ', Module.End.mul_apply, ihn, pow_succ', map_mul, LinearEquiv.mul_apply]; rfl
    have hA_comm_K : ∀ (k : K) (F : U →ₗ[ZMod 3] U),
        (F = F1 ∨ F = F2 ∨ F = F3 ∨ F = F4) → ∀ v : U, F (ρ k v) = ρ k (F v) := by
      have hA_k : ∀ (k : K) (v : U), A (ρ k v) = ρ k (A v) := fun k v => by
        change ρ a0 (ρ k v) = ρ k (ρ a0 v)
        have h1 : ρ a0 (ρ k v) = ρ (a0 * k) v := by rw [map_mul]; rfl
        have h2 : ρ k (ρ a0 v) = ρ (k * a0) v := by rw [map_mul]; rfl
        rw [h1, mul_comm a0 k, ← h2]
      have hA2_k : ∀ (k : K) (v : U), A2 (ρ k v) = ρ k (A2 v) := fun k v => by
        change A (A (ρ k v)) = ρ k (A (A v)); rw [hA_k, hA_k]
      have hA3_k : ∀ (k : K) (v : U), A3 (ρ k v) = ρ k (A3 v) := fun k v => by
        change A (A2 (ρ k v)) = ρ k (A (A2 v)); rw [hA2_k, hA_k]
      intro k F hF v
      rcases hF with rfl | rfl | rfl | rfl <;>
        simp only [F1, F2, F3, F4, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply,
          map_add, map_smul, hA_k, hA2_k, hA3_k]
    have hA13_U0 : ∀ u ∈ U0, (A ^ 13) u = u := fun u hu => by
      rw [hApow 13 u]
      have hmem : a0 ^ 13 ∈ K0 := (mk'_eq_one_iff K0 (a0 ^ 13)).mp (by rw [map_pow]; exact ha0_13)
      exact hmem u hu
    -- Verify `(A - I) * F1 * F2 * F3 * F4 = A^13 - I` in `Module.End (ZMod 3) U`:
    have hpoly_id : (A - I) * (F1 * (F2 * (F3 * F4))) = A ^ 13 - I := by
      have hA2 : A2 = A ^ 2 := by rw [sq]; rfl
      have hA3 : A3 = A ^ 3 := by rw [pow_succ', sq]; rfl
      have h1 : F1 = A ^ 3 + (2 : ZMod 3) • A + (2 : ZMod 3) • 1 := by dsimp [F1, I]; rw [hA3]; rfl
      have h2 : F2 = A ^ 3 + A ^ 2 + (2 : ZMod 3) • 1 := by dsimp [F2, I]; rw [hA3, hA2]; rfl
      have h3 : F3 = A ^ 3 + A ^ 2 + A + (2 : ZMod 3) • 1 := by dsimp [F3, I]; rw [hA3, hA2]; rfl
      have h4 : F4 = A ^ 3 + (2 : ZMod 3) • A ^ 2 + (2 : ZMod 3) • A + (2 : ZMod 3) • 1 := by
        dsimp [F4, I]; rw [hA3, hA2]; rfl
      have hsm2 : ∀ X : U →ₗ[ZMod 3] U, (2 : ZMod 3) • X = (2 : U →ₗ[ZMod 3] U) * X := fun X => by
        ext v; simp [two_smul, two_mul]
      have hchar3 : (3 : U →ₗ[ZMod 3] U) = 0 := by
        ext v
        have h111 : (3 : U →ₗ[ZMod 3] U) = 1 + 1 + 1 := by norm_num
        rw [h111, LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.zero_apply]
        have h30 : ((1 : ZMod 3) + 1 + 1) • v = 0 := by
          rw [show (1 : ZMod 3) + 1 + 1 = 0 by decide, zero_smul]
        simpa only [add_smul, one_smul] using h30
      have h22_end : (2 : ℤ) • (2 : U →ₗ[ZMod 3] U) = (4 : ℤ) • (1 : U →ₗ[ZMod 3] U) := by
        rw [show (2 : U →ₗ[ZMod 3] U) = (2 : ℤ) • (1 : U →ₗ[ZMod 3] U) by simp, smul_smul]; rfl
      rw [h1, h2, h3, h4]
      change (A - 1) * ((A ^ 3 + (2 : ZMod 3) • A + (2 : ZMod 3) • 1) *
        ((A ^ 3 + A ^ 2 + (2 : ZMod 3) • 1) *
        ((A ^ 3 + A ^ 2 + A + (2 : ZMod 3) • 1) *
        (A ^ 3 + (2 : ZMod 3) • A ^ 2 + (2 : ZMod 3) • A + (2 : ZMod 3) • 1)))) = A ^ 13 - 1
      simp only [hsm2, mul_one]
      let g12 : U →ₗ[ZMod 3] U := 1 + A + 2 * A ^ 2 + 2 * A ^ 4 + A ^ 5 + A ^ 6
      let g34 : U →ₗ[ZMod 3] U := 1 + 2 * A ^ 2 + 2 * A ^ 3 + 2 * A ^ 4 + A ^ 6
      let gAll : U →ₗ[ZMod 3] U :=
        1 + A + A ^ 2 + A ^ 3 + A ^ 4 + A ^ 5 + A ^ 6 + A ^ 7 + A ^ 8 + A ^ 9 + A ^ 10 + A ^ 11 + A ^ 12
      have hg12 : (A ^ 3 + 2 * A + 2) * (A ^ 3 + A ^ 2 + 2) = g12 := by
        have h : (A ^ 3 + 2 * A + 2) * (A ^ 3 + A ^ 2 + 2) = g12 + 3 * (1 + A + 2 * A ^ 3) := by
          dsimp [g12]; noncomm_ring; rw [h22_end]
        rw [h, hchar3, zero_mul, add_zero]
      have hg34 : (A ^ 3 + A ^ 2 + A + 2) * (A ^ 3 + 2 * A ^ 2 + 2 * A + 2) = g34 := by
        have h : (A ^ 3 + A ^ 2 + A + 2) * (A ^ 3 + 2 * A ^ 2 + 2 * A + 2) =
            g34 + 3 * (1 + 2 * A + 2 * A ^ 2 + 2 * A ^ 3 + A ^ 4 + A ^ 5) := by
          dsimp [g34]; noncomm_ring; rw [h22_end]
        rw [h, hchar3, zero_mul, add_zero]
      have hgAll : g12 * g34 = gAll := by
        have h : g12 * g34 = gAll + 3 * (A ^ 2 + A ^ 3 + 3 * A ^ 4 + 2 * A ^ 5 + 3 * A ^ 6 +
            2 * A ^ 7 + 3 * A ^ 8 + A ^ 9 + A ^ 10) := by
          dsimp [g12, g34, gAll]; noncomm_ring
        rw [h, hchar3, zero_mul, add_zero]
      have hassoc : (A ^ 3 + 2 * A + 2) * ((A ^ 3 + A ^ 2 + 2) *
          ((A ^ 3 + A ^ 2 + A + 2) * (A ^ 3 + 2 * A ^ 2 + 2 * A + 2))) = gAll := by
        rw [← mul_assoc (A ^ 3 + 2 * A + 2), hg12, hg34, hgAll]
      rw [hassoc]; dsimp [gAll]; noncomm_ring
    have hprod_zero_U0 : ∀ u ∈ U0, F1 (F2 (F3 (F4 u))) = 0 := by
      intro u hu
      have hU0_F : ∀ (F : U →ₗ[ZMod 3] U), (F = F1 ∨ F = F2 ∨ F = F3 ∨ F = F4) → ∀ w ∈ U0, F w ∈ U0 := by
        intro F hF w hw
        have hAw : A w ∈ U0 := hU0_inv a0 w hw
        have hA2w : A2 w ∈ U0 := hU0_inv a0 _ hAw
        have hA3w : A3 w ∈ U0 := hU0_inv a0 _ hA2w
        rcases hF with rfl | rfl | rfl | rfl <;>
          simp only [F1, F2, F3, F4, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply]
        · exact U0.add_mem (U0.add_mem hA3w (U0.smul_mem 2 hAw)) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem hA3w hA2w) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem (U0.add_mem hA3w hA2w) hAw) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem (U0.add_mem hA3w (U0.smul_mem 2 hA2w)) (U0.smul_mem 2 hAw)) (U0.smul_mem 2 hw)
      let w := F1 (F2 (F3 (F4 u)))
      have hw_U0 : w ∈ U0 := hU0_F F1 (Or.inl rfl) _ (hU0_F F2 (Or.inr (Or.inl rfl)) _
        (hU0_F F3 (Or.inr (Or.inr (Or.inl rfl))) _ (hU0_F F4 (Or.inr (Or.inr (Or.inr rfl))) u hu)))
      have hAw_eq : A w = w := by
        have h1 : ((A - I) * (F1 * (F2 * (F3 * F4)))) u = (A ^ 13 - I) u := congrArg (fun f => f u) hpoly_id
        rw [LinearMap.sub_apply, hA13_U0 u hu] at h1
        change A w - w = u - u at h1
        rw [sub_self] at h1; exact sub_eq_zero.mp h1
      by_contra hw0
      have hfix := hfpf (QuotientGroup.mk' K0 a0) ⟨w, hw_U0⟩ (fun h => hw0 (congrArg Subtype.val h))
        (Subtype.ext hAw_eq)
      exact ha0_ne1 hfix
    have hkill_one : (∀ u ∈ U0, F1 u = 0) ∨ (∀ u ∈ U0, F2 u = 0) ∨ (∀ u ∈ U0, F3 u = 0) ∨ (∀ u ∈ U0, F4 u = 0) := by
      have hker_dich : ∀ F : U →ₗ[ZMod 3] U, (F = F1 ∨ F = F2 ∨ F = F3 ∨ F = F4) →
          (∀ u ∈ U0, F u = 0) ∨ (∀ u ∈ U0, F u = 0 → u = 0) := by
        intro F hF
        let S : Submodule (ZMod 3) U := U0 ⊓ LinearMap.ker F
        have hS_inv : ∀ (k : K) (v : U), v ∈ S → ρ k v ∈ S := fun k v ⟨hv1, hv2⟩ =>
          ⟨hU0_inv k v hv1, by
            rw [SetLike.mem_coe, LinearMap.mem_ker] at hv2
            rw [SetLike.mem_coe, LinearMap.mem_ker, hA_comm_K k F hF v, hv2, map_zero]⟩
        rcases hU0_irred S inf_le_left hS_inv with hbot | htop
        · right; intro u hu hFu
          have : u ∈ S := ⟨hu, LinearMap.mem_ker.mpr hFu⟩
          rwa [hbot, Submodule.mem_bot] at this
        · left; intro u hu
          have : u ∈ S := by rw [htop]; exact hu
          exact LinearMap.mem_ker.mp this.2
      have hU0_F : ∀ (F : U →ₗ[ZMod 3] U), (F = F1 ∨ F = F2 ∨ F = F3 ∨ F = F4) → ∀ w ∈ U0, F w ∈ U0 := by
        intro F hF w hw
        have hAw : A w ∈ U0 := hU0_inv a0 w hw
        have hA2w : A2 w ∈ U0 := hU0_inv a0 _ hAw
        have hA3w : A3 w ∈ U0 := hU0_inv a0 _ hA2w
        rcases hF with rfl | rfl | rfl | rfl <;>
          simp only [F1, F2, F3, F4, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply]
        · exact U0.add_mem (U0.add_mem hA3w (U0.smul_mem 2 hAw)) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem hA3w hA2w) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem (U0.add_mem hA3w hA2w) hAw) (U0.smul_mem 2 hw)
        · exact U0.add_mem (U0.add_mem (U0.add_mem hA3w (U0.smul_mem 2 hA2w)) (U0.smul_mem 2 hAw)) (U0.smul_mem 2 hw)
      rcases hker_dich F1 (Or.inl rfl) with h1 | h1inj
      · exact Or.inl h1
      rcases hker_dich F2 (Or.inr (Or.inl rfl)) with h2 | h2inj
      · exact Or.inr (Or.inl h2)
      rcases hker_dich F3 (Or.inr (Or.inr (Or.inl rfl))) with h3 | h3inj
      · exact Or.inr (Or.inr (Or.inl h3))
      rcases hker_dich F4 (Or.inr (Or.inr (Or.inr rfl))) with h4 | h4inj
      · exact Or.inr (Or.inr (Or.inr h4))
      exfalso; rcases hU0_nt' with ⟨⟨u, hu⟩, hu0⟩
      have h40 := hU0_F F4 (Or.inr (Or.inr (Or.inr rfl))) u hu
      have h30 := hU0_F F3 (Or.inr (Or.inr (Or.inl rfl))) _ h40
      have h20 := hU0_F F2 (Or.inr (Or.inl rfl)) _ h30
      have hz := h1inj _ h20 (hprod_zero_U0 u hu)
      have hz2 := h2inj _ h30 hz
      have hz3 := h3inj _ h40 hz2
      exact hu0 (Subtype.ext (h4inj u hu hz3))
    have hA_inv_z0 : ∀ (v : U), z0 (A (z0 v)) = ρ a0⁻¹ v := fun v => by
      change z0 (ρ a0 (z0 v)) = ρ a0⁻¹ v; rw [hz0_inv a0 (z0 v), hz02 v]
    have hrecip : ∀ (v : U), (∀ (c0 c1 c2 c3 : ZMod 3),
        c3 • A3 (z0 v) + c2 • A2 (z0 v) + c1 • A (z0 v) + c0 • z0 v = 0 →
        c0 • A3 v + c1 • A2 v + c2 • A v + c3 • v = 0) := by
      intro v c0 c1 c2 c3 h
      have hz := congrArg z0 h
      simp only [map_add, map_smul, map_zero] at hz
      have hzA1 : z0 (A (z0 v)) = ρ a0⁻¹ v := hA_inv_z0 v
      have hzA2 : z0 (A2 (z0 v)) = ρ (a0 ^ 2)⁻¹ v := by
        change z0 (ρ a0 (ρ a0 (z0 v))) = _
        rw [hz0_inv, hz0_inv, hz02, ← LinearEquiv.mul_apply, ← map_mul, sq, mul_inv]
      have hzA3 : z0 (A3 (z0 v)) = ρ (a0 ^ 3)⁻¹ v := by
        change z0 (ρ a0 (ρ a0 (ρ a0 (z0 v)))) = _
        rw [hz0_inv, hz0_inv, hz0_inv, hz02, ← LinearEquiv.mul_apply, ← map_mul, ← LinearEquiv.mul_apply, ← map_mul]
        congr 1; group
      rw [hzA1, hzA2, hzA3, hz02] at hz
      have ha3 := congrArg (ρ (a0 ^ 3)) hz
      simp only [map_add, map_smul, map_zero] at ha3
      have hm3 : ρ (a0 ^ 3) (ρ (a0 ^ 3)⁻¹ v) = v := by rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      have hm2 : ρ (a0 ^ 3) (ρ (a0 ^ 2)⁻¹ v) = A v := by
        rw [← LinearEquiv.mul_apply, ← map_mul]
        have : a0 ^ 3 * (a0 ^ 2)⁻¹ = a0 := by rw [pow_succ, sq]; group
        rw [this]; rfl
      have hm1 : ρ (a0 ^ 3) (ρ a0⁻¹ v) = A2 v := by
        rw [← LinearEquiv.mul_apply, ← map_mul]
        have : a0 ^ 3 * a0⁻¹ = a0 * a0 := by rw [pow_succ, sq]; group
        rw [this, map_mul]; rfl
      have hm0 : ρ (a0 ^ 3) v = A3 v := by
        have : a0 ^ 3 = a0 * (a0 * a0) := by rw [pow_succ, sq, mul_assoc]
        rw [this, map_mul, map_mul]; rfl
      rw [hm3, hm2, hm1, hm0] at ha3
      calc c0 • A3 v + c1 • A2 v + c2 • A v + c3 • v
          = c3 • v + c2 • A v + c1 • A2 v + c0 • A3 v := by abel
      _ = 0 := ha3
    -- Bézout identities on `U` via `Module.End (ZMod 3) U`:
    have hsm2' : ∀ X : U →ₗ[ZMod 3] U, (2 : ZMod 3) • X = (2 : U →ₗ[ZMod 3] U) * X := fun X => by
      ext v; simp [two_smul, two_mul]
    have hchar3' : (3 : U →ₗ[ZMod 3] U) = 0 := by
      ext v
      have h111 : (3 : U →ₗ[ZMod 3] U) = 1 + 1 + 1 := by norm_num
      rw [h111, LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.zero_apply]
      have h30 : ((1 : ZMod 3) + 1 + 1) • v = 0 := by
        rw [show (1 : ZMod 3) + 1 + 1 = 0 by decide, zero_smul]
      simpa only [add_smul, one_smul] using h30
    have h22_end' : (2 : ℤ) • (2 : U →ₗ[ZMod 3] U) = (4 : ℤ) • (1 : U →ₗ[ZMod 3] U) := by
      rw [show (2 : U →ₗ[ZMod 3] U) = (2 : ℤ) • (1 : U →ₗ[ZMod 3] U) by simp, smul_smul]; rfl
    have hI1 : I = (1 : U →ₗ[ZMod 3] U) := rfl
    have hA2' : A2 = A ^ 2 := by rw [sq]; rfl
    have hA3' : A3 = A ^ 3 := by rw [pow_succ', sq]; rfl
    have hbez12 : ∀ v : U, ((2 : ZMod 3) • A) (F1 v) + (A + (2 : ZMod 3) • I) (F2 v) = v := by
      have hid : ((2 : ZMod 3) • A) * F1 + (A + (2 : ZMod 3) • I) * F2 = 1 := by
        have h1 : F1 = A ^ 3 + 2 * A + 2 := by dsimp [F1]; rw [hA3', hI1, hsm2', hsm2', mul_one]
        have h2 : F2 = A ^ 3 + A ^ 2 + 2 := by dsimp [F2]; rw [hA3', hA2', hI1, hsm2', mul_one]
        have hL : (2 : ZMod 3) • A = 2 * A := hsm2' A
        have hR : A + (2 : ZMod 3) • I = A + 2 := by rw [hI1, hsm2', mul_one]
        rw [h1, h2, hL, hR]
        have h : 2 * A * (A ^ 3 + 2 * A + 2) + (A + 2) * (A ^ 3 + A ^ 2 + 2) =
            1 + 3 * (A ^ 4 + A ^ 3 + 2 * A ^ 2 + 2 * A + 1) := by
          noncomm_ring; rw [h22_end']
        rw [h, hchar3', zero_mul, add_zero]
      intro v; exact congrArg (fun f => f v) hid
    have hbez34 : ∀ v : U, A2 (F3 v) + ((2 : ZMod 3) • A2 + A + (2 : ZMod 3) • I) (F4 v) = v := by
      have hid : A2 * F3 + ((2 : ZMod 3) • A2 + A + (2 : ZMod 3) • I) * F4 = 1 := by
        have h3 : F3 = A ^ 3 + A ^ 2 + A + 2 := by dsimp [F3]; rw [hA3', hA2', hI1, hsm2', mul_one]
        have h4 : F4 = A ^ 3 + 2 * A ^ 2 + 2 * A + 2 := by
          dsimp [F4]; rw [hA3', hA2', hI1, hsm2', hsm2', hsm2', mul_one]
        have hR : (2 : ZMod 3) • A2 + A + (2 : ZMod 3) • I = 2 * A ^ 2 + A + 2 := by
          rw [hA2', hI1, hsm2', hsm2', mul_one]
        rw [hR, hA2', h3, h4]
        have h : A ^ 2 * (A ^ 3 + A ^ 2 + A + 2) + (2 * A ^ 2 + A + 2) * (A ^ 3 + 2 * A ^ 2 + 2 * A + 2) =
            1 + 3 * (A ^ 5 + 2 * A ^ 4 + 3 * A ^ 3 + 4 * A ^ 2 + 2 * A + 1) := by
          noncomm_ring; rw [h22_end']
        rw [h, hchar3', zero_mul, add_zero]
      intro v; exact congrArg (fun f => f v) hid
    rw [eq_bot_iff]; intro v ⟨hv1, hv2⟩
    rcases hv2 with ⟨u, hu, rfl⟩
    have hzv_U0 : z0 (z0 u) ∈ U0 := by rw [hz02 u]; exact hu
    rw [Submodule.mem_bot]
    rcases hkill_one with h1 | h2 | h3 | h4
    · have hf1 : F1 (z0 u) = 0 := h1 (z0 u) hv1
      have hf2 : F2 (z0 u) = 0 := by
        have hz1 := h1 (z0 (z0 u)) hzv_U0
        have hr := hrecip (z0 u) 2 2 0 1 (by
          simpa [F1, I, one_smul, zero_smul, add_zero] using hz1)
        have h2f2 : (2 : ZMod 3) • F2 (z0 u) = 0 := by
          simp only [F2, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply, smul_add, smul_smul]
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          rw [h22, one_smul]; simpa [one_smul, zero_smul, add_zero] using hr
        exact (smul_eq_zero.mp h2f2).resolve_left (by decide)
      have hb := hbez12 (z0 u)
      rw [hf1, hf2, map_zero, map_zero, add_zero] at hb; exact hb.symm
    · have hf2 : F2 (z0 u) = 0 := h2 (z0 u) hv1
      have hf1 : F1 (z0 u) = 0 := by
        have hz2 := h2 (z0 (z0 u)) hzv_U0
        have hr := hrecip (z0 u) 2 0 1 1 (by
          simpa [F2, I, one_smul, zero_smul, add_zero] using hz2)
        have h2f1 : (2 : ZMod 3) • F1 (z0 u) = 0 := by
          simp only [F1, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply, smul_add, smul_smul]
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          rw [h22, one_smul]; simpa [one_smul, zero_smul, add_zero] using hr
        exact (smul_eq_zero.mp h2f1).resolve_left (by decide)
      have hb := hbez12 (z0 u)
      rw [hf1, hf2, map_zero, map_zero, add_zero] at hb; exact hb.symm
    · have hf3 : F3 (z0 u) = 0 := h3 (z0 u) hv1
      have hf4 : F4 (z0 u) = 0 := by
        have hz3 := h3 (z0 (z0 u)) hzv_U0
        have hr := hrecip (z0 u) 2 1 1 1 (by
          simpa [F3, I, one_smul] using hz3)
        have h2f4 : (2 : ZMod 3) • F4 (z0 u) = 0 := by
          simp only [F4, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply, smul_add, smul_smul]
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          rw [h22, one_smul]; simpa [one_smul] using hr
        exact (smul_eq_zero.mp h2f4).resolve_left (by decide)
      have hb := hbez34 (z0 u)
      rw [hf3, hf4, map_zero, map_zero, add_zero] at hb; exact hb.symm
    · have hf4 : F4 (z0 u) = 0 := h4 (z0 u) hv1
      have hf3 : F3 (z0 u) = 0 := by
        have hz4 := h4 (z0 (z0 u)) hzv_U0
        have hr := hrecip (z0 u) 2 2 2 1 (by
          simpa [F4, I, one_smul] using hz4)
        have h2f3 : (2 : ZMod 3) • F3 (z0 u) = 0 := by
          simp only [F3, LinearMap.add_apply, LinearMap.smul_apply, I, LinearMap.id_apply, smul_add, smul_smul]
          have h22 : (2 : ZMod 3) * 2 = 1 := by decide
          rw [h22, one_smul]; simpa [one_smul] using hr
        exact (smul_eq_zero.mp h2f3).resolve_left (by decide)
      have hb := hbez34 (z0 u)
      rw [hf3, hf4, map_zero, map_zero, add_zero] at hb; exact hb.symm
  have hW_dim : Module.finrank (ZMod 3) W = 2 * m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U0 (U0.map z0.toLinearMap)
    have h2 : Module.finrank (ZMod 3) (U0.map z0.toLinearMap) = m := (z0.submoduleMap U0).finrank_eq.symm
    rw [hinf_bot, finrank_bot, add_zero, h2] at h1
    change Module.finrank (ZMod 3) W = m + m at h1
    omega
  have hW_card : Fintype.card W = 3 ^ (2 * m) := by rw [card_eq_prime_pow_finrank (p := 3), hW_dim]
  let repK : Kbar → K := fun q => (QuotientGroup.mk'_surjective K0 q).choose
  have hrepK : ∀ q : Kbar, QuotientGroup.mk' K0 (repK q) = q := fun q =>
    (QuotientGroup.mk'_surjective K0 q).choose_spec
  have hagree : ∀ (k : K) (w : W), ρ k (z0 w.1) = ρ (repK (QuotientGroup.mk' K0 k)) (z0 w.1) := by
    intro k w
    have hzw : z0 w.1 ∈ W := by
      rcases Submodule.mem_sup.mp w.2 with ⟨u1, hu1, _, ⟨u2, hu2, rfl⟩, hweq⟩
      rw [← hweq, map_add, LinearEquiv.coe_coe, hz02 u2, add_comm]
      exact Submodule.add_mem_sup hu2 ⟨u1, hu1, rfl⟩
    have hdiff : (repK (QuotientGroup.mk' K0 k))⁻¹ * k ∈ K0 :=
      (QuotientGroup.eq (s := K0)).mp (hrepK (QuotientGroup.mk' K0 k))
    have hfix := hpart1 _ hdiff (z0 w.1) hzw
    have h1 : ρ (repK (QuotientGroup.mk' K0 k)) (ρ ((repK (QuotientGroup.mk' K0 k))⁻¹ * k) (z0 w.1)) =
        ρ k (z0 w.1) := by rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [hfix] at h1; exact h1.symm
  let FixQ : Kbar → Finset W := fun q => Finset.univ.filter (fun w : W => w ≠ 0 ∧ ρ (repK q) (z0 w.1) = w.1)
  have hFixQ_le : ∀ q : Kbar, (FixQ q).card ≤ 3 ^ m - 1 := by
    intro q
    have hdecomp : ∀ w : W, ∃ (u1 u2 : U0), w.1 = u1.1 + z0 u2.1 := fun w => by
      rcases Submodule.mem_sup.mp w.2 with ⟨u1, hu1, _, ⟨u2, hu2, rfl⟩, heq⟩
      exact ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, heq.symm⟩
    have huniqW : ∀ (u1 v1 u2 v2 : U0), u1.1 + z0 u2.1 = v1.1 + z0 v2.1 → u1 = v1 ∧ u2 = v2 := by
      intro u1 v1 u2 v2 heq
      have hdiff : u1.1 - v1.1 = z0 (v2.1 - u2.1) := by
        rw [map_sub]
        calc u1.1 - v1.1 = (u1.1 + z0 u2.1) - v1.1 - z0 u2.1 := by abel
        _ = (v1.1 + z0 v2.1) - v1.1 - z0 u2.1 := by rw [heq]
        _ = z0 v2.1 - z0 u2.1 := by abel
      have hmem : u1.1 - v1.1 ∈ U0 ⊓ U0.map z0.toLinearMap :=
        ⟨U0.sub_mem u1.2 v1.2, ⟨v2.1 - u2.1, U0.sub_mem v2.2 u2.2, hdiff.symm⟩⟩
      rw [hinf_bot, Submodule.mem_bot] at hmem
      have h1 : u1 = v1 := Subtype.ext (sub_eq_zero.mp hmem)
      have h2 : u2 = v2 := Subtype.ext (sub_eq_zero.mp (z0.injective (by rw [← hdiff, hmem, map_zero]))).symm
      exact ⟨h1, h2⟩
    let φ : FixQ q → {u : U0 // u ≠ 0} := fun ⟨w, hw⟩ =>
      let u1 := (hdecomp w).choose
      let u2 := (hdecomp w).choose_spec.choose
      have hspec : w.1 = u1.1 + z0 u2.1 := (hdecomp w).choose_spec.choose_spec
      have hfix : ρ (repK q) (z0 w.1) = w.1 := (Finset.mem_filter.mp hw).2.2
      have hrel : ρ (repK q) u2.1 = u1.1 := by
        have h1 : ρ (repK q) (z0 (u1.1 + z0 u2.1)) = ρ (repK q) u2.1 + z0 (ρ (repK q)⁻¹ u1.1) := by
          rw [map_add, hz02 u2.1, map_add, add_comm]
          congr 1; have h := hz0_inv (repK q)⁻¹ u1.1; rw [inv_inv] at h; exact h.symm
        rw [hspec] at hfix
        have heq := huniqW ⟨ρ (repK q) u2.1, hU0_inv _ u2.1 u2.2⟩ u1
          ⟨ρ (repK q)⁻¹ u1.1, hU0_inv _ u1.1 u1.2⟩ u2 (h1.symm.trans hfix)
        exact congrArg Subtype.val heq.1
      ⟨u2, fun hu20 => by
        have hu2_val : u2.1 = 0 := by rw [hu20]; rfl
        have hu10 : u1.1 = 0 := by rw [← hrel, hu2_val, map_zero]
        have hw0 : w = 0 := Subtype.ext (by rw [hspec, hu10, hu2_val, map_zero, add_zero]; rfl)
        exact (Finset.mem_filter.mp hw).2.1 hw0⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨w1, hw1⟩ ⟨w2, hw2⟩ h
      have hu2_eq : (hdecomp w1).choose_spec.choose = (hdecomp w2).choose_spec.choose := congrArg Subtype.val h
      have hrel_of : ∀ (w : W) (hw : w ∈ FixQ q),
          (hdecomp w).choose.1 = ρ (repK q) (hdecomp w).choose_spec.choose.1 := fun w hw => by
        let u1 := (hdecomp w).choose
        let u2 := (hdecomp w).choose_spec.choose
        have hspec : w.1 = u1.1 + z0 u2.1 := (hdecomp w).choose_spec.choose_spec
        have hfix : ρ (repK q) (z0 w.1) = w.1 := (Finset.mem_filter.mp hw).2.2
        have h1 : ρ (repK q) (z0 (u1.1 + z0 u2.1)) = ρ (repK q) u2.1 + z0 (ρ (repK q)⁻¹ u1.1) := by
          rw [map_add, hz02 u2.1, map_add, add_comm]
          congr 1; have hh := hz0_inv (repK q)⁻¹ u1.1; rw [inv_inv] at hh; exact hh.symm
        rw [hspec] at hfix
        have heq := huniqW ⟨ρ (repK q) u2.1, hU0_inv _ u2.1 u2.2⟩ u1
          ⟨ρ (repK q)⁻¹ u1.1, hU0_inv _ u1.1 u1.2⟩ u2 (h1.symm.trans hfix)
        exact (congrArg Subtype.val heq.1).symm
      apply Subtype.ext; apply Subtype.ext
      rw [(hdecomp w1).choose_spec.choose_spec, (hdecomp w2).choose_spec.choose_spec]
      congr 1
      · rw [hrel_of w1 hw1, hrel_of w2 hw2, hu2_eq]
      · rw [hu2_eq]
    have hle := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe] at hle
    have hcomp := Fintype.card_subtype_compl (fun u : U0 => u = 0)
    have h0 : Fintype.card {u : U0 // u = 0} = 1 := Fintype.card_unique
    have hnz : Fintype.card {u : U0 // u ≠ 0} = 3 ^ m - 1 := by
      change Fintype.card {u : U0 // ¬ u = 0} = 3 ^ m - 1; rw [← hU0_card]; omega
    omega
  -- Total union across `q : Kbar` has size `≤ 13^e * (3^m - 1) < (3^m + 1) * (3^m - 1) = 3^(2m) - 1`:
  let cov : Finset W := Finset.univ.biUnion FixQ
  have hcov_le : cov.card ≤ 13 ^ e * (3 ^ m - 1) := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ q : Kbar, (FixQ q).card ≤ ∑ _q : Kbar, (3 ^ m - 1) := Finset.sum_le_sum fun q _ => hFixQ_le q
    _ = Fintype.card Kbar * (3 ^ m - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 13 ^ e * (3 ^ m - 1) := by rw [he_card]
  have he_le_13 : e ≤ 13 ^ (e - 1) := by
    have hgen : ∀ n : ℕ, 1 ≤ n → n ≤ 13 ^ (n - 1) := by
      intro n; induction n with
      | zero => omega
      | succ n ihn =>
        intro hn; by_cases hn0 : n = 0
        · rw [hn0]; decide
        · have ih' := ihn (by omega)
          have hpow : 13 ^ (n + 1 - 1) = 13 * 13 ^ (n - 1) := by
            rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ, mul_comm]
          omega
    exact hgen e he_pos
  have h13_lt : 13 ^ e < 3 ^ m + 1 := by
    have h1 : 13 ^ e < 27 ^ e := Nat.pow_lt_pow_left (by omega) (by omega)
    have h2 : 27 ^ e = 3 ^ (3 * e) := by rw [pow_mul]; norm_num
    have h3 : 3 ^ (3 * e) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega
  have hNZ_W : (Finset.univ.filter (fun w : W => w ≠ 0)).card = (3 ^ m + 1) * (3 ^ m - 1) := by
    have hNZ_W_card : (Finset.univ.filter (fun w : W => w ≠ 0)).card = Fintype.card W - 1 := by
      convert card_filter_ne_zero (V := W)
    rw [hNZ_W_card, hW_card]
    have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    zify [hge1, Nat.one_le_pow (2 * m) 3 (by omega)]
    rw [mul_comm 2 m, pow_mul]; ring
  have h3m_pos : 0 < 3 ^ m - 1 := by
    have : 3 ≤ 3 ^ m := calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    omega
  have hdiff : ((Finset.univ.filter (fun w : W => w ≠ 0)) \ cov).Nonempty := by
    apply Finset.card_pos.mp
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun w : W => w ≠ 0)) cov
    have hi : ((Finset.univ.filter (fun w : W => w ≠ 0)) ∩ cov).card ≤ cov.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hstrict : cov.card < (Finset.univ.filter (fun w : W => w ≠ 0)).card := by
      rw [hNZ_W]; exact hcov_le.trans_lt (Nat.mul_lt_mul_of_pos_right h13_lt h3m_pos)
    omega
  obtain ⟨w, hw⟩ := hdiff
  rcases Finset.mem_sdiff.mp hw with ⟨hwNZ, hw_not⟩
  have hw0 : w ≠ 0 := (Finset.mem_filter.mp hwNZ).2
  refine ⟨hpart1, w.1, w.2, fun h => hw0 (Subtype.ext h), fun k hfix => hw_not ?_⟩
  refine Finset.mem_biUnion.mpr ⟨QuotientGroup.mk' K0 k, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0, (hagree k w).symm.trans hfix⟩⟩

end GK2313Solvable
