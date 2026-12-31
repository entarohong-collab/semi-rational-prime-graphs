import GK2313Solvable.Defs

set_option maxHeartbeats 800000

/-!
# Elementary Lemmas on Finite Solvable Groups

Elementary proofs of the structural lemmas needed in the solvable case. The Feit-Thompson theorem,
Thompson's theorem on Frobenius kernels, and the Gruenberg-Kegel theorem are not used:

1. Largest normal `p`-subgroup `Op G p` and largest normal `q'`-subgroup `O_coprime G q`,
   minimal normal elementary abelian `p`-subgroups of finite solvable groups, and
   `C_G(Op G q) ≤ Op G q` when `Op G p = ⊥` for all primes `p ≠ q`.
2. Fixed-point-free involution inversion lemma (`fpf_involution_abelian_and_inverts`),
   inversion-count bijection (`card_invSet_mul_card_fixSubgroup`), and quotient
   submultiplicativity (`card_invSet_le_mul_quotient`).
3. Coprime fixed-point lifting (`coprime_fixed_lift_comm`, `coprime_fixed_lift_solvable`) and
   Burnside Frattini coprime-action lemma (`coprime_trivial_on_frattini_implies_trivial`).
4. Elementary averaging proof (`not_fpf_elemAbelian_sq`) that `C_p × C_p` cannot act
   fixed-point-freely on any nontrivial finite abelian `q`-group (`p ≠ q`).
-/

namespace GK2313Solvable

open scoped Classical
open Subgroup QuotientGroup

/-! ## Section 1: Normal Products, `Op`, `O_coprime`, and Minimal Normal Subgroups -/

lemma mem_sup_iff_mul_of_normal {G : Type*} [Group G] (A B : Subgroup G) [hA : A.Normal] (x : G) :
    x ∈ (A ⊔ B : Subgroup G) ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let P : Subgroup G :=
    { carrier := {y : G | ∃ a ∈ A, ∃ b ∈ B, y = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
        refine ⟨a1 * (b1 * a2 * b1⁻¹), A.mul_mem ha1 (hA.conj_mem a2 ha2 b1),
          b1 * b2, B.mul_mem hb1 hb2, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨b⁻¹ * a⁻¹ * b, ?_, b⁻¹, B.inv_mem hb, by group⟩
        have h := hA.conj_mem a⁻¹ (A.inv_mem ha) b⁻¹
        rwa [inv_inv] at h }
  have hP : (A ⊔ B : Subgroup G) = P := by
    apply le_antisymm
    · exact sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
        (fun b hb => ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.mul_mem _ ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb)
  rw [hP]; rfl

lemma normal_sup {G : Type*} [Group G] (A B : Subgroup G) [hA : A.Normal] [hB : B.Normal] :
    (A ⊔ B : Subgroup G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rcases (mem_sup_iff_mul_of_normal A B x).mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [mem_sup_iff_mul_of_normal]
  exact ⟨g * a * g⁻¹, hA.conj_mem a ha g, g * b * g⁻¹, hB.conj_mem b hb g, by group⟩

lemma card_sup_mul_card_inf_of_normal {G : Type*} [Group G] [Fintype G]
    (A B : Subgroup G) [A.Normal] :
    Nat.card ↥(A ⊔ B : Subgroup G) * Nat.card ↥(A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B : Subgroup G) := fun p =>
    ⟨p.1.1 * p.2.1, (mem_sup_iff_mul_of_normal A B _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hfiber : ∀ y : ↥(A ⊔ B : Subgroup G),
      (Finset.univ.filter (fun p : A × B => f p = y)).card = Fintype.card ↥(A ⊓ B : Subgroup G) := by
    intro y
    rcases (mem_sup_iff_mul_of_normal A B y.1).mp y.2 with ⟨a0, ha0, b0, hb0, hy0⟩
    let φ : ↥(A ⊓ B : Subgroup G) → A × B := fun c =>
      (⟨a0 * c.1, A.mul_mem ha0 c.2.1⟩, ⟨c.1⁻¹ * b0, B.mul_mem (B.inv_mem c.2.2) hb0⟩)
    have hbij : Finset.univ.filter (fun p : A × B => f p = y) = Finset.univ.image φ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hfab
        have heq : a.1 * b.1 = a0 * b0 := (congrArg Subtype.val hfab).trans hy0
        let c : G := a0⁻¹ * a.1
        have hcA : c ∈ A := A.mul_mem (A.inv_mem ha0) a.2
        have hcB : c ∈ B := by
          have hc_eq : c = b0 * b.1⁻¹ := by
            calc a0⁻¹ * a.1 = a0⁻¹ * (a.1 * b.1) * b.1⁻¹ := by group
            _ = a0⁻¹ * (a0 * b0) * b.1⁻¹ := by rw [heq]
            _ = b0 * b.1⁻¹ := by group
          rw [hc_eq]; exact B.mul_mem hb0 (B.inv_mem b.2)
        refine ⟨⟨c, hcA, hcB⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
        · change a0 * (a0⁻¹ * a.1) = a.1; group
        · change (a0⁻¹ * a.1)⁻¹ * b0 = b.1
          calc (a0⁻¹ * a.1)⁻¹ * b0 = a.1⁻¹ * (a0 * b0) := by group
          _ = a.1⁻¹ * (a.1 * b.1) := by rw [← heq]
          _ = b.1 := by group
      · rintro ⟨c, hc⟩
        rw [← hc]
        apply Subtype.ext
        change (a0 * c.1) * (c.1⁻¹ * b0) = y.1
        rw [hy0]; group
    have hφ_inj : Function.Injective φ := by
      intro c1 c2 h
      have h1 : a0 * c1.1 = a0 * c2.1 := congrArg (fun p : A × B => p.1.1) h
      exact Subtype.ext (mul_left_cancel h1)
    rw [hbij, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  have hsum : Fintype.card (A × B) =
      ∑ y : ↥(A ⊔ B : Subgroup G), (Finset.univ.filter (fun p : A × B => f p = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (f p))
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod] at hsum
  simpa [Nat.card_eq_fintype_card] using hsum.symm

lemma isPGroup_sup_of_normal {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (A B : Subgroup G) [A.Normal] [B.Normal] (hA : IsPGroup p A) (hB : IsPGroup p B) :
    IsPGroup p (A ⊔ B : Subgroup G) := by
  have hcard := card_sup_mul_card_inf_of_normal A B
  obtain ⟨a, ha⟩ := hA.exists_card_eq
  obtain ⟨b, hb⟩ := hB.exists_card_eq
  rw [ha, hb, ← pow_add] at hcard
  exact IsPGroup.of_card_dvd_pow ⟨Nat.card ↥(A ⊓ B : Subgroup G), hcard.symm⟩

/-- The largest normal `p`-subgroup `O_p(G)` of a finite group `G`. -/
noncomputable def Op (G : Type*) [Group G] [Fintype G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

lemma le_Op {G : Type*} [Group G] [Fintype G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hpg : IsPGroup p N) : N ≤ Op G p :=
  le_sSup ⟨hN, hpg⟩

lemma Op_props {G : Type*} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    (Op G p).Normal ∧ IsPGroup p (Op G p) := by
  let S : Finset (Subgroup G) := Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ IsPGroup p N)
  let fid : Subgroup G → Subgroup G := id
  have hS : ∀ T : Finset (Subgroup G), (∀ N ∈ T, N.Normal ∧ IsPGroup p N) →
      (T.sup fid).Normal ∧ IsPGroup p ↥(T.sup fid) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sup_empty]; exact ⟨inferInstance, IsPGroup.of_bot⟩
    | @insert A T _ ih =>
      intro hmem
      have hA := hmem A (Finset.mem_insert_self A T)
      have hT := ih (fun N hN => hmem N (Finset.mem_insert_of_mem hN))
      have : A.Normal := hA.1
      have : (T.sup fid).Normal := hT.1
      rw [Finset.sup_insert]
      exact ⟨normal_sup A (T.sup fid), isPGroup_sup_of_normal A (T.sup fid) hA.2 hT.2⟩
  have heq : Op G p = S.sup fid := by
    apply le_antisymm
    · exact sSup_le fun N hN => Finset.le_sup (f := fid) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)
    · exact Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
  rw [heq]
  exact hS S (fun N hN => (Finset.mem_filter.mp hN).2)

instance Op_normal {G : Type*} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    (Op G p).Normal := (Op_props p).1

lemma Op_isPGroup {G : Type*} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (Op G p) := (Op_props p).2

lemma Op_quotient_eq_bot {G : Type*} [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    Op (G ⧸ Op G p) p = ⊥ := by
  let K : Subgroup G := Op G p
  let Mbar : Subgroup (G ⧸ K) := Op (G ⧸ K) p
  have hMbar_norm : Mbar.Normal := Op_normal p
  have hMbar_pg : IsPGroup p Mbar := Op_isPGroup p
  let M : Subgroup G := Mbar.comap (QuotientGroup.mk' K)
  have hM_norm : M.Normal := hMbar_norm.comap (QuotientGroup.mk' K)
  have hM_pg : IsPGroup p M := by
    let piM : M →* Mbar :=
      { toFun := fun x => ⟨QuotientGroup.mk' K x.1, x.2⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hsurj : Function.Surjective piM := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K y.1
      exact ⟨⟨g, by change QuotientGroup.mk' K g ∈ Mbar; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    have hK_le : K ≤ M := fun x hx => by
      change QuotientGroup.mk' K x ∈ Mbar; rw [(mk'_eq_one_iff K x).mpr hx]; exact Mbar.one_mem
    let fKer : K →* piM.ker :=
      { toFun := fun k => ⟨⟨k.1, hK_le k.2⟩, Subtype.ext ((mk'_eq_one_iff K k.1).mpr k.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let eKer : K ≃* piM.ker := MulEquiv.ofBijective fKer
      ⟨fun a b h => Subtype.ext (congrArg (fun z : piM.ker => (z.1 : G)) h),
       fun z => ⟨⟨z.1.1, (mk'_eq_one_iff K z.1.1).mp (congrArg Subtype.val z.2)⟩, rfl⟩⟩
    have hcard := Subgroup.card_ker_mul_card_of_surjective hsurj
    rw [← Nat.card_congr eKer.toEquiv] at hcard
    obtain ⟨a, ha⟩ := (Op_isPGroup (G := G) p).exists_card_eq
    obtain ⟨b, hb⟩ := hMbar_pg.exists_card_eq
    rw [ha, hb, ← pow_add] at hcard
    exact IsPGroup.of_card hcard.symm
  have hM_le_K : M ≤ K := le_Op hM_norm hM_pg
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y
  exact (mk'_eq_one_iff K g).mpr (hM_le_K hy)

/-- The largest normal `q'`-subgroup `O_{q'}(G)` (normal subgroups of order coprime to `q`). -/
noncomputable def O_coprime (G : Type*) [Group G] [Fintype G] (q : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Nat.Coprime (Nat.card N) q}

lemma le_O_coprime {G : Type*} [Group G] [Fintype G] {q : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hcop : Nat.Coprime (Nat.card N) q) : N ≤ O_coprime G q :=
  le_sSup ⟨hN, hcop⟩

lemma O_coprime_props {G : Type*} [Group G] [Fintype G] (q : ℕ) :
    (O_coprime G q).Normal ∧ Nat.Coprime (Nat.card (O_coprime G q)) q := by
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ Nat.Coprime (Nat.card N) q)
  let fid : Subgroup G → Subgroup G := id
  have hS : ∀ T : Finset (Subgroup G), (∀ N ∈ T, N.Normal ∧ Nat.Coprime (Nat.card N) q) →
      (T.sup fid).Normal ∧ Nat.Coprime (Nat.card ↥(T.sup fid)) q := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sup_empty]
      exact ⟨inferInstance, by rw [Subgroup.card_bot]; exact Nat.coprime_one_left q⟩
    | @insert A T _ ih =>
      intro hmem
      have hA := hmem A (Finset.mem_insert_self A T)
      have hT := ih (fun N hN => hmem N (Finset.mem_insert_of_mem hN))
      have : A.Normal := hA.1
      have : (T.sup fid).Normal := hT.1
      rw [Finset.sup_insert]
      refine ⟨normal_sup A (T.sup fid), ?_⟩
      have hcard := card_sup_mul_card_inf_of_normal A (T.sup fid)
      have hdvd : Nat.card ↥(A ⊔ T.sup fid : Subgroup G) ∣ Nat.card A * Nat.card ↥(T.sup fid) :=
        ⟨Nat.card ↥(A ⊓ T.sup fid : Subgroup G), hcard.symm⟩
      exact (hA.2.mul_left hT.2).coprime_dvd_left hdvd
  have heq : O_coprime G q = S.sup fid := by
    apply le_antisymm
    · exact sSup_le fun N hN => Finset.le_sup (f := fid) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)
    · exact Finset.sup_le fun N hN => le_sSup (Finset.mem_filter.mp hN).2
  rw [heq]
  exact hS S (fun N hN => (Finset.mem_filter.mp hN).2)

instance O_coprime_normal {G : Type*} [Group G] [Fintype G] (q : ℕ) :
    (O_coprime G q).Normal := (O_coprime_props q).1

lemma O_coprime_coprime {G : Type*} [Group G] [Fintype G] (q : ℕ) :
    Nat.Coprime (Nat.card (O_coprime G q)) q := (O_coprime_props q).2

lemma O_coprime_quotient_eq_bot {G : Type*} [Group G] [Fintype G] (q : ℕ) :
    O_coprime (G ⧸ O_coprime G q) q = ⊥ := by
  let R : Subgroup G := O_coprime G q
  let Mbar : Subgroup (G ⧸ R) := O_coprime (G ⧸ R) q
  have hMbar_norm : Mbar.Normal := O_coprime_normal q
  have hMbar_cop : Nat.Coprime (Nat.card Mbar) q := O_coprime_coprime q
  let M : Subgroup G := Mbar.comap (QuotientGroup.mk' R)
  have hM_norm : M.Normal := hMbar_norm.comap (QuotientGroup.mk' R)
  have hM_cop : Nat.Coprime (Nat.card M) q := by
    let piM : M →* Mbar :=
      { toFun := fun x => ⟨QuotientGroup.mk' R x.1, x.2⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hsurj : Function.Surjective piM := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective R y.1
      exact ⟨⟨g, by change QuotientGroup.mk' R g ∈ Mbar; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    have hR_le : R ≤ M := fun x hx => by
      change QuotientGroup.mk' R x ∈ Mbar; rw [(mk'_eq_one_iff R x).mpr hx]; exact Mbar.one_mem
    let fKer : R →* piM.ker :=
      { toFun := fun k => ⟨⟨k.1, hR_le k.2⟩, Subtype.ext ((mk'_eq_one_iff R k.1).mpr k.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let eKer : R ≃* piM.ker := MulEquiv.ofBijective fKer
      ⟨fun a b h => Subtype.ext (congrArg (fun z : piM.ker => (z.1 : G)) h),
       fun z => ⟨⟨z.1.1, (mk'_eq_one_iff R z.1.1).mp (congrArg Subtype.val z.2)⟩, rfl⟩⟩
    have hcard := Subgroup.card_ker_mul_card_of_surjective hsurj
    rw [← Nat.card_congr eKer.toEquiv] at hcard
    rw [← hcard]
    exact (O_coprime_coprime (G := G) q).mul_left hMbar_cop
  have hM_le_R : M ≤ R := le_O_coprime hM_norm hM_cop
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R y
  exact (mk'_eq_one_iff R g).mpr (hM_le_R hy)

/-- Every nontrivial normal subgroup `R ⊴ G` of a finite solvable group `G` contains a minimal
normal subgroup `M ⊴ G` which is an elementary abelian `p`-group for some prime `p ∣ |R|`. -/
lemma exists_minimal_normal_elemAbelian_le_of_solvable {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] (R : Subgroup G) [hR : R.Normal] (hR_ne : R ≠ ⊥) :
    ∃ (p : ℕ) (_ : p.Prime), p ∣ Fintype.card R ∧
      ∃ M : Subgroup G, M.Normal ∧ M ≤ R ∧ M ≠ ⊥ ∧
        (∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M) ∧
        IsPGroup p M ∧ (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (∀ x ∈ M, x ^ p = 1) := by
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ N ≤ R ∧ N ≠ ⊥)
  have hR_mem : R ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR, le_rfl, hR_ne⟩
  obtain ⟨M, hMS, hM_min⟩ := Finset.exists_min_image S (fun N => Fintype.card N) ⟨R, hR_mem⟩
  rcases (Finset.mem_filter.mp hMS).2 with ⟨hM_norm, hM_leR, hM_ne⟩
  have hmin : ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M := by
    intro N hN_norm hN_le
    by_cases hN_bot : N = ⊥
    · exact Or.inl hN_bot
    · right
      have hNS : N ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN_norm, hN_le.trans hM_leR, hN_bot⟩
      exact Subgroup.eq_of_le_of_card_ge hN_le
        (by simpa [Nat.card_eq_fintype_card] using hM_min N hNS)
  have hM_solv : Group.IsSolvable M := inferInstance
  have hcomm_lt : ⁅M, M⁆ ≠ M := by
    intro heq
    have hder : ∀ n : ℕ, derivedSeries M n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [derivedSeries_succ, ih, eq_top_iff]
        intro x _
        have hxM : x.1 ∈ ⁅M, M⁆ := by rw [heq]; exact x.2
        have hmap : Subgroup.map M.subtype ⁅(⊤ : Subgroup M), (⊤ : Subgroup M)⁆ = ⁅M, M⁆ := by
          rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
        rw [← hmap] at hxM
        rcases hxM with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
    rcases hM_solv.solvable with ⟨n, hn⟩
    rw [hder n] at hn
    apply hM_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact congrArg Subtype.val (show (⟨x, hx⟩ : M) ∈ (⊥ : Subgroup M) by rw [← hn]; trivial)
  have hcomm_norm : ⁅M, M⁆.Normal := by have : M.Normal := hM_norm; infer_instance
  have hcomm_le : ⁅M, M⁆ ≤ M := Subgroup.commutator_le.mpr fun a ha b hb =>
    M.mul_mem (M.mul_mem (M.mul_mem ha hb) (M.inv_mem ha)) (M.inv_mem hb)
  have hcomm_bot : ⁅M, M⁆ = ⊥ := (hmin ⁅M, M⁆ hcomm_norm hcomm_le).resolve_right hcomm_lt
  have hM_comm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := by
    intro a ha b hb
    have hc : a * b * a⁻¹ * b⁻¹ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [hcomm_bot, Subgroup.mem_bot] at hc
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [hc, one_mul]
  have hM_card_ne1 : Fintype.card M ≠ 1 := by
    intro h1; apply hM_ne; rw [Subgroup.eq_bot_iff_forall]; intro x hx
    have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1)
  obtain ⟨p, hp, hpM⟩ := Nat.exists_prime_and_dvd hM_card_ne1
  have : Fact p.Prime := ⟨hp⟩
  have hpR : p ∣ Fintype.card R := by
    have hd : Nat.card (M.subgroupOf R) ∣ Nat.card R := Subgroup.card_subgroup_dvd_card _
    have heq : Nat.card (M.subgroupOf R) = Fintype.card M := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hM_leR x.2⟩, x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [heq, Nat.card_eq_fintype_card] at hd
    exact dvd_trans hpM hd
  let Mp : Subgroup G :=
    { carrier := {x : G | x ∈ M ∧ x ^ p = 1}
      one_mem' := ⟨M.one_mem, one_pow p⟩
      mul_mem' := by
        rintro a b ⟨haM, hap⟩ ⟨hbM, hbp⟩
        refine ⟨M.mul_mem haM hbM, ?_⟩
        rw [(show Commute a b from hM_comm a haM b hbM).mul_pow p, hap, hbp, one_mul]
      inv_mem' := by
        rintro a ⟨haM, hap⟩
        exact ⟨M.inv_mem haM, by rw [inv_pow, hap, inv_one]⟩ }
  have hMp_norm : Mp.Normal := by
    refine ⟨fun x ⟨hxM, hxp⟩ g => ⟨hM_norm.conj_mem x hxM g, ?_⟩⟩
    calc (g * x * g⁻¹) ^ p = g * x ^ p * g⁻¹ := by simp
    _ = 1 := by rw [hxp]; group
  have hMp_le : Mp ≤ M := fun _ hx => hx.1
  have hMp_ne : Mp ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := M) p hpM
    intro hbot
    have hx_mem : (x : G) ∈ Mp :=
      ⟨x.2, by
        have hoG : orderOf (x : G) = p :=
          (orderOf_injective M.subtype Subtype.coe_injective x).trans hx
        exact hoG ▸ pow_orderOf_eq_one (x : G)⟩
    rw [hbot, Subgroup.mem_bot] at hx_mem
    have hx1 : x = 1 := Subtype.ext hx_mem
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hMp_eq : Mp = M := (hmin Mp hMp_norm hMp_le).resolve_left hMp_ne
  have hexp : ∀ x ∈ M, x ^ p = 1 := fun x hx => (hMp_eq ▸ hx : x ∈ Mp).2
  have hpg : IsPGroup p M := fun x => ⟨1, Subtype.ext (by rw [pow_one]; exact hexp x.1 x.2)⟩
  exact ⟨p, hp, hpR, M, hM_norm, hM_leR, hM_ne, hmin, hpg, hM_comm, hexp⟩

/-- In a finite solvable group `G`, if `Op G p = ⊥` for every prime `p ≠ q`, then
`C_G(Op G q) ≤ Op G q`. -/
lemma centralizer_Op_le_of_solvable {G : Type*} [Group G] [Fintype G]
    [Group.IsSolvable G] {q : ℕ} [Fact q.Prime]
    (hother : ∀ p : ℕ, p.Prime → p ≠ q → Op G p = ⊥) :
    Subgroup.centralizer (Op G q : Set G) ≤ Op G q := by
  let K : Subgroup G := Op G q
  let C : Subgroup G := Subgroup.centralizer (K : Set G)
  have hC_norm : C.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro k hk
    have hk' : g⁻¹ * k * g ∈ K := by
      have h := (Op_normal q : K.Normal).conj_mem k hk g⁻¹; rwa [inv_inv] at h
    have hc := hx (g⁻¹ * k * g) hk'
    calc k * (g * x * g⁻¹) = g * ((g⁻¹ * k * g) * x) * g⁻¹ := by group
    _ = g * (x * (g⁻¹ * k * g)) * g⁻¹ := by rw [hc]
    _ = (g * x * g⁻¹) * k := by group
  by_contra hnot
  let Rbar : Subgroup (G ⧸ K) := C.map (QuotientGroup.mk' K)
  have hRbar_norm : Rbar.Normal := by
    refine ⟨fun y hy z => ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K z
    exact ⟨g * x * g⁻¹, hC_norm.conj_mem x hx g, by simp [mul_assoc]⟩
  have hRbar_ne : Rbar ≠ ⊥ := by
    intro hbot; apply hnot; intro x hxC
    have hmem : QuotientGroup.mk' K x ∈ Rbar := ⟨x, hxC, rfl⟩
    rw [hbot, Subgroup.mem_bot, mk'_eq_one_iff] at hmem
    exact hmem
  have : Group.IsSolvable (G ⧸ K) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective K)
  obtain ⟨p, hp, _, Mbar, hMbar_norm, hMbar_le, hMbar_ne, _, hMbar_pg, hMbar_comm, _⟩ :=
    exists_minimal_normal_elemAbelian_le_of_solvable Rbar hRbar_ne
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpq : p = q
  · subst hpq
    have hle : Mbar ≤ Op (G ⧸ K) p := le_Op hMbar_norm hMbar_pg
    rw [Op_quotient_eq_bot p] at hle
    exact hMbar_ne (le_bot_iff.mp hle)
  · let M0 : Subgroup G := Mbar.comap (QuotientGroup.mk' K) ⊓ C
    have hM0_norm : M0.Normal := by
      have : (Mbar.comap (QuotientGroup.mk' K)).Normal := hMbar_norm.comap _
      have : C.Normal := hC_norm
      exact Subgroup.normal_inf_normal _ _
    let pi0 : M0 →* Mbar :=
      { toFun := fun x => ⟨QuotientGroup.mk' K x.1, x.2.1⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hpi0_surj : Function.Surjective pi0 := by
      intro y
      rcases hMbar_le y.2 with ⟨c, hcC, hcy⟩
      exact ⟨⟨c, by change QuotientGroup.mk' K c ∈ Mbar; rw [hcy]; exact y.2, hcC⟩, Subtype.ext hcy⟩
    have hker_cent : ∀ z ∈ pi0.ker, ∀ x : M0, x * z = z * x := by
      intro z hz x
      have hzK : z.1 ∈ K := (mk'_eq_one_iff K z.1).mp (congrArg Subtype.val hz)
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp x.2.2 z.1 hzK).symm)
    have hker_pg_q : IsPGroup q pi0.ker := by
      intro ⟨z, hz⟩
      have hzK : z.1 ∈ K := (mk'_eq_one_iff K z.1).mp (congrArg Subtype.val hz)
      obtain ⟨k, hk⟩ := (Op_isPGroup (G := G) q) ⟨z.1, hzK⟩
      exact ⟨k, Subtype.ext (Subtype.ext (congrArg (fun u : Op G q => (u : G)) hk))⟩
    have hcop_ker_idx : Nat.Coprime (Nat.card pi0.ker) pi0.ker.index := by
      have hidx : pi0.ker.index = Nat.card Mbar := by
        have h1 := pi0.ker.index_mul_card
        have h2 := Subgroup.card_ker_mul_card_of_surjective hpi0_surj
        have hpos : 0 < Nat.card pi0.ker := Nat.card_pos
        nlinarith
      rw [hidx]
      obtain ⟨a, ha⟩ := hker_pg_q.exists_card_eq
      obtain ⟨b, hb⟩ := hMbar_pg.exists_card_eq
      rw [ha, hb]
      have hqp : Nat.Coprime q p :=
        (Fact.out : q.Prime).coprime_iff_not_dvd.mpr fun hd =>
          hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) hp).mp hd).symm
      exact (hqp.pow_left a).pow_right b
    obtain ⟨P_M0, hP_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_ker_idx
    have hP_card_eq : Nat.card P_M0 = Nat.card Mbar := by
      have h1 : Nat.card pi0.ker * Nat.card P_M0 = Nat.card M0 := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (Equiv.ofBijective _ hP_comp)
      have h2 := Subgroup.card_ker_mul_card_of_surjective hpi0_surj
      have hpos : 0 < Nat.card pi0.ker := Nat.card_pos
      nlinarith
    have hP_M0_pg : IsPGroup p P_M0 := by
      obtain ⟨b, hb⟩ := hMbar_pg.exists_card_eq
      exact IsPGroup.of_card (hP_card_eq.trans hb)
    have hP_M0_all : ∀ x : M0, (∃ k : ℕ, x ^ (p ^ k) = 1) → x ∈ P_M0 := by
      rintro x ⟨k, hxk⟩
      obtain ⟨⟨z, y⟩, hzy⟩ := hP_comp.2 x
      have hx_eq : x = z.1 * y.1 := hzy.symm
      have hcomm_zy : Commute z.1 y.1 := (hker_cent z.1 z.2 y.1).symm
      have hzy_pk : z.1 ^ (p ^ k) * y.1 ^ (p ^ k) = 1 := by
        rw [← hcomm_zy.mul_pow (p ^ k), ← hx_eq, hxk]
      obtain ⟨l, hl⟩ := hP_M0_pg y
      have hy_pl : y.1 ^ (p ^ l) = 1 := congrArg Subtype.val hl
      have hz_p : z.1 ^ (p ^ (k + l)) = 1 := by
        have h1 := congrArg (fun u : M0 => u ^ (p ^ l)) hzy_pk
        have hy_zero : (y.1 ^ (p ^ k)) ^ (p ^ l) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hy_pl, one_pow]
        rw [one_pow, (hcomm_zy.pow_pow (p ^ k) (p ^ k)).mul_pow, hy_zero, mul_one,
          ← pow_mul, ← pow_add] at h1
        exact h1
      obtain ⟨m, hm⟩ := hker_pg_q z
      have hz_qm : z.1 ^ (q ^ m) = 1 := congrArg Subtype.val hm
      have hcop_pq : Nat.Coprime (p ^ (k + l)) (q ^ m) :=
        ((hp.coprime_iff_not_dvd.mpr fun hd =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : q.Prime)).mp hd)).pow_left _).pow_right _
      have hz1 : z.1 = 1 := orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes hcop_pq (orderOf_dvd_of_pow_eq_one hz_p) (orderOf_dvd_of_pow_eq_one hz_qm))
      rw [hx_eq, hz1, one_mul]
      exact y.2
    let P : Subgroup G := P_M0.map M0.subtype
    have hP_pg : IsPGroup p P := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      obtain ⟨k, hk⟩ := hP_M0_pg ⟨x, hx⟩
      exact ⟨k, Subtype.ext (congrArg (fun u : P_M0 => (u : G)) hk)⟩
    have hP_norm : P.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rcases hx with ⟨u, hu, rfl⟩
      let u' : M0 := ⟨g * u.1 * g⁻¹, hM0_norm.conj_mem u.1 u.2 g⟩
      obtain ⟨k, hk⟩ := hP_M0_pg ⟨u, hu⟩
      have huk : u.1 ^ (p ^ k) = 1 := congrArg (fun z : P_M0 => (z : G)) hk
      have hu'k : u' ^ (p ^ k) = 1 := Subtype.ext (by
        change (g * u.1 * g⁻¹) ^ (p ^ k) = 1
        calc (g * u.1 * g⁻¹) ^ (p ^ k) = g * u.1 ^ (p ^ k) * g⁻¹ := by simp
        _ = 1 := by rw [huk]; group)
      exact ⟨u', hP_M0_all u' ⟨k, hu'k⟩, rfl⟩
    have hP_le_bot : P ≤ ⊥ := hother p hp hpq ▸ le_Op hP_norm hP_pg
    have hMbar_card_gt1 : 1 < Nat.card Mbar := by
      by_contra hle1; apply hMbar_ne; rw [Subgroup.eq_bot_iff_forall]; intro y hy
      have hsub : Subsingleton Mbar := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : Mbar) 1)
    have hP_card : Nat.card P = Nat.card Mbar := by
      dsimp [P]; rw [Subgroup.card_map_of_injective M0.subtype_injective, hP_card_eq]
    have hP_card_eq1 : Nat.card P = 1 := by rw [le_bot_iff.mp hP_le_bot, Subgroup.card_bot]
    omega

/-! ## Section 2: Fixed-Point-Free Involutions and Inversion Counting -/

lemma fpf_involution_abelian_and_inverts {K : Type*} [Group K] [Fintype K]
    (σ : MulAut K) (hσ2 : ∀ k : K, σ (σ k) = k) (hfpf : ∀ k : K, σ k = k → k = 1) :
    (∀ k : K, σ k = k⁻¹) ∧ (∀ a b : K, a * b = b * a) := by
  let f : K → K := fun k => k⁻¹ * σ k
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    have hfix : σ (a * b⁻¹) = a * b⁻¹ := by
      rw [map_mul, map_inv]
      calc σ a * (σ b)⁻¹ = a * (a⁻¹ * σ a) * (σ b)⁻¹ := by group
      _ = a * (b⁻¹ * σ b) * (σ b)⁻¹ := by rw [hab]
      _ = a * b⁻¹ := by group
    exact mul_inv_eq_one.mp (hfpf _ hfix)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  have hinv : ∀ g : K, σ g = g⁻¹ := by
    intro g; obtain ⟨k, rfl⟩ := hsurj g
    dsimp [f]; rw [map_mul, map_inv, hσ2 k, mul_inv_rev, inv_inv]
  refine ⟨hinv, fun a b => ?_⟩
  have h1 : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [← hinv (a * b), map_mul, hinv a, hinv b]
  have h3 : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := h1.symm.trans (mul_inv_rev a b)
  calc a * b = (b⁻¹ * a⁻¹)⁻¹ := by group
  _ = (a⁻¹ * b⁻¹)⁻¹ := by rw [h3]
  _ = b * a := by group

noncomputable def invSet {K : Type*} [Group K] [Fintype K] (σ : MulAut K) : Finset K :=
  Finset.univ.filter (fun k : K => σ k = k⁻¹)

def fixSubgroup {K : Type*} [Group K] (σ : MulAut K) : Subgroup K where
  carrier := {k : K | σ k = k}
  one_mem' := map_one σ
  mul_mem' := fun {a b} ha hb => by
    change σ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' := fun {a} ha => by
    change σ a⁻¹ = a⁻¹
    rw [map_inv, ha]

lemma card_invSet_mul_card_fixSubgroup {K : Type*} [Group K] [Fintype K]
    (hodd : Odd (Fintype.card K)) (σ : MulAut K) (hσ2 : ∀ k : K, σ (σ k) = k) :
    (invSet σ).card * Fintype.card (fixSubgroup σ) = Fintype.card K := by
  let C : Subgroup K := fixSubgroup σ
  let f : K ⧸ C → invSet σ := Quotient.lift (fun g => ⟨g * (σ g)⁻¹, by
    rw [invSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hσ2, mul_inv_rev, inv_inv]⟩⟩) (by
    intro a b hab
    have hfix : σ (a⁻¹ * b) = a⁻¹ * b := (QuotientGroup.leftRel_apply (s := C)).mp hab
    apply Subtype.ext
    change a * (σ a)⁻¹ = b * (σ b)⁻¹
    rw [map_mul, map_inv] at hfix
    calc a * (σ a)⁻¹ = a * (((σ a)⁻¹ * σ b) * (σ b)⁻¹) := by group
    _ = a * ((a⁻¹ * b) * (σ b)⁻¹) := by rw [hfix]
    _ = b * (σ b)⁻¹ := by group)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      have heq : a * (σ a)⁻¹ = b * (σ b)⁻¹ := congrArg Subtype.val hxy
      apply Quotient.sound
      change QuotientGroup.leftRel C a b
      rw [QuotientGroup.leftRel_apply (s := C)]
      change σ (a⁻¹ * b) = a⁻¹ * b
      rw [map_mul, map_inv]
      calc (σ a)⁻¹ * σ b = a⁻¹ * (a * (σ a)⁻¹) * σ b := by group
      _ = a⁻¹ * (b * (σ b)⁻¹) * σ b := by rw [heq]
      _ = a⁻¹ * b := by group
    · rintro ⟨k, hk⟩
      have hσk : σ k = k⁻¹ := (Finset.mem_filter.mp hk).2
      rcases hodd.of_dvd_nat (orderOf_dvd_card (x := k)) with ⟨m, hm⟩
      let g : K := k ^ (m + 1)
      have hσg : σ g = g⁻¹ := by dsimp [g]; rw [map_pow, hσk, inv_pow]
      have hprod : g * (σ g)⁻¹ = k := by
        rw [hσg, inv_inv]; dsimp [g]
        rw [← pow_add, show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega, ← hm,
          pow_succ, pow_orderOf_eq_one, one_mul]
      exact ⟨Quotient.mk'' g, Subtype.ext hprod⟩
  have hcard_eq : Fintype.card (K ⧸ C) = (invSet σ).card := by
    rw [Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_coe]
  have hlag : Nat.card (K ⧸ C) * Nat.card C = Nat.card K := C.index_mul_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq] at hlag
  exact hlag

lemma card_invSet_le_mul_quotient {K : Type*} [Group K] [Fintype K]
    (hodd : Odd (Fintype.card K)) (σ : MulAut K) (hσ2 : ∀ k : K, σ (σ k) = k)
    (N : Subgroup K) [hN : N.Normal] (hN_inv : ∀ n ∈ N, σ n ∈ N) :
    ∃ (σN : MulAut N) (σQ : MulAut (K ⧸ N)),
      (∀ n : N, (σN n : K) = σ n.1) ∧
      (∀ k : K, σQ (QuotientGroup.mk' N k) = QuotientGroup.mk' N (σ k)) ∧
      (∀ n : N, σN (σN n) = n) ∧
      (∀ q : K ⧸ N, σQ (σQ q) = q) ∧
      (invSet σ).card ≤ (invSet σN).card * (invSet σQ).card := by
  let σN : MulAut N :=
    { toFun := fun n => ⟨σ n.1, hN_inv n.1 n.2⟩
      invFun := fun n => ⟨σ n.1, hN_inv n.1 n.2⟩
      left_inv := fun n => Subtype.ext (hσ2 n.1)
      right_inv := fun n => Subtype.ext (hσ2 n.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1) }
  let σQ_hom : K ⧸ N →* K ⧸ N :=
    QuotientGroup.lift N ((QuotientGroup.mk' N).comp σ.toMonoidHom) (fun n hn => by
      change QuotientGroup.mk' N (σ n) = 1
      exact (mk'_eq_one_iff N (σ n)).mpr (hN_inv n hn))
  have hσQ2 : ∀ q : K ⧸ N, σQ_hom (σQ_hom q) = q := by
    intro q; obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N q
    change QuotientGroup.mk' N (σ (σ k)) = QuotientGroup.mk' N k; rw [hσ2 k]
  let σQ : MulAut (K ⧸ N) :=
    { toFun := σQ_hom, invFun := σQ_hom, left_inv := hσQ2, right_inv := hσQ2, map_mul' := σQ_hom.map_mul' }
  refine ⟨σN, σQ, fun _ => rfl, fun _ => rfl, fun n => Subtype.ext (hσ2 n.1), hσQ2, ?_⟩
  let π : K → K ⧸ N := QuotientGroup.mk' N
  have hmaps : ∀ k ∈ invSet σ, π k ∈ invSet σQ := by
    intro k hk
    have hσk : σ k = k⁻¹ := (Finset.mem_filter.mp hk).2
    rw [invSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change QuotientGroup.mk' N (σ k) = (QuotientGroup.mk' N k)⁻¹
    rw [hσk, map_inv]
  have hfiber : ∀ q ∈ invSet σQ, ((invSet σ).filter (fun k => π k = q)).card ≤ (invSet σN).card := by
    intro q _
    by_cases hempty : ((invSet σ).filter (fun k => π k = q)).Nonempty
    · obtain ⟨k0, hk0⟩ := hempty
      rcases Finset.mem_filter.mp hk0 with ⟨hk0_inv, hk0_q⟩
      have hσk0 : σ k0 = k0⁻¹ := (Finset.mem_filter.mp hk0_inv).2
      rcases hodd.of_dvd_nat (orderOf_dvd_card (x := k0)) with ⟨m, hm⟩
      let g : K := k0 ^ (m + 1)
      have hσg : σ g = g⁻¹ := by dsimp [g]; rw [map_pow, hσk0, inv_pow]
      have hg2 : g * g = k0 := by
        dsimp [g]
        rw [← pow_add, show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega, ← hm,
          pow_succ, pow_orderOf_eq_one, one_mul]
      let φ_inv : K → N := fun k =>
        if h : k0⁻¹ * k ∈ N then ⟨g * (k0⁻¹ * k) * g⁻¹, hN.conj_mem _ h g⟩ else 1
      have hφ_mem : ∀ k ∈ (invSet σ).filter (fun k => π k = q), φ_inv k ∈ invSet σN := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk_inv, hk_q⟩
        have hσk : σ k = k⁻¹ := (Finset.mem_filter.mp hk_inv).2
        have hnN : k0⁻¹ * k ∈ N := by
          rw [← mk'_eq_one_iff N, map_mul, map_inv]
          change (π k0)⁻¹ * π k = 1; rw [hk0_q, hk_q, inv_mul_cancel]
        have hw_eq : g * (k0⁻¹ * k) * g⁻¹ = g⁻¹ * k * g⁻¹ := by rw [← hg2]; group
        have hφk : φ_inv k = ⟨g * (k0⁻¹ * k) * g⁻¹, hN.conj_mem _ hnN g⟩ := by
          dsimp [φ_inv]; split_ifs; rfl
        rw [hφk, invSet]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        change σ (g * (k0⁻¹ * k) * g⁻¹) = (g * (k0⁻¹ * k) * g⁻¹)⁻¹
        rw [hw_eq, map_mul, map_mul, map_inv, hσg, hσk, inv_inv]; group
      have hφ_inj : Set.InjOn φ_inv ((invSet σ).filter (fun k => π k = q)) := by
        intro a ha b hb hab
        have hna : k0⁻¹ * a ∈ N := by
          rw [← mk'_eq_one_iff N, map_mul, map_inv]
          change (π k0)⁻¹ * π a = 1; rw [hk0_q, (Finset.mem_filter.mp ha).2, inv_mul_cancel]
        have hnb : k0⁻¹ * b ∈ N := by
          rw [← mk'_eq_one_iff N, map_mul, map_inv]
          change (π k0)⁻¹ * π b = 1; rw [hk0_q, (Finset.mem_filter.mp hb).2, inv_mul_cancel]
        have hφa : φ_inv a = ⟨g * (k0⁻¹ * a) * g⁻¹, hN.conj_mem _ hna g⟩ := by
          dsimp [φ_inv]; split_ifs; rfl
        have hφb : φ_inv b = ⟨g * (k0⁻¹ * b) * g⁻¹, hN.conj_mem _ hnb g⟩ := by
          dsimp [φ_inv]; split_ifs; rfl
        rw [hφa, hφb] at hab
        have hval : g * (k0⁻¹ * a) * g⁻¹ = g * (k0⁻¹ * b) * g⁻¹ := congrArg Subtype.val hab
        have h1 : k0⁻¹ * a = k0⁻¹ * b := by
          calc k0⁻¹ * a = g⁻¹ * (g * (k0⁻¹ * a) * g⁻¹) * g := by group
          _ = g⁻¹ * (g * (k0⁻¹ * b) * g⁻¹) * g := by rw [hval]
          _ = k0⁻¹ * b := by group
        exact mul_left_cancel h1
      exact Finset.card_le_card_of_injOn φ_inv hφ_mem hφ_inj
    · simp [Finset.not_nonempty_iff_eq_empty.mp hempty]
  calc (invSet σ).card
      = ∑ q ∈ invSet σQ, ((invSet σ).filter (fun k => π k = q)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hk => ⟨π k, hmaps k hk, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
          · intro q1 _ q2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro k h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  _ ≤ ∑ _q ∈ invSet σQ, (invSet σN).card := Finset.sum_le_sum hfiber
  _ = (invSet σN).card * (invSet σQ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Section 3: Coprime Action, Fixed-Point Lifting, and Frattini Coprime Lemma -/

lemma coprime_fixed_lift_comm {Q A : Type*} [Group Q] [Fintype Q] [CommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card Q) (Fintype.card A))
    (φ : Q →* MulAut A) (B : Subgroup A)
    {a : A} (hfix : ∀ q : Q, φ q a * a⁻¹ ∈ B) :
    ∃ a0 : A, (∀ q : Q, φ q a0 = a0) ∧ a0 * a⁻¹ ∈ B := by
  let s : A := ∏ q : Q, φ q a
  have hs_fix : ∀ q0 : Q, φ q0 s = s := by
    intro q0; dsimp [s]; rw [map_prod]
    have hcomp : ∀ q : Q, φ q0 (φ q a) = φ (q0 * q) a := fun q => by rw [map_mul]; rfl
    simp_rw [hcomp]
    exact Fintype.prod_equiv (Equiv.mulLeft q0) _ _ (fun _ => rfl)
  have hs_mod : QuotientGroup.mk' B s = (QuotientGroup.mk' B a) ^ Fintype.card Q := by
    change QuotientGroup.mk' B (∏ q : Q, φ q a) = (QuotientGroup.mk' B a) ^ Fintype.card Q
    rw [map_prod (QuotientGroup.mk' B)]
    have hterm : ∀ q : Q, QuotientGroup.mk' B (φ q a) = QuotientGroup.mk' B a := by
      intro q
      have h1 : QuotientGroup.mk' B (φ q a * a⁻¹) = 1 := (mk'_eq_one_iff B _).mpr (hfix q)
      rw [map_mul, map_inv] at h1
      exact eq_of_mul_inv_eq_one h1
    simp_rw [hterm, Finset.prod_const, Finset.card_univ]
  have hcop_ord : Nat.Coprime (Fintype.card Q) (orderOf (QuotientGroup.mk' B a)) := by
    have hdvd : orderOf (QuotientGroup.mk' B a) ∣ Fintype.card A :=
      dvd_trans (orderOf_map_dvd (QuotientGroup.mk' B) a) (orderOf_dvd_card (x := a))
    exact hcop.coprime_dvd_right hdvd
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime (x := QuotientGroup.mk' B a) hcop_ord
  refine ⟨s ^ d, fun q0 => by rw [map_pow, hs_fix q0], ?_⟩
  rw [← mk'_eq_one_iff B, map_mul, map_inv, map_pow, hs_mod, hd, mul_inv_cancel]

lemma coprime_fixed_lift_solvable {Q : Type*} [Group Q] [Fintype Q] :
    ∀ (m : ℕ) (K : Type*) [Group K] [Fintype K] [Group.IsSolvable K]
      (N : Subgroup K) [N.Normal],
      Fintype.card N = m →
      Nat.Coprime (Fintype.card Q) (Fintype.card K) →
      ∀ (φ : Q →* MulAut K), (∀ q : Q, ∀ n ∈ N, φ q n ∈ N) →
      ∀ a : K, (∀ q : Q, φ q a * a⁻¹ ∈ N) →
      ∃ a0 : K, (∀ q : Q, φ q a0 = a0) ∧ a0 * a⁻¹ ∈ N := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K _ _ _ N hN_norm hcardN hcop φ hN_inv a hfix
    by_cases hN_bot : N = ⊥
    · refine ⟨a, fun q => ?_, by rw [mul_inv_cancel]; exact N.one_mem⟩
      have h1 := hfix q; rw [hN_bot, Subgroup.mem_bot] at h1; exact eq_of_mul_inv_eq_one h1
    · let D : Subgroup K := ⁅N, N⁆
      have hD_le : D ≤ N := Subgroup.commutator_le.mpr fun x hx y hy =>
        N.mul_mem (N.mul_mem (N.mul_mem hx hy) (N.inv_mem hx)) (N.inv_mem hy)
      have hD_norm : D.Normal := inferInstance
      have hD_inv : ∀ q : Q, ∀ d ∈ D, φ q d ∈ D := by
        intro q d hd
        have hN_map : N.map (φ q).toMonoidHom = N := by
          apply le_antisymm
          · rintro _ ⟨x, hx, rfl⟩; exact hN_inv q x hx
          · intro x hx
            refine ⟨(φ q)⁻¹ x, ?_, (φ q).apply_symm_apply x⟩
            have hinv := hN_inv q⁻¹ x hx
            simpa [map_inv] using hinv
        have hmap : D.map (φ q).toMonoidHom = D := by
          dsimp [D]; rw [Subgroup.map_commutator]
          exact congrArg₂ Bracket.bracket hN_map hN_map
        rw [← hmap]; exact ⟨d, hd, rfl⟩
      have hD_lt : Fintype.card D < m := by
        have hne : D ≠ N := by
          intro heq
          have hN_solv : Group.IsSolvable N := inferInstance
          have hder : ∀ n : ℕ, derivedSeries N n = ⊤ := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
              rw [derivedSeries_succ, ihn, eq_top_iff]
              intro x _
              have hxD : x.1 ∈ ⁅N, N⁆ := by change x.1 ∈ D; rw [heq]; exact x.2
              have hmap : Subgroup.map N.subtype ⁅(⊤ : Subgroup N), (⊤ : Subgroup N)⁆ = ⁅N, N⁆ := by
                rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
              rw [← hmap] at hxD
              rcases hxD with ⟨y, hy, hyx⟩
              exact (Subtype.ext hyx) ▸ hy
          rcases hN_solv.solvable with ⟨n, hn⟩
          rw [hder n] at hn
          apply hN_bot; rw [Subgroup.eq_bot_iff_forall]; intro x hx
          exact congrArg Subtype.val (show (⟨x, hx⟩ : N) ∈ (⊥ : Subgroup N) by rw [← hn]; trivial)
        have hle_card : Fintype.card D ≤ Fintype.card N := by
          simpa [Nat.card_eq_fintype_card] using Subgroup.card_le_of_le hD_le
        have hne_card : Fintype.card D ≠ Fintype.card N := fun hce =>
          hne (Subgroup.eq_of_le_of_card_ge hD_le (by simpa [Nat.card_eq_fintype_card] using hce.ge))
        omega
      let Kbar := K ⧸ D
      let π : K →* Kbar := QuotientGroup.mk' D
      have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective D
      let Nbar : Subgroup Kbar := N.map π
      have hNbar_comm : ∀ x ∈ Nbar, ∀ y ∈ Nbar, x * y = y * x := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hcomm : π (x * y * x⁻¹ * y⁻¹) = 1 :=
          (mk'_eq_one_iff D _).mpr (Subgroup.commutator_mem_commutator hx hy)
        simp only [map_mul, map_inv] at hcomm
        calc π x * π y = (π x * π y * (π x)⁻¹ * (π y)⁻¹) * (π y * π x) := by group
        _ = π y * π x := by rw [hcomm, one_mul]
      have hφ_comp : ∀ q1 q2 : Q, ∀ x : K, φ q1 (φ q2 x) = φ (q1 * q2) x := fun q1 q2 x => by
        rw [map_mul]; rfl
      let φbar_fun : Q → MulAut Kbar := fun q =>
        let f : Kbar →* Kbar := QuotientGroup.lift D (π.comp (φ q).toMonoidHom)
          (fun d hd => (mk'_eq_one_iff D (φ q d)).mpr (hD_inv q d hd))
        let g : Kbar →* Kbar := QuotientGroup.lift D (π.comp (φ q⁻¹).toMonoidHom)
          (fun d hd => (mk'_eq_one_iff D (φ q⁻¹ d)).mpr (hD_inv q⁻¹ d hd))
        { toFun := f, invFun := g
          left_inv := fun y => by
            obtain ⟨x, rfl⟩ := hπ_surj y
            change π (φ q⁻¹ (φ q x)) = π x
            rw [hφ_comp, inv_mul_cancel, map_one]; rfl
          right_inv := fun y => by
            obtain ⟨x, rfl⟩ := hπ_surj y
            change π (φ q (φ q⁻¹ x)) = π x
            rw [hφ_comp, mul_inv_cancel, map_one]; rfl
          map_mul' := f.map_mul' }
      let φbar : Q →* MulAut Kbar :=
        { toFun := φbar_fun
          map_one' := by ext y; obtain ⟨x, rfl⟩ := hπ_surj y; change π (φ 1 x) = π x; simp
          map_mul' := fun q1 q2 => by
            ext y; obtain ⟨x, rfl⟩ := hπ_surj y
            change π (φ (q1 * q2) x) = π (φ q1 (φ q2 x)); rw [hφ_comp] }
      have hφbar_comp : ∀ q1 q2 : Q, ∀ y : Kbar, φbar q1 (φbar q2 y) = φbar (q1 * q2) y :=
        fun q1 q2 y => by rw [map_mul]; rfl
      let c : Q → Nbar := fun q => ⟨φbar q (π a) * (π a)⁻¹, by
        change π (φ q a) * (π a)⁻¹ ∈ Nbar
        rw [← map_inv, ← map_mul]; exact ⟨φ q a * a⁻¹, hfix q, rfl⟩⟩
      let commNbar : CommGroup Nbar :=
        { (inferInstance : Group Nbar) with
          mul_comm := fun x y => Subtype.ext (hNbar_comm x.1 x.2 y.1 y.2) }
      have hNbar_inv : ∀ q : Q, ∀ x ∈ Nbar, φbar q x ∈ Nbar := by
        rintro q _ ⟨x, hx, rfl⟩; exact ⟨φ q x, hN_inv q x hx, rfl⟩
      let ψ : Q →* MulAut Nbar :=
        { toFun := fun q =>
            { toFun := fun x => ⟨φbar q x.1, hNbar_inv q x.1 x.2⟩
              invFun := fun x => ⟨φbar q⁻¹ x.1, hNbar_inv q⁻¹ x.1 x.2⟩
              left_inv := fun x => Subtype.ext (by
                change φbar q⁻¹ (φbar q x.1) = x.1
                rw [hφbar_comp, inv_mul_cancel, map_one]; rfl)
              right_inv := fun x => Subtype.ext (by
                change φbar q (φbar q⁻¹ x.1) = x.1
                rw [hφbar_comp, mul_inv_cancel, map_one]; rfl)
              map_mul' := fun x y => Subtype.ext (map_mul (φbar q) x.1 y.1) }
          map_one' := by ext x; change (φbar 1 x.1 : Kbar) = x.1; simp
          map_mul' := fun q1 q2 => by
            ext x; change (φbar (q1 * q2) x.1 : Kbar) = φbar q1 (φbar q2 x.1); rw [hφbar_comp] }
      have hcoc : ∀ q1 q2 : Q, c (q1 * q2) = ψ q1 (c q2) * c q1 := by
        intro q1 q2
        apply Subtype.ext
        change φbar (q1 * q2) (π a) * (π a)⁻¹ =
          (φbar q1 (φbar q2 (π a) * (π a)⁻¹)) * (φbar q1 (π a) * (π a)⁻¹)
        rw [← hφbar_comp, map_mul, map_inv]; group
      let prod_c : Nbar := @Finset.prod Q Nbar commNbar.toCommMonoid Finset.univ c
      have hprod_rel : ∀ q0 : Q, ψ q0 prod_c * c q0 ^ Fintype.card Q = prod_c := by
        intro q0
        let _ : CommGroup Nbar := commNbar
        change ψ q0 (∏ q : Q, c q) * c q0 ^ Fintype.card Q = ∏ q : Q, c q
        rw [map_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        have hrew : ∀ q : Q, ψ q0 (c q) * c q0 = c (q0 * q) := fun q => (hcoc q0 q).symm
        simp_rw [hrew]
        exact Fintype.prod_equiv (Equiv.mulLeft q0) _ _ (fun _ => rfl)
      have hcop_Nbar : Nat.Coprime (Fintype.card Q) (Fintype.card Nbar) := by
        have h1 : Nat.card Nbar ∣ Nat.card N := by
          let fN : N →* Nbar :=
            { toFun := fun x => ⟨π x.1, x.1, x.2, rfl⟩
              map_one' := by ext; simp
              map_mul' := fun _ _ => by ext; simp }
          have hsurjN : Function.Surjective fN := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hm := Subgroup.card_ker_mul_card_of_surjective hsurjN
          exact ⟨Nat.card fN.ker, by rw [← hm, mul_comm]⟩
        have hdvd : Fintype.card Nbar ∣ Fintype.card K := by
          simpa [Nat.card_eq_fintype_card] using dvd_trans h1 (Subgroup.card_subgroup_dvd_card N)
        exact hcop.coprime_dvd_right hdvd
      let d : ℕ := ((Fintype.card Q : ZMod (Fintype.card Nbar))⁻¹).val
      have hd_mul : (d * Fintype.card Q) % Fintype.card Nbar = 1 % Fintype.card Nbar := by
        have : NeZero (Fintype.card Nbar) := ⟨Fintype.card_pos.ne'⟩
        have hunit : IsUnit ((Fintype.card Q : ℕ) : ZMod (Fintype.card Nbar)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop_Nbar
        have hmulZ : ((d : ℕ) : ZMod (Fintype.card Nbar)) * ((Fintype.card Q : ℕ) : ZMod (Fintype.card Nbar)) = 1 := by
          dsimp [d]; rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hunit]
        simpa [ZMod.val_mul, ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val hmulZ
      have hpow_dQ : ∀ x : Nbar, (x ^ Fintype.card Q) ^ d = x := by
        intro x
        have hcardx : x ^ Fintype.card Nbar = 1 := pow_card_eq_one
        rw [← pow_mul, mul_comm (Fintype.card Q) d]
        have hdiv := Nat.div_add_mod (d * Fintype.card Q) (Fintype.card Nbar)
        rw [← hdiv, pow_add, pow_mul, hcardx, one_pow, one_mul, hd_mul]
        by_cases h1 : Fintype.card Nbar = 1
        · have hsub : Subsingleton Nbar := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim _ _
        · have hposN : 0 < Fintype.card Nbar := Fintype.card_pos
          rw [Nat.mod_eq_of_lt (by omega : 1 < Fintype.card Nbar), pow_one]
      let bbar : Nbar := prod_c ^ d
      have hbbar_rel : ∀ q0 : Q, ψ q0 bbar * c q0 = bbar := by
        intro q0
        let _ : CommGroup Nbar := commNbar
        have hpow_d := congrArg (fun u : Nbar => u ^ d) (hprod_rel q0)
        rw [mul_pow, ← map_pow, hpow_dQ (c q0)] at hpow_d
        exact hpow_d
      rcases bbar.2 with ⟨b, hbN, hπb⟩
      let a1 : K := b * a
      have ha1_fixD : ∀ q : Q, φ q a1 * a1⁻¹ ∈ D := by
        intro q
        rw [← mk'_eq_one_iff D]
        change π (φ q (b * a) * (b * a)⁻¹) = 1
        have h1 : π (φ q b) * (π (φ q a) * (π a)⁻¹) = π b := by
          have hrel := congrArg Subtype.val (hbbar_rel q)
          change φbar q bbar.1 * (φbar q (π a) * (π a)⁻¹) = bbar.1 at hrel
          rw [← hπb] at hrel; exact hrel
        simp only [map_mul, map_inv]
        calc π (φ q b) * π (φ q a) * (π b * π a)⁻¹
            = (π (φ q b) * (π (φ q a) * (π a)⁻¹)) * (π b)⁻¹ := by group
        _ = π b * (π b)⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel _
      obtain ⟨a0, ha0_fix, ha0_modD⟩ := ih (Fintype.card D) hD_lt K D rfl hcop φ hD_inv a1 ha1_fixD
      refine ⟨a0, ha0_fix, ?_⟩
      have heq : a0 * a⁻¹ = (a0 * a1⁻¹) * b := by dsimp [a1]; group
      rw [heq]; exact N.mul_mem (hD_le ha0_modD) hbN

/-- Frattini-type `p`-subgroup `Φ_p(K) = ⁅K, K⁆ ⊔ ⟨x ^ p | x : K⟩`. -/
def frattiniP (K : Type*) [Group K] (p : ℕ) : Subgroup K :=
  ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ ⊔ Subgroup.closure {y : K | ∃ x : K, y = x ^ p}

lemma frattiniP_invariant {K : Type*} [Group K] (p : ℕ) (σ : MulAut K) :
    ∀ x ∈ frattiniP K p, σ x ∈ frattiniP K p := by
  have hle : (frattiniP K p).map σ.toMonoidHom ≤ frattiniP K p := by
    dsimp [frattiniP]
    rw [Subgroup.map_sup, sup_le_iff]
    constructor
    · rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr σ.surjective]
      exact le_sup_left
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      change σ (x ^ p) ∈ frattiniP K p
      rw [map_pow]
      exact (le_sup_right : Subgroup.closure _ ≤ frattiniP K p) (Subgroup.subset_closure ⟨σ x, rfl⟩)
  intro x hx; exact hle ⟨x, hx, rfl⟩

instance frattiniP_normal {K : Type*} [Group K] (p : ℕ) : (frattiniP K p).Normal :=
  ⟨fun x hx g => frattiniP_invariant p (MulAut.conj g) x hx⟩

lemma frattiniP_quotient_elemAbelian {K : Type*} [Group K] (p : ℕ) :
    (∀ a b : K ⧸ frattiniP K p, a * b = b * a) ∧
    (∀ a : K ⧸ frattiniP K p, a ^ p = 1) := by
  let Φ := frattiniP K p
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Φ a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Φ b
    have hcomm : QuotientGroup.mk' Φ (x * y * x⁻¹ * y⁻¹) = 1 :=
      (mk'_eq_one_iff Φ _).mpr ((le_sup_left : ⁅(⊤ : Subgroup K), ⊤⁆ ≤ Φ)
        (Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)))
    simp only [map_mul, map_inv] at hcomm
    calc QuotientGroup.mk' Φ x * QuotientGroup.mk' Φ y
        = (QuotientGroup.mk' Φ x * QuotientGroup.mk' Φ y *
            (QuotientGroup.mk' Φ x)⁻¹ * (QuotientGroup.mk' Φ y)⁻¹) *
          (QuotientGroup.mk' Φ y * QuotientGroup.mk' Φ x) := by group
    _ = QuotientGroup.mk' Φ y * QuotientGroup.mk' Φ x := by rw [hcomm, one_mul]
  · intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Φ a
    rw [← map_pow, mk'_eq_one_iff]
    exact (le_sup_right : Subgroup.closure _ ≤ Φ) (Subgroup.subset_closure ⟨x, rfl⟩)

lemma lt_normalizer_of_isPGroup.{u} {K : Type u} [Group K] [Fintype K] {p : ℕ} [Fact p.Prime]
    (hK : IsPGroup p K) {H : Subgroup K} (hH : H ≠ ⊤) : H < Subgroup.normalizer (H : Set K) := by
  suffices hall : ∀ (n : ℕ) (G : Type u) [Group G] [Fintype G], Fintype.card G = n →
      IsPGroup p G → ∀ H : Subgroup G, H ≠ ⊤ → H < Subgroup.normalizer (H : Set G) by
    exact hall (Fintype.card K) K rfl hK H hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG hG H hH
    have : Nontrivial G := by
      by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv
      apply hH; rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 1]; exact H.one_mem
    have : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    by_cases hZ_le : Subgroup.center G ≤ H
    · let Z : Subgroup G := Subgroup.center G
      have hZ_gt1 : 1 < Fintype.card Z := Fintype.one_lt_card
      let Gbar := G ⧸ Z
      have hlt : Fintype.card Gbar < n := by
        have hm : Nat.card Gbar * Nat.card Z = Nat.card G := Z.index_mul_card
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
        calc Fintype.card Gbar = Fintype.card Gbar * 1 := (mul_one _).symm
        _ < Fintype.card Gbar * Fintype.card Z := Nat.mul_lt_mul_of_pos_left hZ_gt1 Fintype.card_pos
        _ = n := hm.trans hcardG
      have hGbar_pg : IsPGroup p Gbar := hG.to_quotient Z
      let Hbar : Subgroup Gbar := H.map (QuotientGroup.mk' Z)
      have hHbar_ne : Hbar ≠ ⊤ := by
        intro htop; apply hH; rw [eq_top_iff]; intro g _
        have hmem : QuotientGroup.mk' Z g ∈ Hbar := by rw [htop]; trivial
        rcases hmem with ⟨h, hh, hgh⟩
        have hdiff : h⁻¹ * g ∈ Z := by rw [← mk'_eq_one_iff Z, map_mul, map_inv, hgh, inv_mul_cancel]
        rw [show g = h * (h⁻¹ * g) by group]; exact H.mul_mem hh (hZ_le hdiff)
      have hlt_bar := ih (Fintype.card Gbar) hlt Gbar rfl hGbar_pg Hbar hHbar_ne
      obtain ⟨gbar, hgbar_norm, hgbar_not⟩ := IsConcreteLE.exists_of_lt hlt_bar
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z gbar
      refine lt_of_le_of_ne Subgroup.le_normalizer ?_
      intro heq
      apply hgbar_not
      have hg_norm : g ∈ Subgroup.normalizer (H : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          have hmem : QuotientGroup.mk' Z (g * x * g⁻¹) ∈ Hbar := by
            have := (Subgroup.mem_normalizer_iff.mp hgbar_norm (QuotientGroup.mk' Z x)).mp ⟨x, hx, rfl⟩
            simpa [map_mul, map_inv] using this
          rcases hmem with ⟨h, hh, hgh⟩
          have hdiff : h⁻¹ * (g * x * g⁻¹) ∈ Z := by
            rw [← mk'_eq_one_iff Z, map_mul, map_inv, hgh, inv_mul_cancel]
          rw [show g * x * g⁻¹ = h * (h⁻¹ * (g * x * g⁻¹)) by group]
          exact H.mul_mem hh (hZ_le hdiff)
        · intro hgx
          have hmem : QuotientGroup.mk' Z x ∈ Hbar := by
            refine (Subgroup.mem_normalizer_iff.mp hgbar_norm (QuotientGroup.mk' Z x)).mpr ?_
            have : QuotientGroup.mk' Z (g * x * g⁻¹) ∈ Hbar := ⟨_, hgx, rfl⟩
            simpa [map_mul, map_inv] using this
          rcases hmem with ⟨h, hh, hxh⟩
          have hdiff : h⁻¹ * x ∈ Z := by rw [← mk'_eq_one_iff Z, map_mul, map_inv, hxh, inv_mul_cancel]
          rw [show x = h * (h⁻¹ * x) by group]; exact H.mul_mem hh (hZ_le hdiff)
      rw [← heq] at hg_norm
      exact ⟨g, hg_norm, rfl⟩
    · rw [IsConcreteLE.not_le_iff_exists] at hZ_le
      rcases hZ_le with ⟨z, hzZ, hz_notH⟩
      refine lt_of_le_of_ne Subgroup.le_normalizer ?_
      intro heq; apply hz_notH
      rw [heq, Subgroup.mem_normalizer_iff]
      intro x; rw [(Subgroup.mem_center_iff.mp hzZ x).symm, mul_inv_cancel_right]

lemma eq_top_of_sup_frattiniP_eq_top {K : Type*} [Group K] [Fintype K] {p : ℕ} [hp : Fact p.Prime]
    (hK : IsPGroup p K) {H : Subgroup K} (hsup : H ⊔ frattiniP K p = ⊤) : H = ⊤ := by
  by_contra hne
  let S : Finset (Subgroup K) := Finset.univ.filter (fun M : Subgroup K => H ≤ M ∧ M ≠ ⊤)
  obtain ⟨M, hMS, hM_max⟩ := Finset.exists_max_image S (fun M => Fintype.card M)
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hne⟩⟩
  rcases (Finset.mem_filter.mp hMS).2 with ⟨hH_leM, hM_ne⟩
  have hltN : M < Subgroup.normalizer (M : Set K) := lt_normalizer_of_isPGroup hK hM_ne
  have hN_top : Subgroup.normalizer (M : Set K) = ⊤ := by
    by_contra hN_ne
    have hNS : Subgroup.normalizer (M : Set K) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_leM.trans hltN.le, hN_ne⟩
    have hle := hM_max (Subgroup.normalizer (M : Set K)) hNS
    have hlt_card : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set K)) := by
      have h1 : Nat.card M ≤ Nat.card (Subgroup.normalizer (M : Set K)) := Subgroup.card_le_of_le hltN.le
      have h2 : Nat.card M ≠ Nat.card (Subgroup.normalizer (M : Set K)) := fun hc =>
        hltN.ne (Subgroup.eq_of_le_of_card_ge hltN.le hc.ge)
      simpa [Nat.card_eq_fintype_card] using (show Nat.card M < Nat.card (Subgroup.normalizer (M : Set K)) by omega)
    omega
  have hM_norm : M.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
  have hKM_pg : IsPGroup p (K ⧸ M) := hK.to_quotient M
  have hKM_card_p : Fintype.card (K ⧸ M) = p := by
    have hne1 : Fintype.card (K ⧸ M) ≠ 1 := by
      intro h1; apply hM_ne; rw [eq_top_iff]; intro g _
      have hsub : Subsingleton (K ⧸ M) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (mk'_eq_one_iff M g).mp (Subsingleton.elim _ _)
    obtain ⟨k, hk⟩ := hKM_pg.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; rw [Nat.card_eq_fintype_card, pow_zero] at hk; omega
    have hp_dvd : p ∣ Fintype.card (K ⧸ M) := by
      rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self p (by omega)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := K ⧸ M) p hp_dvd
    let L : Subgroup K := (Subgroup.zpowers x).comap (QuotientGroup.mk' M)
    have hM_lt_L : M < L := by
      refine lt_of_le_of_ne (fun m hm => by
        change QuotientGroup.mk' M m ∈ Subgroup.zpowers x
        rw [(mk'_eq_one_iff M m).mpr hm]; exact Subgroup.one_mem _) ?_
      intro heq
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M x
      have hgL : g ∈ L := by
        change QuotientGroup.mk' M g ∈ Subgroup.zpowers x
        rw [hg]; exact Subgroup.mem_zpowers x
      rw [← heq] at hgL
      have hx1 : x = 1 := hg ▸ (mk'_eq_one_iff M g).mpr hgL
      rw [hx1, orderOf_one] at hx; exact hp.out.ne_one hx.symm
    have hL_top : L = ⊤ := by
      by_contra hL_ne
      have hLS : L ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ L, hH_leM.trans hM_lt_L.le, hL_ne⟩
      have hle := hM_max L hLS
      have hlt_c : Fintype.card M < Fintype.card L := by
        have h1 : Nat.card M ≤ Nat.card L := Subgroup.card_le_of_le hM_lt_L.le
        have h2 : Nat.card M ≠ Nat.card L := fun hc => hM_lt_L.ne (Subgroup.eq_of_le_of_card_ge hM_lt_L.le hc.ge)
        simpa [Nat.card_eq_fintype_card] using (show Nat.card M < Nat.card L by omega)
      omega
    have hz_top : Subgroup.zpowers x = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
      exact show g ∈ L by rw [hL_top]; trivial
    have hcard_z : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx]
    rw [hz_top, Subgroup.card_top, Nat.card_eq_fintype_card] at hcard_z
    exact hcard_z
  have hΦ_le_M : frattiniP K p ≤ M := by
    dsimp [frattiniP]
    rw [sup_le_iff]
    constructor
    · obtain ⟨g0, hg0⟩ := exists_prime_orderOf_dvd_card (G := K ⧸ M) p (by rw [hKM_card_p])
      have hcyc : ∀ y : K ⧸ M, ∃ r : ℤ, g0 ^ r = y := by
        intro y
        have htop : Subgroup.zpowers g0 = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, hg0, Nat.card_eq_fintype_card, hKM_card_p]
        exact Subgroup.mem_zpowers_iff.mp (by rw [htop]; trivial)
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [← mk'_eq_one_iff M]
      obtain ⟨r1, hr1⟩ := hcyc (QuotientGroup.mk' M a)
      obtain ⟨r2, hr2⟩ := hcyc (QuotientGroup.mk' M b)
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ← hr1, ← hr2]
      rw [← zpow_add, ← zpow_neg, ← zpow_add, ← zpow_neg, ← zpow_add]
      have : r1 + r2 + -r1 + -r2 = 0 := by ring
      rw [this, zpow_zero]
    · rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      change x ^ p ∈ M
      rw [← mk'_eq_one_iff M, map_pow, ← hKM_card_p]
      exact pow_card_eq_one
  exact hM_ne (eq_top_iff.mpr (by rw [← hsup]; exact sup_le hH_leM hΦ_le_M))

lemma coprime_trivial_on_frattini_implies_trivial {Q K : Type*} [Group Q] [Fintype Q]
    [Group K] [Fintype K] {p : ℕ} [Fact p.Prime] (hK : IsPGroup p K)
    (hcop : Nat.Coprime (Fintype.card Q) (Fintype.card K))
    (φ : Q →* MulAut K)
    (htriv : ∀ q : Q, ∀ x : K, φ q x * x⁻¹ ∈ frattiniP K p) :
    ∀ q : Q, ∀ x : K, φ q x = x := by
  have : Group.IsNilpotent K := hK.isNilpotent
  let C : Subgroup K :=
    { carrier := {x : K | ∀ q : Q, φ q x = x}
      one_mem' := fun q => map_one (φ q)
      mul_mem' := fun {a b} ha hb q => by rw [map_mul, ha q, hb q]
      inv_mem' := fun {a} ha q => by rw [map_inv, ha q] }
  have hsup : C ⊔ frattiniP K p = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨a0, ha0_fix, ha0_mod⟩ :=
      coprime_fixed_lift_solvable (Fintype.card (frattiniP K p)) K (frattiniP K p) rfl hcop φ
        (fun q d hd => frattiniP_invariant p (φ q) d hd) a (fun q => htriv q a)
    have ha_eq : a = (a0 * a⁻¹)⁻¹ * a0 := by group
    rw [ha_eq]
    exact Subgroup.mul_mem _
      ((le_sup_right : frattiniP K p ≤ C ⊔ frattiniP K p) ((frattiniP K p).inv_mem ha0_mod))
      ((le_sup_left : C ≤ C ⊔ frattiniP K p) ha0_fix)
  have hC_top : C = ⊤ := eq_top_of_sup_frattiniP_eq_top hK hsup
  intro q x
  exact (show x ∈ C by rw [hC_top]; trivial) q

/-! ## Section 4: Elementary `C_p × C_p` Non-FPF Theorem -/

lemma not_fpf_elemAbelian_sq {A M : Type*} [CommGroup A] [Fintype A] [CommGroup M] [Fintype M]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hA_card : Fintype.card A = p ^ 2) (hA_exp : ∀ a : A, a ^ p = 1)
    (hM_exp : ∀ m : M, m ^ q = 1)
    (φ : A →* MulAut M)
    (hfpf : ∀ a : A, a ≠ 1 → ∀ m : M, φ a m = m → m = 1) :
    ∀ m : M, m = 1 := by
  intro m
  have hp_gt1 : 1 < p := hp.one_lt
  have hA_ne1 : ∃ a0 : A, a0 ≠ 1 := by
    by_contra hall; push Not at hall
    have hsub : Subsingleton A := ⟨fun x y => (hall x).trans (hall y).symm⟩
    have hle1 : Fintype.card A ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [hA_card] at hle1; nlinarith [hp.two_le]
  let L : Finset (Subgroup A) := Finset.univ.filter (fun H : Subgroup A => Fintype.card H = p)
  have hzpow_mem_L : ∀ a : A, a ≠ 1 → Subgroup.zpowers a ∈ L := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have ho : orderOf a = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hA_exp a))).resolve_left
        (fun h1 => ha (orderOf_eq_one_iff.mp h1))
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, ho]
  have huniq_L : ∀ a : A, a ≠ 1 → ∀ H ∈ L, a ∈ H ↔ H = Subgroup.zpowers a := by
    intro a ha H hHL
    have hH_card : Fintype.card H = p := (Finset.mem_filter.mp hHL).2
    constructor
    · intro haH
      have hle : Subgroup.zpowers a ≤ H := Subgroup.zpowers_le.mpr haH
      have hcz : Fintype.card (Subgroup.zpowers a) = p :=
        (Finset.mem_filter.mp (hzpow_mem_L a ha)).2
      exact (Subgroup.eq_of_le_of_card_ge hle
        (by simpa [Nat.card_eq_fintype_card] using (hcz.trans hH_card.symm).ge)).symm
    · rintro rfl; exact Subgroup.mem_zpowers a
  let subFin : Subgroup A → Finset A := fun H => Finset.univ.filter (fun a : A => a ∈ H)
  have hsubFin_card : ∀ H : Subgroup A, (subFin H).card = Fintype.card H := fun H =>
    (Fintype.card_subtype (fun a : A => a ∈ H)).symm
  have hprod_H : ∀ H ∈ L, ∏ a ∈ subFin H, φ a m = 1 := by
    intro H hHL
    have hH_card : Fintype.card H = p := (Finset.mem_filter.mp hHL).2
    have hex_h0 : ∃ h0 : A, h0 ∈ H ∧ h0 ≠ 1 := by
      by_contra hall; push Not at hall
      have hsub : Subsingleton H := ⟨fun x y => Subtype.ext ((hall x.1 x.2).trans (hall y.1 y.2).symm)⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    rcases hex_h0 with ⟨h0, hh0H, hh0_ne⟩
    refine hfpf h0 hh0_ne _ ?_
    rw [map_prod]
    have hcomp : ∀ a : A, φ h0 (φ a m) = φ (h0 * a) m := fun a => by rw [map_mul]; rfl
    simp_rw [hcomp]
    refine Finset.prod_bij (fun a _ => h0 * a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, H.mul_mem hh0H ha.2⟩
    · intro a1 _ a2 _ h; exact mul_left_cancel h
    · intro b hb; rw [Finset.mem_filter] at hb
      exact ⟨h0⁻¹ * b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.mul_mem (H.inv_mem hh0H) hb.2⟩, by group⟩
    · intro _ _; rfl
  have hprod_A : ∏ a : A, φ a m = 1 := by
    rcases hA_ne1 with ⟨a0, ha0⟩
    refine hfpf a0 ha0 _ ?_
    rw [map_prod]
    have hcomp : ∀ a : A, φ a0 (φ a m) = φ (a0 * a) m := fun a => by rw [map_mul]; rfl
    simp_rw [hcomp]
    exact Fintype.prod_equiv (Equiv.mulLeft a0) _ _ (fun _ => rfl)
  have hpart : (Finset.univ : Finset A).erase 1 = L.biUnion (fun H => (subFin H).erase 1) := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion]
    constructor
    · intro ha1
      refine ⟨Subgroup.zpowers a, hzpow_mem_L a ha1, ha1, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Subgroup.mem_zpowers a⟩
    · rintro ⟨_, _, ha1, _⟩; exact ha1
  have hdisj : Set.PairwiseDisjoint (L : Set (Subgroup A)) (fun H => (subFin H).erase 1) := by
    intro H1 hH1 H2 hH2 hneH
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := Finset.mem_erase.mp ha1
    have h2 := Finset.mem_erase.mp ha2
    have e1 := (huniq_L a h1.1 H1 hH1).mp (Finset.mem_filter.mp h1.2).2
    have e2 := (huniq_L a h1.1 H2 hH2).mp (Finset.mem_filter.mp h2.2).2
    exact hneH (e1.trans e2.symm)
  have hL_card : L.card = p + 1 := by
    have hc1 : ((Finset.univ : Finset A).erase 1).card = p ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hA_card]
    have hc2 : (L.biUnion (fun H => (subFin H).erase 1)).card = L.card * (p - 1) := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ H ∈ L, ((subFin H).erase 1).card = p - 1 := by
        intro H hHL
        have h1m : (1 : A) ∈ subFin H := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, H.one_mem⟩
        rw [Finset.card_erase_of_mem h1m, hsubFin_card H, (Finset.mem_filter.mp hHL).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hpart, hc2] at hc1
    have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have : (p + 1) * (p - 1) + 1 = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
      omega
    rw [hfac] at hc1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) hc1
  have hprod_all_H : ∏ H ∈ L, (∏ a ∈ subFin H, φ a m) = 1 := Finset.prod_eq_one hprod_H
  have hsplit_H : ∀ H ∈ L, ∏ a ∈ subFin H, φ a m = m * ∏ a ∈ (subFin H).erase 1, φ a m := by
    intro H _
    have h1m : (1 : A) ∈ subFin H := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, H.one_mem⟩
    rw [← Finset.mul_prod_erase (subFin H) (fun a => φ a m) h1m, map_one]; rfl
  rw [Finset.prod_congr rfl hsplit_H, Finset.prod_mul_distrib, Finset.prod_const, hL_card,
      ← Finset.prod_biUnion hdisj, ← hpart] at hprod_all_H
  have hsplit_A : m * ∏ a ∈ (Finset.univ : Finset A).erase 1, φ a m = 1 := by
    have := Finset.mul_prod_erase (Finset.univ : Finset A) (fun a => φ a m) (Finset.mem_univ 1)
    rw [map_one] at this; exact this.trans hprod_A
  have hmp : m ^ p = 1 := by
    calc m ^ p = m ^ p * (m * ∏ a ∈ (Finset.univ : Finset A).erase 1, φ a m) := by rw [hsplit_A, mul_one]
    _ = m ^ (p + 1) * ∏ a ∈ (Finset.univ : Finset A).erase 1, φ a m := by rw [pow_succ]; group
    _ = 1 := hprod_all_H
  have hcop_pq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcop_pq (orderOf_dvd_of_pow_eq_one hmp) (orderOf_dvd_of_pow_eq_one (hM_exp m)))

end GK2313Solvable
