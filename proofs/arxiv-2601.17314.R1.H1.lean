import OMAReductions.R_arxiv_2601_17314_R1
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @dynamicwebpaige

namespace OMA_Arxiv260117314_H1

open OMA.S_arxiv_2601_17314

/-! ### Section 1: Explicit Maschke Complement and Permutation Representations -/

private lemma isHonestCharacter_of_linearRep {W : Type} [Group W]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : W →* Module.End ℂ V) :
    IsHonestCharacter (fun w => LinearMap.trace ℂ V (ρ w)) := by
  let d := Module.finrank ℂ V
  let b : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let M : W →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  refine ⟨d, M.toHomUnits, fun w => ?_⟩
  change Matrix.trace (LinearMap.toMatrix b b (ρ w)) = LinearMap.trace ℂ V (ρ w)
  exact (LinearMap.trace_eq_matrix_trace ℂ b (ρ w)).symm

private lemma isHonestCharacter_sub_of_equivariant_inj {W : Type} [Group W] [Fintype W]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [Module.Finite ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [Module.Finite ℂ V₂]
    (ρ₁ : W →* Module.End ℂ V₁) (ρ₂ : W →* Module.End ℂ V₂)
    (Φ : V₁ →ₗ[ℂ] V₂) (hΦ_inj : Function.Injective Φ)
    (hΦ_eq : ∀ w x, Φ (ρ₁ w x) = ρ₂ w (Φ x)) :
    IsHonestCharacter (fun w => LinearMap.trace ℂ V₂ (ρ₂ w) - LinearMap.trace ℂ V₁ (ρ₁ w)) := by
  let S : Submodule ℂ V₂ := LinearMap.range Φ
  obtain ⟨T₀, hST₀⟩ := Submodule.exists_isCompl S
  let P₀ : Module.End ℂ V₂ := Φ.comp (LinearMap.linearProjOfIsCompl T₀ Φ hΦ_inj hST₀)
  have hP₀_mem : ∀ v : V₂, P₀ v ∈ S := fun v =>
    ⟨LinearMap.linearProjOfIsCompl T₀ Φ hΦ_inj hST₀ v, rfl⟩
  have hP₀_id : ∀ y ∈ S, P₀ y = y := by
    rintro _ ⟨x, rfl⟩
    simp [P₀, LinearMap.linearProjOfIsCompl_apply_left]
  have hS_inv : ∀ (w : W), ∀ y ∈ S, ρ₂ w y ∈ S := by
    rintro w _ ⟨x, rfl⟩
    exact ⟨ρ₁ w x, hΦ_eq w x⟩
  have hcard_ne : (Fintype.card W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℂ := (Fintype.card W : ℂ)⁻¹
  let P : Module.End ℂ V₂ := c • ∑ w : W, (ρ₂ w) * P₀ * (ρ₂ w⁻¹)
  have hP_apply : ∀ v : V₂, P v = c • ∑ w : W, ρ₂ w (P₀ (ρ₂ w⁻¹ v)) := by
    intro v
    simp [P, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
  have hP_mem : ∀ v : V₂, P v ∈ S := by
    intro v
    rw [hP_apply]
    exact S.smul_mem c (S.sum_mem fun w _ => hS_inv w _ (hP₀_mem _))
  have hP_id : ∀ y ∈ S, P y = y := by
    intro y hy
    rw [hP_apply]
    have hterm : ∀ w : W, ρ₂ w (P₀ (ρ₂ w⁻¹ y)) = y := by
      intro w
      rw [hP₀_id _ (hS_inv w⁻¹ y hy)]
      change ((ρ₂ w) * (ρ₂ w⁻¹)) y = y
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp [c, hcard_ne]
  have hP_eq : ∀ (g : W) (v : V₂), P (ρ₂ g v) = ρ₂ g (P v) := by
    intro g v
    rw [hP_apply, hP_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ (fun u => ?_)
    have hmul1 : ρ₂ g * ρ₂ (g⁻¹ * u) = ρ₂ u := by
      rw [← map_mul, mul_inv_cancel_left]
    have hmul2 : ρ₂ (g⁻¹ * u)⁻¹ v = ρ₂ u⁻¹ (ρ₂ g v) := by
      change ρ₂ (g⁻¹ * u)⁻¹ v = (ρ₂ u⁻¹ * ρ₂ g) v
      rw [← map_mul, mul_inv_rev, inv_inv]
    change ρ₂ u (P₀ (ρ₂ u⁻¹ (ρ₂ g v))) = ρ₂ g (ρ₂ (g⁻¹ * u) (P₀ (ρ₂ (g⁻¹ * u)⁻¹ v)))
    rw [hmul2]
    change ρ₂ u (P₀ (ρ₂ u⁻¹ (ρ₂ g v))) = (ρ₂ g * ρ₂ (g⁻¹ * u)) (P₀ (ρ₂ u⁻¹ (ρ₂ g v)))
    rw [hmul1]
  let K : Submodule ℂ V₂ := LinearMap.ker P
  have hK_inv : ∀ (w : W) (y : V₂), y ∈ K → ρ₂ w y ∈ K := by
    intro w y hy
    change P (ρ₂ w y) = 0
    rw [hP_eq, show P y = 0 from hy, map_zero]
  let ρK : W →* Module.End ℂ K :=
    { toFun := fun w => (ρ₂ w).restrict (fun y hy => hK_inv w y hy)
      map_one' := by
        ext ⟨y, hy⟩
        simp
      map_mul' := fun w₁ w₂ => by
        ext ⟨y, hy⟩
        simp [Module.End.mul_apply] }
  let f : V₁ × K →ₗ[ℂ] V₂ := Φ.coprod K.subtype
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have hsub : Φ (x₁ - x₂) + (y₁.1 - y₂.1) = 0 := by
        have h' : Φ x₁ + y₁.1 = Φ x₂ + y₂.1 := h
        rw [map_sub]
        calc
          Φ x₁ - Φ x₂ + (y₁.1 - y₂.1) = (Φ x₁ + y₁.1) - (Φ x₂ + y₂.1) := by abel
          _ = 0 := sub_eq_zero.mpr h'
      have hP0 := congrArg P hsub
      rw [map_add, map_zero, hP_id _ ⟨x₁ - x₂, rfl⟩] at hP0
      have hyK : P (y₁.1 - y₂.1) = 0 := by
        rw [map_sub, show P y₁.1 = 0 from y₁.2, show P y₂.1 = 0 from y₂.2, sub_self]
      rw [hyK, add_zero] at hP0
      have hx : x₁ = x₂ := sub_eq_zero.mp (hΦ_inj (by rw [hP0, map_zero]))
      have hy : y₁ = y₂ := by
        apply Subtype.ext
        rw [hP0, zero_add] at hsub
        exact sub_eq_zero.mp hsub
      exact Prod.ext hx hy
    · intro v
      obtain ⟨x, hx⟩ := hP_mem v
      have hy : v - P v ∈ K := by
        change P (v - P v) = 0
        rw [map_sub, hP_id _ (hP_mem v), sub_self]
      refine ⟨(x, ⟨v - P v, hy⟩), ?_⟩
      change Φ x + (v - P v) = v
      rw [hx]
      abel
  let e : (V₁ × K) ≃ₗ[ℂ] V₂ := LinearEquiv.ofBijective f hf_bij
  have htrace : ∀ w : W,
      LinearMap.trace ℂ K (ρK w) = LinearMap.trace ℂ V₂ (ρ₂ w) - LinearMap.trace ℂ V₁ (ρ₁ w) := by
    intro w
    have hconj : e.conj (LinearMap.prodMap (ρ₁ w) (ρK w)) = ρ₂ w := by
      apply LinearMap.ext
      intro v
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
      rw [LinearEquiv.conj_apply]
      change e (LinearMap.prodMap (ρ₁ w) (ρK w) (e.symm (e (x, y)))) = ρ₂ w (e (x, y))
      rw [e.symm_apply_apply]
      change Φ (ρ₁ w x) + ρ₂ w y.1 = ρ₂ w (Φ x + y.1)
      rw [hΦ_eq, map_add]
    have h1 : LinearMap.trace ℂ V₂ (ρ₂ w) =
        LinearMap.trace ℂ (V₁ × K) (LinearMap.prodMap (ρ₁ w) (ρK w)) := by
      rw [← hconj, LinearMap.trace_conj']
    rw [LinearMap.trace_prodMap'] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hrep := isHonestCharacter_of_linearRep ρK
  simpa [htrace] using hrep

private noncomputable def permRep {W α : Type*} [Group W] (act : W →* Equiv.Perm α) :
    W →* Module.End ℂ (α → ℂ) where
  toFun w :=
    { toFun := fun f a => f (act w⁻¹ a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f a
    simp
  map_mul' := fun w₁ w₂ => by
    ext f a
    change f (act (w₁ * w₂)⁻¹ a) = f (act w₂⁻¹ (act w₁⁻¹ a))
    rw [mul_inv_rev, map_mul]
    rfl

private lemma trace_permRep {W α : Type*} [Group W] [Fintype α] [DecidableEq α]
    (act : W →* Equiv.Perm α) (w : W) :
    LinearMap.trace ℂ (α → ℂ) (permRep act w) =
      ((Finset.univ.filter fun a : α => act w a = a).card : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ α)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have hterm : ∀ a : α,
      (permRep act w (Pi.single a (1 : ℂ))) a = if act w a = a then (1 : ℂ) else 0 := by
    intro a
    change (Pi.single a (1 : ℂ) : α → ℂ) (act w⁻¹ a) = if act w a = a then (1 : ℂ) else 0
    rw [Pi.single_apply]
    have hiff : act w⁻¹ a = a ↔ act w a = a := by
      rw [map_inv]
      constructor <;> intro h
      · calc
          act w a = act w ((act w)⁻¹ a) := by rw [h]
          _ = a := by simp
      · calc
          (act w)⁻¹ a = (act w)⁻¹ (act w a) := by rw [h]
          _ = a := by simp
    by_cases h : act w a = a
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-! ### Section 2: Matroid Automorphism and Basic Flat/Rank Lemmas -/

private lemma comap_eq_self {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) (w : W) :
    M.comap (σ w) = M := by
  refine Matroid.ext_indep (by simp [hE]) (fun I _ => ?_)
  simp [Matroid.comap_indep_iff, (σ w).injective.injOn, hσ w I]

private lemma eRk_image_eq {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I))
    (w : W) (X : Set (Fin n)) :
    M.eRk (σ w '' X) = M.eRk X := by
  rw [← Matroid.eRk_comap, comap_eq_self hE σ hσ w]

private lemma closure_image_eq {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I))
    (w : W) (X : Set (Fin n)) :
    M.closure (σ w '' X) = σ w '' M.closure X := by
  have h := congrArg (fun N => N.closure X) (comap_eq_self hE σ hσ w)
  rw [Matroid.comap_closure_eq] at h
  have h2 := congrArg (fun S => σ w '' S) h.symm
  simpa [Set.image_preimage_eq _ (σ w).surjective] using h2.symm

private lemma mem_closure_empty_iff {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I))
    (w : W) (x : Fin n) :
    σ w x ∈ M.closure ∅ ↔ x ∈ M.closure ∅ := by
  have h := closure_image_eq hE σ hσ w ∅
  rw [Set.image_empty] at h
  constructor
  · intro hx
    rw [h] at hx
    rcases hx with ⟨y, hy, hyx⟩
    exact (σ w).injective hyx ▸ hy
  · intro hx
    rw [h]
    exact ⟨x, hx, rfl⟩

private lemma isFlat_image_iff {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I))
    (w : W) (F : Set (Fin n)) :
    M.IsFlat (σ w '' F) ↔ M.IsFlat F := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq,
    closure_image_eq hE σ hσ w F]
  exact (σ w).injective.image_injective.eq_iff

private lemma eRk_ne_top_fin {n : ℕ} (M : Matroid (Fin n)) (X : Set (Fin n)) :
    M.eRk X ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.toFinite X)) (M.eRk_le_encard X)

private lemma isRkFinite_fin {n : ℕ} (M : Matroid (Fin n)) (X : Set (Fin n)) :
    M.IsRkFinite X :=
  Matroid.eRk_ne_top_iff.mp (eRk_ne_top_fin M X)

private lemma eq_of_isFlat_subset_of_eRk_toNat_eq {n : ℕ} {M : Matroid (Fin n)}
    {A B : Set (Fin n)} (hA : M.IsFlat A) (hB : M.IsFlat B) (hAB : A ⊆ B)
    (hrk : (M.eRk A).toNat = (M.eRk B).toNat) : A = B := by
  have heq : M.eRk A = M.eRk B := by
    rw [← ENat.natCast_toNat (eRk_ne_top_fin M A), ← ENat.natCast_toNat (eRk_ne_top_fin M B), hrk]
  have hcl := (isRkFinite_fin M A).closure_eq_closure_of_subset_of_eRk_ge_eRk hAB heq.ge
  rwa [hA.closure, hB.closure] at hcl

private lemma reverseAt_one (r : ℕ) : reverseAt r 1 = Polynomial.X ^ r := by
  unfold reverseAt
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Polynomial.coeff_one, hi]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

private lemma finset_image_loops_eq {W : Type} [Group W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) (w : W) :
    let L₀ : GroundSubset n := by classical exact Finset.univ.filter (fun x => x ∈ M.closure ∅)
    L₀.image (σ w) = L₀ := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_closure_empty_iff hE σ hσ w y).mpr hy
  · intro hx
    refine ⟨(σ w).symm x, ?_, by simp⟩
    exact (mem_closure_empty_iff hE σ hσ w ((σ w).symm x)).mp (by simpa using hx)

/-! ### Section 3: Boolean Hypercube Injective Equivariant Operator -/

private abbrev PairIdx (α : Type*) (a b : ℕ) :=
  { p : Finset α × Finset α // p.1.card = a ∧ p.2.card = b }

private def castPairIdx {α : Type*} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    PairIdx α a₁ b₁ ≃ PairIdx α a₂ b₂ where
  toFun p := ⟨p.1, ha ▸ p.2.1, hb ▸ p.2.2⟩
  invFun p := ⟨p.1, ha.symm ▸ p.2.1, hb.symm ▸ p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def actPair {W α : Type*} [Group W] [DecidableEq α]
    (τ : W →* Equiv.Perm α) (a b : ℕ) : W →* Equiv.Perm (PairIdx α a b) where
  toFun w :=
    { toFun := fun p =>
        ⟨(p.1.1.image (τ w), p.1.2.image (τ w)),
          by rw [Finset.card_image_of_injective _ (τ w).injective, p.2.1],
          by rw [Finset.card_image_of_injective _ (τ w).injective, p.2.2]⟩
      invFun := fun p =>
        ⟨(p.1.1.image (τ w⁻¹), p.1.2.image (τ w⁻¹)),
          by rw [Finset.card_image_of_injective _ (τ w⁻¹).injective, p.2.1],
          by rw [Finset.card_image_of_injective _ (τ w⁻¹).injective, p.2.2]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext <;>
        · ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            have hcancel : (τ w⁻¹) ((τ w) z) = z := by rw [map_inv]; simp
            rwa [hcancel]
          · intro hx
            refine ⟨(τ w) x, ⟨x, hx, rfl⟩, ?_⟩
            rw [map_inv]; simp
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext <;>
        · ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            have hcancel : (τ w) ((τ w⁻¹) z) = z := by rw [map_inv]; simp
            rwa [hcancel]
          · intro hx
            refine ⟨(τ w⁻¹) x, ⟨x, hx, rfl⟩, ?_⟩
            rw [map_inv]; simp }
  map_one' := by
    ext1 p
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1.image (τ 1) = p.1.1
      simp
    · change p.1.2.image (τ 1) = p.1.2
      simp
  map_mul' := fun w₁ w₂ => by
    ext1 p
    apply Subtype.ext
    apply Prod.ext
    · change p.1.1.image (τ (w₁ * w₂)) = (p.1.1.image (τ w₂)).image (τ w₁)
      rw [map_mul, Finset.image_image]
      rfl
    · change p.1.2.image (τ (w₁ * w₂)) = (p.1.2.image (τ w₂)).image (τ w₁)
      rw [map_mul, Finset.image_image]
      rfl

private def stepUp {α : Type*} [DecidableEq α] {a b : ℕ}
    (p : PairIdx α a (b + 1)) (x : α) (hx : x ∈ p.1.2 \ p.1.1) :
    PairIdx α (a + 1) b :=
  ⟨(insert x p.1.1, p.1.2.erase x),
    by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, p.2.1],
    by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hx).1, p.2.2, Nat.add_sub_cancel]⟩

private def stepDown {α : Type*} [DecidableEq α] {a b : ℕ}
    (q : PairIdx α (a + 1) b) (x : α) (hx : x ∈ q.1.1 \ q.1.2) :
    PairIdx α a (b + 1) :=
  ⟨(q.1.1.erase x, insert x q.1.2),
    by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hx).1, q.2.1, Nat.add_sub_cancel],
    by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, q.2.2]⟩

private def swapXY {α : Type*} [DecidableEq α] {a b : ℕ}
    (p : PairIdx α a b) (x y : α) (hx : x ∈ p.1.2 \ p.1.1) (hy : y ∈ p.1.1 \ p.1.2) :
    PairIdx α a b :=
  ⟨(insert x (p.1.1.erase y), insert y (p.1.2.erase x)),
    by
      have hx1 : x ∉ p.1.1.erase y := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_of_mem_erase h)
      have hy1 : y ∈ p.1.1 := (Finset.mem_sdiff.mp hy).1
      have hpos : 1 ≤ p.1.1.card := Finset.card_pos.mpr ⟨y, hy1⟩
      rw [Finset.card_insert_of_notMem hx1, Finset.card_erase_of_mem hy1]
      omega,
    by
      have hy2 : y ∉ p.1.2.erase x := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_of_mem_erase h)
      have hx2 : x ∈ p.1.2 := (Finset.mem_sdiff.mp hx).1
      have hpos : 1 ≤ p.1.2.card := Finset.card_pos.mpr ⟨x, hx2⟩
      rw [Finset.card_insert_of_notMem hy2, Finset.card_erase_of_mem hx2]
      omega⟩

private lemma stepDown_stepUp_self {α : Type*} [DecidableEq α] {a b : ℕ}
    (p : PairIdx α a (b + 1)) (x : α) (hx : x ∈ p.1.2 \ p.1.1)
    (hx' : x ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2) :
    stepDown (stepUp p x hx) x hx' = p := by
  apply Subtype.ext
  apply Prod.ext
  · exact Finset.erase_insert (Finset.mem_sdiff.mp hx).2
  · exact Finset.insert_erase (Finset.mem_sdiff.mp hx).1

private lemma stepUp_stepDown_self {α : Type*} [DecidableEq α] {a b : ℕ}
    (q : PairIdx α (a + 1) b) (x : α) (hx : x ∈ q.1.1 \ q.1.2)
    (hx' : x ∈ (stepDown q x hx).1.2 \ (stepDown q x hx).1.1) :
    stepUp (stepDown q x hx) x hx' = q := by
  apply Subtype.ext
  apply Prod.ext
  · exact Finset.insert_erase (Finset.mem_sdiff.mp hx).1
  · exact Finset.erase_insert (Finset.mem_sdiff.mp hx).2

private lemma stepDown_stepUp_eq_swapXY {α : Type*} [DecidableEq α] {a b : ℕ}
    (p : PairIdx α a (b + 1)) (x y : α)
    (hx : x ∈ p.1.2 \ p.1.1) (hy : y ∈ p.1.1 \ p.1.2)
    (hy' : y ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2) :
    stepDown (stepUp p x hx) y hy' = swapXY p x y hx hy := by
  have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ (Finset.mem_sdiff.mp hy).1)
  apply Subtype.ext
  apply Prod.ext
  · change (insert x p.1.1).erase y = insert x (p.1.1.erase y)
    exact Finset.erase_insert_of_ne hxy
  · rfl

private lemma stepUp_stepDown_eq_swapXY {α : Type*} [DecidableEq α] {a b : ℕ}
    (p : PairIdx α (a + 1) (b + 1)) (x y : α)
    (hx : x ∈ p.1.2 \ p.1.1) (hy : y ∈ p.1.1 \ p.1.2)
    (hx' : x ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1) :
    stepUp (stepDown p y hy) x hx' = swapXY p x y hx hy := by
  have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ (Finset.mem_sdiff.mp hy).1)
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (insert y p.1.2).erase x = insert y (p.1.2.erase x)
    exact Finset.erase_insert_of_ne hxy.symm

private noncomputable def opUp {α : Type*} [Fintype α] [DecidableEq α] (a b : ℕ) :
    (PairIdx α a (b + 1) → ℂ) →ₗ[ℂ] (PairIdx α (a + 1) b → ℂ) where
  toFun v q := ∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then v (stepDown q x h) else 0
  map_add' u v := by
    ext q
    change (∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then (u (stepDown q x h) + v (stepDown q x h)) else 0) =
      (∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then u (stepDown q x h) else 0) +
      (∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then v (stepDown q x h) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ q.1.1 \ q.1.2 <;> simp [h]
  map_smul' c v := by
    ext q
    change (∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then c * v (stepDown q x h) else 0) =
      c * ∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then v (stepDown q x h) else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ q.1.1 \ q.1.2 <;> simp [h]

private noncomputable def opDown {α : Type*} [Fintype α] [DecidableEq α] (a b : ℕ) :
    (PairIdx α (a + 1) b → ℂ) →ₗ[ℂ] (PairIdx α a (b + 1) → ℂ) where
  toFun w p := ∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then w (stepUp p x h) else 0
  map_add' u v := by
    ext p
    change (∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then (u (stepUp p x h) + v (stepUp p x h)) else 0) =
      (∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then u (stepUp p x h) else 0) +
      (∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then v (stepUp p x h) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ p.1.2 \ p.1.1 <;> simp [h]
  map_smul' c v := by
    ext p
    change (∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then c * v (stepUp p x h) else 0) =
      c * ∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then v (stepUp p x h) else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ p.1.2 \ p.1.1 <;> simp [h]

private lemma opDown_opUp_apply {α : Type*} [Fintype α] [DecidableEq α] (a b : ℕ)
    (v : PairIdx α a (b + 1) → ℂ) (p : PairIdx α a (b + 1)) :
    opDown a b (opUp a b v) p =
      ((p.1.2 \ p.1.1).card : ℂ) * v p +
        ∑ x : α, ∑ y : α,
          if h : x ∈ p.1.2 \ p.1.1 ∧ y ∈ p.1.1 \ p.1.2 then
            v (swapXY p x y h.1 h.2)
          else 0 := by
  change ∑ x : α, (if hx : x ∈ p.1.2 \ p.1.1 then
      ∑ y : α, if hy : y ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2 then
        v (stepDown (stepUp p x hx) y hy) else 0
    else 0) = _
  have hinner : ∀ (x : α) (hx : x ∈ p.1.2 \ p.1.1),
      (∑ y : α, if hy : y ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2 then
          v (stepDown (stepUp p x hx) y hy) else 0) =
        v p + ∑ y : α, if hy : y ∈ p.1.1 \ p.1.2 then v (swapXY p x y hx hy) else 0 := by
    intro x hx
    have hx_mem : x ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2 := by
      simp [stepUp]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [dif_pos hx_mem, stepDown_stepUp_self]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx_not : x ∉ p.1.1 \ p.1.2 := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp h).1
    rw [dif_neg hx_not, zero_add]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hiff : y ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2 ↔ y ∈ p.1.1 \ p.1.2 := by
      simp [stepUp, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hyx]
    by_cases h : y ∈ p.1.1 \ p.1.2
    · rw [dif_pos (hiff.mpr h), dif_pos h, stepDown_stepUp_eq_swapXY]
    · rw [dif_neg (mt hiff.mp h), dif_neg h]
  have hrew : ∀ x : α,
      (if hx : x ∈ p.1.2 \ p.1.1 then
          ∑ y : α, if hy : y ∈ (stepUp p x hx).1.1 \ (stepUp p x hx).1.2 then
            v (stepDown (stepUp p x hx) y hy) else 0
        else 0) =
      (if x ∈ p.1.2 \ p.1.1 then v p else 0) +
        ∑ y : α, if h : x ∈ p.1.2 \ p.1.1 ∧ y ∈ p.1.1 \ p.1.2 then
          v (swapXY p x y h.1 h.2) else 0 := by
    intro x
    by_cases hx : x ∈ p.1.2 \ p.1.1
    · rw [dif_pos hx, if_pos hx, hinner x hx]
      congr 1
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy : y ∈ p.1.1 \ p.1.2
      · simp [hx, hy]
      · simp [hx, hy]
    · simp [hx]
  simp_rw [hrew, Finset.sum_add_distrib]
  congr 1
  have hf : (Finset.univ.filter fun x : α => x ∈ p.1.2 \ p.1.1) = p.1.2 \ p.1.1 := by
    ext x; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]

private lemma opUp_opDown_apply {α : Type*} [Fintype α] [DecidableEq α] (a b : ℕ)
    (v : PairIdx α (a + 1) (b + 1) → ℂ) (p : PairIdx α (a + 1) (b + 1)) :
    opUp a (b + 1) (opDown a (b + 1) v) p =
      ((p.1.1 \ p.1.2).card : ℂ) * v p +
        ∑ x : α, ∑ y : α,
          if h : x ∈ p.1.2 \ p.1.1 ∧ y ∈ p.1.1 \ p.1.2 then
            v (swapXY p x y h.1 h.2)
          else 0 := by
  change ∑ y : α, (if hy : y ∈ p.1.1 \ p.1.2 then
      ∑ x : α, if hx : x ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1 then
        v (stepUp (stepDown p y hy) x hx) else 0
    else 0) = _
  have hinner : ∀ (y : α) (hy : y ∈ p.1.1 \ p.1.2),
      (∑ x : α, if hx : x ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1 then
          v (stepUp (stepDown p y hy) x hx) else 0) =
        v p + ∑ x : α, if hx : x ∈ p.1.2 \ p.1.1 then v (swapXY p x y hx hy) else 0 := by
    intro y hy
    have hy_mem : y ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1 := by
      simp [stepDown]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    rw [dif_pos hy_mem, stepUp_stepDown_self]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hy_not : y ∉ p.1.2 \ p.1.1 := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp h).1
    rw [dif_neg hy_not, zero_add]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hiff : x ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1 ↔ x ∈ p.1.2 \ p.1.1 := by
      simp [stepDown, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hxy]
    by_cases h : x ∈ p.1.2 \ p.1.1
    · rw [dif_pos (hiff.mpr h), dif_pos h, stepUp_stepDown_eq_swapXY]
    · rw [dif_neg (mt hiff.mp h), dif_neg h]
  have hrew : ∀ y : α,
      (if hy : y ∈ p.1.1 \ p.1.2 then
          ∑ x : α, if hx : x ∈ (stepDown p y hy).1.2 \ (stepDown p y hy).1.1 then
            v (stepUp (stepDown p y hy) x hx) else 0
        else 0) =
      (if y ∈ p.1.1 \ p.1.2 then v p else 0) +
        ∑ x : α, if h : x ∈ p.1.2 \ p.1.1 ∧ y ∈ p.1.1 \ p.1.2 then
          v (swapXY p x y h.1 h.2) else 0 := by
    intro y
    by_cases hy : y ∈ p.1.1 \ p.1.2
    · rw [dif_pos hy, if_pos hy, hinner y hy]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x ∈ p.1.2 \ p.1.1
      · simp [hx, hy]
      · simp [hx, hy]
    · simp [hy]
  simp_rw [hrew, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  have hf : (Finset.univ.filter fun y : α => y ∈ p.1.1 \ p.1.2) = p.1.1 \ p.1.2 := by
    ext y; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul]

private lemma inner_opUp_eq_inner_opDown {α : Type*} [Fintype α] [DecidableEq α] (a b : ℕ)
    (v : PairIdx α a (b + 1) → ℂ) (w : PairIdx α (a + 1) b → ℂ) :
    (∑ q : PairIdx α (a + 1) b, star (opUp a b v q) * w q) =
      ∑ p : PairIdx α a (b + 1), star (v p) * opDown a b w p := by
  have hlhs : (∑ q : PairIdx α (a + 1) b, star (opUp a b v q) * w q) =
      ∑ x : α, ∑ q : PairIdx α (a + 1) b,
        if h : x ∈ q.1.1 \ q.1.2 then star (v (stepDown q x h)) * w q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    change star (∑ x : α, if h : x ∈ q.1.1 \ q.1.2 then v (stepDown q x h) else 0) * w q = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ q.1.1 \ q.1.2 <;> simp [h]
  have hrhs : (∑ p : PairIdx α a (b + 1), star (v p) * opDown a b w p) =
      ∑ x : α, ∑ p : PairIdx α a (b + 1),
        if h : x ∈ p.1.2 \ p.1.1 then star (v p) * w (stepUp p x h) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    change star (v p) * (∑ x : α, if h : x ∈ p.1.2 \ p.1.1 then w (stepUp p x h) else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ p.1.2 \ p.1.1 <;> simp [h]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hL : (∑ q : PairIdx α (a + 1) b,
      if h : x ∈ q.1.1 \ q.1.2 then star (v (stepDown q x h)) * w q else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : PairIdx α (a + 1) b => x ∈ q.1.1 \ q.1.2),
        if h : x ∈ q.1.1 \ q.1.2 then star (v (stepDown q x h)) * w q else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun q _ hq => ?_)
    have hnot : x ∉ q.1.1 \ q.1.2 := by simpa using hq
    exact dif_neg hnot
  have hR : (∑ p : PairIdx α a (b + 1),
      if h : x ∈ p.1.2 \ p.1.1 then star (v p) * w (stepUp p x h) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : PairIdx α a (b + 1) => x ∈ p.1.2 \ p.1.1),
        if h : x ∈ p.1.2 \ p.1.1 then star (v p) * w (stepUp p x h) else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
    have hnot : x ∉ p.1.2 \ p.1.1 := by simpa using hp
    exact dif_neg hnot
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun q hq => stepDown q x (Finset.mem_filter.mp hq).2)
    (fun p hp => stepUp p x (Finset.mem_filter.mp hp).2)
    (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stepDown]⟩)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stepUp]⟩)
    (fun q hq => stepUp_stepDown_self q x (Finset.mem_filter.mp hq).2 _)
    (fun p hp => stepDown_stepUp_self p x (Finset.mem_filter.mp hp).2 _)
    (fun q hq => ?_)
  have hx : x ∈ q.1.1 \ q.1.2 := (Finset.mem_filter.mp hq).2
  have hx' : x ∈ (stepDown q x hx).1.2 \ (stepDown q x hx).1.1 := by simp [stepDown]
  rw [dif_pos hx, dif_pos hx', stepUp_stepDown_self]

private lemma card_sdiff_sub_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((B \ A).card : ℂ) - ((A \ B).card : ℂ) = (B.card : ℂ) - (A.card : ℂ) := by
  have h1 : ((B \ A).card : ℂ) + ((B ∩ A).card : ℂ) = (B.card : ℂ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter B A
  have h2 : ((A \ B).card : ℂ) + ((A ∩ B).card : ℂ) = (A.card : ℂ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter A B
  rw [Finset.inter_comm] at h1
  linear_combination h1 - h2

private lemma sum_ofReal_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : ℂ)) = ((∑ i ∈ s, f i : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma opUp_injective {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ} (hab : a ≤ b) :
    Function.Injective (opUp (α := α) a b) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  cases a with
  | zero =>
    ext p
    have hA : p.1.1 = ∅ := Finset.card_eq_zero.mp p.2.1
    have h0 : opDown 0 b (opUp 0 b v) p = 0 := by rw [hv, map_zero]; rfl
    rw [opDown_opUp_apply] at h0
    have hdouble : (∑ x : α, ∑ y : α,
        if h : x ∈ p.1.2 \ p.1.1 ∧ y ∈ p.1.1 \ p.1.2 then
          v (swapXY p x y h.1 h.2) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
      simp [hA]
    rw [hdouble, add_zero, hA, Finset.sdiff_empty, p.2.2] at h0
    have hne : ((b + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
    exact (mul_eq_zero.mp h0).resolve_left hne
  | succ a' =>
    have hcomm : ∀ p : PairIdx α (a' + 1) (b + 1),
        opDown (a' + 1) b (opUp (a' + 1) b v) p - opUp a' (b + 1) (opDown a' (b + 1) v) p =
          (((b - a' : ℕ) : ℂ)) * v p := by
      intro p
      rw [opDown_opUp_apply, opUp_opDown_apply]
      have hdiff : ((p.1.2 \ p.1.1).card : ℂ) - ((p.1.1 \ p.1.2).card : ℂ) =
          ((b - a' : ℕ) : ℂ) := by
        rw [card_sdiff_sub_card_sdiff, p.2.1, p.2.2]
        have hba : a' ≤ b := by omega
        push_cast [Nat.cast_sub hba]
        ring
      rw [← hdiff]
      ring
    have hinner1 : (∑ p : PairIdx α (a' + 1) (b + 1),
        star (v p) * opDown (a' + 1) b (opUp (a' + 1) b v) p) = 0 := by
      rw [hv, map_zero]
      simp
    have hinner2 : (∑ p : PairIdx α (a' + 1) (b + 1),
        star (v p) * opUp a' (b + 1) (opDown a' (b + 1) v) p) =
        ∑ r : PairIdx α a' (b + 2),
          ((Complex.normSq (opDown a' (b + 1) v r) : ℝ) : ℂ) := by
      have hstar := inner_opUp_eq_inner_opDown a' (b + 1) (opDown a' (b + 1) v) v
      have hconj := congrArg star hstar
      simp only [star_sum, star_mul', star_star] at hconj
      calc
        (∑ p, star (v p) * opUp a' (b + 1) (opDown a' (b + 1) v) p)
            = ∑ r, star (opDown a' (b + 1) v r) * opDown a' (b + 1) v r := by
              simpa [mul_comm] using hconj
        _ = ∑ r, ((Complex.normSq (opDown a' (b + 1) v r) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hsum : (∑ r : PairIdx α a' (b + 2),
          ((Complex.normSq (opDown a' (b + 1) v r) : ℝ) : ℂ)) +
        ((b - a' : ℕ) : ℂ) * ∑ p : PairIdx α (a' + 1) (b + 1),
          ((Complex.normSq (v p) : ℝ) : ℂ) = 0 := by
      have hdiff_sum : (∑ p : PairIdx α (a' + 1) (b + 1),
          star (v p) * (opDown (a' + 1) b (opUp (a' + 1) b v) p -
            opUp a' (b + 1) (opDown a' (b + 1) v) p)) =
          ((b - a' : ℕ) : ℂ) * ∑ p : PairIdx α (a' + 1) (b + 1),
            ((Complex.normSq (v p) : ℝ) : ℂ) := by
        simp_rw [hcomm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have hsq : star (v p) * v p = ((Complex.normSq (v p) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        calc
          star (v p) * (((b - a' : ℕ) : ℂ) * v p) = ((b - a' : ℕ) : ℂ) * (star (v p) * v p) := by
            ring
          _ = ((b - a' : ℕ) : ℂ) * ((Complex.normSq (v p) : ℝ) : ℂ) := by rw [hsq]
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff_sum
      rw [hinner1, hinner2, zero_sub] at hdiff_sum
      linear_combination -hdiff_sum
    have hre : (∑ r : PairIdx α a' (b + 2), Complex.normSq (opDown a' (b + 1) v r)) +
        ((b - a' : ℕ) : ℝ) * ∑ p : PairIdx α (a' + 1) (b + 1), Complex.normSq (v p) = 0 := by
      rw [sum_ofReal_eq, sum_ofReal_eq] at hsum
      have h := congrArg Complex.re hsum
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] using h
    have h1nonneg : 0 ≤ ∑ r : PairIdx α a' (b + 2), Complex.normSq (opDown a' (b + 1) v r) :=
      Finset.sum_nonneg (fun r _ => Complex.normSq_nonneg _)
    have h2nonneg : 0 ≤ ∑ p : PairIdx α (a' + 1) (b + 1), Complex.normSq (v p) :=
      Finset.sum_nonneg (fun p _ => Complex.normSq_nonneg _)
    have hpos : (0 : ℝ) < ((b - a' : ℕ) : ℝ) := by
      have : 0 < b - a' := by omega
      exact_mod_cast this
    have h2zero : ∑ p : PairIdx α (a' + 1) (b + 1), Complex.normSq (v p) = 0 := by
      nlinarith
    ext p
    have hp0 : Complex.normSq (v p) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg (v q))).mp h2zero
        p (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp hp0

private lemma opUp_equivariant {W α : Type*} [Group W] [Fintype α] [DecidableEq α]
    (τ : W →* Equiv.Perm α) (a b : ℕ) (w : W) (v : PairIdx α a (b + 1) → ℂ) :
    opUp a b (permRep (actPair τ a (b + 1)) w v) =
      permRep (actPair τ (a + 1) b) w (opUp a b v) := by
  ext q
  change (∑ x : α, if hx : x ∈ q.1.1 \ q.1.2 then
      v (actPair τ a (b + 1) w⁻¹ (stepDown q x hx)) else 0) =
    ∑ y : α, if hy : y ∈ (actPair τ (a + 1) b w⁻¹ q).1.1 \ (actPair τ (a + 1) b w⁻¹ q).1.2 then
      v (stepDown (actPair τ (a + 1) b w⁻¹ q) y hy) else 0
  refine Fintype.sum_equiv (τ w⁻¹) _ _ (fun x => ?_)
  have hiff : x ∈ q.1.1 \ q.1.2 ↔
      (τ w⁻¹) x ∈ (actPair τ (a + 1) b w⁻¹ q).1.1 \ (actPair τ (a + 1) b w⁻¹ q).1.2 := by
    change x ∈ q.1.1 \ q.1.2 ↔ (τ w⁻¹) x ∈ q.1.1.image (τ w⁻¹) \ q.1.2.image (τ w⁻¹)
    simp only [Finset.mem_sdiff, Finset.mem_image, (τ w⁻¹).injective.eq_iff, exists_eq_right]
  by_cases hx : x ∈ q.1.1 \ q.1.2
  · rw [dif_pos hx, dif_pos (hiff.mp hx)]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · change (q.1.1.erase x).image (τ w⁻¹) = (q.1.1.image (τ w⁻¹)).erase ((τ w⁻¹) x)
      exact Finset.image_erase (τ w⁻¹).injective q.1.1 x
    · change (insert x q.1.2).image (τ w⁻¹) = insert ((τ w⁻¹) x) (q.1.2.image (τ w⁻¹))
      exact Finset.image_insert (τ w⁻¹) x q.1.2
  · rw [dif_neg hx, dif_neg (mt hiff.mpr hx)]

private lemma exists_equivariant_inj_pairs {W α : Type*} [Group W] [Fintype α] [DecidableEq α]
    (τ : W →* Equiv.Perm α) :
    ∀ (m a b : ℕ), a + m ≤ b →
      ∃ Φ : (PairIdx α a (b + m) → ℂ) →ₗ[ℂ] (PairIdx α (a + m) b → ℂ),
        Function.Injective Φ ∧
        ∀ (w : W) (v : PairIdx α a (b + m) → ℂ),
          Φ (permRep (actPair τ a (b + m)) w v) = permRep (actPair τ (a + m) b) w (Φ v) := by
  intro m
  induction m with
  | zero =>
    intro a b _
    exact ⟨LinearMap.id, Function.injective_id, fun _ _ => rfl⟩
  | succ m ih =>
    intro a b hab
    have hstep_le : a ≤ b + m := by omega
    have hih_le : (a + 1) + m ≤ b := by omega
    obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ := ih (a + 1) b hih_le
    let eCast : (PairIdx α (a + 1 + m) b → ℂ) ≃ₗ[ℂ] (PairIdx α (a + (m + 1)) b → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ (castPairIdx (by omega) rfl).symm
    let Φ : (PairIdx α a (b + (m + 1)) → ℂ) →ₗ[ℂ] (PairIdx α (a + (m + 1)) b → ℂ) :=
      eCast.toLinearMap.comp (Ψ.comp (opUp a (b + m)))
    refine ⟨Φ, eCast.injective.comp (hΨ_inj.comp (opUp_injective hstep_le)), fun w v => ?_⟩
    have heCast_eq : ∀ u : PairIdx α (a + 1 + m) b → ℂ,
        eCast (permRep (actPair τ (a + 1 + m) b) w u) =
          permRep (actPair τ (a + (m + 1)) b) w (eCast u) := by
      intro u
      ext p
      rfl
    change eCast (Ψ (opUp a (b + m) (permRep (actPair τ a (b + m + 1)) w v))) = _
    rw [opUp_equivariant, hΨ_eq, heCast_eq]
    rfl

/-! ### Section 4: Powerset Combinatorial Identities for Boolean Orbit Lattices -/

private lemma sum_powerset_neg_one {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) :
    (∑ K ∈ S.powerset, (-1 : ℂ) ^ K.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ K ∈ S.powerset, (-1 : ℂ) ^ (insert a K).card = -((-1 : ℂ) ^ K.card) := by
          intro K hK
          have haK : a ∉ K := fun h => ha (Finset.mem_powerset.mp hK h)
          rw [Finset.card_insert_of_notMem haK, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
        simp [Finset.insert_ne_empty]
      · intro K₁ hK₁ K₂ hK₂ heq
        have ha1 : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
        have ha2 : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
        have h' := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h'
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨K, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a K))

private lemma sum_powerset_reverse_id {Ω : Type*} [DecidableEq Ω] (wt : Ω → ℕ) (S : Finset Ω) :
    (∑ K ∈ S.powerset, ∑ K' ∈ K.powerset,
        Polynomial.C ((-1 : ℂ) ^ K'.card) * Polynomial.X ^ (∑ o ∈ K \ K', wt o)) =
      Polynomial.X ^ (∑ o ∈ S, wt o) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, pow_add]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [ih, Finset.sum_image]
      · have hstep : ∀ K ∈ S.powerset,
            (∑ K' ∈ (insert a K).powerset,
              Polynomial.C ((-1 : ℂ) ^ K'.card) *
                Polynomial.X ^ (∑ o ∈ (insert a K) \ K', wt o)) =
            (Polynomial.X ^ wt a - 1) *
              (∑ K' ∈ K.powerset,
                Polynomial.C ((-1 : ℂ) ^ K'.card) * Polynomial.X ^ (∑ o ∈ K \ K', wt o)) := by
          intro K hK
          have haK : a ∉ K := fun h => ha (Finset.mem_powerset.mp hK h)
          rw [Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image]
            · have h1 : ∀ K' ∈ K.powerset,
                  Polynomial.C ((-1 : ℂ) ^ K'.card) *
                    Polynomial.X ^ (∑ o ∈ (insert a K) \ K', wt o) =
                  Polynomial.X ^ wt a *
                    (Polynomial.C ((-1 : ℂ) ^ K'.card) * Polynomial.X ^ (∑ o ∈ K \ K', wt o)) := by
                intro K' hK'
                have haK' : a ∉ K' := fun h => haK (Finset.mem_powerset.mp hK' h)
                have hsdiff : (insert a K) \ K' = insert a (K \ K') := by
                  ext o
                  simp only [Finset.mem_sdiff, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hoK, hoK'⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hoK, hoK'⟩
                  · rintro (rfl | ⟨hoK, hoK'⟩)
                    · exact ⟨Or.inl rfl, haK'⟩
                    · exact ⟨Or.inr hoK, hoK'⟩
                have haKK' : a ∉ K \ K' := fun h => haK (Finset.mem_sdiff.mp h).1
                rw [hsdiff, Finset.sum_insert haKK', pow_add]
                ring
              have h2 : ∀ K' ∈ K.powerset,
                  Polynomial.C ((-1 : ℂ) ^ (insert a K').card) *
                    Polynomial.X ^ (∑ o ∈ (insert a K) \ (insert a K'), wt o) =
                  -(Polynomial.C ((-1 : ℂ) ^ K'.card) * Polynomial.X ^ (∑ o ∈ K \ K', wt o)) := by
                intro K' hK'
                have haK' : a ∉ K' := fun h => haK (Finset.mem_powerset.mp hK' h)
                have hsdiff : (insert a K) \ (insert a K') = K \ K' := by
                  ext o
                  simp only [Finset.mem_sdiff, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hoK, ho⟩
                    · exact absurd (Or.inl rfl) ho
                    · exact ⟨hoK, fun h => ho (Or.inr h)⟩
                  · rintro ⟨hoK, hoK'⟩
                    refine ⟨Or.inr hoK, ?_⟩
                    rintro (rfl | h)
                    · exact haK hoK
                    · exact hoK' h
                rw [hsdiff, Finset.card_insert_of_notMem haK', pow_succ, map_mul, map_neg, map_one]
                ring
              rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
                Finset.sum_neg_distrib]
              ring
            · intro K₁ hK₁ K₂ hK₂ heq
              have ha1 : a ∉ K₁ := fun h => haK (Finset.mem_powerset.mp hK₁ h)
              have ha2 : a ∉ K₂ := fun h => haK (Finset.mem_powerset.mp hK₂ h)
              have h' := congrArg (fun T => T.erase a) heq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h'
          · rw [Finset.disjoint_left]
            intro T hT1 hT2
            rcases Finset.mem_image.mp hT2 with ⟨K', _, rfl⟩
            exact haK (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a K'))
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih]
        ring
      · intro K₁ hK₁ K₂ hK₂ heq
        have ha1 : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
        have ha2 : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
        have h' := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h'
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨K, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a K))

/-! ### Section 5: Regime 1 — Loops-plus-Boolean Matroids -/

private theorem regime_boolean {W : Type} [Group W] [Fintype W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (hIndep : M.Indep (Set.univ \ M.closure ∅))
    (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) :
    ∃ D : W → IntervalData n,
      (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w) := by
  classical
  let L₀ : GroundSubset n := Finset.univ.filter fun x => x ∈ M.closure ∅
  let E' : Finset (Fin n) := Finset.univ \ L₀
  have hL₀_coe : (L₀ : Set (Fin n)) = M.closure ∅ := by
    ext x; simp [L₀]
  have hE'_coe : (E' : Set (Fin n)) = Set.univ \ M.closure ∅ := by
    ext x; simp [E', L₀]
  have hE'_indep : M.Indep (E' : Set (Fin n)) := by
    rwa [hE'_coe]
  have hclosure_eq : ∀ S : Finset (Fin n), S ⊆ E' →
      M.closure (S : Set (Fin n)) = (L₀ ∪ S : Set (Fin n)) := by
    intro S hS
    apply Set.Subset.antisymm
    · intro x hx
      by_cases hxL : x ∈ L₀
      · exact Or.inl hxL
      · right
        by_contra hxS
        have hsub : ((insert x S : Finset (Fin n)) : Set (Fin n)) ⊆ (E' : Set (Fin n)) := by
          intro y hy
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
          rcases hy with rfl | hyS
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hxL⟩
          · exact hS hyS
        have hind_ins : M.Indep ((insert x S : Finset (Fin n)) : Set (Fin n)) :=
          hE'_indep.subset hsub
        have hind_S : M.Indep (S : Set (Fin n)) := hE'_indep.subset (by exact_mod_cast hS)
        have hle : M.eRk ((insert x S : Finset (Fin n)) : Set (Fin n)) ≤ M.eRk (S : Set (Fin n)) := by
          have hins_sub : ((insert x S : Finset (Fin n)) : Set (Fin n)) ⊆ M.closure (S : Set (Fin n)) := by
            intro y hy
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
            rcases hy with rfl | hyS
            · exact hx
            · exact M.subset_closure (S : Set (Fin n)) (by simp [hE]) hyS
          exact (M.eRk_mono hins_sub).trans_eq (M.eRk_closure_eq _)
        rw [hind_ins.eRk_eq_encard, hind_S.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
          Set.encard_coe_eq_coe_finsetCard, Finset.card_insert_of_notMem hxS] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    · rintro x (hxL | hxS)
      · have hx0 : x ∈ M.closure ∅ := by simpa [L₀] using hxL
        exact M.closure_subset_closure (Set.empty_subset _) hx0
      · exact M.subset_closure (S : Set (Fin n)) (by simp [hE]) hxS
  have hisFlat_iff : ∀ F : GroundSubset n, M.IsFlat (F : Set (Fin n)) ↔ L₀ ⊆ F := by
    intro F
    constructor
    · intro hF x hx
      have hx0 : x ∈ M.closure ∅ := by simpa [L₀] using hx
      have hsub : M.closure ∅ ⊆ M.closure (F : Set (Fin n)) :=
        M.closure_subset_closure (Set.empty_subset _)
      rw [hF.closure] at hsub
      exact hsub hx0
    · intro hLF
      have hSsub : F \ L₀ ⊆ E' := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      have hF_eq : (F : Set (Fin n)) = (L₀ ∪ (F \ L₀ : Finset (Fin n)) : Set (Fin n)) := by
        ext x
        simp only [Finset.mem_coe, Set.mem_union, Finset.mem_sdiff]
        constructor
        · intro hxF
          by_cases hxL : x ∈ L₀
          · exact Or.inl hxL
          · exact Or.inr ⟨hxF, hxL⟩
        · rintro (hxL | ⟨hxF, _⟩)
          · exact hLF hxL
          · exact hxF
      rw [hF_eq, ← hclosure_eq (F \ L₀) hSsub]
      exact M.isFlat_closure _
  have heRk_flat : ∀ F : GroundSubset n, L₀ ⊆ F →
      (M.eRk (F : Set (Fin n))).toNat = (F \ L₀).card := by
    intro F hLF
    have hSsub : F \ L₀ ⊆ E' := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    have hF_eq : (F : Set (Fin n)) = M.closure ((F \ L₀ : Finset (Fin n)) : Set (Fin n)) := by
      rw [hclosure_eq (F \ L₀) hSsub]
      ext x
      simp only [Finset.mem_coe, Set.mem_union, Finset.mem_sdiff]
      constructor
      · intro hxF
        by_cases hxL : x ∈ L₀
        · exact Or.inl hxL
        · exact Or.inr ⟨hxF, hxL⟩
      · rintro (hxL | ⟨hxF, _⟩)
        · exact hLF hxL
        · exact hxF
    have hind : M.Indep ((F \ L₀ : Finset (Fin n)) : Set (Fin n)) :=
      hE'_indep.subset (by exact_mod_cast hSsub)
    rw [hF_eq, M.eRk_closure_eq, hind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
      ENat.toNat_natCast]
  have hrelRk_flat : ∀ A B : GroundSubset n, L₀ ⊆ A → A ⊆ B →
      relativeRank M A B = (B \ A).card := by
    intro A B hLA hAB
    unfold relativeRank
    rw [heRk_flat A hLA, heRk_flat B (hLA.trans hAB)]
    have hsub : A \ L₀ ⊆ B \ L₀ := Finset.sdiff_subset_sdiff hAB (Finset.Subset.refl L₀)
    have hsdiff : (B \ L₀) \ (A \ L₀) = B \ A := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxB, hxL⟩, hnot⟩
        exact ⟨hxB, fun hxA => hnot ⟨hxA, hxL⟩⟩
      · rintro ⟨hxB, hxA⟩
        exact ⟨⟨hxB, fun hxL => hxA (hLA hxL)⟩, fun h => hxA h.1⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hcard
    omega
  -- Restricted permutation action of W on E'
  let α := { x : Fin n // x ∈ E' }
  have hE'_inv : ∀ (w : W) (x : Fin n), x ∈ E' ↔ σ w x ∈ E' := by
    intro w x
    simp only [E', L₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
    exact (mem_closure_empty_iff hE σ hσ w x).symm.not
  let τ : W →* Equiv.Perm α :=
    { toFun := fun w => (σ w).subtypePerm (fun x => (hE'_inv w x).symm)
      map_one' := by
        ext ⟨x, hx⟩
        simp
      map_mul' := fun w₁ w₂ => by
        ext ⟨x, hx⟩
        simp }
  -- Orbit data for each w : W
  let Ω (w : W) : Type := Quotient (Equiv.Perm.SameCycle.setoid (τ w))
  let q (w : W) : α → Ω w := Quotient.mk (Equiv.Perm.SameCycle.setoid (τ w))
  let wt (w : W) (o : Ω w) : ℕ := (Finset.univ.filter fun x : α => q w x = o).card
  let toSub (w : W) (I : Finset (Ω w)) : Finset α := Finset.univ.filter fun x : α => q w x ∈ I
  let toFlat (w : W) (I : Finset (Ω w)) : GroundSubset n :=
    L₀ ∪ (toSub w I).map (Function.Embedding.subtype _)
  let orbitsOf (w : W) (F : GroundSubset n) : Finset (Ω w) :=
    (Finset.univ.filter fun x : α => x.1 ∈ F).image (q w)
  have hq_perm : ∀ (w : W) (x : α), q w (τ w x) = q w x := by
    intro w x
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
  have hwt_pos : ∀ (w : W) (o : Ω w), 1 ≤ wt w o := by
    intro w o
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have htoSub_card : ∀ (w : W) (I : Finset (Ω w)), (toSub w I).card = ∑ o ∈ I, wt w o := by
    intro w I
    have h := Finset.card_eq_sum_card_fiberwise (s := toSub w I) (t := I) (f := q w)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [h]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    congr 1
    ext x
    simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ ho, hx⟩⟩
  have htoSub_inv : ∀ (w : W) (I : Finset (Ω w)), (toSub w I).image (τ w) = toSub w I := by
    intro w I
    ext x
    simp only [toSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hq_perm]
    · intro hx
      refine ⟨(τ w).symm x, ?_, by simp⟩
      have h := hq_perm w ((τ w).symm x)
      rw [Equiv.apply_symm_apply] at h
      rwa [← h]
  have htoFlat_mem : ∀ (w : W) (I : Finset (Ω w)), toFlat w I ∈ fixedFlats M (σ w) := by
    intro w I
    simp only [fixedFlats, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · exact (hisFlat_iff _).mpr Finset.subset_union_left
    · have hL₀_img : L₀.image (σ w) = L₀ := finset_image_loops_eq hE σ hσ w
      have hsub_img : ((toSub w I).map (Function.Embedding.subtype _)).image (σ w) =
          (toSub w I).map (Function.Embedding.subtype _) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          refine ⟨τ w y, ?_, rfl⟩
          rw [← htoSub_inv w I]
          exact Finset.mem_image_of_mem (τ w) hy
        · rintro ⟨y, hy, rfl⟩
          rw [← htoSub_inv w I] at hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
          refine ⟨z.1, ⟨z, hz, rfl⟩, ?_⟩
          exact congrArg Subtype.val hzy
      rw [Finset.image_union, hL₀_img, hsub_img]
  have horbits_toFlat : ∀ (w : W) (I : Finset (Ω w)), orbitsOf w (toFlat w I) = I := by
    intro w I
    ext o
    simp only [orbitsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_union.mp hx with hxL | hxS
      · exact absurd hxL (Finset.mem_sdiff.mp x.2).2
      · rcases Finset.mem_map.mp hxS with ⟨y, hy, hyx⟩
        have hxy : y = x := Subtype.ext hyx
        rw [← hxy]
        exact (Finset.mem_filter.mp hy).2
    · intro ho
      obtain ⟨x, rfl⟩ := Quotient.exists_rep o
      refine ⟨x, ?_, rfl⟩
      apply Finset.mem_union_right
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ho⟩, rfl⟩
  have htoFlat_orbits : ∀ (w : W) (F : GroundSubset n),
      F ∈ fixedFlats M (σ w) → toFlat w (orbitsOf w F) = F := by
    intro w F hF
    simp only [fixedFlats, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at hF
    have hLF : L₀ ⊆ F := (hisFlat_iff F).mp hF.1
    have hpow_mem : ∀ (k : ℕ) (x : Fin n), x ∈ F → ((σ w) ^ k) x ∈ F := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [pow_succ', Equiv.Perm.mul_apply, ← hF.2]
        exact Finset.mem_image_of_mem (σ w) (ih x hx)
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxL | hxS
      · exact hLF hxL
      · rcases Finset.mem_map.mp hxS with ⟨y, hy, rfl⟩
        have hyo : q w y ∈ orbitsOf w F := (Finset.mem_filter.mp hy).2
        rcases Finset.mem_image.mp hyo with ⟨z, hz, hzy⟩
        have hzF : z.1 ∈ F := (Finset.mem_filter.mp hz).2
        have hsc : (τ w).SameCycle z y := Quotient.exact hzy
        obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
        have hkval : ((σ w) ^ k) z.1 = y.1 := by
          have hpow_sub : ∀ (m : ℕ) (u : α), (((τ w) ^ m) u).1 = ((σ w) ^ m) u.1 := by
            intro m
            induction m with
            | zero => intro u; rfl
            | succ m ihm =>
              intro u
              rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
              exact congrArg (σ w) (ihm u)
          rw [← hpow_sub k z, hk]
        change y.1 ∈ F
        rw [← hkval]
        exact hpow_mem k z.1 hzF
    · intro hxF
      by_cases hxL : x ∈ L₀
      · exact Finset.mem_union_left _ hxL
      · apply Finset.mem_union_right
        have hxE : x ∈ E' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩
        refine Finset.mem_map.mpr ⟨⟨x, hxE⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Finset.mem_image_of_mem (q w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩)
  have htoFlat_subset_iff : ∀ (w : W) (I J : Finset (Ω w)),
      toFlat w I ⊆ toFlat w J ↔ I ⊆ J := by
    intro w I J
    constructor
    · intro hIJ o ho
      obtain ⟨x, rfl⟩ := Quotient.exists_rep o
      have hxI : x.1 ∈ toFlat w I :=
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ho⟩, rfl⟩)
      have hxJ := hIJ hxI
      rcases Finset.mem_union.mp hxJ with hxL | hxS
      · exact absurd hxL (Finset.mem_sdiff.mp x.2).2
      · rcases Finset.mem_map.mp hxS with ⟨y, hy, hyx⟩
        have hxy : y = x := Subtype.ext hyx
        rw [← hxy]
        exact (Finset.mem_filter.mp hy).2
    · intro hIJ x hx
      rcases Finset.mem_union.mp hx with hxL | hxS
      · exact Finset.mem_union_left _ hxL
      · rcases Finset.mem_map.mp hxS with ⟨y, hy, rfl⟩
        exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hIJ (Finset.mem_filter.mp hy).2⟩, rfl⟩)
  have htoFlat_inj : ∀ (w : W), Function.Injective (toFlat w) := by
    intro w I J h
    have h1 := congrArg (orbitsOf w) h
    rwa [horbits_toFlat, horbits_toFlat] at h1
  have hrelRk_toFlat : ∀ (w : W) (I J : Finset (Ω w)), I ⊆ J →
      relativeRank M (toFlat w I) (toFlat w J) = ∑ o ∈ J \ I, wt w o := by
    intro w I J hIJ
    rw [hrelRk_flat _ _ Finset.subset_union_left ((htoFlat_subset_iff w I J).mpr hIJ)]
    have hsdiff : toFlat w J \ toFlat w I = (toSub w (J \ I)).map (Function.Embedding.subtype _) := by
      ext x
      simp only [toFlat, toSub, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨hxL | ⟨y, hyJ, rfl⟩, hnot⟩
        · exact absurd (Or.inl hxL) hnot
        · refine ⟨y, ⟨hyJ, fun hyI => hnot (Or.inr ⟨y, hyI, rfl⟩)⟩, rfl⟩
      · rintro ⟨y, ⟨hyJ, hyI⟩, rfl⟩
        refine ⟨Or.inr ⟨y, hyJ, rfl⟩, ?_⟩
        rintro (hyL | ⟨z, hzI, hzy⟩)
        · exact (Finset.mem_sdiff.mp y.2).2 hyL
        · exact hyI ((Subtype.ext hzy) ▸ hzI)
    rw [hsdiff, Finset.card_map, htoSub_card]
  have hinterval_eq : ∀ (w : W) (I J : Finset (Ω w)), I ⊆ J →
      fixedInterval (fixedFlats M (σ w)) (toFlat w I) (toFlat w J) =
        (J \ I).powerset.image (fun K => toFlat w (I ∪ K)) := by
    intro w I J hIJ
    ext C
    simp only [fixedInterval, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hCF, hIC, hCJ⟩
      have hC_eq : C = toFlat w (orbitsOf w C) := (htoFlat_orbits w C hCF).symm
      rw [hC_eq] at hIC hCJ
      rw [htoFlat_subset_iff] at hIC hCJ
      refine ⟨orbitsOf w C \ I, Finset.sdiff_subset_sdiff hCJ (Finset.Subset.refl I), ?_⟩
      rw [Finset.union_sdiff_of_subset hIC, ← hC_eq]
    · rintro ⟨K, hK, rfl⟩
      refine ⟨htoFlat_mem w _, (htoFlat_subset_iff w _ _).mpr Finset.subset_union_left,
        (htoFlat_subset_iff w _ _).mpr ?_⟩
      exact Finset.union_subset hIJ (hK.trans Finset.sdiff_subset)
  -- Define IntervalData D w
  let D : W → IntervalData n := fun w =>
    { mobius := fun A B => (-1 : ℂ) ^ (orbitsOf w B \ orbitsOf w A).card
      kl := fun _ _ => 1
      signedInverseKL := fun A B => Polynomial.C ((-1 : ℂ) ^ (orbitsOf w B \ orbitsOf w A).card) }
  refine ⟨D, ?_, ?_⟩
  · -- Verify ValidIntervalData
    intro w A hA B hB hAB
    have hA_eq : A = toFlat w (orbitsOf w A) := (htoFlat_orbits w A hA).symm
    have hB_eq : B = toFlat w (orbitsOf w B) := (htoFlat_orbits w B hB).symm
    let I := orbitsOf w A
    let J := orbitsOf w B
    have hIJ : I ⊆ J := (htoFlat_subset_iff w I J).mp (by rwa [← hA_eq, ← hB_eq])
    have hint : fixedInterval (fixedFlats M (σ w)) A B =
        (J \ I).powerset.image (fun K => toFlat w (I ∪ K)) := by
      rw [hA_eq, hB_eq]
      exact hinterval_eq w I J hIJ
    have hinj_img : Set.InjOn (fun K : Finset (Ω w) => toFlat w (I ∪ K)) ((J \ I).powerset : Set _) := by
      intro K₁ hK₁ K₂ hK₂ heq
      have hU := htoFlat_inj w heq
      have hd1 : Disjoint I K₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hK₁)
      have hd2 : Disjoint I K₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hK₂)
      have h' := congrArg (fun T => T \ I) hU
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h'
    have hAB_iff : A = B ↔ J \ I = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro h; subst h; exact Finset.Subset.refl _
      · intro hJI
        have hIeq : I = J := Finset.Subset.antisymm hIJ hJI
        rw [hA_eq, hB_eq]
        exact congrArg (toFlat w) hIeq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Mobius sum
      rw [hint, Finset.sum_image hinj_img]
      have hterm : ∀ K ∈ (J \ I).powerset, (D w).mobius A (toFlat w (I ∪ K)) = (-1 : ℂ) ^ K.card := by
        intro K hK
        have hd : Disjoint I K := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hK)
        change (-1 : ℂ) ^ (orbitsOf w (toFlat w (I ∪ K)) \ I).card = (-1 : ℂ) ^ K.card
        rw [horbits_toFlat, Finset.union_sdiff_cancel_left hd]
      rw [Finset.sum_congr rfl hterm, sum_powerset_neg_one]
      by_cases h : A = B
      · simp [h, hAB_iff.mp h]
      · simp [h, mt hAB_iff.mpr h]
    · -- 2. kl A A = 1
      intro _; rfl
    · -- 3. kl degree bound
      intro hne i hi
      have hne_sdiff : (J \ I).Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hAB_iff.mpr hne)
      obtain ⟨o₀, ho₀⟩ := hne_sdiff
      have hr_pos : 1 ≤ relativeRank M A B := by
        rw [hA_eq, hB_eq, hrelRk_toFlat w I J hIJ]
        exact (hwt_pos w o₀).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ho₀)
      have hi_ne : i ≠ 0 := by omega
      simp [D, Polynomial.coeff_one, hi_ne]
    · -- 4. Reverse identity
      simp only [D, mul_one]
      rw [reverseAt_one, hA_eq, hB_eq, hrelRk_toFlat w I J hIJ, hinterval_eq w I J hIJ,
        Finset.sum_image hinj_img]
      have houter : ∀ K ∈ (J \ I).powerset,
          (∑ E ∈ fixedInterval (fixedFlats M (σ w)) (toFlat w I) (toFlat w (I ∪ K)),
            Polynomial.C ((-1 : ℂ) ^ (orbitsOf w E \ orbitsOf w (toFlat w I)).card) *
              Polynomial.X ^ relativeRank M E (toFlat w (I ∪ K))) =
          ∑ K' ∈ K.powerset,
            Polynomial.C ((-1 : ℂ) ^ K'.card) * Polynomial.X ^ (∑ o ∈ K \ K', wt w o) := by
        intro K hK
        have hd : Disjoint I K := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hK)
        rw [hinterval_eq w I (I ∪ K) Finset.subset_union_left, Finset.union_sdiff_cancel_left hd]
        have hinj2 : Set.InjOn (fun K' : Finset (Ω w) => toFlat w (I ∪ K')) (K.powerset : Set _) := by
          intro K₁ hK₁ K₂ hK₂ heq
          have hU := htoFlat_inj w heq
          have hd1 : Disjoint I K₁ := hd.mono_right (Finset.mem_powerset.mp hK₁)
          have hd2 : Disjoint I K₂ := hd.mono_right (Finset.mem_powerset.mp hK₂)
          have h' := congrArg (fun T => T \ I) hU
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h'
        rw [Finset.sum_image hinj2]
        refine Finset.sum_congr rfl (fun K' hK' => ?_)
        have hK'K : K' ⊆ K := Finset.mem_powerset.mp hK'
        have hd' : Disjoint I K' := hd.mono_right hK'K
        rw [horbits_toFlat, horbits_toFlat, Finset.union_sdiff_cancel_left hd',
          hrelRk_toFlat w (I ∪ K') (I ∪ K) (Finset.union_subset_union_right hK'K)]
        have hsdiff_eq : (I ∪ K) \ (I ∪ K') = K \ K' := by
          ext o
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hoI | hoK, hnot⟩
            · exact absurd (Or.inl hoI) hnot
            · exact ⟨hoK, fun hoK' => hnot (Or.inr hoK')⟩
          · rintro ⟨hoK, hoK'⟩
            refine ⟨Or.inr hoK, ?_⟩
            rintro (hoI | h)
            · exact Finset.disjoint_left.mp hd hoI hoK
            · exact hoK' h
        rw [hsdiff_eq]
      rw [Finset.sum_congr rfl houter]
      exact (sum_powerset_reverse_id (wt w) (J \ I)).symm
    · -- 5. Inverse KL sum
      rw [hint, Finset.sum_image hinj_img]
      have hterm : ∀ K ∈ (J \ I).powerset,
          (D w).kl A (toFlat w (I ∪ K)) * (D w).signedInverseKL (toFlat w (I ∪ K)) B =
            Polynomial.C ((-1 : ℂ) ^ ((J \ I) \ K).card) := by
        intro K _
        have hsdiff : J \ (I ∪ K) = (J \ I) \ K := by
          ext o
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        simp only [D, one_mul, horbits_toFlat]
        change Polynomial.C ((-1 : ℂ) ^ (J \ (I ∪ K)).card) = _
        rw [hsdiff]
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      have hbij : (∑ K ∈ (J \ I).powerset, (-1 : ℂ) ^ ((J \ I) \ K).card) =
          ∑ K ∈ (J \ I).powerset, (-1 : ℂ) ^ K.card := by
        refine Finset.sum_bij' (fun K _ => (J \ I) \ K) (fun K _ => (J \ I) \ K)
          (fun K _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun K _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun K hK => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK))
          (fun K hK => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK))
          (fun _ _ => rfl)
      rw [hbij, sum_powerset_neg_one]
      by_cases h : A = B
      · simp [h, hAB_iff.mp h]
      · simp [h, mt hAB_iff.mpr h]
  · -- Compute inverseZValue coefficients and apply Maschke + Boolean hypercube operator
    dsimp only
    intro i j k hk hki hij hjr
    -- Identify the coefficient C m w up to sign ε(w)
    let χ : ℕ → W → ℂ := fun m w =>
      ((Finset.univ.filter fun S : Finset α => S.card = m ∧ S.image (τ w) = S).card : ℂ)
    have hcoeff : ∀ (m : ℕ) (w : W),
        (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff m =
          (-1 : ℂ) ^ (E'.card + Fintype.card (Ω w)) * χ m w := by
      intro m w
      unfold inverseZValue
      dsimp only
      have hL₀_eq : (Finset.univ.filter fun x : Fin n => x ∈ M.closure ∅) = L₀ := by
        ext x; simp [L₀]
      rw [hL₀_eq]
      have hbot : L₀ = toFlat w ∅ := by
        ext x
        simp [toFlat, toSub]
      have htop : (Finset.univ : GroundSubset n) = toFlat w Finset.univ := by
        ext x
        simp only [Finset.mem_univ, true_iff, toFlat, toSub, Finset.mem_union, Finset.mem_map,
          Finset.mem_filter, true_and, Function.Embedding.coe_subtype]
        by_cases hxL : x ∈ L₀
        · exact Or.inl hxL
        · exact Or.inr ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩⟩, rfl⟩
      have hrel_top : relativeRank M L₀ Finset.univ = E'.card := by
        rw [hrelRk_flat L₀ Finset.univ (Finset.Subset.refl L₀) (Finset.subset_univ L₀)]
      rw [hrel_top, hbot, htop, hinterval_eq w ∅ Finset.univ (Finset.empty_subset _)]
      simp only [Finset.sdiff_empty, Finset.empty_union]
      rw [Finset.sum_image (fun K₁ _ K₂ _ h => htoFlat_inj w h)]
      have hterm : ∀ K : Finset (Ω w),
          (D w).signedInverseKL (toFlat w ∅) (toFlat w K) *
            Polynomial.X ^ relativeRank M (toFlat w K) (toFlat w Finset.univ) *
            Polynomial.C ((D w).mobius (toFlat w K) (toFlat w Finset.univ)) =
          Polynomial.C ((-1 : ℂ) ^ Fintype.card (Ω w)) *
            Polynomial.X ^ (∑ o ∈ Finset.univ \ K, wt w o) := by
        intro K
        simp only [D, horbits_toFlat, Finset.sdiff_empty,
          hrelRk_toFlat w K Finset.univ (Finset.subset_univ K)]
        have hsign : (-1 : ℂ) ^ K.card * (-1 : ℂ) ^ (Finset.univ \ K).card =
            (-1 : ℂ) ^ Fintype.card (Ω w) := by
          rw [← pow_add, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K),
            Finset.card_univ, Nat.add_sub_cancel' (Finset.card_le_univ K)]
        calc
          Polynomial.C ((-1 : ℂ) ^ K.card) *
              Polynomial.X ^ (∑ o ∈ Finset.univ \ K, wt w o) *
              Polynomial.C ((-1 : ℂ) ^ (Finset.univ \ K).card)
              = Polynomial.C ((-1 : ℂ) ^ K.card * (-1 : ℂ) ^ (Finset.univ \ K).card) *
                  Polynomial.X ^ (∑ o ∈ Finset.univ \ K, wt w o) := by
                rw [map_mul]; ring
          _ = Polynomial.C ((-1 : ℂ) ^ Fintype.card (Ω w)) *
                Polynomial.X ^ (∑ o ∈ Finset.univ \ K, wt w o) := by
                rw [hsign]
      have hpow_eq : Finset.univ.powerset = (Finset.univ : Finset (Finset (Ω w))) := by
        ext K; simp
      rw [hpow_eq, Finset.sum_congr rfl (fun K _ => hterm K), ← Finset.mul_sum]
      have hneg : (-1 : Polynomial ℂ) ^ E'.card = Polynomial.C ((-1 : ℂ) ^ E'.card) := by
        simp [map_pow]
      rw [hneg, ← mul_assoc, ← map_mul, ← pow_add]
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      congr 1
      -- Reindex K ↦ univ \ K and biject with τ w-invariant subsets of α of card m
      have hbij1 : (∑ K : Finset (Ω w),
            (Polynomial.X ^ (∑ o ∈ Finset.univ \ K, wt w o) : Polynomial ℂ).coeff m) =
          ∑ K : Finset (Ω w),
            (Polynomial.X ^ (∑ o ∈ K, wt w o) : Polynomial ℂ).coeff m := by
        refine Finset.sum_bij' (fun K _ => Finset.univ \ K) (fun K _ => Finset.univ \ K)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun K _ => Finset.sdiff_sdiff_eq_self (Finset.subset_univ K))
          (fun K _ => Finset.sdiff_sdiff_eq_self (Finset.subset_univ K))
          (fun _ _ => rfl)
      rw [hbij1]
      simp_rw [Polynomial.coeff_X_pow]
      have hsum_card : (∑ K : Finset (Ω w), if m = ∑ o ∈ K, wt w o then (1 : ℂ) else 0) =
          ((Finset.univ.filter fun K : Finset (Ω w) => ∑ o ∈ K, wt w o = m).card : ℂ) := by
        have h1 : ∀ K : Finset (Ω w),
            (if m = ∑ o ∈ K, wt w o then (1 : ℂ) else 0) =
              if ∑ o ∈ K, wt w o = m then (1 : ℂ) else 0 := by
          intro K
          by_cases h : ∑ o ∈ K, wt w o = m
          · simp [h]
          · simp [h, Ne.symm h]
        simp_rw [h1]
        simp [Finset.sum_boole]
      rw [hsum_card]
      congr 1
      -- Bijection between orbit sets of weight m and τ w-invariant subsets of α of size m
      refine Finset.card_bij' (fun K _ => toSub w K) (fun S _ => S.image (q w))
        (fun K hK => ?_) (fun S hS => ?_) (fun K _ => ?_) (fun S hS => ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, htoSub_inv w K⟩
        rw [htoSub_card]
        exact (Finset.mem_filter.mp hK).2
      · have hS' := (Finset.mem_filter.mp hS).2
        have htoSub_eq : toSub w (S.image (q w)) = S := by
          have hpow_S : ∀ (t : ℕ) (x : α), x ∈ S → ((τ w) ^ t) x ∈ S := by
            intro t
            induction t with
            | zero => intro x hx; simpa using hx
            | succ t iht =>
              intro x hx
              rw [pow_succ', Equiv.Perm.mul_apply, ← hS'.2]
              exact Finset.mem_image_of_mem (τ w) (iht x hx)
          ext x
          simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨y, hyS, hyx⟩
            obtain ⟨t, ht⟩ := (Quotient.exact hyx).exists_nat_pow_eq
            rw [← ht]
            exact hpow_S t y hyS
          · intro hxS
            exact ⟨x, hxS, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← htoSub_card, htoSub_eq]
        exact hS'.1
      · ext o
        simp only [Finset.mem_image, toSub, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro ho
          obtain ⟨x, rfl⟩ := Quotient.exists_rep o
          exact ⟨x, ho, rfl⟩
      · have hS' := (Finset.mem_filter.mp hS).2
        have hpow_S : ∀ (t : ℕ) (x : α), x ∈ S → ((τ w) ^ t) x ∈ S := by
          intro t
          induction t with
          | zero => intro x hx; simpa using hx
          | succ t iht =>
            intro x hx
            rw [pow_succ', Equiv.Perm.mul_apply, ← hS'.2]
            exact Finset.mem_image_of_mem (τ w) (iht x hx)
        ext x
        simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨y, hyS, hyx⟩
          obtain ⟨t, ht⟩ := (Quotient.exact hyx).exists_nat_pow_eq
          rw [← ht]
          exact hpow_S t y hyS
        · intro hxS
          exact ⟨x, hxS, rfl⟩
    -- Signs cancel identically in C i w * C j w - C (i - k) w * C (j + k) w
    have htrace_pair : ∀ (a b : ℕ) (w : W),
        LinearMap.trace ℂ (PairIdx α a b → ℂ) (permRep (actPair τ a b) w) = χ a w * χ b w := by
      intro a b w
      rw [trace_permRep]
      have hcard_eq : (Finset.univ.filter fun p : PairIdx α a b => actPair τ a b w p = p).card =
          (Finset.univ.filter fun S : Finset α => S.card = a ∧ S.image (τ w) = S).card *
          (Finset.univ.filter fun S : Finset α => S.card = b ∧ S.image (τ w) = S).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij'
          (fun p _ => p.1)
          (fun q hq =>
            ⟨q,
              ((Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2).1,
              ((Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2).1⟩)
          (fun p hp => ?_)
          (fun q hq => ?_)
          (fun _ _ => rfl)
          (fun _ _ => rfl)
        · have hp' : actPair τ a b w p = p := (Finset.mem_filter.mp hp).2
          have h1 : p.1.1.image (τ w) = p.1.1 := congrArg (fun r => r.1.1) hp'
          have h2 : p.1.2.image (τ w) = p.1.2 := congrArg (fun r => r.1.2) hp'
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1, h1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2, h2⟩⟩
        · have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2.2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact Subtype.ext (Prod.ext h1 h2)
      rw [hcard_eq, Nat.cast_mul]
    have hchar_eq : (fun w =>
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i *
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff j -
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (i - k) *
            (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (j + k)) =
        fun w =>
          LinearMap.trace ℂ (PairIdx α i j → ℂ) (permRep (actPair τ i j) w) -
          LinearMap.trace ℂ (PairIdx α (i - k) (j + k) → ℂ)
            (permRep (actPair τ (i - k) (j + k)) w) := by
      funext w
      rw [hcoeff i w, hcoeff j w, hcoeff (i - k) w, hcoeff (j + k) w,
        htrace_pair i j w, htrace_pair (i - k) (j + k) w]
      have hsq : (-1 : ℂ) ^ (E'.card + Fintype.card (Ω w)) *
          (-1 : ℂ) ^ (E'.card + Fintype.card (Ω w)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      linear_combination (χ i w * χ j w - χ (i - k) w * χ (j + k) w) * hsq
    rw [hchar_eq]
    have hle : (i - k) + k ≤ j := by omega
    obtain ⟨Φ₀, hΦ₀_inj, hΦ₀_eq⟩ := exists_equivariant_inj_pairs τ k (i - k) j hle
    let eCast : (PairIdx α (i - k + k) j → ℂ) ≃ₗ[ℂ] (PairIdx α i j → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ (castPairIdx (by omega) rfl).symm
    let Φ : (PairIdx α (i - k) (j + k) → ℂ) →ₗ[ℂ] (PairIdx α i j → ℂ) :=
      eCast.toLinearMap.comp Φ₀
    refine isHonestCharacter_sub_of_equivariant_inj
      (permRep (actPair τ (i - k) (j + k)))
      (permRep (actPair τ i j))
      Φ (eCast.injective.comp hΦ₀_inj) (fun w v => ?_)
    have heCast_eq : ∀ u : PairIdx α (i - k + k) j → ℂ,
        eCast (permRep (actPair τ (i - k + k) j) w u) = permRep (actPair τ i j) w (eCast u) := by
      intro u; ext p; rfl
    change eCast (Φ₀ (permRep (actPair τ (i - k) (j + k)) w v)) = _
    rw [hΦ₀_eq, heCast_eq]
    rfl

/-! ### Section 6: Regime 2 — Rank ≤ 2 Matroids -/

private theorem regime_rank_one {W : Type} [Group W] [Fintype W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (hr1 : M.eRank.toNat = 1)
    (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) :
    ∃ D : W → IntervalData n,
      (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w) := by
  classical
  let L₀ : GroundSubset n := Finset.univ.filter fun x => x ∈ M.closure ∅
  have hL₀_coe : (L₀ : Set (Fin n)) = M.closure ∅ := by ext x; simp [L₀]
  have hL₀_flat : M.IsFlat (L₀ : Set (Fin n)) := hL₀_coe ▸ M.isFlat_closure ∅
  have hU_flat : M.IsFlat ((Finset.univ : GroundSubset n) : Set (Fin n)) := by
    rw [Finset.coe_univ, ← hE]
    exact M.ground_isFlat
  have hL₀_rk : (M.eRk (L₀ : Set (Fin n))).toNat = 0 := by
    rw [hL₀_coe, M.eRk_closure_eq, M.eRk_empty, ENat.toNat_zero]
  have hU_rk : (M.eRk ((Finset.univ : GroundSubset n) : Set (Fin n))).toNat = 1 := by
    rw [Finset.coe_univ, M.eRk_univ_eq, hr1]
  have hL₀_ne_U : L₀ ≠ Finset.univ := by
    intro h
    rw [h, hU_rk] at hL₀_rk
    exact absurd hL₀_rk (by omega)
  have hflat_cases : ∀ F : GroundSubset n, M.IsFlat (F : Set (Fin n)) →
      F = L₀ ∨ F = Finset.univ := by
    intro F hF
    have hle : (M.eRk (F : Set (Fin n))).toNat ≤ 1 := by
      have h1 : M.eRk (F : Set (Fin n)) ≤ M.eRank := M.eRk_le_eRank _
      have h2 := ENat.toNat_le_toNat h1 (by rw [← M.eRk_univ_eq]; exact eRk_ne_top_fin M Set.univ)
      omega
    have hL₀F : (L₀ : Set (Fin n)) ⊆ (F : Set (Fin n)) := by
      rw [hL₀_coe, ← hF.closure]
      exact M.closure_subset_closure (Set.empty_subset _)
    have hcases : (M.eRk (F : Set (Fin n))).toNat = 0 ∨ (M.eRk (F : Set (Fin n))).toNat = 1 := by
      omega
    rcases hcases with h0 | h1
    · left
      have heq := eq_of_isFlat_subset_of_eRk_toNat_eq hL₀_flat hF hL₀F (by rw [hL₀_rk, h0])
      exact Finset.coe_injective heq.symm
    · right
      have heq := eq_of_isFlat_subset_of_eRk_toNat_eq hF hU_flat (by simp) (by rw [h1, hU_rk])
      exact Finset.coe_injective heq
  have hfixed_eq : ∀ w : W, fixedFlats M (σ w) = {L₀, Finset.univ} := by
    intro w
    ext F
    simp only [fixedFlats, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hF
      exact hflat_cases F hF.1
    · rintro (rfl | rfl)
      · exact ⟨hL₀_flat, finset_image_loops_eq hE σ hσ w⟩
      · refine ⟨hU_flat, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨(σ w).symm x, by simp⟩
  let D : W → IntervalData n := fun _ =>
    { mobius := fun A B => if A = B then 1 else -1
      kl := fun _ _ => 1
      signedInverseKL := fun A B => Polynomial.C (if A = B then 1 else -1) }
  refine ⟨D, ?_, ?_⟩
  · intro w A hA B hB hAB
    rw [hfixed_eq w] at hA hB ⊢
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · have hint : fixedInterval {L₀, Finset.univ} L₀ L₀ = {L₀} := by
          ext C
          simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h1, h2⟩
            · rfl
            · exact absurd (Finset.Subset.antisymm h1 h2) hL₀_ne_U
          · rintro rfl
            exact ⟨Or.inl rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
        have hrk : relativeRank M L₀ L₀ = 0 := by simp [relativeRank]
        simp [D, hint, hrk, reverseAt_one]
      · obtain rfl : B = Finset.univ := Finset.mem_singleton.mp hB'
        have hint : fixedInterval {L₀, Finset.univ} L₀ Finset.univ = {L₀, Finset.univ} := by
          ext C
          simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; exact h.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Finset.Subset.refl _, Finset.subset_univ _⟩
            · exact ⟨Or.inr rfl, Finset.subset_univ _, Finset.Subset.refl _⟩
        have hintL : fixedInterval {L₀, Finset.univ} L₀ L₀ = {L₀} := by
          ext C
          simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h1, h2⟩
            · rfl
            · exact absurd (Finset.Subset.antisymm h1 h2) hL₀_ne_U
          · rintro rfl
            exact ⟨Or.inl rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
        have hrk : relativeRank M L₀ Finset.univ = 1 := by
          unfold relativeRank; rw [hL₀_rk, hU_rk]
        have hrk0 : relativeRank M L₀ L₀ = 0 := by simp [relativeRank]
        have hrkU0 : relativeRank M Finset.univ Finset.univ = 0 := by simp [relativeRank]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hint, Finset.sum_pair hL₀_ne_U]
          simp [D, hL₀_ne_U]
        · intro h; exact absurd h hL₀_ne_U
        · intro _ i hi
          have hi0 : i ≠ 0 := by omega
          simp [D, Polynomial.coeff_one, hi0]
        · rw [hrk, reverseAt_one, hint, Finset.sum_pair hL₀_ne_U, hintL, hint,
            Finset.sum_singleton, Finset.sum_pair hL₀_ne_U]
          simp only [D, ↓reduceIte, if_neg hL₀_ne_U, hrk0, hrk, hrkU0, pow_zero, pow_one,
            map_one, map_neg, one_mul, mul_one]
          ring
        · rw [hint, Finset.sum_pair hL₀_ne_U]
          simp [D, hL₀_ne_U]
    · obtain rfl : A = Finset.univ := Finset.mem_singleton.mp hA'
      obtain rfl : B = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hAB
      have hint : fixedInterval {L₀, Finset.univ} Finset.univ Finset.univ = {Finset.univ} := by
        ext C
        simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h1, _⟩
          · exact absurd (Finset.Subset.antisymm (Finset.subset_univ _) h1) hL₀_ne_U
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩
      have hrk : relativeRank M Finset.univ Finset.univ = 0 := by simp [relativeRank]
      simp [D, hint, hrk, reverseAt_one]
  · dsimp only
    intro i j k hk hki hij hjr
    rw [hr1] at hjr
    omega

private theorem regime_rank_two {W : Type} [Group W] [Fintype W] {n : ℕ} {M : Matroid (Fin n)}
    (hE : M.E = Set.univ) (hr2 : M.eRank.toNat = 2)
    (σ : W →* Equiv.Perm (Fin n))
    (hσ : ∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) :
    ∃ D : W → IntervalData n,
      (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w) := by
  classical
  let L₀ : GroundSubset n := Finset.univ.filter fun x => x ∈ M.closure ∅
  have hL₀_coe : (L₀ : Set (Fin n)) = M.closure ∅ := by ext x; simp [L₀]
  have hL₀_flat : M.IsFlat (L₀ : Set (Fin n)) := hL₀_coe ▸ M.isFlat_closure ∅
  have hU_flat : M.IsFlat ((Finset.univ : GroundSubset n) : Set (Fin n)) := by
    rw [Finset.coe_univ, ← hE]
    exact M.ground_isFlat
  have hL₀_rk : (M.eRk (L₀ : Set (Fin n))).toNat = 0 := by
    rw [hL₀_coe, M.eRk_closure_eq, M.eRk_empty, ENat.toNat_zero]
  have hU_rk : (M.eRk ((Finset.univ : GroundSubset n) : Set (Fin n))).toNat = 2 := by
    rw [Finset.coe_univ, M.eRk_univ_eq, hr2]
  have hL₀_ne_U : L₀ ≠ Finset.univ := by
    intro h
    rw [h, hU_rk] at hL₀_rk
    exact absurd hL₀_rk (by omega)
  let 𝒜 : Finset (GroundSubset n) :=
    Finset.univ.powerset.filter fun F =>
      M.IsFlat (F : Set (Fin n)) ∧ (M.eRk (F : Set (Fin n))).toNat = 1
  have h𝒜_nonempty : 𝒜.Nonempty := by
    have hnot : ∃ x : Fin n, x ∉ L₀ := by
      by_contra h
      push Not at h
      exact hL₀_ne_U (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨x, hxL⟩ := hnot
    have hx_nl : M.IsNonloop x := by
      rw [Matroid.isNonloop_iff_mem_compl_loops]
      refine ⟨by simp [hE], ?_⟩
      simpa [L₀, Matroid.loops] using hxL
    let F : GroundSubset n := Finset.univ.filter fun y => y ∈ M.closure {x}
    have hF_coe : (F : Set (Fin n)) = M.closure {x} := by ext y; simp [F]
    refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩⟩
    · rw [hF_coe]; exact M.isFlat_closure _
    · rw [hF_coe, M.eRk_closure_eq, hx_nl.eRk_eq]; simp
  have hL₀_not_𝒜 : L₀ ∉ 𝒜 := by
    intro h
    have hrk := (Finset.mem_filter.mp h).2.2
    omega
  have hU_not_𝒜 : Finset.univ ∉ 𝒜 := by
    intro h
    have hrk := (Finset.mem_filter.mp h).2.2
    omega
  have h𝒜_props : ∀ F ∈ 𝒜, M.IsFlat (F : Set (Fin n)) ∧
      (M.eRk (F : Set (Fin n))).toNat = 1 ∧ L₀ ⊆ F ∧ F ≠ L₀ ∧ F ≠ Finset.univ := by
    intro F hF
    have hF' := (Finset.mem_filter.mp hF).2
    refine ⟨hF'.1, hF'.2, ?_, fun h => hL₀_not_𝒜 (h ▸ hF), fun h => hU_not_𝒜 (h ▸ hF)⟩
    intro x hx
    have hx0 : x ∈ M.closure ∅ := by simpa [L₀] using hx
    have hsub : M.closure ∅ ⊆ M.closure (F : Set (Fin n)) :=
      M.closure_subset_closure (Set.empty_subset _)
    rw [hF'.1.closure] at hsub
    exact hsub hx0
  have h𝒜_antichain : ∀ F₁ ∈ 𝒜, ∀ F₂ ∈ 𝒜, F₁ ⊆ F₂ → F₁ = F₂ := by
    intro F₁ h1 F₂ h2 hsub
    have hp1 := h𝒜_props F₁ h1
    have hp2 := h𝒜_props F₂ h2
    exact Finset.coe_injective (eq_of_isFlat_subset_of_eRk_toNat_eq hp1.1 hp2.1
      (by exact_mod_cast hsub) (by rw [hp1.2.1, hp2.2.1]))
  have hflat_cases : ∀ F : GroundSubset n, M.IsFlat (F : Set (Fin n)) →
      F = L₀ ∨ F ∈ 𝒜 ∨ F = Finset.univ := by
    intro F hF
    have hle : (M.eRk (F : Set (Fin n))).toNat ≤ 2 := by
      have h1 : M.eRk (F : Set (Fin n)) ≤ M.eRank := M.eRk_le_eRank _
      have h2 := ENat.toNat_le_toNat h1 (by rw [← M.eRk_univ_eq]; exact eRk_ne_top_fin M Set.univ)
      omega
    have hL₀F : (L₀ : Set (Fin n)) ⊆ (F : Set (Fin n)) := by
      rw [hL₀_coe, ← hF.closure]
      exact M.closure_subset_closure (Set.empty_subset _)
    have hcases : (M.eRk (F : Set (Fin n))).toNat = 0 ∨
        (M.eRk (F : Set (Fin n))).toNat = 1 ∨ (M.eRk (F : Set (Fin n))).toNat = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · left
      exact Finset.coe_injective
        (eq_of_isFlat_subset_of_eRk_toNat_eq hL₀_flat hF hL₀F (by rw [hL₀_rk, h0])).symm
    · right; left
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hF, h1⟩
    · right; right
      exact Finset.coe_injective
        (eq_of_isFlat_subset_of_eRk_toNat_eq hF hU_flat (by simp) (by rw [h2, hU_rk]))
  let 𝒜w (w : W) : Finset (GroundSubset n) := 𝒜.filter fun F => F.image (σ w) = F
  have hfixed_mem_iff : ∀ (w : W) (F : GroundSubset n),
      F ∈ fixedFlats M (σ w) ↔ F = L₀ ∨ F ∈ 𝒜w w ∨ F = Finset.univ := by
    intro w F
    simp only [fixedFlats, 𝒜w, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hflat, himg⟩
      rcases hflat_cases F hflat with rfl | h𝒜F | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h𝒜F, himg⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | ⟨h𝒜F, himg⟩ | rfl)
      · exact ⟨hL₀_flat, finset_image_loops_eq hE σ hσ w⟩
      · exact ⟨(h𝒜_props F h𝒜F).1, himg⟩
      · refine ⟨hU_flat, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨(σ w).symm x, by simp⟩
  have hfixed_eq : ∀ w : W,
      fixedFlats M (σ w) = insert L₀ (insert Finset.univ (𝒜w w)) := by
    intro w
    ext F
    rw [hfixed_mem_iff w F]
    simp only [Finset.mem_insert]
    tauto
  have hL₀_not_𝒜w : ∀ w : W, L₀ ∉ 𝒜w w := fun w h => hL₀_not_𝒜 (Finset.mem_filter.mp h).1
  have hU_not_𝒜w : ∀ w : W, Finset.univ ∉ 𝒜w w := fun w h => hU_not_𝒜 (Finset.mem_filter.mp h).1
  have hsum_fixed : ∀ (w : W) {β : Type} [AddCommMonoid β] (f : GroundSubset n → β),
      (∑ C ∈ fixedFlats M (σ w), f C) = f L₀ + f Finset.univ + ∑ F ∈ 𝒜w w, f F := by
    intro w β _ f
    rw [hfixed_eq w]
    have h1 : L₀ ∉ insert (Finset.univ : GroundSubset n) (𝒜w w) := by
      simp [hL₀_ne_U, hL₀_not_𝒜w w]
    rw [Finset.sum_insert h1, Finset.sum_insert (hU_not_𝒜w w), add_assoc]
  have hint_self : ∀ (w : W) (A : GroundSubset n), A ∈ fixedFlats M (σ w) →
      fixedInterval (fixedFlats M (σ w)) A A = {A} := by
    intro w A hA
    ext C
    simp only [fixedInterval, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Finset.Subset.antisymm h2 h1
    · rintro rfl; exact ⟨hA, Finset.Subset.refl _, Finset.Subset.refl _⟩
  have hint_L₀_F : ∀ (w : W) (F : GroundSubset n), F ∈ 𝒜w w →
      fixedInterval (fixedFlats M (σ w)) L₀ F = {L₀, F} := by
    intro w F hFw
    have hF := (Finset.mem_filter.mp hFw).1
    have hp := h𝒜_props F hF
    ext C
    simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hC, hL₀C, hCF⟩
      rcases (hfixed_mem_iff w C).mp hC with rfl | hCw | rfl
      · exact Or.inl rfl
      · exact Or.inr (h𝒜_antichain C (Finset.mem_filter.mp hCw).1 F hF hCF)
      · exact absurd (Finset.Subset.antisymm (Finset.subset_univ _) hCF) hp.2.2.2.2
    · rintro (hC | hC)
      · rw [hC]
        exact ⟨(hfixed_mem_iff w L₀).mpr (Or.inl rfl), Finset.Subset.refl _, hp.2.2.1⟩
      · rw [hC]
        exact ⟨(hfixed_mem_iff w F).mpr (Or.inr (Or.inl hFw)), hp.2.2.1, Finset.Subset.refl _⟩
  have hint_F_U : ∀ (w : W) (F : GroundSubset n), F ∈ 𝒜w w →
      fixedInterval (fixedFlats M (σ w)) F Finset.univ = {F, Finset.univ} := by
    intro w F hFw
    have hF := (Finset.mem_filter.mp hFw).1
    have hp := h𝒜_props F hF
    ext C
    simp only [fixedInterval, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hC, hFC, _⟩
      rcases (hfixed_mem_iff w C).mp hC with rfl | hCw | rfl
      · exact absurd (Finset.Subset.antisymm hFC hp.2.2.1) hp.2.2.2.1
      · exact Or.inl (h𝒜_antichain F hF C (Finset.mem_filter.mp hCw).1 hFC).symm
      · exact Or.inr rfl
    · rintro (hC | hC)
      · rw [hC]
        exact ⟨(hfixed_mem_iff w F).mpr (Or.inr (Or.inl hFw)), Finset.Subset.refl _,
          Finset.subset_univ _⟩
      · rw [hC]
        exact ⟨(hfixed_mem_iff w Finset.univ).mpr (Or.inr (Or.inr rfl)), Finset.subset_univ _,
          Finset.Subset.refl _⟩
  have hint_L₀_U : ∀ w : W,
      fixedInterval (fixedFlats M (σ w)) L₀ Finset.univ = fixedFlats M (σ w) := by
    intro w
    ext C
    simp only [fixedInterval, Finset.mem_filter]
    constructor
    · intro h; exact h.1
    · intro hC
      refine ⟨hC, ?_, Finset.subset_univ _⟩
      rcases (hfixed_mem_iff w C).mp hC with rfl | hCw | rfl
      · exact Finset.Subset.refl _
      · exact (h𝒜_props C (Finset.mem_filter.mp hCw).1).2.2.1
      · exact Finset.subset_univ _
  let mC (w : W) : ℂ := ((𝒜w w).card : ℂ)
  let mob (w : W) (A B : GroundSubset n) : ℂ :=
    if A = B then 1 else if A = L₀ ∧ B = Finset.univ then mC w - 1 else -1
  let D : W → IntervalData n := fun w =>
    { mobius := mob w
      kl := fun _ _ => 1
      signedInverseKL := fun A B => Polynomial.C (mob w A B) }
  refine ⟨D, ?_, ?_⟩
  · -- Verify ValidIntervalData
    intro w A hA B hB hAB
    by_cases hEq : A = B
    · subst hEq
      have hrk : relativeRank M A A = 0 := by simp [relativeRank]
      simp [D, mob, hint_self w A hA, hrk, reverseAt_one]
    · rcases (hfixed_mem_iff w A).mp hA with rfl | hAw | rfl
      · rcases (hfixed_mem_iff w B).mp hB with rfl | hBw | rfl
        · exact absurd rfl hEq
        · -- Interval (L₀, F)
          have hF := (Finset.mem_filter.mp hBw).1
          have hp := h𝒜_props B hF
          have hLF_ne : L₀ ≠ B := hp.2.2.2.1.symm
          have hrk : relativeRank M L₀ B = 1 := by
            simp [relativeRank, hL₀_rk, hp.2.1]
          have hrk0 : relativeRank M L₀ L₀ = 0 := by simp [relativeRank]
          have hrkB0 : relativeRank M B B = 0 := by simp [relativeRank]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hint_L₀_F w B hBw, Finset.sum_pair hLF_ne]
            simp [D, mob, hLF_ne, hp.2.2.2.2]
          · intro h; exact absurd h hLF_ne
          · intro _ i hi
            have hi0 : i ≠ 0 := by omega
            simp [D, Polynomial.coeff_one, hi0]
          · rw [hrk, reverseAt_one, hint_L₀_F w B hBw, Finset.sum_pair hLF_ne,
              hint_self w L₀ hA, hint_L₀_F w B hBw, Finset.sum_singleton, Finset.sum_pair hLF_ne]
            simp only [D, mob, if_pos rfl, if_neg hLF_ne, hp.2.2.2.2, and_false, if_false,
              hrk0, hrk, hrkB0, pow_zero, pow_one, map_one, map_neg, one_mul, mul_one]
            ring
          · rw [hint_L₀_F w B hBw, Finset.sum_pair hLF_ne]
            simp [D, mob, hLF_ne, hp.2.2.2.2]
        · -- Interval (L₀, univ)
          have hrk : relativeRank M L₀ Finset.univ = 2 := by
            unfold relativeRank; rw [hL₀_rk, hU_rk]
          have hrk0 : relativeRank M L₀ L₀ = 0 := by simp [relativeRank]
          have hrkU0 : relativeRank M Finset.univ Finset.univ = 0 := by simp [relativeRank]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hint_L₀_U w, hsum_fixed w]
            have h𝒜sum : (∑ F ∈ 𝒜w w, (D w).mobius L₀ F) = -(mC w) := by
              have ht : ∀ F ∈ 𝒜w w, (D w).mobius L₀ F = (-1 : ℂ) := by
                intro F hFw
                have hp := h𝒜_props F (Finset.mem_filter.mp hFw).1
                simp [D, mob, hp.2.2.2.1.symm, hp.2.2.2.2]
              rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
              simp [mC]
            rw [h𝒜sum]
            simp only [D, mob, if_pos rfl, if_neg hL₀_ne_U, true_and, if_true]
            ring
          · intro h; exact absurd h hL₀_ne_U
          · intro _ i hi
            have hi0 : i ≠ 0 := by omega
            simp [D, Polynomial.coeff_one, hi0]
          · rw [hrk, reverseAt_one, hint_L₀_U w, hsum_fixed w]
            have hLterm : (∑ E ∈ fixedInterval (fixedFlats M (σ w)) L₀ L₀,
                Polynomial.C ((D w).mobius L₀ E) * Polynomial.X ^ relativeRank M E L₀) *
                (D w).kl L₀ Finset.univ = 1 := by
              rw [hint_self w L₀ hA, Finset.sum_singleton]
              simp [D, mob, hrk0]
            have h𝒜term : (∑ F ∈ 𝒜w w,
                (∑ E ∈ fixedInterval (fixedFlats M (σ w)) L₀ F,
                  Polynomial.C ((D w).mobius L₀ E) * Polynomial.X ^ relativeRank M E F) *
                  (D w).kl F Finset.univ) =
                Polynomial.C (mC w) * (Polynomial.X - 1) := by
              have ht : ∀ F ∈ 𝒜w w,
                  (∑ E ∈ fixedInterval (fixedFlats M (σ w)) L₀ F,
                    Polynomial.C ((D w).mobius L₀ E) * Polynomial.X ^ relativeRank M E F) *
                    (D w).kl F Finset.univ = Polynomial.X - 1 := by
                intro F hFw
                have hp := h𝒜_props F (Finset.mem_filter.mp hFw).1
                have hrkLF : relativeRank M L₀ F = 1 := by simp [relativeRank, hL₀_rk, hp.2.1]
                have hrkFF : relativeRank M F F = 0 := by simp [relativeRank]
                rw [hint_L₀_F w F hFw, Finset.sum_pair hp.2.2.2.1.symm]
                simp only [D, mob, if_pos rfl, if_neg hp.2.2.2.1.symm, hp.2.2.2.2, and_false,
                  if_false, hrkLF, hrkFF, pow_one, pow_zero, map_one, map_neg, one_mul, mul_one]
                ring
              rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
              have hcast : ((𝒜w w).card : Polynomial ℂ) = Polynomial.C (mC w) := by simp [mC]
              rw [hcast]
            have hUterm : (∑ E ∈ fixedInterval (fixedFlats M (σ w)) L₀ Finset.univ,
                Polynomial.C ((D w).mobius L₀ E) * Polynomial.X ^ relativeRank M E Finset.univ) *
                (D w).kl Finset.univ Finset.univ =
                Polynomial.X ^ 2 + Polynomial.C (mC w - 1) - Polynomial.C (mC w) * Polynomial.X := by
              rw [hint_L₀_U w, hsum_fixed w]
              have ht : ∀ F ∈ 𝒜w w,
                  Polynomial.C ((D w).mobius L₀ F) * Polynomial.X ^ relativeRank M F Finset.univ =
                    -Polynomial.X := by
                intro F hFw
                have hp := h𝒜_props F (Finset.mem_filter.mp hFw).1
                have hrkFU : relativeRank M F Finset.univ = 1 := by
                  unfold relativeRank; rw [hp.2.1, hU_rk]
                simp only [D, mob, if_neg hp.2.2.2.1.symm, hp.2.2.2.2, and_false, if_false,
                  hrkFU, pow_one, map_neg, map_one]
                ring
              rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
              have hcast : ((𝒜w w).card : Polynomial ℂ) = Polynomial.C (mC w) := by simp [mC]
              rw [hcast]
              simp only [D, mob, if_pos rfl, if_neg hL₀_ne_U, true_and, if_true, hrk, hrkU0,
                pow_zero, map_one, one_mul, mul_one]
              ring
            rw [hLterm, h𝒜term, hUterm, map_sub, map_one]
            ring
          · rw [hint_L₀_U w, hsum_fixed w]
            have ht : ∀ F ∈ 𝒜w w,
                (D w).kl L₀ F * (D w).signedInverseKL F Finset.univ = Polynomial.C (-1 : ℂ) := by
              intro F hFw
              have hp := h𝒜_props F (Finset.mem_filter.mp hFw).1
              simp [D, mob, hp.2.2.2.1, hp.2.2.2.2]
            rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
            have hcast : ((𝒜w w).card : Polynomial ℂ) = Polynomial.C (mC w) := by simp [mC]
            rw [hcast]
            simp only [D, mob, if_pos rfl, if_neg hL₀_ne_U, true_and, if_true, one_mul,
              map_sub, map_neg, map_one]
            ring
      · -- A ∈ 𝒜w w, so B must be Finset.univ
        have hA' := (Finset.mem_filter.mp hAw).1
        have hp := h𝒜_props A hA'
        rcases (hfixed_mem_iff w B).mp hB with rfl | hBw | rfl
        · exact absurd (Finset.Subset.antisymm hAB hp.2.2.1) hp.2.2.2.1
        · exact absurd (h𝒜_antichain A hA' B (Finset.mem_filter.mp hBw).1 hAB) hEq
        · have hrk : relativeRank M A Finset.univ = 1 := by
            unfold relativeRank; rw [hp.2.1, hU_rk]
          have hrk0 : relativeRank M A A = 0 := by simp [relativeRank]
          have hrkU0 : relativeRank M Finset.univ Finset.univ = 0 := by simp [relativeRank]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hint_F_U w A hAw, Finset.sum_pair hp.2.2.2.2]
            simp [D, mob, hp.2.2.2.1, hp.2.2.2.2]
          · intro h; exact absurd h hp.2.2.2.2
          · intro _ i hi
            have hi0 : i ≠ 0 := by omega
            simp [D, Polynomial.coeff_one, hi0]
          · rw [hrk, reverseAt_one, hint_F_U w A hAw, Finset.sum_pair hp.2.2.2.2,
              hint_self w A hA, hint_F_U w A hAw, Finset.sum_singleton, Finset.sum_pair hp.2.2.2.2]
            simp only [D, mob, if_pos rfl, if_neg hp.2.2.2.2, hp.2.2.2.1, false_and, if_false,
              hrk0, hrk, hrkU0, pow_zero, pow_one, map_one, map_neg, one_mul, mul_one]
            ring
          · rw [hint_F_U w A hAw, Finset.sum_pair hp.2.2.2.2]
            simp [D, mob, hp.2.2.2.1, hp.2.2.2.2]
      · -- A = Finset.univ contradicts A ⊆ B and A ≠ B
        exact absurd (Finset.Subset.antisymm (Finset.subset_univ _) hAB).symm hEq
  · -- Compute inverseZValue and prove IsHonestCharacter for (1, 1, 1)
    dsimp only
    intro i j k hk hki hij hjr
    rw [hr2] at hjr
    have hi : i = 1 := by omega
    have hj : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hi; subst hj; subst hk1
    have hinvZ : ∀ w : W,
        inverseZValue M (fixedFlats M (σ w)) (D w) =
          Polynomial.C (mC w - 1) * Polynomial.X ^ 2 +
            Polynomial.C (mC w) * Polynomial.X + Polynomial.C (mC w - 1) := by
      intro w
      unfold inverseZValue
      dsimp only
      have hL₀_eq : (Finset.univ.filter fun x : Fin n => x ∈ M.closure ∅) = L₀ := by
        ext x; simp [L₀]
      rw [hL₀_eq]
      have hrk : relativeRank M L₀ Finset.univ = 2 := by
        unfold relativeRank; rw [hL₀_rk, hU_rk]
      have hrkU0 : relativeRank M Finset.univ Finset.univ = 0 := by simp [relativeRank]
      rw [hrk, hint_L₀_U w, hsum_fixed w]
      have ht : ∀ F ∈ 𝒜w w,
          (D w).signedInverseKL L₀ F * Polynomial.X ^ relativeRank M F Finset.univ *
            Polynomial.C ((D w).mobius F Finset.univ) = Polynomial.X := by
        intro F hFw
        have hp := h𝒜_props F (Finset.mem_filter.mp hFw).1
        have hrkFU : relativeRank M F Finset.univ = 1 := by
          unfold relativeRank; rw [hp.2.1, hU_rk]
        simp only [D, mob, if_neg hp.2.2.2.1.symm, if_neg hp.2.2.2.2, hp.2.2.2.1, hp.2.2.2.2,
          and_false, false_and, if_false, hrkFU, pow_one, map_neg, map_one]
        ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
      have hcast : ((𝒜w w).card : Polynomial ℂ) = Polynomial.C (mC w) := by simp [mC]
      rw [hcast]
      simp only [D, mob, if_pos rfl, if_neg hL₀_ne_U, true_and, if_true, hrk, hrkU0,
        pow_zero, map_one, one_mul, mul_one]
      have hsq : (-1 : Polynomial ℂ) ^ 2 = 1 := by ring
      rw [hsq, one_mul]
      ring
    have hval : ∀ w : W,
        (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 *
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 -
        (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (1 - 1) *
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (1 + 1) =
        2 * mC w - 1 := by
      intro w
      rw [hinvZ w]
      have hc0 : (Polynomial.C (mC w - 1) * Polynomial.X ^ 2 +
            Polynomial.C (mC w) * Polynomial.X + Polynomial.C (mC w - 1)).coeff 0 = mC w - 1 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Polynomial.coeff_C]
        norm_num
      have hc1 : (Polynomial.C (mC w - 1) * Polynomial.X ^ 2 +
            Polynomial.C (mC w) * Polynomial.X + Polynomial.C (mC w - 1)).coeff 1 = mC w := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Polynomial.coeff_C]
        norm_num
      have hc2 : (Polynomial.C (mC w - 1) * Polynomial.X ^ 2 +
            Polynomial.C (mC w) * Polynomial.X + Polynomial.C (mC w - 1)).coeff 2 = mC w - 1 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow, Polynomial.coeff_C]
        norm_num
      have h10 : 1 - 1 = 0 := rfl
      have h12 : 1 + 1 = 2 := rfl
      rw [h10, h12, hc0, hc1, hc2]
      ring
    -- Build W-action on Bool × {F // F ∈ 𝒜}
    have h𝒜_img : ∀ (w : W) (F : GroundSubset n), F ∈ 𝒜 → F.image (σ w) ∈ 𝒜 := by
      intro w F hF
      have hF' := (Finset.mem_filter.mp hF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
      · rw [Finset.coe_image]
        exact (isFlat_image_iff hE σ hσ w (F : Set (Fin n))).mpr hF'.1
      · rw [Finset.coe_image, eRk_image_eq hE σ hσ w (F : Set (Fin n))]
        exact hF'.2
    let γ := Bool × { F : GroundSubset n // F ∈ 𝒜 }
    let actγ : W →* Equiv.Perm γ :=
      { toFun := fun w =>
          { toFun := fun p => (p.1, ⟨p.2.1.image (σ w), h𝒜_img w p.2.1 p.2.2⟩)
            invFun := fun p => (p.1, ⟨p.2.1.image (σ w⁻¹), h𝒜_img w⁻¹ p.2.1 p.2.2⟩)
            left_inv := fun p => by
              refine Prod.ext rfl ?_
              apply Subtype.ext
              ext x
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                have hcancel : (σ w⁻¹) ((σ w) z) = z := by rw [map_inv]; simp
                rwa [hcancel]
              · intro hx
                refine ⟨(σ w) x, ⟨x, hx, rfl⟩, ?_⟩
                rw [map_inv]; simp
            right_inv := fun p => by
              refine Prod.ext rfl ?_
              apply Subtype.ext
              ext x
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                have hcancel : (σ w) ((σ w⁻¹) z) = z := by rw [map_inv]; simp
                rwa [hcancel]
              · intro hx
                refine ⟨(σ w⁻¹) x, ⟨x, hx, rfl⟩, ?_⟩
                rw [map_inv]; simp }
        map_one' := by
          ext1 p
          refine Prod.ext rfl ?_
          apply Subtype.ext
          change p.2.1.image (σ 1) = p.2.1
          simp
        map_mul' := fun w₁ w₂ => by
          ext1 p
          refine Prod.ext rfl ?_
          apply Subtype.ext
          change p.2.1.image (σ (w₁ * w₂)) = (p.2.1.image (σ w₂)).image (σ w₁)
          rw [map_mul, Finset.image_image]
          rfl }
    have htraceγ : ∀ w : W, LinearMap.trace ℂ (γ → ℂ) (permRep actγ w) = 2 * mC w := by
      intro w
      rw [trace_permRep]
      have hcard : (Finset.univ.filter fun p : γ => actγ w p = p).card = 2 * (𝒜w w).card := by
        have hprod : (Finset.univ.filter fun p : γ => actγ w p = p).card =
            ((Finset.univ : Finset Bool) ×ˢ 𝒜w w).card := by
          refine Finset.card_bij'
            (fun p _ => (p.1, p.2.1))
            (fun q hq => (q.1, ⟨q.2, (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1⟩))
            (fun p hp => ?_)
            (fun q hq => ?_)
            (fun _ _ => rfl)
            (fun _ _ => rfl)
          · have hp' : actγ w p = p := (Finset.mem_filter.mp hp).2
            have himg : p.2.1.image (σ w) = p.2.1 := congrArg (fun r => r.2.1) hp'
            exact Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨p.2.2, himg⟩⟩
          · have himg : q.2.image (σ w) = q.2 :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            exact Prod.ext rfl (Subtype.ext himg)
        rw [hprod, Finset.card_product]
        simp
      rw [hcard, Nat.cast_mul]
      simp [mC]
    have htrace1 : ∀ w : W,
        LinearMap.trace ℂ (Unit → ℂ) (permRep (1 : W →* Equiv.Perm Unit) w) = 1 := by
      intro w
      rw [trace_permRep]
      simp
    let Φ : (Unit → ℂ) →ₗ[ℂ] (γ → ℂ) :=
      { toFun := fun f _ => f ()
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hΦ_inj : Function.Injective Φ := by
      intro f g hfg
      obtain ⟨F₀, hF₀⟩ := h𝒜_nonempty
      ext u
      cases u
      exact congrFun hfg (true, ⟨F₀, hF₀⟩)
    have hΦ_eq : ∀ (w : W) (f : Unit → ℂ),
        Φ (permRep (1 : W →* Equiv.Perm Unit) w f) = permRep actγ w (Φ f) := by
      intro w f
      ext p
      rfl
    have hres := isHonestCharacter_sub_of_equivariant_inj
      (permRep (1 : W →* Equiv.Perm Unit)) (permRep actγ) Φ hΦ_inj hΦ_eq
    have hfun_eq : (fun w =>
        LinearMap.trace ℂ (γ → ℂ) (permRep actγ w) -
        LinearMap.trace ℂ (Unit → ℂ) (permRep (1 : W →* Equiv.Perm Unit) w)) =
      (fun w =>
        (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 *
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff 1 -
        (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (1 - 1) *
          (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff (1 + 1)) := by
      funext w
      rw [htraceγ w, htrace1 w, hval w]
    rwa [← hfun_eq]

end OMA_Arxiv260117314_H1

theorem OMA.solution : OMA.R_arxiv_2601_17314_R1.H1 := by
  intro W _ _ n M hE hH1 σ hσ
  rcases hH1 with hrk | hIndep
  · have hcases : M.eRank.toNat = 0 ∨ M.eRank.toNat = 1 ∨ M.eRank.toNat = 2 := by omega
    rcases hcases with hr0 | hr1 | hr2
    · have hEmpty : Set.univ \ M.closure ∅ = ∅ := by
        have heRk0 : M.eRank = 0 := by
          have hne : M.eRank ≠ ⊤ := by
            rw [← M.eRk_univ_eq]
            exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.toFinite Set.univ))
              (M.eRk_le_encard Set.univ)
          rw [← ENat.natCast_toNat hne, hr0]
          rfl
        have hloopy : M = Matroid.loopyOn M.E := Matroid.eRank_eq_zero_iff.mp heRk0
        have hcl : M.closure ∅ = Set.univ := by
          rw [hloopy, Matroid.loopyOn_closure_eq, hE]
        simp [hcl]
      have hIndep0 : M.Indep (Set.univ \ M.closure ∅) := by
        rw [hEmpty]
        exact M.empty_indep
      exact OMA_Arxiv260117314_H1.regime_boolean hE hIndep0 σ hσ
    · exact OMA_Arxiv260117314_H1.regime_rank_one hE hr1 σ hσ
    · exact OMA_Arxiv260117314_H1.regime_rank_two hE hr2 σ hσ
  · exact OMA_Arxiv260117314_H1.regime_boolean hE hIndep σ hσ
