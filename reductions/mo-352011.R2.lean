import OMAStatements.S_mo_352011

/-!
# Reduction R2 for MathOverflow 352011 (ZFC counterexample to Naimark's problem)

Splits `mo-352011` into the two core components of Ryotaro Tanaka's ZFC
counterexample (`arXiv:2609.26930`, Lean 4 formalization in
`r-tanaka-math/mathlib-annex`, Apache-2.0):

* `H1`: Existence of an infinite-dimensional simple unital C*-algebra `B`
  with a pure state `φ₀` excised by a decreasing sequence of projections
  `p : ℕ → B` and approximately-inner pure-state homogeneity (proved by the
  CAR algebra `M_{2^∞}` in `mo-352011.R2.H1`).
* `H2`: From any such `B`, the atomic shell construction produces a
  non-separable simple unital C*-algebra `A` admitting an irreducible
  representation and having all irreducible representations unitarily
  equivalent (proved in `mo-352011.R2.H2`).
-/

namespace OMA.R_mo_352011_R2

open scoped ComplexOrder

def H1 : Prop :=
  ∃ (B : Type) (_ : CStarAlgebra B),
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ¬ FiniteDimensional ℂ B ∧
    (∀ I : TwoSidedIdeal B, IsClosed (I : Set B) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (φ₀ : B →L[ℂ] ℂ) (p : ℕ → B),
      φ₀ ∈ ({φ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1}).extremePoints ℝ ∧
      p 0 = 1 ∧ (∀ n : ℕ, IsStarProjection (p n)) ∧ (∀ n : ℕ, p (n + 1) ≤ p n) ∧
      (∀ n : ℕ, φ₀ (p n) = 1) ∧
      ∀ b : B, Filter.Tendsto (fun n => ‖p n * b * p n - φ₀ b • p n‖) Filter.atTop (nhds 0)) ∧
    ∀ (φ ψ : B →L[ℂ] ℂ),
      φ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ψ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ∃ α : B ≃⋆ₐ[ℂ] B, (∀ a : B, φ (α a) = ψ a) ∧
        ∀ (F : Finset B) (ε : ℝ), 0 < ε →
          ∃ v : unitary B, ∀ a ∈ F, ‖α a - (v : B) * a * star (v : B)‖ < ε

def H2 : Prop :=
  (∃ (B : Type) (_ : CStarAlgebra B),
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ¬ FiniteDimensional ℂ B ∧
    (∀ I : TwoSidedIdeal B, IsClosed (I : Set B) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (φ₀ : B →L[ℂ] ℂ) (p : ℕ → B),
      φ₀ ∈ ({φ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1}).extremePoints ℝ ∧
      p 0 = 1 ∧ (∀ n : ℕ, IsStarProjection (p n)) ∧ (∀ n : ℕ, p (n + 1) ≤ p n) ∧
      (∀ n : ℕ, φ₀ (p n) = 1) ∧
      ∀ b : B, Filter.Tendsto (fun n => ‖p n * b * p n - φ₀ b • p n‖) Filter.atTop (nhds 0)) ∧
    ∀ (φ ψ : B →L[ℂ] ℂ),
      φ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ψ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ∃ α : B ≃⋆ₐ[ℂ] B, (∀ a : B, φ (α a) = ψ a) ∧
        ∀ (F : Finset B) (ε : ℝ), 0 < ε →
          ∃ v : unitary B, ∀ a ∈ F, ‖α a - (v : B) * a * star (v : B)‖ < ε) →
  ∃ (A : Type) (_ : CStarAlgebra A),
    ¬ TopologicalSpace.SeparableSpace A ∧
    (∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      (∃ a : A, π a ≠ 0) ∧
      ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤) ∧
    ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
      ((∃ a : A, π₁ a ≠ 0) ∧
        ∀ K : Submodule ℂ H₁, IsClosed (K : Set H₁) → (∀ a, ∀ x ∈ K, π₁ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
      ((∃ a : A, π₂ a ≠ 0) ∧
        ∀ K : Submodule ℂ H₂, IsClosed (K : Set H₂) → (∀ a, ∀ x ∈ K, π₂ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x)

lemma not_isPostliminal_of_simple_nonsep
    (A : Type) [CStarAlgebra A]
    (hnonsep : ¬ TopologicalSpace.SeparableSpace A)
    (hsimple : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hirr : OMA.S_mo_352011.IsIrreducible π) :
    ¬ OMA.S_mo_352011.IsPostliminal A := by
  intro hpost
  have hnt : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnonsep inferInstance
  have hbot_ne_top : (⊥ : TwoSidedIdeal A) ≠ ⊤ := bot_ne_top
  have hbot_closed : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
    simp [TwoSidedIdeal.coe_bot]
  obtain ⟨I, hIclosed, hbot_lt_I, hIcomp⟩ := hpost ⊥ hbot_closed hbot_ne_top
  have hItop : I = ⊤ := (hsimple I hIclosed).resolve_left (ne_of_gt hbot_lt_I)
  have h1_mem : (1 : A) ∈ I := by rw [hItop]; trivial
  have hcomp1 : IsCompactOperator (π 1) :=
    hIcomp H π hirr (fun a ha => by
      have ha0 : a = 0 := by simpa [TwoSidedIdeal.mem_bot] using ha
      simp [ha0]) 1 h1_mem
  have hpi1_eq_id : π 1 = ContinuousLinearMap.id ℂ H := by
    have hker_inv : ∀ a : A, ∀ x ∈ LinearMap.ker (π 1).toLinearMap,
        π a x ∈ LinearMap.ker (π 1).toLinearMap := by
      intro a x hx
      change π 1 (π a x) = 0
      have : π 1 * π a = π a * π 1 := by
        rw [← map_mul, ← map_mul, one_mul, mul_one]
      have hx' : π 1 x = 0 := hx
      calc
        π 1 (π a x) = (π 1 * π a) x := rfl
        _ = (π a * π 1) x := by rw [this]
        _ = π a (π 1 x) := rfl
        _ = π a 0 := by rw [hx']
        _ = 0 := map_zero _
    have hker_closed : IsClosed (LinearMap.ker (π 1).toLinearMap : Set H) :=
      isClosed_eq (π 1).continuous continuous_const
    rcases hirr.2 (LinearMap.ker (π 1).toLinearMap) hker_closed hker_inv with hbot | htop
    · apply ContinuousLinearMap.ext
      intro x
      have hx : π 1 x - x ∈ LinearMap.ker (π 1).toLinearMap := by
        change π 1 (π 1 x - x) = 0
        rw [map_sub]
        have hid : π 1 * π 1 = π 1 := by rw [← map_mul, mul_one]
        change (π 1 * π 1) x - π 1 x = 0
        rw [hid, sub_self]
      rw [hbot] at hx
      exact sub_eq_zero.mp hx
    · obtain ⟨a, ha⟩ := hirr.1
      exfalso
      apply ha
      apply ContinuousLinearMap.ext
      intro x
      have h1a : π 1 (π a x) = 0 := by
        have hm : π a x ∈ LinearMap.ker (π 1).toLinearMap := by rw [htop]; trivial
        exact hm
      have heq : π 1 (π a x) = π a x := by
        change (π 1 * π a) x = π a x
        rw [← map_mul, one_mul]
      exact heq.symm.trans h1a
  have hcomp_id : IsCompactOperator (ContinuousLinearMap.id ℂ H) := by
    rw [← hpi1_eq_id]; exact hcomp1
  have hfinH : FiniteDimensional ℂ H := by
    obtain ⟨K, hKcomp, hKnhds⟩ := hcomp_id
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hKnhds
    have hcb : Metric.closedBall (0 : H) (r / 2) ⊆ K := fun x hx =>
      hrsub (by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr))
    exact FiniteDimensional.of_isCompact_closedBall ℂ (half_pos hr)
      (hKcomp.of_isClosed_subset Metric.isClosed_closedBall hcb)
  let πu : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := π
      map_one' := hpi1_eq_id
      map_mul' := map_mul π
      map_zero' := map_zero π
      map_add' := map_add π
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hpi1_eq_id]
        rfl
      map_star' := map_star π }
  have hker_closed : IsClosed ((TwoSidedIdeal.ker πu.toRingHom) : Set A) := by
    have hcont : Continuous πu :=
      (AddMonoidHomClass.continuous_of_bound πu.toLinearMap 1 fun a => by
        change ‖π a‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le π a)
    have hset : ((TwoSidedIdeal.ker πu.toRingHom) : Set A) = {a : A | πu a = 0} := by
      ext a; exact TwoSidedIdeal.mem_ker πu.toRingHom
    rw [hset]
    exact isClosed_eq hcont continuous_const
  have hker_ne_top : TwoSidedIdeal.ker πu.toRingHom ≠ ⊤ := by
    intro htop
    obtain ⟨a, ha⟩ := hirr.1
    have hmem : a ∈ TwoSidedIdeal.ker πu.toRingHom := by rw [htop]; trivial
    exact ha ((TwoSidedIdeal.mem_ker πu.toRingHom).mp hmem)
  have hker_bot : TwoSidedIdeal.ker πu.toRingHom = ⊥ :=
    (hsimple _ hker_closed).resolve_right hker_ne_top
  have hinj : Function.Injective πu.toLinearMap := by
    intro a b hab
    have hmem : a - b ∈ TwoSidedIdeal.ker πu.toRingHom := by
      rw [TwoSidedIdeal.mem_ker πu.toRingHom]
      change πu (a - b) = 0
      rw [map_sub, show πu a = πu b from hab, sub_self]
    rw [hker_bot] at hmem
    exact sub_eq_zero.mp (by simpa [TwoSidedIdeal.mem_bot] using hmem)
  have hfinA : FiniteDimensional ℂ A :=
    FiniteDimensional.of_injective πu.toLinearMap hinj
  exact hnonsep inferInstance

theorem main : H1 → H2 → type_of% @OMA.S_mo_352011.main := by
  intro h1 h2
  obtain ⟨A, hA, hnonsep, hsimple, ⟨H, hH1, hH2, hH3, π, hirr⟩, hunique⟩ := h2 h1
  refine ⟨A, inferInstance, hnonsep,
    not_isPostliminal_of_simple_nonsep A hnonsep hsimple H π hirr, ?_⟩
  intro H₁ _ _ _ H₂ _ _ _ π₁ π₂ h1irr h2irr _
  exact hunique H₁ H₂ π₁ π₂ h1irr h2irr

end OMA.R_mo_352011_R2
