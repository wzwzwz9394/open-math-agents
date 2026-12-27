import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Filter

noncomputable section

/-- The ambient cyclic trace representation of the bounded operator sequence quotient. -/
def H1 : Prop :=
  ∀ (E U : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (ω : Ultrafilter ℕ),
    (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U) (c : O → Q), (∀ a n, c a n = a) →
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) →
    ∀ (P R : StarSubalgebra ℂ O) (Ω : E) (u : Q),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → R ≤ P →
    Set.centralizer (Set.centralizer (P : Set O)) = P →
    Set.centralizer (Set.centralizer (R : Set O)) = R →
    (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B),
    let T := B →L[ℂ] B
    ∃ (M D A : StarSubalgebra ℂ T) (V : E →ₗᵢ[ℂ] B) (W : B →ₗᵢ[ℂ] U)
      (π : P ≃⋆ₐ[ℂ] A) (σ : R ≃⋆ₐ[ℂ] D),
    let p := fun (a : Q) (b : T) => ∀ ξ, ρ a (W ξ) = W (b ξ)
    (∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
    Dense {ξ | ∃ x ∈ M, ξ = x (V Ω)} ∧ Set.centralizer (Set.centralizer (M : Set T)) = M ∧
    A ≤ M ∧ D ≤ M ∧ Set.centralizer (Set.centralizer (A : Set T)) = A ∧
    (∀ ξ, W (V ξ) = J ξ) ∧ (∀ (x : P) ξ, (π x).1 (V ξ) = V (x.1 ξ)) ∧
    (∀ x : P, p (c x.1) (π x).1) ∧
    (∀ x : R, p (u * c x.1 * star u) (σ x).1) ∧
    (∀ s : Set R, Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = R →
      Set.centralizer (Set.centralizer ((fun x => (σ x).1) '' s : Set T)) = D) ∧
    ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ a : Q, (∀ n, a n ∈ P ∧ ‖a n‖ ≤ ‖x‖ + ε) ∧
      p a x ∧ p (star a) (star x)

/-- Restriction of a tracial algebra to the cyclic subspace of a von Neumann subalgebra. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
    let O := E →L[ℂ] E
    ∀ (M L : StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ M, ξ = x Ω} →
    Set.centralizer (Set.centralizer (M : Set O)) = M →
    Set.centralizer (Set.centralizer (L : Set O)) = L → L ≤ M →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B)
      (W : B →ₗᵢ[ℂ] E) (ζ : B) (g : L →⋆ₐ[ℂ] (B →L[ℂ] B)),
    W ζ = Ω ∧ (∀ a, ‖g a‖ = ‖a‖) ∧ (∀ a ξ, a.1 (W ξ) = W (g a ξ)) ∧
    DenseRange (fun a : L => g a ζ) ∧
    ∀ (N : StarSubalgebra ℂ O) (hNL : N ≤ L) (s : Set N),
      Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = N →
      Set.centralizer (Set.centralizer ((fun x : N => g ⟨x.1, hNL x.2⟩) '' s)) =
        Set.range (fun x : N => g ⟨x.1, hNL x.2⟩)

theorem main : H1 → H2 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 E U _ _ _ _ _ _ ω hω
  dsimp only
  intro ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hR hu
  obtain ⟨K, _, _, _, M, D₀, A₀, V₀, W₀, π₀, σ₀, htr₀, hcyc₀, hM, hAM, hDM,
    hA₀, hWV₀, hπV, hπ₀, hσ₀, hnormal₀, hMP⟩ :=
    h1 E U ω hω ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hR hu
  let O := K →L[ℂ] K
  let s : Set O := (D₀ : Set O) ∪ A₀
  have hstar : star s ⊆ s := by
    intro x hx
    change star x ∈ s at hx
    rcases hx with hx | hx
    · apply Or.inl
      change x ∈ D₀
      rw [← star_star x]
      exact star_mem hx
    · apply Or.inr
      change x ∈ A₀
      rw [← star_star x]
      exact star_mem hx
  let L₀ := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ s : Set O)
  have hLs : (L₀ : Set O) = Set.centralizer (Set.centralizer s) := by
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.mpr hstar]
  have hL₀ : Set.centralizer (Set.centralizer (L₀ : Set O)) = L₀ := by
    rw [hLs, Set.centralizer_centralizer_centralizer]
  have hAL : A₀ ≤ L₀ := by
    intro x hx
    change x ∈ (L₀ : Set O)
    rw [hLs]
    exact Set.subset_centralizer_centralizer (Or.inr hx)
  have hDL : D₀ ≤ L₀ := by
    intro x hx
    change x ∈ (L₀ : Set O)
    rw [hLs]
    exact Set.subset_centralizer_centralizer (Or.inl hx)
  have hLM : L₀ ≤ M := by
    change (L₀ : Set O) ⊆ M
    rw [hLs, ← hM]
    exact Set.centralizer_subset (Set.centralizer_subset (Set.union_subset hDM hAM))
  have hD₀ : Set.centralizer (Set.centralizer (D₀ : Set O)) = D₀ := by
    have ha : Subtype.val '' (Set.univ : Set R) = (R : Set (E →L[ℂ] E)) := by
      rw [Set.image_univ]
      exact Subtype.range_coe_subtype
    have hb : (fun x : R => (σ₀ x).1) '' (Set.univ : Set R) = (D₀ : Set O) := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (σ₀ y).2
      · intro hx
        exact ⟨σ₀.symm ⟨x, hx⟩, Set.mem_univ _, congrArg Subtype.val (σ₀.apply_symm_apply _)⟩
    have hh := hnormal₀ Set.univ (by rwa [ha])
    rwa [hb] at hh
  have hΩ₀ : ‖V₀ Ω‖ = 1 := by rw [V₀.norm_map, hΩ]
  obtain ⟨B, _, _, _, W₁, ζ, g, hζ, hgn, hact, hcyc', hnormal⟩ :=
    h2 K M L₀ (V₀ Ω) hΩ₀ htr₀ hcyc₀ hM hL₀ hLM
  have hg : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hgn (x - y), map_sub, h, sub_self, norm_zero]
  let incl := fun (N : StarSubalgebra ℂ O) (hN : N ≤ L₀) => N.subtype.codRestrict L₀ (fun x => hN x.2)
  let gA := g.comp (incl A₀ hAL)
  let gD := g.comp (incl D₀ hDL)
  let A := gA.range
  let D := gD.range
  let L := g.range
  let πmap := gA.comp π₀.toStarAlgHom
  let σmap := gD.comp σ₀.toStarAlgHom
  have hπinj : Function.Injective πmap := fun _ _ h =>
    π₀.injective (Subtype.ext (congrArg (fun a : L₀ => (a : O)) (hg h)))
  have hσinj : Function.Injective σmap := fun _ _ h =>
    σ₀.injective (Subtype.ext (congrArg (fun a : L₀ => (a : O)) (hg h)))
  have hπmem (x : P) : πmap x ∈ A := ⟨π₀ x, rfl⟩
  have hσmem (x : R) : σmap x ∈ D := ⟨σ₀ x, rfl⟩
  let π' := πmap.codRestrict A hπmem
  let σ' := σmap.codRestrict D hσmem
  have hπsurj : Function.Surjective π' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨π₀.symm x, Subtype.ext (congrArg gA (π₀.apply_symm_apply x))⟩
  have hσsurj : Function.Surjective σ' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨σ₀.symm x, Subtype.ext (congrArg gD (σ₀.apply_symm_apply x))⟩
  let π := StarAlgEquiv.ofBijective π' ⟨fun _ _ h => hπinj (congrArg Subtype.val h), hπsurj⟩
  let σ := StarAlgEquiv.ofBijective σ' ⟨fun _ _ h => hσinj (congrArg Subtype.val h), hσsurj⟩
  have hVL (x : P) : W₁ (πmap x ζ) = V₀ (x.1 Ω) := by
    change W₁ (g (incl A₀ hAL (π₀ x)) ζ) = V₀ (x.1 Ω)
    rw [← hact, hζ]
    exact hπV x Ω
  have hVr (ξ : E) : V₀ ξ ∈ Set.range W₁ := by
    have hclosed := W₁.isometry.isUniformInducing.isComplete_range.isClosed
    have hclosed' : IsClosed (V₀ ⁻¹' Set.range W₁) := hclosed.preimage V₀.isometry.continuous
    have hsub : {ξ | ∃ x ∈ P, ξ = x Ω} ⊆ V₀ ⁻¹' Set.range W₁ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨πmap ⟨x, hx⟩ ζ, hVL ⟨x, hx⟩⟩
    exact (hclosed'.closure_subset_iff.mpr hsub) (hcyc ξ)
  let V₁ : E →ₗᵢ[ℂ] LinearMap.range W₁.toLinearMap :=
    { toLinearMap := V₀.toLinearMap.codRestrict _ hVr
      norm_map' := V₀.norm_map }
  let V := W₁.equivRange.symm.toLinearIsometry.comp V₁
  have hV (ξ : E) : W₁ (V ξ) = V₀ ξ :=
    congrArg Subtype.val (W₁.equivRange.apply_symm_apply (V₁ ξ))
  have hVζ : V Ω = ζ := W₁.injective ((hV Ω).trans hζ.symm)
  let W := W₀.comp W₁
  have hWA (x : A₀) (ξ : B) : x.1 (W₁ ξ) = W₁ (gA x ξ) := hact (incl A₀ hAL x) ξ
  have hWD (x : D₀) (ξ : B) : x.1 (W₁ ξ) = W₁ (gD x ξ) := hact (incl D₀ hDL x) ξ
  refine ⟨B, ‹_›, ‹_›, ‹_›, L, D, A, V, W, π, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⟪(g x * g y) (V Ω), V Ω⟫_ℂ = ⟪(g y * g x) (V Ω), V Ω⟫_ℂ
    rw [← map_mul, ← map_mul]
    rw [← W₁.inner_map_map, ← W₁.inner_map_map, ← hact, ← hact, hV]
    exact htr₀ _ (hLM x.2) _ (hLM y.2)
  · rw [hVζ]
    apply Dense.mono _ hcyc'
    rintro ξ ⟨a, ha⟩
    exact ⟨g a, ⟨a, rfl⟩, ha.symm⟩
  · let t : Set L₀ := {x | x.1 ∈ s}
    have ht : Subtype.val '' t = s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        rcases hx with hx | hx
        · exact ⟨⟨x, hDL hx⟩, Or.inl hx, rfl⟩
        · exact ⟨⟨x, hAL hx⟩, Or.inr hx, rfl⟩
    have hgt : g '' t = (D : Set (B →L[ℂ] B)) ∪ A := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hy | hy
        · exact Or.inl ⟨⟨y.1, hy⟩, rfl⟩
        · exact Or.inr ⟨⟨y.1, hy⟩, rfl⟩
      · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
        · exact ⟨incl D₀ hDL y, Or.inl y.2, rfl⟩
        · exact ⟨incl A₀ hAL y, Or.inr y.2, rfl⟩
    have hh := hnormal L₀ le_rfl t (by rw [ht, hLs])
    change Set.centralizer (Set.centralizer (g '' t)) = (L : Set (B →L[ℂ] B)) at hh
    rwa [hgt] at hh
  · have hs : Subtype.val '' (Set.univ : Set A₀) = (A₀ : Set O) := by
      rw [Set.image_univ]
      exact Subtype.range_coe_subtype
    have hh := hnormal A₀ hAL Set.univ (by rwa [hs])
    rw [Set.image_univ] at hh
    exact hh
  · intro ξ
    exact (congrArg W₀ (hV ξ)).trans (hWV₀ ξ)
  · intro x ξ
    change ρ (c x.1) (W₀ (W₁ ξ)) = W₀ (W₁ (gA (π₀ x) ξ))
    rw [hπ₀, hWA]
  · intro x ξ
    change ρ (u * c x.1 * star u) (W₀ (W₁ ξ)) = W₀ (W₁ (gD (σ₀ x) ξ))
    rw [hσ₀, hWD]
  · intro t ht
    let t' : Set D₀ := σ₀ '' t
    have ht' : Subtype.val '' t' = (fun x : R => (σ₀ x).1) '' t := by
      rw [Set.image_image]
    have hh := hnormal D₀ hDL t' (by rw [ht', hnormal₀ t ht])
    change Set.centralizer (Set.centralizer (gD '' t')) = (D : Set (B →L[ℂ] B)) at hh
    rwa [Set.image_image] at hh
  · rintro _ ⟨x, rfl⟩ ε hε
    have hn : ‖x.1‖ = ‖g x‖ := by
      exact (hgn x).symm
    obtain ⟨a, ha, ha₁, ha₂⟩ := hMP x.1 (hLM x.2) ε hε
    refine ⟨a, fun n => ⟨(ha n).1, hn ▸ (ha n).2⟩, ?_, ?_⟩
    · intro ξ
      change ρ a (W₀ (W₁ ξ)) = W₀ (W₁ (g x ξ))
      rw [ha₁, hact]
    · intro ξ
      change ρ (star a) (W₀ (W₁ ξ)) = W₀ (W₁ (star (g x) ξ))
      rw [ha₂, ← map_star]
      exact congrArg W₀ (hact (star x) ξ)

end

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
