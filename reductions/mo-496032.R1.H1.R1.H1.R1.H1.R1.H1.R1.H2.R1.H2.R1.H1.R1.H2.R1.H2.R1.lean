import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter CategoryTheory AlgebraicTopology

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem support_parallel {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f ν : S → E3} (hf : IsImmersion f) (hn : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0))
    {e : E3} {a : S} (hs : (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a))) :
    ∃ k : ℝ, k • ν a = e ∧ inner ℝ e (ν a) = k := by
  let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f a
  let c := extChartAt (𝓘(ℝ, E2)) a
  have hchart : HasFDerivAt (fun z => f (c.symm z)) D (c a) := by
    have h := (hf.1.mdifferentiable (by simp) a).hasMFDerivAt.2
    change HasFDerivWithinAt
      (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) a f) D (range (𝓘(ℝ, E2))) (c a) at h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  have hmax : IsLocalMax (fun z => inner ℝ e (f (c.symm z))) (c a) := by
    have heq : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
    have hm : IsMaxOn (fun z => inner ℝ e (f (c.symm z))) univ (c a) :=
      isMaxOn_univ_iff.mpr (fun z => by simpa only [heq] using hs (c.symm z))
    exact hm.isLocalMax univ_mem
  have hD : (innerSL ℝ e).comp D = 0 :=
    ((innerSL ℝ e).hasFDerivAt.comp (c a) hchart).fderiv.symm.trans hmax.fderiv_eq_zero
  let V : Submodule ℝ E3 := D.toLinearMap.range
  have hdim := V.finrank_add_finrank_orthogonal
  have hV : Module.finrank ℝ V = 2 := by
    change Module.finrank ℝ D.toLinearMap.range = 2
    rw [LinearMap.finrank_range_of_inj (show Function.Injective D from hf.2 a),
      finrank_euclideanSpace_fin]
  rw [hV, finrank_euclideanSpace_fin] at hdim
  have hdim' : Module.finrank ℝ Vᗮ = 1 := by omega
  have hν : ν a ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    exact (hn a).2 v)
  have he' : e ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hD v)
  have hn0 : (⟨ν a, hν⟩ : Vᗮ) ≠ 0 := by
    intro h
    have hc : ν a = 0 := congrArg Subtype.val h
    simpa [hc] using (hn a).1
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) ⟨ν a, hν⟩ hn0).mp
    hdim' ⟨e, he'⟩
  have hk' : k • ν a = e := congrArg Subtype.val hk
  refine ⟨k, hk', ?_⟩
  rw [← hk', real_inner_smul_left, real_inner_self_eq_norm_sq, (hn a).1, one_pow, mul_one]

-- Use a fixed spatial chart near each point of the time strip.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SmoothFamily F →
    (∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t)) →
    ∀ p : ℝ × S, p ∈ Icc 0 1 ×ˢ univ →
    ∃ A : ℝ × S → E2 →L[ℝ] E3,
      ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E2 →L[ℝ] E3)) ∞ A
        (Icc 0 1 ×ˢ univ) p ∧
      ∀ᶠ q in 𝓝[Icc 0 1 ×ˢ univ] p, Function.Injective (A q) ∧
        ∀ v, A q v ∈ (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F q.1) q.2).toLinearMap.range

-- The local continuous sign selects one of the two smooth unit normals.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S]
    (ν : ℝ × S → E3) (p : ℝ × S) (K : Set (ℝ × S)), p ∈ K →
    ∀ A : ℝ × S → E2 →L[ℝ] E3,
      ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E2 →L[ℝ] E3)) ∞ A K p →
      ContinuousWithinAt ν K p →
      (∀ᶠ q in 𝓝[K] p, Function.Injective (A q) ∧ ‖ν q‖ = 1 ∧
        ∀ v, inner ℝ (ν q) (A q v) = 0) →
      ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ ν K p

-- Take the positive cone on the jointly embedded unit conormal. Extend its
-- deformation by Guillermou, Kashiwara and Schapira, arXiv:1005.1517,
-- Proposition A.5. Theorem 3.7 and Corollary 1.7 give sheaf continuation
-- with invariant global cohomology. The immersed front preserves the
-- microlocal stalk degree along each branch of this cone.
-- In the local coordinate with conormal +dx, the closed half-space x ≥ 0
-- gives degree zero. The open half-space x < 0 gives degree one, so the
-- final extension by zero needs shift [1]. The exterior stalks vanish by
-- compact support, and the interior rank-one system over ZMod 2 is constant.
-- Identify the compactification with the closed final side modulo its
-- boundary, and dualize the degree-two and degree-three cohomology groups.
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F ν : ℝ → S → E3),
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ (fun p : ℝ × S => F p.1 p.2) →
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ (fun p : ℝ × S => ν p.1 p.2) →
    (∀ t ≤ 0, F t = F 0 ∧ ν t = ν 0) → (∀ t ≥ 1, F t = F 1 ∧ ν t = ν 1) →
    (∀ t, IsImmersion (F t)) →
    (∀ t, ∀ x, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) →
    Topology.IsClosedEmbedding (fun p : ℝ × S => (p.1, F p.1 p.2, ν p.1 p.2)) →
    Function.Injective (F 0) → Function.Injective (F 1) →
    (∃ a : S, ∀ x, inner ℝ (ν 0 a) (F 0 a) ≤ inner ℝ (ν 0 a) (F 0 x)) →
    (∃ b : S, ∀ x, inner ℝ (ν 1 b) (F 1 x) ≤ inner ℝ (ν 1 b) (F 1 b)) →
    ∀ f g : S → E3, F 0 = f → F 1 = g →
    let U (A : Set E3) : Set E3 :=
      {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}
    let hom (n : ℕ) (X : TopCat.{0}) :=
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X
    Nonempty (hom 2 (TopCat.of (closure (U (range f)))) ≅
      hom 3 (TopCat.of (OnePoint (U (range g)))))

theorem main : H1 → H2 → H3 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro frame normal compare S _ _ _ _ _ _ _ F ν smooth imm cont unit lift
    inj₀ inj₁ _ e _ a b ha hb hneg hpos
  have hn : SmoothFamily ν := by
    intro p hp
    obtain ⟨A, hA, hrange⟩ := frame S F smooth imm p hp
    refine normal S (fun q => ν q.1 q.2) p _ hp A hA (cont p hp) ?_
    filter_upwards [hrange, self_mem_nhdsWithin (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set S)) (a := p)]
      with q hq htime
    refine ⟨hq.1, (unit q.1 htime.1 q.2).1, fun v => ?_⟩
    obtain ⟨w, hw⟩ := hq.2 v
    rw [← hw]
    exact (unit q.1 htime.1 q.2).2 w
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := by simp
  obtain ⟨k, hk, hk'⟩ := support_parallel (imm 0 h₀) (unit 0 h₀) ha
  obtain ⟨l, hl, hl'⟩ := support_parallel (imm 1 h₁) (unit 1 h₁) hb
  rw [hk'] at hneg
  rw [hl'] at hpos
  have inward : ∃ a : S, ∀ x, inner ℝ (ν 0 a) (F 0 a) ≤ inner ℝ (ν 0 a) (F 0 x) := by
    refine ⟨a, fun x => ?_⟩
    have hx := ha x
    rw [← hk, real_inner_smul_left, real_inner_smul_left] at hx
    exact (mul_le_mul_left_of_neg hneg).mp hx
  have outward : ∃ b : S, ∀ x, inner ℝ (ν 1 b) (F 1 x) ≤ inner ℝ (ν 1 b) (F 1 b) := by
    refine ⟨b, fun x => ?_⟩
    have hx := hb x
    rw [← hl, real_inner_smul_left, real_inner_smul_left] at hx
    exact le_of_mul_le_mul_left hx hpos
  let ρ := Real.smoothTransition
  have hr (t : ℝ) : ρ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ht : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞
      (fun p : ℝ × S => (ρ p.1, p.2)) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hm (p : ℝ × S) : (ρ p.1, p.2) ∈ Icc 0 1 ×ˢ (univ : Set S) :=
    ⟨hr p.1, mem_univ _⟩
  have sF := smooth.comp_contMDiff ht hm
  have sν := hn.comp_contMDiff ht hm
  have hleft (t : ℝ) (ht₀ : t ≤ 0) :
      F (ρ t) = F (ρ 0) ∧ ν (ρ t) = ν (ρ 0) := by
    simp [ρ, Real.smoothTransition.zero_of_nonpos ht₀]
  have hright (t : ℝ) (ht₁ : 1 ≤ t) :
      F (ρ t) = F (ρ 1) ∧ ν (ρ t) = ν (ρ 1) := by
    simp [ρ, Real.smoothTransition.one_of_one_le ht₁]
  let L : ℝ × S → ℝ × E3 × E3 := fun p => (p.1, F (ρ p.1) p.2, ν (ρ p.1) p.2)
  have hL : Continuous L := continuous_fst.prodMk (sF.continuous.prodMk sν.continuous)
  have hprop : IsProperMap ((Prod.fst : ℝ × (E3 × E3) → ℝ) ∘ L) :=
    isProperMap_fst_of_compactSpace
  have hproper := isProperMap_of_comp_of_t2 hL continuous_fst hprop
  have hinj : Function.Injective L := by
    rintro ⟨t, x⟩ ⟨u, y⟩ heq
    have ht' : t = u := congrArg Prod.fst heq
    subst u
    have hxy : x = y := lift (ρ t) (hr t) (congrArg Prod.snd heq)
    exact Prod.ext rfl hxy
  have hjoint := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hL hinj hproper.isClosedMap
  have hcompare := compare S (fun t => F (ρ t)) (fun t => ν (ρ t)) sF sν hleft hright
    (fun t => imm (ρ t) (hr t)) (fun t => unit (ρ t) (hr t)) hjoint
  exact hcompare (by simpa [ρ] using inj₀) (by simpa [ρ] using inj₁)
    (by simpa [ρ] using inward) (by simpa [ρ] using outward) (F 0) (F 1)
    (by simp [ρ]) (by simp [ρ])

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
