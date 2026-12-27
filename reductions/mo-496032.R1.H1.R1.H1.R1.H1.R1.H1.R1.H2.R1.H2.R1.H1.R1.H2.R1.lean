import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter CategoryTheory AlgebraicTopology

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

private theorem support_nonzero {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f ν : S → E3} (hf : IsImmersion f) (hn : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0))
    {e : E3} (he : e ≠ 0) {a : S} (hs : (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a))) :
    inner ℝ e (ν a) ≠ 0 := by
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
  have hk0 : k ≠ 0 := by
    intro hz
    exact he (by simpa [hz] using hk'.symm)
  rw [← hk', real_inner_smul_left, real_inner_self_eq_norm_sq, (hn a).1, one_pow, mul_one]
  exact hk0


/-- The bounded side is open. Its closure is compact and has connected complement in the
one-point compactification. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] (f : S → E3),
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f →
    let U : Set E3 := {p | p ∉ range f ∧ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p)}
    IsOpen U ∧ IsCompact (closure U) ∧
      IsConnected (((↑) : E3 → OnePoint E3) '' closure U)ᶜ

/--
Use the Guillermou–Kashiwara–Schapira kernel for the lifted isotopy
(arXiv 1005.1517, Theorem 3.7 and Corollary 1.7). It carries the constant
sheaf on the closed initial bounded side to a sheaf on the final bounded side.
The immersed space-time front preserves the degree of the microlocal stalk.
An outward final conormal gives the extension by zero from the open bounded
side with cohomological shift one. The rank-one local system over the
two-element field is constant. Global cohomology in
degree two compares ordinary degree two with compactly supported degree three.
Over the field, dualizing the finite-dimensional groups gives the comparison
in singular homology. The positive-degree reduced group of the one-point
compactification computes the compactly supported group.
-/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F ν : ℝ → S → E3), SmoothFamily F →
    (∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t)) →
    ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) →
    (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fun x => (F t x, ν t x))) →
    Function.Injective (F 0) → Function.Injective (F 1) →
    OrdConnected ({t | ¬ Function.Injective (F t)} ∩ Icc 0 1) →
    ∀ (e : E3), e ≠ 0 → ∀ a b : S,
      (∀ x, inner ℝ e (F 0 x) ≤ inner ℝ e (F 0 a)) →
      (∀ x, inner ℝ e (F 1 x) ≤ inner ℝ e (F 1 b)) →
      inner ℝ e (ν 0 a) < 0 → 0 < inner ℝ e (ν 1 b) →
      let U (A : Set E3) : Set E3 :=
        {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}
      let hom (n : ℕ) (X : TopCat.{0}) :=
        ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ZMod 2))).obj X
      Nonempty (hom 2 (TopCat.of (closure (U (range (F 0))))) ≅
        hom 3 (TopCat.of (OnePoint (U (range (F 1))))))

/-- Alexander duality gives vanishing for the closed side with connected
exterior. Jordan–Brouwer separation gives the nonempty bounded component. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f : S → E3), IsImmersion f → Function.Injective f →
    let U : Set E3 := {p | p ∉ range f ∧ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p)}
    IsCompact (closure U) → IsConnected (((↑) : E3 → OnePoint E3) '' closure U)ᶜ →
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (closure U))) ∧ U.Nonempty

/-- The compactification of a nonempty open set contains the top homology
of the ambient sphere as a direct summand, by collapsing outside a ball. -/
def H4 : Prop :=
  ∀ (U : Set E3), IsOpen U → U.Nonempty →
    ¬ Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (OnePoint U)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro geometry compare vanish fundamental S _ _ _ _ _ _ _ F ν smooth imm cont unit lift
    inj0 inj1 single e he a b ha hb
  let boundedSide (A : Set E3) : Set E3 :=
    {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}
  let homology (n : ℕ) (X : Type) [TopologicalSpace X] :=
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hn0 := support_nonzero (imm 0 h0) (unit 0 h0) he ha
  have hn1 := support_nonzero (imm 1 h1) (unit 1 h1) he hb
  obtain ⟨_, hcompact, hconnected⟩ := geometry S (F 0) (imm 0 h0).1
  obtain ⟨hopen, hcompact1, hconnected1⟩ := geometry S (F 1) (imm 1 h1).1
  have hne := (vanish S (F 1) (imm 1 h1) inj1 hcompact1 hconnected1).2
  have noIso : ¬ Nonempty (homology 2 (closure (boundedSide (range (F 0)))) ≅
      homology 3 (OnePoint (boundedSide (range (F 1))))) := by
    rintro ⟨i⟩
    have hz := (vanish S (F 0) (imm 0 h0) inj0 hcompact hconnected).1
    exact fundamental (boundedSide (range (F 1))) hopen hne (hz.of_iso i.symm)
  constructor
  · intro hpos0
    by_contra hpos1
    let μ (t : ℝ) (x : S) := -ν t x
    have hμ : ContinuousOn (fun p : ℝ × S => μ p.1 p.2) (Icc 0 1 ×ˢ univ) := cont.neg
    have hunit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : S) :
        ‖μ t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
          inner ℝ (μ t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0 := by
      obtain ⟨hlen, horth⟩ := unit t ht x
      exact ⟨by simpa only [μ, norm_neg] using hlen,
        fun v => by
          let w : E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v
          change inner ℝ (-ν t x) w = 0
          have hw : inner ℝ (ν t x) w = 0 := horth v
          rw [inner_neg_left, hw, neg_zero]⟩
    have hlift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        Function.Injective (fun x => (F t x, μ t x)) := by
      intro x y h
      have hf : F t x = F t y := congrArg Prod.fst h
      have hm : -ν t x = -ν t y := congrArg Prod.snd h
      exact lift t ht (Prod.ext hf (neg_injective hm))
    have hm0 : inner ℝ e (μ 0 a) < 0 := by simpa only [μ, inner_neg_right, neg_lt_zero] using hpos0
    have hm1 : 0 < inner ℝ e (μ 1 b) := by
      rw [show μ 1 b = -ν 1 b from rfl, inner_neg_right, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hpos1) hn1
    exact noIso (compare S F μ smooth imm hμ hunit hlift inj0 inj1 single e he a b ha hb hm0 hm1)
  · intro hpos1
    by_contra hpos0
    have hneg0 := lt_of_le_of_ne (le_of_not_gt hpos0) hn0
    exact noIso (compare S F ν smooth imm cont unit lift inj0 inj1 single e he a b ha hb hneg0 hpos1)

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
