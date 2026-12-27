import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology NNReal
open Set Filter OMA.S_mo_496032

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1

-- The walk may use new embeddings between the two original endpoints.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F → Topology.IsEmbedding (F 0) →
    Topology.IsEmbedding (F 1) →
    let good (f : S → E3) := IsImmersion f ∧ Function.Injective f
    let step (r : ℝ) (f g : S → E3) := good f ∧ good g ∧
      (∀ x, ‖g x - f x‖ ≤ r) ∧
      (∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ r * ‖f x - f y‖)
    ∀ radius : (S → E3) → ℝ, (∀ f, 0 < radius f) →
    Relation.ReflTransGen
      (fun f g => step (radius f) f g ∨ step (radius g) g f) (F 0) (F 1)

-- Every compact embedded surface has a smooth retraction on an ambient neighborhood.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [Nonempty S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f : S → E3), IsImmersion f → Function.Injective f →
    ∃ (U : Set E3) (p : E3 → S), IsOpen U ∧ range f ⊆ U ∧ Function.LeftInverse p f ∧
      ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E2)) ∞ p U

-- A smooth retraction extends sufficiently small changes to compactly supported displacements.
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S] (f : S → E3),
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f →
    (∃ (U : Set E3) (p : E3 → S), IsOpen U ∧ range f ⊆ U ∧ Function.LeftInverse p f ∧
      ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E2)) ∞ p U) →
    ∃ r > 0, ∀ g : S → E3, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ g →
      (∀ x, ‖g x - f x‖ ≤ r) →
      (∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ r * ‖f x - f y‖) →
      ∃ d : E3 → E3, ContDiff ℝ ∞ d ∧ LipschitzWith (1 / 2) d ∧
        HasCompactSupport d ∧ ∀ x, f x + d (f x) = g x

-- A displacement with Lipschitz constant at most one half gives a smooth ambient equivalence.
def H4 : Prop :=
  ∀ d : E3 → E3, ContDiff ℝ ∞ d → LipschitzWith (1 / 2) d → HasCompactSupport d →
    ∃ e : E3 ≃ E3, ContDiff ℝ ∞ (e : E3 → E3) ∧ ContDiff ℝ ∞ (e.symm : E3 → E3) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → e x = x) ∧ ∀ x, e x = x + d x

private theorem derivInjective {e : E3 ≃ E3}
    (he : ContDiff ℝ ∞ (e : E3 → E3) ∧ ContDiff ℝ ∞ (e.symm : E3 → E3)) (x : E3) :
    Function.Injective (fderiv ℝ e x) := by
  have hf := (he.1.differentiable (by simp) x).hasFDerivAt
  have hg := (he.2.differentiable (by simp) (e x)).hasFDerivAt
  have h := (hg.comp x hf).fderiv
  have hcomp : (e.symm : E3 → E3) ∘ e = id := by
    funext y
    exact e.symm_apply_apply y
  rw [hcomp, fderiv_id] at h
  intro v w hvw
  have hv := congrArg (fun A : E3 →L[ℝ] E3 => A v) h.symm
  have hw := congrArg (fun A : E3 →L[ℝ] E3 => A w) h.symm
  change fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v at hv
  change fderiv ℝ e.symm (e x) (fderiv ℝ e x w) = w at hw
  rw [hvw] at hv
  exact hv.symm.trans hw

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1.H1 := by
  intro walk tubes extend invert S _ _ _ _ _ _ _ F safe hzero hone
  classical
  let Good (f : S → E3) := IsImmersion f ∧ Function.Injective f
  let Small (r : ℝ) (f g : S → E3) :=
    (∀ x, ‖g x - f x‖ ≤ r) ∧
      (∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ r * ‖f x - f y‖)
  let Step (r : ℝ) (f g : S → E3) := Good f ∧ Good g ∧ Small r f g
  let Ambient (e : E3 ≃ E3) :=
    ContDiff ℝ ∞ (e : E3 → E3) ∧ ContDiff ℝ ∞ (e.symm : E3 → E3) ∧
      ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → e x = x
  have ambient_refl : Ambient (Equiv.refl E3) :=
    ⟨contDiff_id, contDiff_id, 0, fun _ _ => rfl⟩
  have ambient_symm {e : E3 ≃ E3} (he : Ambient e) : Ambient e.symm := by
    obtain ⟨h₁, h₂, R, hR⟩ := he
    exact ⟨h₂, h₁, R, fun x hx => e.injective (by rw [e.apply_symm_apply, hR x hx])⟩
  have ambient_trans {e₁ e₂ : E3 ≃ E3} (h₁ : Ambient e₁) (h₂ : Ambient e₂) :
      Ambient (e₁.trans e₂) := by
    obtain ⟨hd₁, hi₁, R₁, hR₁⟩ := h₁
    obtain ⟨hd₂, hi₂, R₂, hR₂⟩ := h₂
    refine ⟨hd₂.comp hd₁, hi₁.comp hi₂, max R₁ R₂, fun x hx => ?_⟩
    change e₂ (e₁ x) = x
    rw [hR₁ x ((le_max_left _ _).trans hx), hR₂ x ((le_max_right _ _).trans hx)]
  have result : ∃ e : E3 ≃ E3, Ambient e ∧ e ∘ F 0 = F 1 := by
    cases isEmpty_or_nonempty S with
    | inl h =>
      exact ⟨Equiv.refl E3, ambient_refl, funext fun x => isEmptyElim x⟩
    | inr h =>
      have localBound (f : S → E3) : ∃ r > 0, Good f → ∀ g,
          Good g → Small r f g →
          ∃ d : E3 → E3, ContDiff ℝ ∞ d ∧ LipschitzWith (1 / 2) d ∧
            HasCompactSupport d ∧ ∀ x, f x + d (f x) = g x := by
        by_cases hf : Good f
        · obtain ⟨r, hr, hd⟩ := extend S f hf.1.1 (tubes S f hf.1 hf.2)
          exact ⟨r, hr, fun _ g hg hg' => hd g hg.1.1 hg'.1 hg'.2⟩
        · exact ⟨1, zero_lt_one, fun h => (hf h).elim⟩
      choose radius hr hd using localBound
      have move {f g : S → E3} (hfg : Step (radius f) f g) :
          ∃ e : E3 ≃ E3, Ambient e ∧ e ∘ f = g := by
        obtain ⟨d, hcont, hlip, hsupp, hval⟩ := hd f hfg.1 g hfg.2.1 hfg.2.2
        obtain ⟨e, hes, hei, hef, heq⟩ := invert d hcont hlip hsupp
        exact ⟨e, ⟨hes, hei, hef⟩, funext fun x => (heq (f x)).trans (hval x)⟩
      have chain := walk S F safe hzero hone radius hr
      generalize F 1 = g at chain ⊢
      induction chain with
      | refl => exact ⟨Equiv.refl E3, ambient_refl, rfl⟩
      | @tail f g _ edge ih =>
        obtain ⟨a, ha, hae⟩ := ih
        have step : ∃ b : E3 ≃ E3, Ambient b ∧ b ∘ f = g := by
          rcases edge with hfg | hgf
          · exact move hfg
          · obtain ⟨b, hb, hbe⟩ := move hgf
            refine ⟨b.symm, ambient_symm hb, funext fun x => ?_⟩
            have hx := congrFun hbe x
            change b (g x) = f x at hx
            simp [← hx]
        obtain ⟨b, hb, hbe⟩ := step
        refine ⟨a.trans b, ambient_trans ha hb, funext fun x => ?_⟩
        change b (a (F 0 x)) = g x
        rw [show a (F 0 x) = f x from congrFun hae x]
        exact congrFun hbe x
  obtain ⟨e, he, hee⟩ := result
  obtain ⟨R, hR⟩ := he.2.2
  obtain ⟨z, hz'⟩ := NormedSpace.exists_lt_norm ℝ E3 R
  have hz : e =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with x hx
    exact hR x hx.le
  exact ⟨e, z, hee, he.1, e.injective, derivInjective ⟨he.1, he.2.1⟩, hz⟩

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1
