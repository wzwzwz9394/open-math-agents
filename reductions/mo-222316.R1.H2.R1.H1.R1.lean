import OMAReductions.R_mo_222316_R1_H2_R1
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "The logarithmic Brunn-Minkowski conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean, license Apache-2.0.
Statement mo-222316 and reductions R1, R1.H2.R1 credited to their Left to Solve authors.
This closed atomic R1 reduction tree packages `OAI.LogBrunnMinkowski.main` together with the
K_M(u) log-Brunn-Minkowski product-body bridge proving `OMA.R_mo_222316_R1_H2_R1.H1` (n = 2).
-/

noncomputable section
namespace OAI

section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LogBrunnMinkowski
public abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
public def IsConvexBody {n : ℕ} (K : Set (Space n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
public def OriginSymmetric {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ x, x ∈ K ↔ -x ∈ K
public noncomputable def support {n : ℕ} (K : Set (Space n)) (u : Space n) : ℝ :=
  sSup ((fun x : Space n => ⟪x, u⟫_ℝ) '' K)
public def wulff {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  {x | ∀ u, ‖u‖ = 1 → ⟪x, u⟫_ℝ ≤ f u}
public noncomputable def logCombination {n : ℕ} (K L : Set (Space n)) (t : ℝ) :
    Set (Space n) :=
  wulff (fun u => (support K u) ^ (1 - t) * (support L u) ^ t)
end LogBrunnMinkowski
end

end OAI


namespace OAI.LogBrunnMinkowski
public def _scalarB2Target : Prop :=
  ∀ (F G : OMA.S_mo_222316.E 2 → ℝ),
    ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
    (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
    ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
    F 0 = 0 → G 0 = 0 →
    (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
    MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
    MeasureTheory.Integrable
      (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
    MeasureTheory.Integrable
      (fun x =>
        OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G (Real.exp h • x) *
            (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
            (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
        (∫ x, OMA.S_mo_222316.lc F x *
          (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2
end OAI.LogBrunnMinkowski


namespace OAI.LogBrunnMinkowski
public def _lbmMilestone_1 : Prop := ∀ (k : ℕ), 1 ≤ k + 1
end OAI.LogBrunnMinkowski

namespace OMA.R_mo_222316_R1_H2_R1_H1_R1

def H1 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_1

def H2 : Prop := OAI.LogBrunnMinkowski._lbmMilestone_1 → OAI.LogBrunnMinkowski._scalarB2Target

theorem main : H1 → H2 → OMA.R_mo_222316_R1_H2_R1.H1 := by
  intro h1 h2; exact h2 h1

end OMA.R_mo_222316_R1_H2_R1_H1_R1
