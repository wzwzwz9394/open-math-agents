import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_373510 IsManifold AlgebraicTopology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Coordinates := ComplexCoordinates 2
private abbrev Surface := ClosedComplexManifold.{0} 2
private abbrev Charts (Y : Surface) := Y.carrier → OpenPartialHomeomorph Y.carrier Coordinates
private abbrev FormValue (k : ℕ) := Coordinates [⋀^Fin k]→L[ℝ] ℝ
private abbrev Form (Y : Surface) (k : ℕ) := Y.carrier → Coordinates → FormValue k

private def ChartCover {Y : Surface} (e : Charts Y) : Prop :=
  ∀ a, e a ∈ maximalAtlas 𝓘(ℂ, Coordinates) ω Y.carrier ∧ a ∈ (e a).source ∧
    ∃ z r, 0 < r ∧ (e a).target = Metric.ball z r

private def transition {Y : Surface} (e : Charts Y) (a b : Y.carrier) (z : Coordinates) :
    Coordinates := e b ((e a).symm z)

private def overlap {Y : Surface} (e : Charts Y) (a b : Y.carrier) : Set Coordinates :=
  (e a).target ∩ (e a).symm ⁻¹' (e b).source

private def GlobalForm {Y : Surface} (e : Charts Y) {k : ℕ} (f : Form Y k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (e a).target) ∧
    ∀ a b, ∀ z ∈ overlap e a b,
      (f b (transition e a b z)).compContinuousLinearMap
        (fderiv ℝ (transition e a b) z) = f a z

private def IsClosed {Y : Surface} (e : Charts Y) (f : Form Y 2) : Prop :=
  GlobalForm e f ∧ ∀ a z, z ∈ (e a).target → extDerivWithin (f a) (e a).target z = 0

private def IsExact {Y : Surface} (e : Charts Y) (f : Form Y 2) : Prop :=
  ∃ p : Form Y 1, GlobalForm e p ∧
    ∀ a z, z ∈ (e a).target → f a z = extDerivWithin (p a) (e a).target z

private def ClosedForms {Y : Surface} (e : Charts Y) : Submodule ℝ (Form Y 2) where
  carrier := {f | IsClosed e f}
  zero_mem' := by
    refine ⟨⟨fun a => contDiffOn_const, ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      rfl
    · intro a z hz
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  add_mem' := by
    intro f g hf hg
    change IsClosed e f at hf
    change IsClosed e g at hg
    refine ⟨⟨fun a => (hf.1.1 a).add (hg.1.1 a), ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      have hf' := DFunLike.congr_fun (hf.1.2 a b z hz) v
      have hg' := DFunLike.congr_fun (hg.1.2 a b z hz) v
      simpa using congrArg₂ (· + ·) hf' hg'
    · intro a z hz
      change extDerivWithin (fun x => f a x + g a x) (e a).target z = 0
      have hdf := ((hf.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hdg := ((hg.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      rw [extDerivWithin_fun_add ((e a).open_target.uniqueDiffWithinAt hz) hdf hdg,
        hf.2 a z hz, hg.2 a z hz, add_zero]
  smul_mem' := by
    intro r f hf
    change IsClosed e f at hf
    refine ⟨⟨fun a => (hf.1.1 a).const_smul r, ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      have hf' := DFunLike.congr_fun (hf.1.2 a b z hz) v
      simpa using congrArg (r • ·) hf'
    · intro a z hz
      change extDerivWithin (fun x => r • f a x) (e a).target z = 0
      rw [extDerivWithin_fun_smul r (f a) ((e a).open_target.uniqueDiffWithinAt hz),
        hf.2 a z hz, smul_zero]

private abbrev SingularTwoHomology (Y : Surface) : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).obj
    (TopCat.of Y.carrier)

/-- The second real singular homology of a hyperkahler surface has dimension at most 22. -/
def H1 : Prop :=
  ∀ Y : Surface, IsHyperkahler Y →
    Module.Finite ℝ (SingularTwoHomology Y) ∧
      Module.finrank ℝ (SingularTwoHomology Y) ≤ 22

/-- The degree-two de Rham comparison sends closed forms to functionals on singular
homology. If the functional vanishes, the form has a global primitive. -/
def H2 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∃ compare : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (SingularTwoHomology Y),
      ∀ f : ClosedForms e, compare f = 0 → IsExact e f.1

theorem main :
    H1 → H2 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hBetti hCompare Y hY e he f g hf hg
  obtain ⟨hfinite, hdim⟩ := hBetti Y hY
  let : Module.Finite ℝ (SingularTwoHomology Y) := hfinite
  obtain ⟨compare, hExact⟩ := hCompare Y e he
  let forms : Fin 23 → ClosedForms e :=
    Fin.cons ⟨f, hf⟩ (fun i : Fin 22 => ⟨g i, hg i⟩)
  have hdep : ¬ LinearIndependent ℝ (compare ∘ forms) := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_fin] at hc
    omega
  obtain ⟨w, hw, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hsum : compare (∑ j, w j • forms j) = 0 := by
    simpa only [map_sum, map_smul, Function.comp_apply] using hw
  have hprimitive := hExact _ hsum
  refine ⟨w 0, fun j => w j.succ, ?_, ?_⟩
  · by_cases h : w 0 = 0
    · right
      intro hz
      exact hi (Fin.cases h (fun j => congrFun hz j) i)
    · exact Or.inl h
  · change IsExact e (w 0 • f + ∑ j : Fin 22, w j.succ • g j)
    convert hprimitive using 1
    rw [Fin.sum_univ_succ]
    change w 0 • f + ∑ j : Fin 22, w j.succ • g j =
      (ClosedForms e).subtype (w 0 • forms 0 + ∑ j : Fin 22, w j.succ • forms j.succ)
    rw [map_add, map_sum, map_smul]
    congr 1

end

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
