import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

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

open CategoryTheory MeasureTheory
open scoped Simplicial Classical

private abbrev Singular (Y : Surface) := TopCat.toSSet.obj (TopCat.of Y.carrier)

private abbrev Simplex (Y : Surface) (n : ℕ) := (Singular Y) _⦋n⦌

private def simplexMap {Y : Surface} {n : ℕ} (s : Simplex Y n) :
    C(stdSimplex ℝ (Fin (n + 1)), Y.carrier) :=
  TopCat.toSSetObjEquiv (TopCat.of Y.carrier) (.op ⦋n⦌) s

private def domain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

private def barycentric {n : ℕ} (x : Fin n → ℝ) (hx : x ∈ domain n) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (1 - ∑ j, x j) x, by
    constructor
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using sub_nonneg.mpr hx.2
      · simpa using hx.1 k
    · rw [Fin.sum_univ_succ]
      simp⟩

private def profile {Y : Surface} (e : Charts Y) (a : Y.carrier) {n : ℕ}
    (s : Simplex Y n) (x : Fin n → ℝ) : Coordinates :=
  if hx : x ∈ domain n then e a (simplexMap s (barycentric x hx)) else 0

private def Fits {Y : Surface} (e : Charts Y) {n : ℕ}
    (s : Simplex Y n) (a : Y.carrier) : Prop :=
  (∀ z, simplexMap s z ∈ (e a).source) ∧
    ContDiffOn ℝ ∞ (profile e a s) (domain n)

private def integrand {Y : Surface} (e : Charts Y) (a : Y.carrier) (s : Simplex Y 2)
    (f : ClosedForms e) (x : Fin 2 → ℝ) : ℝ :=
  f.1 a (profile e a s x)
    ![fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 0 1),
      fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 1 1)]

private theorem domain_as_intersection :
    domain 2 = (⋂ j : Fin 2, Set.ofPred (fun x : Fin 2 → ℝ => 0 ≤ x j)) ∩
      Set.ofPred (fun x : Fin 2 → ℝ => x 0 + x 1 ≤ 1) := by
  ext x
  simp [domain, Fin.sum_univ_two]

private theorem continuous_sumCoords : Continuous (fun x : Fin 2 → ℝ => x 0 + x 1) :=
  (continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2))

private theorem domain_compact : IsCompact (domain 2) := by
  have hclosed : _root_.IsClosed (domain 2) := by
    rw [domain_as_intersection]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_le continuous_sumCoords continuous_const)
  refine (isCompact_Icc (a := fun _ : Fin 2 => (0 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    hclosed ?_
  intro x hx
  obtain ⟨hn, hs⟩ := hx
  rw [Fin.sum_univ_two] at hs
  refine ⟨hn, fun i => ?_⟩
  fin_cases i
  · exact le_trans (le_add_of_nonneg_right (hn 1)) hs
  · exact le_trans (le_add_of_nonneg_left (hn 0)) hs

private theorem domain_uniqueDiff : UniqueDiffOn ℝ (domain 2) := by
  apply uniqueDiffOn_convex
  · rw [domain_as_intersection]
    refine (convex_iInter fun i => ?_).inter ?_
    · exact convex_halfSpace_ge (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).isLinear 0
    · let coord (i : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
      exact convex_halfSpace_le (coord 0 + coord 1).isLinear 1
  · let U := (⋂ j : Fin 2, Set.ofPred (fun x : Fin 2 → ℝ => 0 < x j)) ∩
        Set.ofPred (fun x : Fin 2 → ℝ => x 0 + x 1 < 1)
    have hOpen : IsOpen U := by
      exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
        (isOpen_lt continuous_sumCoords continuous_const)
    have hSub : U ⊆ domain 2 := by
      intro x hx
      have hx' : (∀ j : Fin 2, 0 < x j) ∧ x 0 + x 1 < 1 := by
        simpa only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred] using hx
      refine ⟨fun j => le_of_lt (hx'.1 j), ?_⟩
      simpa only [Fin.sum_univ_two] using le_of_lt hx'.2
    refine ⟨fun _ => 1 / 4, (interior_maximal hSub hOpen) ?_⟩
    refine ⟨Set.mem_iInter.mpr fun j => ?_, ?_⟩
    · change (0 : ℝ) < 1 / 4
      norm_num
    · change (1 : ℝ) / 4 + 1 / 4 < 1
      norm_num

theorem integrableSmall : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ a (s : Simplex Y 2), Fits e s a → ∀ f : ClosedForms e,
      IntegrableOn (integrand e a s f) (domain 2)
  intro Y e _ a s hs f
  have hMaps : Set.MapsTo (profile e a s) (domain 2) (e a).target := by
    intro x hx
    unfold profile
    rw [dif_pos hx]
    exact (e a).map_source (hs.1 (barycentric x hx))
  have hForm := (f.2.1.1 a).continuousOn.comp hs.2.continuousOn hMaps
  have hDer := hs.2.continuousOn_fderivWithin domain_uniqueDiff (by simp)
  have hPair : ContinuousOn (fun x =>
      ![fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 0 1),
        fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 1 1)]) (domain 2) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact hDer.clm_apply continuousOn_const
    · exact hDer.clm_apply continuousOn_const
  exact (hForm.eval hPair).integrableOn_compact domain_compact

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.integrableSmall
