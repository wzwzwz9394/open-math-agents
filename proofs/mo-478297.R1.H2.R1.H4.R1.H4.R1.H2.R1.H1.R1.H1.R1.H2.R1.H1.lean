import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma projection_coe (P : StarSubalgebra ℂ (E →L[ℂ] E)) (x : P) :
    IsStarProjection (x : E →L[ℂ] E) ↔ IsStarProjection x := by
  rw [isStarProjection_iff', isStarProjection_iff']
  constructor
  · rintro ⟨hm, hs⟩
    exact ⟨Subtype.ext hm, Subtype.ext hs⟩
  · rintro ⟨hm, hs⟩
    exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩

private lemma projection_mul_iff {p q : E →L[ℂ] E}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p * q = p ↔ p.range ≤ q.range := by
  have rev : p * q = p → q * p = p := by
    intro h
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using
      congrArg star h
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨p y, congrArg (fun a : E →L[ℂ] E => a y) (rev h)⟩
  · intro h
    have hqq : q * q = q := hq.isIdempotentElem
    have h' : q * p = p := by
      ext x
      have hx : p x ∈ q.range := h ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      change q (p x) = p x
      rw [← hy]
      exact congrArg (fun a : E →L[ℂ] E => a y) hqq
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using
      congrArg star h'

private theorem vector_projection_limits : H1 := by
  intro E _ _ _ P hP v p q hp hq hmon hupper hleast
  let A (n : ℕ) : E →L[ℂ] E := p n
  have hA n : IsStarProjection (A n) := (projection_coe P _).mpr (hp n)
  let U (n : ℕ) := (A n).range
  let W := (⨆ n, U n).topologicalClosure
  letI (n : ℕ) : (U n).HasOrthogonalProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp (hA n)).choose
  have hproj (n : ℕ) : A n = (U n).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp (hA n)).choose_spec
  have hU : Monotone U := by
    intro m n hmn
    exact (projection_mul_iff (hA m) (hA n)).mp (congrArg Subtype.val (hmon m n hmn))
  let R := W.starProjection
  have hR : IsStarProjection R := isStarProjection_starProjection
  have hlim (x : E) : Tendsto (fun n => A n x) atTop (𝓝 (R x)) := by
    simpa only [hproj] using Submodule.starProjection_tendsto_closure_iSup U hU x
  have hRP : R ∈ P := by
    change R ∈ (P : Set (E →L[ℂ] E))
    rw [← hP]
    intro Y hY
    ext x
    change Y (R x) = R (Y x)
    have hy : Tendsto (fun n => Y (A n x)) atTop (𝓝 (Y (R x))) :=
      Y.continuous.continuousAt.tendsto.comp (hlim x)
    apply tendsto_nhds_unique hy
    have hcomm : (fun n => Y (A n x)) = fun n => A n (Y x) := by
      funext n
      exact congrArg (fun a : E →L[ℂ] E => a x) (hY (A n) (p n).property).symm
    rw [hcomm]
    exact hlim (Y x)
  let r : P := ⟨R, hRP⟩
  have hr : IsStarProjection r := (projection_coe P r).mp hR
  have hrupper (n : ℕ) : p n * r = p n := by
    apply Subtype.ext
    change A n * R = A n
    apply (projection_mul_iff (hA n) hR).mpr
    simpa only [R, Submodule.range_starProjection] using
      (le_iSup U n).trans (iSup U).le_topologicalClosure
  have hqr : q * r = q := hleast r hr hrupper
  have hq' := (projection_coe P q).mpr hq
  have hrq : R * (q : E →L[ℂ] E) = R := by
    apply (projection_mul_iff hR hq').mpr
    change R.range ≤ (q : E →L[ℂ] E).range
    rw [show R.range = W by exact W.range_starProjection]
    apply Submodule.topologicalClosure_minimal
    · exact iSup_le fun n => (projection_mul_iff (hA n) hq').mp
        (congrArg Subtype.val (hupper n))
    · have hset : ((q : E →L[ℂ] E).range : Set E) =
          {x : E | (q : E →L[ℂ] E) x = x} := by
        ext x
        change (∃ y, (q : E →L[ℂ] E) y = x) ↔ (q : E →L[ℂ] E) x = x
        constructor
        · rintro ⟨y, rfl⟩
          have he : (q : E →L[ℂ] E) * q = q := hq'.isIdempotentElem
          exact congrArg (fun a : E →L[ℂ] E => a y) he
        · intro hx
          exact ⟨x, hx⟩
      rw [hset]
      exact isClosed_eq (map_continuous _) continuous_id
  have hqr' : (q : E →L[ℂ] E) * R = (q : E →L[ℂ] E) := congrArg Subtype.val hqr
  have heq : R = (q : E →L[ℂ] E) := by
    have h : (q : E →L[ℂ] E) * R = R := by
      simpa only [star_mul, hR.isSelfAdjoint.star_eq, hq'.isSelfAdjoint.star_eq] using
        congrArg star hrq
    exact h.symm.trans hqr'
  simpa only [heq] using (Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (hlim v))


end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1.vector_projection_limits
