import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma defect_sqrt (P : StarSubalgebra ℂ (E →L[ℂ] E))
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (a : E →L[ℂ] E) (haP : a ∈ P) (ha : star a = a) (han : ‖a‖ ≤ 1) :
    ∃ b ∈ P, star b = b ∧ b * b = 1 - a * a ∧
      ∀ c : E →L[ℂ] E, Commute a c → Commute b c := by
  letI := CStarAlgebra.spectralOrder (E →L[ℂ] E)
  letI := CStarAlgebra.spectralOrderedRing (E →L[ℂ] E)
  have hpos : 0 ≤ a * a := by
    have h := star_mul_self_nonneg a
    rwa [ha] at h
  have hn : ‖a * a‖ ≤ 1 := (norm_mul_le _ _).trans
    (by nlinarith [norm_nonneg a])
  have hd : 0 ≤ 1 - a * a :=
    sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mp hn)
  let b := CFC.sqrt (1 - a * a)
  have hc : ∀ c : E →L[ℂ] E, Commute a c → Commute b c := by
    intro c hac
    exact Commute.cfcₙ_nnreal ((Commute.one_left c).sub_left (hac.mul_left hac)) NNReal.sqrt
  refine ⟨b, ?_, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
    CFC.sqrt_mul_sqrt_self _ hd, hc⟩
  change b ∈ (P : Set (E →L[ℂ] E))
  rw [← hP]
  intro c h
  exact (hc c (h a haP)).eq.symm

private lemma vector_trace_zero (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {r x : E →L[ℂ] E} (hr : r ∈ P) (hx : x ∈ P)
    (hr2 : r * r = 1) (hneg : r * x = -(x * r)) :
    ⟪x Ω, Ω⟫_ℂ = 0 := by
  have heq : r * (x * r) = -x := by
    rw [← mul_assoc, hneg, neg_mul, mul_assoc, hr2, mul_one]
  have heq' : x * r * r = x := by rw [mul_assoc, hr2, mul_one]
  have h := htr r hr (x * r) (P.mul_mem hx hr)
  rw [heq, heq', neg_apply, inner_neg_left] at h
  linear_combination -(1 / 2 : ℂ) * h

private lemma completeSymmetry (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (G a v u : E →L[ℂ] E)
    (haP : a ∈ P) (ha : star a = a) (han : ‖a‖ ≤ 1)
    (hvP : v ∈ P) (huP : u ∈ P)
    (hv : star v = v) (hu : star u = u) (hv2 : v * v = 1) (hu2 : u * u = 1)
    (hvu : v * u = -(u * v)) (hav : Commute a v) (hau : Commute a u)
    (hGv : Commute G v) (hGu : Commute G u) (hξ : v ξ = ξ) (hη : v η = η) :
    ∃ s ∈ P, star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ⟪(G * s - s * G) ξ, η⟫_ℂ = ⟪(G * a - a * G) ξ, η⟫_ℂ := by
  obtain ⟨b, hbP, hb, hb2, hc⟩ := defect_sqrt P hP a haP ha han
  have hba := (hc a (Commute.refl a)).eq
  have hbv := (hc v hav).eq
  have hbu := (hc u hau).eq
  let s := a * v + b * u
  refine ⟨s, P.add_mem (P.mul_mem haP hvP) (P.mul_mem hbP huP), ?_, ?_, ?_, ?_⟩
  · simp only [s, star_add, star_mul, ha, hv, hb, hu, ← hav.eq, ← hbu]
  · dsimp only [s]
    calc
      _ = a * a * (v * v) + b * b * (u * u) +
          (a * b * (v * u) + b * a * (u * v)) := by
        calc
          _ = a * (v * a) * v + b * (u * b) * u +
              (a * (v * b) * u + b * (u * a) * v) := by noncomm_ring
          _ = _ := by
            rw [← hav.eq, ← hbv, ← hau.eq, ← hbu]
            noncomm_ring
      _ = 1 := by
        rw [hv2, hu2, mul_one, mul_one, ← hba, hvu, mul_neg, neg_add_cancel, add_zero, hb2]
        abel
  · have huv : u * v = -(v * u) := by rw [hvu, neg_neg]
    have t1 := vector_trace_zero P Ω htr huP (P.mul_mem haP hvP) hu2 (show
        u * (a * v) = -(a * v * u) by
      rw [← mul_assoc, ← hau.eq, mul_assoc, huv, mul_neg, mul_assoc])
    have t2 := vector_trace_zero P Ω htr hvP (P.mul_mem hbP huP) hv2 (show
        v * (b * u) = -(b * u * v) by
      rw [← mul_assoc, ← hbv, mul_assoc, hvu, mul_neg, mul_assoc])
    rw [show s Ω = (a * v) Ω + (b * u) Ω from rfl, inner_add_left, t1, t2, add_zero]
  · have heq : G * s - s * G = (G * a - a * G) * v + u * (G * b - b * G) := by
      dsimp only [s]
      calc
        _ = G * a * v - a * (v * G) + (G * (b * u) - b * (u * G)) := by noncomm_ring
        _ = G * a * v - a * (G * v) + (G * (u * b) - b * (G * u)) := by
          rw [← hGv.eq, ← hGu.eq, hbu]
        _ = _ := by
          calc
            _ = G * a * v - a * G * v + ((G * u) * b - (b * G) * u) := by noncomm_ring
            _ = G * a * v - a * G * v + ((u * G) * b - b * (u * G)) := by
              rw [hGu.eq, mul_assoc b G u, hGu.eq]
            _ = _ := by rw [← mul_assoc b u G, hbu]; noncomm_ring
    let y := (G * b - b * G) ξ
    have hy : v y = y := by
      have hcomm : Commute v (G * b - b * G) :=
        (hGv.symm.mul_right (show Commute v b from hbv.symm)).sub_right
          ((show Commute v b from hbv.symm).mul_right hGv.symm)
      change (v * (G * b - b * G)) ξ = _
      rw [hcomm.eq]
      change (G * b - b * G) (v ξ) = _
      rw [hξ]
    have hneg : v (u y) = -(u y) := by
      change (v * u) y = _
      rw [hvu, neg_apply]
      change -(u (v y)) = _
      rw [hy]
    have horth : ⟪u y, η⟫_ℂ = 0 := by
      have hvadj : v.adjoint = v := hv
      have hh := adjoint_inner_left v η (u y)
      rw [hvadj, hneg, hη, inner_neg_left] at hh
      linear_combination -(1 / 2 : ℂ) * hh
    rw [heq, add_apply, inner_add_left]
    change ⟪(G * a - a * G) (v ξ), η⟫_ℂ + ⟪u y, η⟫_ℂ = _
    rw [hξ, horth, add_zero]

end

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro E _ _ _
  exact completeSymmetry
