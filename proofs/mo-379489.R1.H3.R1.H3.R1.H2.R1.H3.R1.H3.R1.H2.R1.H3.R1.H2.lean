import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Set Metric MeasureTheory
open scoped ENNReal

private abbrev E := Space 3

private abbrev X := Direction 3 × Space 3

private def tube (δ : ℝ) (p : X) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) :
    Set (Space 3) :=
  (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private def close (δ : ℝ) (p q : X) : Prop :=
  p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q)

private noncomputable def axis : E := EuclideanSpace.single 0 1

private theorem dir_norm (p : X) : ‖(p.1 : E)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using p.1.property

private theorem frame (p : X) : ∃ U : E ≃ₗᵢ[ℝ] E, U axis = (p.1 : E) := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => (p.1 : E))) := by
    refine ⟨fun _ => dir_norm p, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    exact (hne (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ E = Fintype.card (Fin 3) by simp [E, Space])
  exact ⟨b.repr.symm, by simpa [axis] using hb 0 (Set.mem_singleton 0)⟩

private theorem coeff_le (U : E ≃ₗᵢ[ℝ] E) (x : E) (i : Fin 3) : |(U.symm x) i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le (U.symm x) i

private theorem axis_coord {U : E ≃ₗᵢ[ℝ] E} {p : X} (hU : U axis = (p.1 : E)) (i : Fin 3) :
    (U.symm (p.1 : E)) i = if i = 0 then 1 else 0 := by
  rw [← hU, U.symm_apply_apply]
  simp [axis, EuclideanSpace.single, PiLp.single_apply]

private theorem coord_error (U : E ≃ₗᵢ[ℝ] E) {x : E} {p : X} {t δ : ℝ}
    (hx : dist x (p.2 + t • (p.1 : E)) ≤ δ) (i : Fin 3) :
    |(U.symm (x - p.2)) i - t * (U.symm (p.1 : E)) i| ≤ δ := by
  rw [dist_eq_norm] at hx
  have h := (coeff_le U (x - (p.2 + t • (p.1 : E))) i).trans hx
  rw [← sub_sub, map_sub, map_smul] at h
  simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h

private theorem coord_box_volume (U : E ≃ₗᵢ[ℝ] E) (a : E)
    {l₀ r₀ l₁ r₁ l₂ r₂ : ℝ} (h0 : l₀ ≤ r₀) (h1 : l₁ ≤ r₁) :
    volume {x : E | (U.symm (x - a)) 0 ∈ Icc l₀ r₀ ∧
      (U.symm (x - a)) 1 ∈ Icc l₁ r₁ ∧ (U.symm (x - a)) 2 ∈ Icc l₂ r₂} =
      ENNReal.ofReal ((r₀ - l₀) * (r₁ - l₁) * (r₂ - l₂)) := by
  let C : Set E := {z | z 0 ∈ Icc l₀ r₀ ∧ z 1 ∈ Icc l₁ r₁ ∧ z 2 ∈ Icc l₂ r₂}
  change volume ((fun x : E => x - a) ⁻¹' (U.symm.toMeasurableEquiv ⁻¹' C)) = _
  have hs : (fun x : E => x - a) = fun x => x + (-a) := by funext x; exact sub_eq_add_neg x a
  rw [hs, measure_preimage_add_right]
  have hmp : MeasurePreserving U.symm.toMeasurableEquiv volume volume := U.symm.measurePreserving
  rw [hmp.measure_preimage_equiv]
  let box : Set (Fin 3 → ℝ) := univ.pi ![Icc l₀ r₀, Icc l₁ r₁, Icc l₂ r₂]
  have hpre : C = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [C, mem_ofPred_eq, mem_preimage, box, mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i
      fin_cases i <;> assumption
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv,
    volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

private theorem tube_volume_lower {δ : ℝ} (hδ : 0 < δ) (p : X)
    (U : E ≃ₗᵢ[ℝ] E) (hU : U axis = (p.1 : E)) :
    ENNReal.ofReal (δ ^ 2) ≤ volume (tube δ p) := by
  let C : Set E := {x | (U.symm (x - p.2)) 0 ∈ Icc 0 1 ∧
    (U.symm (x - p.2)) 1 ∈ Icc (-δ / 2) (δ / 2) ∧
    (U.symm (x - p.2)) 2 ∈ Icc (-δ / 2) (δ / 2)}
  have hv : volume C = ENNReal.ofReal (δ ^ 2) := by
    unfold C
    rw [coord_box_volume U p.2 (by norm_num) (by linarith)]
    congr 1
    ring
  rw [← hv]
  apply measure_mono
  rintro x ⟨hx0, hx1, hx2⟩
  let y := U.symm (x - p.2)
  let t := y 0
  refine ⟨t, hx0, ?_⟩
  have he : U (y - t • axis) = x - (p.2 + t • (p.1 : E)) := by
    rw [map_sub, map_smul, hU]
    dsimp [y]
    rw [U.apply_symm_apply]
    abel
  rw [dist_eq_norm, ← he, U.norm_map]
  apply le_of_sq_le_sq _ hδ.le
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h1 : |y 1| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hx1.1], hx1.2⟩
  have h2 : |y 2| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hx2.1], hx2.2⟩
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp [t, axis, EuclideanSpace.single]
  rw [sq_abs] at h1' h2'
  nlinarith only [h1', h2', sq_nonneg δ]

private theorem near_start {δ : ℝ} {p : X} {x : E} (hx : x ∈ tube δ p) :
    ‖x - p.2‖ ≤ 1 + δ := by
  obtain ⟨t, ht, hdist⟩ := hx
  change dist x (p.2 + t • (p.1 : E)) ≤ δ at hdist
  rw [dist_eq_norm] at hdist
  have he : x - p.2 = (x - (p.2 + t • (p.1 : E))) + t • (p.1 : E) := by abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, dir_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith [ht.2]

private theorem tube_diameter {δ : ℝ} {p : X} {x y : E}
    (hx : x ∈ tube δ p) (hy : y ∈ tube δ p) : ‖x - y‖ ≤ 1 + 2 * δ := by
  obtain ⟨t, ht, htx⟩ := hx
  obtain ⟨s, hs, hsy⟩ := hy
  rw [dist_eq_norm] at htx hsy
  have he : x - y = ((x - (p.2 + t • (p.1 : E))) -
      (y - (p.2 + s • (p.1 : E)))) + (t - s) • (p.1 : E) := by module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, dir_norm, mul_one, Real.norm_eq_abs]
  have hab : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  linarith [norm_sub_le (x - (p.2 + t • (p.1 : E))) (y - (p.2 + s • (p.1 : E)))]

private theorem overlap_small_angle {δ : ℝ} (hδ : 0 < δ) {p q : X}
    (U : E ≃ₗᵢ[ℝ] E) (hU : U axis = (p.1 : E)) (hclose : close δ p q) :
    ∃ x ∈ tube δ p ∩ tube δ q, ∀ i : Fin 3, i ≠ 0 → |(U.symm (q.1 : E)) i| ≤ 128 * δ := by
  rcases hclose with rfl | hoverlap
  · have hp : p.2 ∈ tube δ p := ⟨0, by simp, by simpa using hδ.le⟩
    exact ⟨p.2, ⟨hp, hp⟩, fun i hi => by simp [axis_coord hU i, hi, hδ.le]⟩
  let I := tube δ p ∩ tube δ q
  obtain ⟨W, hW⟩ := frame q
  have hlower : ENNReal.ofReal (δ ^ 2 / 2) < volume I := by
    apply lt_of_le_of_lt _ hoverlap
    have h := tube_volume_lower hδ q W hW
    rw [show δ ^ 2 / 2 = (1 / 2 : ℝ) * δ ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos]
    have ht := h.trans (le_max_right (volume (tube δ p)) (volume (tube δ q)))
    gcongr
  have hI : I.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hlower
    exact ENNReal.not_lt_zero hlower
  obtain ⟨x, hx⟩ := hI
  refine ⟨x, hx, ?_⟩
  by_cases hsmall : δ ≤ 1 / 64
  · have hy : ∃ y ∈ I, 1 / 16 < |(W.symm (x - q.2)) 0 - (W.symm (y - q.2)) 0| := by
      by_contra hno
      push Not at hno
      let c := (W.symm (x - q.2)) 0
      have hsub : I ⊆ {z : E | (W.symm (z - q.2)) 0 ∈ Icc (c - 1 / 16) (c + 1 / 16) ∧
          (W.symm (z - q.2)) 1 ∈ Icc (-δ) δ ∧ (W.symm (z - q.2)) 2 ∈ Icc (-δ) δ} := by
        intro z hz
        have ha := abs_le.mp (hno z hz)
        obtain ⟨s, _, hs⟩ := hz.2
        have hcoord (i : Fin 3) (hi : i ≠ 0) : |(W.symm (z - q.2)) i| ≤ δ := by
          simpa [axis_coord hW i, hi] using coord_error W hs i
        exact ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩,
          abs_le.mp (hcoord 1 (by decide +kernel)), abs_le.mp (hcoord 2 (by decide +kernel))⟩
      have hvol := measure_mono (μ := volume) hsub
      rw [coord_box_volume W q.2 (by linarith) (by linarith),
        show (c + 1 / 16 - (c - 1 / 16)) * (δ - -δ) * (δ - -δ) = δ ^ 2 / 2 by ring] at hvol
      exact (not_lt_of_ge hvol) hlower
    obtain ⟨y, hy, hysep⟩ := hy
    obtain ⟨s, _, hs⟩ := hx.2
    obtain ⟨t, _, ht⟩ := hy.2
    have hst : 1 / 32 < |s - t| := by
      have hs0 : |(W.symm (x - q.2)) 0 - s| ≤ δ := by
        simpa [axis_coord hW 0] using coord_error W hs 0
      have ht0 : |(W.symm (y - q.2)) 0 - t| ≤ δ := by
        simpa [axis_coord hW 0] using coord_error W ht 0
      have hbound := abs_add_le ((W.symm (x - q.2)) 0 - s)
        ((s - t) + (t - (W.symm (y - q.2)) 0))
      have hbound' := abs_add_le (s - t) (t - (W.symm (y - q.2)) 0)
      rw [show (W.symm (x - q.2)) 0 - s + (s - t + (t - (W.symm (y - q.2)) 0)) =
        (W.symm (x - q.2)) 0 - (W.symm (y - q.2)) 0 by ring] at hbound
      rw [abs_sub_comm t] at hbound'
      linarith
    intro i hi
    obtain ⟨u, _, hu⟩ := hx.1
    obtain ⟨v, _, hv⟩ := hy.1
    have hxp : |(U.symm (x - p.2)) i| ≤ δ := by
      simpa [axis_coord hU i, hi] using coord_error U hu i
    have hyp : |(U.symm (y - p.2)) i| ≤ δ := by
      simpa [axis_coord hU i, hi] using coord_error U hv i
    have hxq := coord_error U hs i
    have hyq := coord_error U ht i
    have he : (s - t) * (U.symm (q.1 : E)) i =
        (U.symm (x - p.2)) i - (U.symm (y - p.2)) i -
        ((U.symm (x - q.2)) i - s * (U.symm (q.1 : E)) i) +
        ((U.symm (y - q.2)) i - t * (U.symm (q.1 : E)) i) := by
      simp only [map_sub, PiLp.sub_apply]
      ring
    have hprod : |s - t| * |(U.symm (q.1 : E)) i| ≤ 4 * δ := by
      rw [← abs_mul, he, abs_le]
      obtain ⟨hxl, hxu⟩ := abs_le.mp hxp
      obtain ⟨hyl, hyu⟩ := abs_le.mp hyp
      obtain ⟨hsl, hsu⟩ := abs_le.mp hxq
      obtain ⟨htl, htu⟩ := abs_le.mp hyq
      constructor <;> linarith
    have hh := (mul_le_mul_of_nonneg_right hst.le (abs_nonneg ((U.symm (q.1 : E)) i))).trans hprod
    linarith
  · intro i _
    have h := coeff_le U (q.1 : E) i
    rw [dir_norm] at h
    linarith

private theorem transverse_bound {δ : ℝ} {p q : X} {x z : E}
    (U : E ≃ₗᵢ[ℝ] E) (hU : U axis = (p.1 : E))
    (hx : x ∈ tube δ p ∩ tube δ q) (hz : z ∈ tube δ q)
    {i : Fin 3} (hi : i ≠ 0) (hangle : |(U.symm (q.1 : E)) i| ≤ 128 * δ) :
    |(U.symm (z - p.2)) i| ≤ 131 * δ := by
  obtain ⟨s, hs, hxs⟩ := hx.2
  obtain ⟨t, ht, hzt⟩ := hz
  obtain ⟨u, _, hxu⟩ := hx.1
  have hxp : |(U.symm (x - p.2)) i| ≤ δ := by
    simpa [axis_coord hU i, hi] using coord_error U hxu i
  have hxq := coord_error U hxs i
  have hzq := coord_error U hzt i
  have he : (U.symm (z - p.2)) i =
        (U.symm (x - p.2)) i +
        ((U.symm (z - q.2)) i - t * (U.symm (q.1 : E)) i) -
        ((U.symm (x - q.2)) i - s * (U.symm (q.1 : E)) i) +
        (t - s) * (U.symm (q.1 : E)) i := by
      simp only [map_sub, PiLp.sub_apply]
      ring
  have hab : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hh : |(t - s) * (U.symm (q.1 : E)) i| ≤ 128 * δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans (by simpa using hangle)
  rw [he, abs_le]
  obtain ⟨hxl, hxu⟩ := abs_le.mp hxp
  obtain ⟨hsl, hsu⟩ := abs_le.mp hxq
  obtain ⟨htl, htu⟩ := abs_le.mp hzq
  obtain ⟨hal, hau⟩ := abs_le.mp hh
  constructor <;> linarith

theorem overlapPrism : H2 := by
  refine ⟨8 * 262 ^ 2, by norm_num, ?_⟩
  intro δ hδ hhalf p
  obtain ⟨U, hU⟩ := frame p
  let shift : E := WithLp.toLp 2 ![-4, -131 * δ, -131 * δ]
  let a := p.2 + U shift
  refine ⟨U, a, 8, 262 * δ, 262 * δ, by norm_num, by positivity, by positivity, by ring_nf; rfl, ?_⟩
  intro q hclose z hz
  obtain ⟨x, hx, hangle⟩ := overlap_small_angle hδ U hU hclose
  have hl : |(U.symm (z - p.2)) 0| ≤ 4 := by
    apply (coeff_le U _ _).trans
    have he : z - p.2 = (z - x) + (x - p.2) := by abel
    rw [he]
    apply (norm_add_le _ _).trans
    linarith [tube_diameter hz hx.2, near_start hx.1]
  have h1 := abs_le.mp (transverse_bound U hU hx hz (by decide +kernel : (1 : Fin 3) ≠ 0)
    (hangle 1 (by decide +kernel)))
  have h2 := abs_le.mp (transverse_bound U hU hx hz (by decide +kernel : (2 : Fin 3) ≠ 0)
    (hangle 2 (by decide +kernel)))
  refine ⟨U.symm (z - p.2) - shift, ?_, ?_⟩
  · obtain ⟨hll, hlu⟩ := abs_le.mp hl
    simp only [mem_ofPred_eq, mem_Icc, PiLp.sub_apply, shift,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor
    · constructor <;> linarith
    · exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  · dsimp [a]
    rw [map_sub, U.apply_symm_apply]
    abel

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2.overlapPrism
