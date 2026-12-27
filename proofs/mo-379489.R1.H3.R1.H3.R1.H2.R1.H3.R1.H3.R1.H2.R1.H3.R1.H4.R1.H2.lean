import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2
open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal
private abbrev E := Space 3

private abbrev X := Direction 3 × Space 3

private def tube (δ : ℝ) (p : X) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private noncomputable def axis : E := EuclideanSpace.single 0 1

private theorem dir_norm (p : X) : ‖(p.1 : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.1.property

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


private def box (U : E ≃ₗᵢ[ℝ] E) (a : E) (l w : ℝ) : Set E :=
  {z | |(U.symm (z - a)) 0| ≤ l ∧ |(U.symm (z - a)) 1| ≤ w ∧
    |(U.symm (z - a)) 2| ≤ w}

private theorem convex_box (U : E ≃ₗᵢ[ℝ] E) (a : E) (l w : ℝ) :
    Convex ℝ (box U a l w) := by
  intro x hx y hy r s hr hs hrs
  have lin : U.symm (r • x + s • y - a) =
      r • U.symm (x - a) + s • U.symm (y - a) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [smul_sub, smul_sub]
    have ha : r • a + s • a = a := by rw [← add_smul, hrs, one_smul]
    calc
      _ = (r • x + s • y) - (r • a + s • a) := by rw [ha]
      _ = _ := by abel
  change |(U.symm (r • x + s • y - a)) 0| ≤ l ∧
    |(U.symm (r • x + s • y - a)) 1| ≤ w ∧
    |(U.symm (r • x + s • y - a)) 2| ≤ w
  rw [lin]
  have combine (i : Fin 3) (b : ℝ) (hx : |(U.symm (x - a)) i| ≤ b)
      (hy : |(U.symm (y - a)) i| ≤ b) :
      |(r • U.symm (x - a) + s • U.symm (y - a)) i| ≤ b := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      _ ≤ |r * (U.symm (x - a)) i| + |s * (U.symm (y - a)) i| := abs_add_le _ _
      _ ≤ r * b + s * b := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
        exact add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
      _ = b := by rw [← add_mul, hrs, one_mul]
  exact ⟨combine 0 l hx.1 hy.1, combine 1 w hx.2.1 hy.2.1, combine 2 w hx.2.2 hy.2.2⟩

private theorem volume_box (U : E ≃ₗᵢ[ℝ] E) (a : E) {l w : ℝ}
    (hl : 0 ≤ l) (hw : 0 ≤ w) :
    volume (box U a l w) = ENNReal.ofReal (8 * l * w ^ 2) := by
  have eq : box U a l w =
      {x : E | (U.symm (x - a)) 0 ∈ Icc (-l) l ∧
        (U.symm (x - a)) 1 ∈ Icc (-w) w ∧ (U.symm (x - a)) 2 ∈ Icc (-w) w} := by
    ext x
    simp only [box, mem_ofPred_eq, abs_le, mem_Icc]
  rw [eq, coord_box_volume U a (by linarith) (by linarith)]
  congr 1
  ring

private theorem tube_dist {δ : ℝ} {p : X} {x z : E}
    (hx : x ∈ tube δ p) (hz : z ∈ tube δ p) : ‖z - x‖ ≤ 1 + 2 * δ := by
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨s, hs, hzs⟩ := hz
  rw [dist_eq_norm] at hxt hzs
  have eq : z - x =
      (z - (p.2 + s • (p.1 : E))) - (x - (p.2 + t • (p.1 : E))) +
        (s - t) • (p.1 : E) := by module
  have hst : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, dir_norm, mul_one, Real.norm_eq_abs]
  linarith [(norm_sub_le (z - (p.2 + s • (p.1 : E))) (x - (p.2 + t • (p.1 : E))))]

private theorem near_volume {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ r) (p : X) (x : E) :
    volume (tube δ p ∩ closedBall x r) ≤ ENNReal.ofReal (8 * r * δ ^ 2) := by
  obtain ⟨U, hU⟩ := frame p
  let a : E := p.2 + (U.symm (x - p.2)) 0 • (p.1 : E)
  have ha : U.symm (a - p.2) = (U.symm (x - p.2)) 0 • U.symm (p.1 : E) := by
    simp [a]
  have hsub : tube δ p ∩ closedBall x r ⊆ box U a r δ := by
    rintro z ⟨⟨t, ht, hzt⟩, hz⟩
    rw [mem_closedBall, dist_eq_norm] at hz
    have eq₀ : (U.symm (z - a)) 0 = (U.symm (z - x)) 0 := by
      rw [show z - a = (z - p.2) - (a - p.2) by abel,
        show z - x = (z - p.2) - (x - p.2) by abel,
        map_sub, map_sub, ha, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.smul_apply, axis_coord hU]
      simp
    have eqj (i : Fin 3) (hi : i ≠ 0) :
        (U.symm (z - a)) i = (U.symm (z - p.2)) i := by
      rw [show z - a = (z - p.2) - (a - p.2) by abel, map_sub, ha, PiLp.sub_apply,
        PiLp.smul_apply, axis_coord hU]
      simp [hi]
    have hlat (i : Fin 3) (hi : i ≠ 0) : |(U.symm (z - a)) i| ≤ δ := by
      rw [eqj i hi]
      simpa [axis_coord hU, hi] using coord_error U hzt i
    exact ⟨eq₀ ▸ (coeff_le U (z - x) 0).trans hz, hlat 1 (by decide), hlat 2 (by decide)⟩
  rw [← volume_box U a hr hd]
  exact measure_mono hsub

private theorem pair_box {δ r : ℝ} (hd : 0 < δ) (_hd₁ : δ ≤ 1 / 2)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hdr : 4 * δ ≤ r) {x y : E}
    (hxy : r ≤ ‖y - x‖) :
    ∃ K : Set E, Convex ℝ K ∧ volume K = ENNReal.ofReal (576 * δ ^ 2 / r ^ 2) ∧
      ∀ p : X, x ∈ tube δ p → y ∈ tube δ p → tube δ p ⊆ K := by
  let d := ‖y - x‖
  have hdpos : 0 < d := hr.trans_le hxy
  let v : Direction 3 := ⟨d⁻¹ • (y - x), by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hdpos, inv_mul_cancel₀ hdpos.ne']⟩
  obtain ⟨U, hU⟩ := frame (v, 0)
  have hyx : y - x = d • (v : E) := by
    change y - x = d • (d⁻¹ • (y - x))
    rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  refine ⟨box U x 2 (6 * δ / r), convex_box U x 2 _, ?_, ?_⟩
  · rw [volume_box U x (by norm_num) (by positivity)]
    congr 1
    ring
  intro p hx hy z hz
  have hz0 : |(U.symm (z - x)) 0| ≤ 2 :=
    (coeff_le U (z - x) 0).trans ((tube_dist hx hz).trans (by linarith))
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨u, hu, hyu⟩ := hy
  obtain ⟨s, hs, hzs⟩ := hz
  rw [dist_eq_norm] at hxt hyu hzs
  let ex := x - (p.2 + t • (p.1 : E))
  let ey := y - (p.2 + u • (p.1 : E))
  let ez := z - (p.2 + s • (p.1 : E))
  have eq₁ : y - x = (ey - ex) + (u - t) • (p.1 : E) := by dsimp [ey, ex]; module
  have eq₂ : z - x = (ez - ex) + (s - t) • (p.1 : E) := by dsimp [ez, ex]; module
  have he₁ : ‖ey - ex‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by linarith)
  have he₂ : ‖ez - ex‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by linarith)
  have hut : r / 2 ≤ |u - t| := by
    have h := norm_add_le (ey - ex) ((u - t) • (p.1 : E))
    rw [← eq₁, norm_smul, Real.norm_eq_abs, dir_norm, mul_one] at h
    linarith
  have hst : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have transverse (i : Fin 3) (hi : i ≠ 0) : |(U.symm (z - x)) i| ≤ 6 * δ / r := by
    have zero_i : (U.symm (y - x)) i = 0 := by
      rw [hyx, map_smul, PiLp.smul_apply]
      have ha := axis_coord hU i
      change (U.symm (v : E)) i = _ at ha
      rw [ha, if_neg hi, smul_zero]
    rw [eq₁, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at zero_i
    have hp : |(U.symm (p.1 : E)) i| ≤ 4 * δ / r := by
      apply (le_div_iff₀ hr).2
      have h := mul_le_mul_of_nonneg_right hut (abs_nonneg ((U.symm (p.1 : E)) i))
      have hid : |u - t| * |(U.symm (p.1 : E)) i| = |(U.symm (ey - ex)) i| := by
        rw [← abs_mul, show (u - t) * (U.symm (p.1 : E)) i =
          -((U.symm (ey - ex)) i) by linarith, abs_neg]
      rw [hid] at h
      linarith [(coeff_le U (ey - ex) i).trans he₁]
    rw [eq₂, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      _ ≤ |(U.symm (ez - ex)) i| + |(s - t) * (U.symm (p.1 : E)) i| := abs_add_le _ _
      _ ≤ 2 * δ + 4 * δ / r := by
        rw [abs_mul]
        apply add_le_add ((coeff_le U (ez - ex) i).trans he₂)
        simpa only [one_mul] using mul_le_mul hst hp (abs_nonneg _) zero_le_one
      _ ≤ 6 * δ / r := by
        apply (le_div_iff₀ hr).2
        rw [add_mul, div_mul_cancel₀ _ hr.ne']
        nlinarith
  exact ⟨hz0, transverse 1 (by decide), transverse 2 (by decide)⟩


private def far (Y : Set E) (r : ℝ) : Set (E × E) :=
  (Y ×ˢ Y) ∩ {xy : E × E | r ≤ dist xy.2 xy.1}

private theorem measurable_far {Y : Set E} (hY : MeasurableSet Y) (r : ℝ) :
    MeasurableSet (far Y r) := by
  exact (hY.prod hY).inter (isClosed_le continuous_const
    (continuous_snd.dist continuous_fst)).measurableSet

private theorem far_lower {δ r ρ : ℝ} (hd : 0 < δ) (hr : 0 < r) (hρ : 0 < ρ)
    (hrρ : 8 * r ≤ ρ / 2) (p : X) (Y : Set E) (hY : MeasurableSet Y)
    (hsub : Y ⊆ tube δ p) (hsize : ENNReal.ofReal (ρ * δ ^ 2) ≤ volume Y) :
    ENNReal.ofReal ((ρ * δ ^ 2) ^ 2 / 2) ≤
      ((volume : Measure E).prod (volume : Measure E)) (far Y r) := by
  let c := ENNReal.ofReal (ρ * δ ^ 2 / 2)
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnear : ∀ x : E, volume (tube δ p ∩ closedBall x r) ≤ c := by
    intro x
    refine (near_volume hd.le hr.le p x).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hrρ (sq_nonneg δ)]
  have pointwise : ∀ x : E, Y.indicator (fun _ => c) x ≤ volume (Prod.mk x ⁻¹' far Y r) := by
    intro x
    by_cases hx : x ∈ Y
    · rw [indicator_of_mem hx]
      have hcover : Y ⊆ (Prod.mk x ⁻¹' far Y r) ∪ (tube δ p ∩ closedBall x r) := by
        intro y hy
        by_cases h : r ≤ dist y x
        · exact Or.inl ⟨⟨hx, hy⟩, h⟩
        · exact Or.inr ⟨hsub hy, le_of_not_ge h⟩
      apply ENNReal.le_of_add_le_add_right hc
      calc
        c + c = ENNReal.ofReal (ρ * δ ^ 2) := by
          dsimp [c]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
        _ ≤ volume Y := hsize
        _ ≤ volume (Prod.mk x ⁻¹' far Y r) + volume (tube δ p ∩ closedBall x r) :=
          (measure_mono hcover).trans (measure_union_le _ _)
        _ ≤ _ := add_le_add_right (hnear x) _
    · rw [indicator_of_notMem hx]
      exact zero_le
  rw [Measure.prod_apply (measurable_far hY r)]
  calc
    ENNReal.ofReal ((ρ * δ ^ 2) ^ 2 / 2) =
        c * ENNReal.ofReal (ρ * δ ^ 2) := by
          dsimp [c]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ ≤ c * volume Y := mul_le_mul_right hsize _
    _ = ∫⁻ x, Y.indicator (fun _ => c) x ∂volume :=
      (lintegral_indicator_const hY c).symm
    _ ≤ _ := lintegral_mono pointwise

private theorem pair_integral {δ r ρ m : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1 / 2)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hdr : 4 * δ ≤ r) (hρ : 0 < ρ) (hrρ : 8 * r ≤ ρ / 2)
    (hm : 0 ≤ m) (S : Finset X) (Y : X → Set E)
    (hKT : ∀ K : Set E, Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
      (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (m / δ ^ 2) * volume K)
    (hY : ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
      ENNReal.ofReal (ρ * δ ^ 2) ≤ volume (Y p)) :
    ENNReal.ofReal (((ρ * δ ^ 2) ^ 2 / 2) * (S.card : ℝ)) ≤
      ENNReal.ofReal (576 * m / r ^ 2) * (volume (⋃ p ∈ S, Y p)) ^ 2 := by
  classical
  let U := ⋃ p ∈ S, Y p
  let μ := (volume : Measure E).prod (volume : Measure E)
  let c := ENNReal.ofReal (576 * m / r ^ 2)
  let f (p : X) : E × E → ℝ≥0∞ := (far (Y p) r).indicator (fun _ => 1)
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun p hp => (hY p hp).1
  have hfar (p : X) (hp : p ∈ S) : MeasurableSet (far (Y p) r) :=
    measurable_far (hY p hp).1 r
  have hcount (xy : E × E) : ∑ p ∈ S, f p xy ≤ (U ×ˢ U).indicator (fun _ => c) xy := by
    let F := S.filter (fun p => xy ∈ far (Y p) r)
    have hF : F ⊆ S := Finset.filter_subset _ _
    have hmem (p : X) (hp : p ∈ F) : xy ∈ far (Y p) r := (Finset.mem_filter.mp hp).2
    have hsum : ∑ p ∈ S, f p xy = (F.card : ℝ≥0∞) := by
      simp only [f, Set.indicator_apply]
      rw [← Finset.sum_filter]
      simp [F]
    rw [hsum]
    by_cases hne : F.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hp' := hmem p hp
      have hUm : xy ∈ U ×ˢ U := ⟨mem_iUnion₂.mpr ⟨p, hF hp, hp'.1.1⟩,
        mem_iUnion₂.mpr ⟨p, hF hp, hp'.1.2⟩⟩
      rw [indicator_of_mem hUm]
      obtain ⟨K, hK, hKvol, hcover⟩ := pair_box hd hd₁ hr hr₁ hdr
        (by simpa only [mem_ofPred_eq, dist_eq_norm] using hp'.2)
      have h := hKT K hK F hF (fun q hq =>
        hcover q ((hY q (hF hq)).2.1 (hmem q hq).1.1) ((hY q (hF hq)).2.1 (hmem q hq).1.2))
      rw [hKvol, ← ENNReal.ofReal_mul (by positivity)] at h
      have eq : (m / δ ^ 2) * (576 * δ ^ 2 / r ^ 2) = 576 * m / r ^ 2 := by
        field_simp
      rwa [eq] at h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  calc
    ENNReal.ofReal (((ρ * δ ^ 2) ^ 2 / 2) * (S.card : ℝ)) =
        ∑ _ ∈ S, ENNReal.ofReal ((ρ * δ ^ 2) ^ 2 / 2) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          simp [mul_comm]
    _ ≤ ∑ p ∈ S, μ (far (Y p) r) := by
      apply Finset.sum_le_sum
      intro p hp
      exact far_lower hd hr hρ hrρ p (Y p) (hY p hp).1 (hY p hp).2.1 (hY p hp).2.2
    _ = ∫⁻ xy, ∑ p ∈ S, f p xy ∂μ := by
      rw [lintegral_finsetSum _ (fun p hp => Measurable.indicator measurable_const (hfar p hp))]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [lintegral_indicator_const (hfar p hp), one_mul]
    _ ≤ ∫⁻ xy, (U ×ˢ U).indicator (fun _ => c) xy ∂μ := lintegral_mono hcount
    _ = _ := by simp only [lintegral_indicator_const (hU.prod hU), μ, Measure.prod_prod, pow_two, c, U]


private theorem pair_start :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ (S : Finset X) (Y : X → Set E),
          S.Nonempty →
          (∀ K : Set E, Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
            (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (δ ^ (-η) / δ ^ 2) * volume K) →
          (∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
            ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y p)) →
          ENNReal.ofReal ((A * δ ^ (1 + ε) * (δ ^ 2 * (S.card : ℝ))) *
            (δ * (S.card : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ volume (⋃ p ∈ S, Y p) := by
  intro ε hε
  refine ⟨1 / 8, by norm_num, (1 / 16) ^ 8, by norm_num, 1 / 64, by norm_num, ?_⟩
  intro δ hd hδ S Y hS hKT hY
  let ρ₀ := δ ^ (1 / 8 : ℝ)
  have hρ : 0 < ρ₀ := Real.rpow_pos_of_pos hd _
  have hpow : ρ₀ ^ 8 = δ := by
    dsimp [ρ₀]
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have hρ₁ : ρ₀ ≤ 1 / 16 := by
    calc
      ρ₀ ≤ (((1 : ℝ) / 16) ^ 8) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hd.le hδ (by norm_num)
      _ = 1 / 16 := by rw [← Real.rpow_natCast_mul (by norm_num)]; norm_num
  have hρone : ρ₀ ≤ 1 := by linarith
  have hdhalf : δ ≤ 1 / 2 := hδ.trans (by norm_num)
  have hdone : δ ≤ 1 := hdhalf.trans (by norm_num)
  let r := ρ₀ ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by exact pow_le_one₀ hρ.le hρone
  have hdr : 4 * δ ≤ r := by
    rw [← hpow]
    have h₁ : ρ₀ ^ 8 ≤ ρ₀ ^ 3 := by
      calc
        ρ₀ ^ 8 = ρ₀ ^ 3 * ρ₀ ^ 5 := by ring
        _ ≤ ρ₀ ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hρone) (by positivity)
        _ = ρ₀ ^ 3 := mul_one _
    have h₂ := mul_le_mul_of_nonneg_right (show 4 * ρ₀ ≤ 1 by linarith) (sq_nonneg ρ₀)
    dsimp [r]
    nlinarith only [h₁, h₂]
  have hrρ : 8 * r ≤ ρ₀ / 2 := by
    dsimp [r]
    nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ.le]
  have hmEq : δ ^ (-(1 / 8 : ℝ)) = ρ₀⁻¹ := Real.rpow_neg hd.le _
  rw [hmEq] at hKT
  have hpair := pair_integral hd hdhalf hr hr₁ hdr hρ hrρ (inv_nonneg.mpr hρ.le) S Y hKT hY
  let N := (S.card : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hS.card_pos
  let μ := volume (⋃ p ∈ S, Y p)
  by_cases htop : μ = ⊤
  · change _ ≤ μ
    rw [htop]
    exact le_top
  have hprod_finite : ENNReal.ofReal (576 * ρ₀⁻¹ / r ^ 2) * μ ^ 2 ≠ ⊤ := by
    simp [ENNReal.mul_ne_top, htop]
  have hreal := ENNReal.toReal_mono hprod_finite hpair
  have hleft : 0 ≤ (ρ₀ * δ ^ 2) ^ 2 / 2 * N := by positivity
  let c := 576 * ρ₀⁻¹ / r ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  change (ENNReal.ofReal ((ρ₀ * δ ^ 2) ^ 2 / 2 * N)).toReal ≤
    (ENNReal.ofReal c * μ ^ 2).toReal at hreal
  rw [ENNReal.toReal_ofReal hleft, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_pow] at hreal
  let t := (1 / 64 : ℝ) * δ * (δ ^ 2 * N) * (δ * N) ^ (-(1 / 2 : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htsq : t ^ 2 = (1 / 64 : ℝ) ^ 2 * δ ^ 5 * N := by
    dsimp [t]
    have hp : ((δ * N) ^ (-(1 / 2 : ℝ))) ^ 2 = (δ * N)⁻¹ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num [Real.rpow_neg_one]
    rw [mul_pow _ ((δ * N) ^ (-(1 / 2 : ℝ))), hp]
    field_simp
  have hcompare : c * t ^ 2 ≤ (ρ₀ * δ ^ 2) ^ 2 / 2 * N := by
    dsimp [c, r]
    rw [htsq, ← hpow]
    have hcalc : 576 * ρ₀⁻¹ / (ρ₀ ^ 2) ^ 2 * ((1 / 64 : ℝ) ^ 2 * (ρ₀ ^ 8) ^ 5 * N) =
        (576 * (1 / 64 : ℝ) ^ 2) * ρ₀ ^ 35 * N := by
      field_simp
    rw [hcalc, show (ρ₀ * (ρ₀ ^ 8) ^ 2) ^ 2 / 2 * N = (1 / 2 : ℝ) * ρ₀ ^ 34 * N by ring]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have hstep : ρ₀ ^ 35 ≤ ρ₀ ^ 34 := by
      rw [show (35 : ℕ) = 34 + 1 by decide, pow_succ]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hρone (pow_nonneg hρ.le 34)
    exact mul_le_mul (by norm_num) hstep (by positivity) (by norm_num)
  have hres : t ≤ μ.toReal := (sq_le_sq₀ ht ENNReal.toReal_nonneg).1
    ((mul_le_mul_iff_right₀ hc).1 (hcompare.trans hreal))
  apply (ENNReal.ofReal_le_iff_le_toReal htop).2
  refine le_trans ?_ hres
  change (1 / 64 : ℝ) * δ ^ (1 + ε) * (δ ^ 2 * N) * (δ * N) ^ (-(1 / 2 : ℝ)) ≤ t
  dsimp [t]
  have hεbound : δ ^ (1 + ε) ≤ δ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hd hdone (show 1 ≤ 1 + ε by linarith)
  gcongr


end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution :
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, h⟩ := OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2.pair_start ε hε
  refine ⟨η, hη, d, hd, A, hA, ?_⟩
  intro δ hδ hδd S Y hS _ _ hKT _ hY
  exact h δ hδ hδd S Y hS hKT hY
