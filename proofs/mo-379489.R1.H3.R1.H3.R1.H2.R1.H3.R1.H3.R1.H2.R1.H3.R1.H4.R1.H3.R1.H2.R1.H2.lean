import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev Param := Direction 3 × Space 3
private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def bounded (S : Finset Param) : Prop :=
  ∀ p ∈ S, ‖p.2‖ ≤ 2

private def distinctTubes (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q))

private theorem tube_subset_ball {δ : ℝ} (hδ : δ ≤ 1) {p : Param} (hp : ‖p.2‖ ≤ 2) :
    tube δ p ⊆ closedBall (0 : Space 3) 4 := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := hx
  have hu : ‖(p.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  have hc : ‖p.2 + t • (p.1 : Space 3)‖ ≤ 3 := by
    have h := norm_add_le p.2 (t • (p.1 : Space 3))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu, mul_one] at h
    linarith [ht.2]
  rw [mem_closedBall, dist_zero_right]
  have h := dist_triangle x (p.2 + t • (p.1 : Space 3)) 0
  rw [dist_zero_right, dist_zero_right] at h
  linarith

private theorem ball_subset_tube (δ : ℝ) (p : Param) :
    closedBall p.2 δ ⊆ tube δ p := by
  intro x hx
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [zero_smul, add_zero] using mem_closedBall.mp hx⟩

open scoped Pointwise

private theorem contracted_subset {δ : ℝ} (hδ : 0 < δ) (p q : Param)
    (hstart : ‖p.2 - q.2‖ ≤ δ / 20)
    (hdir : ‖(p.1 : Space 3) - (q.1 : Space 3)‖ ≤ δ / 20) :
    (fun y : Space 3 => (1 - (9 / 10 : ℝ)) • p.2 + y) ''
      ((9 / 10 : ℝ) • tube δ p) ⊆ tube δ q := by
  rintro y ⟨z, hz, rfl⟩
  rcases hz with ⟨x, hx, rfl⟩
  obtain ⟨t, ht, htδ⟩ := hx
  let r : ℝ := 9 / 10
  have hr : 0 ≤ r := by norm_num [r]
  have hrt : r * t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hr ht.1
    · calc r * t ≤ r * 1 := mul_le_mul_of_nonneg_left ht.2 hr
           _ ≤ 1 := by norm_num [r]
  refine ⟨r * t, hrt, ?_⟩
  rw [dist_eq_norm]
  change ‖(1 - r) • p.2 + r • x - (q.2 + (r * t) • (q.1 : Space 3))‖ ≤ δ
  have hvec :
      (1 - r) • p.2 + r • x - (q.2 + (r * t) • (q.1 : Space 3)) =
        r • (x - (p.2 + t • (p.1 : Space 3))) +
          (p.2 - q.2) + (r * t) • ((p.1 : Space 3) - (q.1 : Space 3)) := by
    module
  rw [hvec]
  have hbound : ‖(r * t) • ((p.1 : Space 3) - (q.1 : Space 3))‖ ≤ δ / 20 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrt.1]
    exact (mul_le_mul_of_nonneg_left hdir hrt.1).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrt.2 (by positivity : 0 ≤ δ / 20))
  have hxnorm : ‖r • (x - (p.2 + t • (p.1 : Space 3)))‖ ≤ r * δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    rw [dist_eq_norm] at htδ
    exact mul_le_mul_of_nonneg_left htδ hr
  calc
    _ ≤ ‖r • (x - (p.2 + t • (p.1 : Space 3)))‖ + ‖p.2 - q.2‖ +
          ‖(r * t) • ((p.1 : Space 3) - (q.1 : Space 3))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ δ := by dsimp [r] at hxnorm; linarith

private theorem tube_volume_pos {δ : ℝ} (hδ : 0 < δ) (p : Param) :
    0 < volume (tube δ p) := by
  refine lt_of_lt_of_le ?_ (measure_mono (ball_subset_tube δ p))
  rw [EuclideanSpace.volume_closedBall_fin_three]
  positivity

private theorem overlap_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (p q : Param) (hp : ‖p.2‖ ≤ 2)
    (hstart : ‖p.2 - q.2‖ ≤ δ / 20)
    (hdir : ‖(p.1 : Space 3) - (q.1 : Space 3)‖ ≤ δ / 20) :
      (1 / 2 : ℝ≥0∞) * volume (tube δ p) < volume (tube δ p ∩ tube δ q) := by
  let r : ℝ := 9 / 10
  let W := ((1 - r) • p.2) +ᵥ (r • tube δ p)
  have hmeasure : volume W = ENNReal.ofReal (r ^ 3) * volume (tube δ p) := by
    dsimp only [W]
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg _ (by norm_num [r])]
    simp
  have hsub : W ⊆ tube δ p ∩ tube δ q := by
    apply subset_inter
    · exact contracted_subset hδ p p (by simp; positivity) (by simp; positivity)
    · exact contracted_subset hδ p q hstart hdir
  have ht : volume (tube δ p) ≠ ∞ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (tube_subset_ball hδ₁ hp))
  calc
    _ < ENNReal.ofReal (r ^ 3) * volume (tube δ p) := by
      apply ENNReal.mul_lt_mul_left (ne_of_gt (tube_volume_pos hδ p)) ht
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hhalf, ENNReal.ofReal_lt_ofReal_iff (by norm_num [r])]
      norm_num [r]
    _ = volume W := hmeasure.symm
    _ ≤ _ := measure_mono hsub

private theorem separated_parameters {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {S : Finset Param} (hb : bounded S) (hx : distinctTubes δ S) :
    ∀ p ∈ S, ∀ q ∈ S,
      ‖p.2 - q.2‖ ≤ δ / 20 → ‖(p.1 : Space 3) - (q.1 : Space 3)‖ ≤ δ / 20 → p = q := by
  intro p hp q hq hstart hdir
  by_contra hne
  apply hx p hp q hq hne
  right
  rcases le_total (volume (tube δ p)) (volume (tube δ q)) with h | h
  · rw [max_eq_right h, inter_comm]
    rw [norm_sub_rev] at hstart hdir
    exact overlap_bound hδ hδ₁ q p (hb q hq) hstart hdir
  · rw [max_eq_left h]
    exact overlap_bound hδ hδ₁ p q (hb p hp) hstart hdir

private theorem norm_of_small_coordinates (δ : ℝ) (hδ : 0 < δ) (x : Space 3)
    (hx : ∀ i, |x i| ≤ δ / 60) : ‖x‖ ≤ δ / 20 := by
  have hs : ∀ i, (x i) ^ 2 ≤ (δ / 60) ^ 2 := fun i =>
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ δ / 60)] using hx i)
  have hsq := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hsq
  by_contra! hn
  have hlt := (sq_lt_sq₀ (by positivity : 0 ≤ δ / 20) (norm_nonneg x)).2 hn
  nlinarith only [hs 0, hs 1, hs 2, hsq, hlt, sq_nonneg δ]

private theorem norm_of_equal_floor {δ : ℝ} (hδ : 0 < δ) {x y : Space 3}
    (he : ∀ i, ⌊x i / (δ / 60)⌋ = ⌊y i / (δ / 60)⌋) : ‖x - y‖ ≤ δ / 20 := by
  apply norm_of_small_coordinates δ hδ
  intro i
  have hp : 0 < δ / 60 := by positivity
  have hx' := Int.floor_le (x i / (δ / 60))
  have hy' := Int.floor_le (y i / (δ / 60))
  have hx'' := Int.lt_floor_add_one (x i / (δ / 60))
  have hy'' := Int.lt_floor_add_one (y i / (δ / 60))
  rw [he i] at hx' hx''
  change |x i - y i| ≤ δ / 60
  apply abs_le.mpr
  constructor
  · have h : y i / (δ / 60) - x i / (δ / 60) < 1 := by linarith
    rw [← sub_div, div_lt_iff₀ hp, one_mul] at h
    linarith
  · have h : x i / (δ / 60) - y i / (δ / 60) < 1 := by linarith
    rw [← sub_div, div_lt_iff₀ hp, one_mul] at h
    linarith

private theorem packing : ∃ P : ℝ, 0 < P ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ T : Finset Param, bounded T → distinctTubes r T →
      (T.card : ℝ) ≤ P / r ^ 6 := by
  classical
  refine ⟨242 ^ 6, by positivity, ?_⟩
  intro δ hδ hδ₁ S hb hx
  let step := δ / 60
  let lo : ℤ := ⌊-2 / step⌋
  let hi : ℤ := ⌊2 / step⌋
  let cell (v : Space 3) (i : Fin 3) : ℤ := ⌊v i / step⌋
  let code (p : Param) := (cell (p.1 : Space 3), cell p.2)
  let I := Finset.Icc lo hi
  let J := Fintype.piFinset (fun _ : Fin 3 => I)
  have hstep : 0 < step := by positivity
  have hinj : Set.InjOn code (↑S : Set Param) := by
    intro p hp q hq he
    apply separated_parameters hδ hδ₁ hb hx p hp q hq
    · exact norm_of_equal_floor hδ (fun i => congrFun (congrArg Prod.snd he) i)
    · exact norm_of_equal_floor hδ (fun i => congrFun (congrArg Prod.fst he) i)
  have hcell (v : Space 3) (hv : ‖v‖ ≤ 2) : cell v ∈ J := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi' : |v i| ≤ 2 :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i| ≤ ‖v‖).trans hv
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi'
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hlo hstep.le),
        Int.floor_mono (div_le_div_of_nonneg_right hhi hstep.le)⟩
  have hsub : S.image code ⊆ J ×ˢ J := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_product.mpr
    refine ⟨hcell _ ?_, hcell _ (hb p hp)⟩
    rw [mem_sphere_zero_iff_norm.mp p.1.property]
    norm_num
  have hS : S.card ≤ I.card ^ 6 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_product] at h
    simp only [J, Fintype.card_piFinset_const] at h
    rwa [show I.card ^ 3 * I.card ^ 3 = I.card ^ 6 by ring] at h
  have hlohi : lo ≤ hi := Int.floor_mono (div_le_div_of_nonneg_right (by norm_num) hstep.le)
  have hI : (I.card : ℝ) ≤ 242 / δ := by
    have hcc : (I.card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le lo hi (hlohi.trans (by omega : hi ≤ hi + 1))
    have hhi : (hi : ℝ) ≤ 2 / step := Int.floor_le _
    have hlo : -2 / step < (lo : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hcc]
    have hrewrite : 2 / step - (-2 / step) = 240 / δ := by dsimp [step]; ring
    have hsmall : 2 ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    rw [show (242 : ℝ) / δ = 240 / δ + 2 / δ by ring]
    linarith
  calc
    (S.card : ℝ) ≤ (I.card : ℝ) ^ 6 := by exact_mod_cast hS
    _ ≤ (242 / δ) ^ 6 := by gcongr
    _ = _ := div_pow _ _ _

private def shading (δ density : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
    ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)

private noncomputable def benchmark (σ r M n : ℝ) : ℝ :=
  r ^ 2 * n / M * (M ^ (-(3 / 2 : ℝ)) * 1 * (r * n)) ^ (-σ)

private theorem coarse_bound :
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  obtain ⟨P, hP, hp⟩ := packing
  refine ⟨P⁻¹, inv_pos.mpr hP, ?_⟩
  intro σ r M density hσ hσ' hr hr' hM hdensity T Z hn hb hx hy
  have hcard : (T.card : ℝ) ≤ P / r ^ 6 := hp r hr hr' T hb hx
  have hn' : (1 : ℝ) ≤ T.card := by exact_mod_cast hn.card_pos
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hr₁ : r ≤ 1 := hr'.trans (by norm_num)
  have hrn : r ≤ r * (T.card : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn' hr.le
  have hmp : (M ^ (-(3 / 2 : ℝ))) ^ (-σ) ≤ M := by
    rw [← Real.rpow_mul hM'.le]
    calc
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
      _ = M := Real.rpow_one M
  have hrp : (r * (T.card : ℝ)) ^ (-σ) ≤ r⁻¹ := by
    calc
      _ ≤ r ^ (-σ) := Real.rpow_le_rpow_of_nonpos hr hrn (neg_nonpos.mpr hσ)
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)
      _ = _ := Real.rpow_neg_one _
  have hbnd : benchmark σ r M T.card ≤ r ^ 2 * (P / r ^ 6) * r⁻¹ := by
    unfold benchmark
    rw [mul_one, Real.mul_rpow (Real.rpow_nonneg hM'.le _) (hr.le.trans hrn)]
    calc
      _ ≤ (r ^ 2 * (P / r ^ 6) / M) * (M * r⁻¹) := by
        have hh : (M ^ (-(3 / 2 : ℝ))) ^ (-σ) * (r * (T.card : ℝ)) ^ (-σ) ≤ M * r⁻¹ :=
          mul_le_mul hmp hrp (Real.rpow_nonneg (hr.le.trans hrn) _) hM'.le
        have hdiv : r ^ 2 * (T.card : ℝ) / M ≤ r ^ 2 * (P / r ^ 6) / M :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (sq_nonneg r)) hM'.le
        exact mul_le_mul hdiv hh (by positivity) (by positivity)
      _ = _ := by field_simp <;> ring
  obtain ⟨p, hpt⟩ := hn
  have hy' : shading r density T Z := hy
  refine le_trans ?_ ((hy' p hpt).2.2.trans (measure_mono
    (subset_iUnion_of_subset p (subset_iUnion_of_subset hpt Subset.rfl))))
  apply ENNReal.ofReal_le_ofReal
  change P⁻¹ * density * r ^ 7 * benchmark σ r M T.card ≤ density * r ^ 2
  calc
    _ ≤ P⁻¹ * density * r ^ 7 * (r ^ 2 * (P / r ^ 6) * r⁻¹) :=
      mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ = _ := by field_simp <;> ring

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2.coarse_bound
