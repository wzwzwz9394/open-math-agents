import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Incidence.CoarsePacketPoints
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem finite_large_weight_subset (P : Finset (Space 2)) (w : Space 2 → ℝ)
    {H B : ℝ} (hP : P.Nonempty) (hH : 0 < H) (hB : 0 < B)
    (hcap : ∀ x ∈ P, w x ≤ B) (hsum : H ≤ ∑ x ∈ P, w x) :
    ∃ A ⊆ P, A.Nonempty ∧ H/(2*B) ≤ (A.card:ℝ) ∧
      ∀ x ∈ A, H/(2*(P.card:ℝ)) ≤ w x := by
  let c := H/(2*(P.card:ℝ))
  let A := P.filter fun x => c ≤ w x
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hbound (x : Space 2) (hx : x ∈ P) :
      w x ≤ (if c ≤ w x then B else 0)+c := by
    by_cases h : c ≤ w x
    · rw [if_pos h]
      exact (hcap x hx).trans (le_add_of_nonneg_right hc.le)
    · rw [if_neg h,zero_add]
      exact (lt_of_not_ge h).le
  have htotal : H ≤ B*(A.card:ℝ)+H/2 := by
    calc
      _ ≤ ∑ x ∈ P, w x := hsum
      _ ≤ ∑ x ∈ P, ((if c ≤ w x then B else 0)+c) := Finset.sum_le_sum hbound
      _ = B*(A.card:ℝ)+H/2 := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul]
        dsimp [A,c]
        field_simp
  have hsize : H/(2*B) ≤ (A.card:ℝ) := (div_le_iff₀ (by positivity)).2 (by linarith only [htotal])
  have hAc : 0 < (A.card:ℝ) := (div_pos hH (by positivity)).trans_le hsize
  exact ⟨A,Finset.filter_subset _ _,Finset.card_pos.mp (Nat.cast_pos.mp hAc),hsize,
    fun x hx => (Finset.mem_filter.mp hx).2⟩
theorem coarse_packet_points {δ Δ s K M H : ℝ}
    (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hM : 0 < M) (hH : 0 < H)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (q : Space 2 → Space 2) (a : Space 2)
    (hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ Δ)
    (hball : ∀ x ∈ P, NormalizedFiniteBallBound δ s K (T x))
    (hcard : ∀ x ∈ P, ((T x).card:ℝ) ≤ M)
    (hweight : H ≤ (coarsePencilWeight P T q a:ℝ)) :
    ∃ A ⊆ P, A.Nonempty ∧ H/(2*(K*Δ^s*M)) ≤ (A.card:ℝ) ∧
      ∀ x ∈ A, H/(2*(P.card:ℝ)) ≤ (((T x).filter fun l => q l = a).card:ℝ) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  apply finite_large_weight_subset P (fun x => (((T x).filter fun l => q l = a).card:ℝ))
    hP hH (by positivity)
  · intro x hx
    have hsub : (T x).filter (fun l => q l = a) ⊆ (T x).filter (fun l => dist l a ≤ Δ) := by
      intro l hl
      obtain ⟨hlT,hla⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hlT,by simpa only [hla] using hnear x hx l hlT⟩
    calc
      _ ≤ (((T x).filter fun l => dist l a ≤ Δ).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ K*Δ^s*((T x).card:ℝ) := normalized_ball_bound_all_radii hs hK (hball x hx) a Δ hδΔ
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcard x hx) (by positivity)
  · simpa only [coarsePencilWeight,Nat.cast_sum] using hweight
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CommonTubeCount
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem common_tube_card_bound {δ r b K : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : 16*δ ≤ r)
    (hR1 : 80*δ/r ≤ 1) (hK : 0 ≤ K)
    (T : Finset (Space 2)) (x y : Space 2) (hx0 : |x 0| ≤ 1)
    (hxy : r ≤ dist x y) (hchart : InBoundedLineChart T)
    (hinc : ∀ l ∈ T, TubeIncident δ x l)
    (hball : NormalizedFiniteBallBound δ b K T) :
    ((T.filter (fun l => TubeIncident δ y l)).card : ℝ) ≤
      K*(80*δ/r)^b*(T.card : ℝ) := by
  let S := T.filter (fun l => TubeIncident δ y l)
  by_cases hS : S.Nonempty
  · obtain ⟨m,hm⟩ := hS
    have hmT := (Finset.mem_filter.mp hm).1
    have hmy := (Finset.mem_filter.mp hm).2
    have hsub : S ⊆ T.filter (fun l => dist l m ≤ 80*δ/r) := by
      intro l hl
      obtain ⟨hlT,hly⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hlT,two_point_tube_parameters_close hδ.le hr hr1 hsmall
        hx0 (hchart l hlT).1 (hchart m hmT).1 (hinc l hlT) hly (hinc m hmT) hmy hxy⟩
    have hR0 : δ ≤ 80*δ/r := by
      apply (le_div_iff₀ hr).2
      nlinarith [mul_le_mul_of_nonneg_left hr1 hδ.le]
    exact (show (S.card : ℝ) ≤ (T.filter (fun l => dist l m ≤ 80*δ/r)).card by
      exact_mod_cast Finset.card_le_card hsub).trans (hball m _ hR0 hR1)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (by positivity) _)) (Nat.cast_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonTubeKernel
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
public noncomputable def truncatedPlanarDistance (δ : ℝ) (x y : Space 2) : ℝ :=
  max δ (min 1 (dist x y))
theorem truncatedPlanarDistance_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (x y : Space 2) :
    0 < truncatedPlanarDistance δ x y ∧ truncatedPlanarDistance δ x y ≤ 1 :=
  ⟨hδ.trans_le (le_max_left _ _),max_le hδ1 (min_le_left _ _)⟩
theorem common_tube_kernel_bound {δ b K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : 0 ≤ b) (hK : 1 ≤ K) (T : Finset (Space 2)) (x y : Space 2)
    (hx0 : |x 0| ≤ 1) (hchart : InBoundedLineChart T)
    (hinc : ∀ l ∈ T, TubeIncident δ x l)
    (hball : NormalizedFiniteBallBound δ b K T) :
    ((T.filter (fun l => TubeIncident δ y l)).card : ℝ) ≤
      K*(80*δ/truncatedPlanarDistance δ x y)^b*(T.card : ℝ) := by
  let r := truncatedPlanarDistance δ x y
  obtain ⟨hr,hr1⟩ := truncatedPlanarDistance_bounds hδ hδ1 x y
  change 0 < r at hr
  change r ≤ 1 at hr1
  by_cases hsmall : 80*δ ≤ r
  · have hlow : 16*δ ≤ r := by linarith
    have hR : 80*δ/r ≤ 1 := (div_le_one hr).2 hsmall
    have hrδ : δ < r := by linarith
    have hdist : r ≤ dist x y := by
      have hm : δ < min 1 (dist x y) := (lt_max_iff.mp hrδ).resolve_left (lt_irrefl _)
      change max δ (min 1 (dist x y)) ≤ dist x y
      rw [max_eq_right hm.le]
      exact min_le_right _ _
    exact common_tube_card_bound hδ hr hr1 hlow hR (zero_le_one.trans hK)
      T x y hx0 hdist hchart hinc hball
  · have hR : 1 ≤ 80*δ/r := (le_div_iff₀ hr).2 (by linarith)
    have hp : 1 ≤ (80*δ/r)^b := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hR hb
    have hm : 1 ≤ K*(80*δ/r)^b := by nlinarith
    calc
      _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_filter_le T _
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
theorem intersect_tube_kernel_bound {δ b K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : 0 ≤ b) (hK : 1 ≤ K) (T U : Finset (Space 2)) (x y : Space 2)
    (hx0 : |x 0| ≤ 1) (hchart : InBoundedLineChart T)
    (hx : ∀ l ∈ T, TubeIncident δ x l) (hy : ∀ l ∈ U, TubeIncident δ y l)
    (hball : NormalizedFiniteBallBound δ b K T) :
    ((T ∩ U).card : ℝ) ≤ K*(80*δ/truncatedPlanarDistance δ x y)^b*(T.card : ℝ) := by
  have hsub : T ∩ U ⊆ T.filter (fun l => TubeIncident δ y l) := by
    intro l hl
    obtain ⟨hlT,hlU⟩ := Finset.mem_inter.mp hl
    exact Finset.mem_filter.mpr ⟨hlT,hy l hlU⟩
  exact (show ((T ∩ U).card : ℝ) ≤ (T.filter (fun l => TubeIncident δ y l)).card by
    exact_mod_cast Finset.card_le_card hsub).trans
      (common_tube_kernel_bound hδ hδ1 hb hK T x y hx0 hchart hx hball)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CommonTubePower
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem truncatedPlanarDistance_inverse_power_le {δ b : ℝ} (_hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (x y : Space 2) :
    (1/truncatedPlanarDistance δ x y)^b ≤
      1+(1/max (dist x y) δ)^b := by
  rcases le_total (dist x y) 1 with hd | hd
  · simp only [truncatedPlanarDistance,min_eq_right hd,max_comm δ (dist x y)]
    linarith
  · simp only [truncatedPlanarDistance,min_eq_left hd,max_eq_right hδ1,
      div_one,Real.one_rpow]
    have hp : 0 ≤ (1/max (dist x y) δ)^b := by positivity
    linarith
theorem intersect_tube_power_bound {δ b K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : 0 ≤ b) (hK : 1 ≤ K) (T U : Finset (Space 2)) (x y : Space 2)
    (hx0 : |x 0| ≤ 1) (hchart : InBoundedLineChart T)
    (hx : ∀ l ∈ T, TubeIncident δ x l) (hy : ∀ l ∈ U, TubeIncident δ y l)
    (hball : NormalizedFiniteBallBound δ b K T) :
    ((T ∩ U).card : ℝ) ≤
      (K*(80*δ)^b*(T.card : ℝ))*(1+(1/max (dist x y) δ)^b) := by
  have hr := (truncatedPlanarDistance_bounds hδ hδ1 x y).1
  have he : (80*δ/truncatedPlanarDistance δ x y)^b =
      (80*δ)^b*(1/truncatedPlanarDistance δ x y)^b := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have hh := intersect_tube_kernel_bound hδ hδ1 hb hK T U x y hx0 hchart hx hy hball
  rw [he] at hh
  apply hh.trans
  have hp := mul_le_mul_of_nonneg_left (truncatedPlanarDistance_inverse_power_le hδ hδ1 x y (b := b))
    (show 0 ≤ K*(80*δ)^b*(T.card : ℝ) by positivity)
  convert hp using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PlanarCriticalPotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped Classical
theorem finite_dyadic_critical_potential (P : Finset (Space 2)) (x : Space 2)
    (N : ℕ) {K t : ℝ} (_hK : 0 ≤ K) (ht : 0 ≤ t)
    (hball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P) :
    (∑ y ∈ P, ENNReal.ofReal ((1/max (dist x y) (1/(2:ℝ)^N))^t)) ≤
      P.card + ENNReal.ofReal ((2:ℝ)^t)*
        (ENNReal.ofReal (K*(P.card:ℝ))+(N:ℝ≥0∞)*ENNReal.ofReal ((K*(P.card:ℝ))*(2:ℝ)^t)) := by
  let μ := planarCountingMeasure P
  have hsmall (j : ℕ) (hj : j ≤ 0+N) :
      μ {y | dist x y < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((K*(P.card : ℝ))*(1/(2:ℝ)^j)^t) := by
    rw [planarCountingMeasure_apply]
    have hr0 : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^j := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by simpa using hj)
    have hr1 : 1/(2:ℝ)^j ≤ 1 := by
      apply (div_le_one (by positivity)).2
      exact one_le_pow₀ (by norm_num)
    have hs : P.filter (fun y => dist x y < 1/(2:ℝ)^j) ⊆
        P.filter (fun y => dist y x ≤ 1/(2:ℝ)^j) := by
      intro y hy
      obtain ⟨hyP,hy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyP,by simpa only [dist_comm] using hy.le⟩
    have hc := (show ((P.filter (fun y => dist x y < 1/(2:ℝ)^j)).card : ℝ) ≤
      (P.filter (fun y => dist y x ≤ 1/(2:ℝ)^j)).card from by exact_mod_cast Finset.card_le_card hs)
    have hh := hc.trans (hball x _ hr0 hr1)
    rw [show (K*(P.card : ℝ))*(1/(2:ℝ)^j)^t = K*(1/(2:ℝ)^j)^t*(P.card : ℝ) by ring]
    exact_mod_cast ENNReal.ofReal_le_ofReal hh
  have hlocal := truncated_scalar_potential_critical μ (fun y => dist x y) (by fun_prop)
    (fun _ => dist_nonneg) ht 0 N hsmall
  simp only [pow_zero,one_div_one,zero_add] at hlocal
  let A := {y : Space 2 | dist x y < 1}
  let F := fun y : Space 2 => ENNReal.ofReal ((1/max (dist x y) (1/(2:ℝ)^N))^t)
  have hfar : (∫⁻ y in Aᶜ, F y ∂μ) ≤ P.card := by
    calc
      _ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂μ := by
        apply setLIntegral_mono' (by measurability)
        intro y hy
        change ¬ dist x y < 1 at hy
        have hd : 1 ≤ max (dist x y) (1/(2:ℝ)^N) :=
          (le_of_not_gt hy).trans (le_max_left _ _)
        have hinv : 1/max (dist x y) (1/(2:ℝ)^N) ≤ 1 :=
          (div_le_one (zero_lt_one.trans_le hd)).2 hd
        exact ENNReal.ofReal_le_one.mpr ((Real.rpow_le_rpow (by positivity) hinv ht).trans_eq (Real.one_rpow _))
      _ ≤ μ univ := by
        simp only [lintegral_one,Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      _ = P.card := by rw [planarCountingMeasure_apply]; simp
  rw [← planarCountingMeasure_lintegral]
  change (∫⁻ y, F y ∂μ) ≤ _
  rw [← lintegral_add_compl F (show MeasurableSet A from by dsimp [A]; measurability)]
  simpa only [mul_assoc,add_comm] using add_le_add hlocal hfar
public noncomputable def planarCriticalConstant (N : ℕ) (t : ℝ) : ℝ :=
  1+(2:ℝ)^t*(1+(N:ℝ)*(2:ℝ)^t)
theorem finite_dyadic_critical_potential_real (P : Finset (Space 2)) (x : Space 2)
    (N : ℕ) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t)
    (hball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P) :
    (∑ y ∈ P, (1/max (dist x y) (1/(2:ℝ)^N))^t) ≤
      K*planarCriticalConstant N t*(P.card:ℝ) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hh := finite_dyadic_critical_potential P x N hK0 ht hball
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity)] at hh
  have he : (P.card:ℝ≥0∞)+ENNReal.ofReal ((2:ℝ)^t)*
      (ENNReal.ofReal (K*(P.card:ℝ))+(N:ℝ≥0∞)*ENNReal.ofReal ((K*(P.card:ℝ))*(2:ℝ)^t)) =
      ENNReal.ofReal ((P.card:ℝ)+(2:ℝ)^t*(K*(P.card:ℝ)+(N:ℝ)*((K*(P.card:ℝ))*(2:ℝ)^t))) := by
    symm
    calc
      _ = ENNReal.ofReal (P.card:ℝ) + ENNReal.ofReal ((2:ℝ)^t) *
          (ENNReal.ofReal (K*(P.card:ℝ)) +
            ENNReal.ofReal (N:ℝ)*ENNReal.ofReal ((K*(P.card:ℝ))*(2:ℝ)^t)) := by
        conv_lhs =>
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ = _ := by simp only [ENNReal.ofReal_natCast]
  rw [he] at hh
  have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh
  have hc := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) P.card)
  unfold planarCriticalConstant
  nlinarith only [hb,hc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PencilFiberEnergy
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
public noncomputable def pencilFiberEnergy (N : ℕ) (τ : ℝ) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ P, if l ∈ T x ∧ l ∈ T y then
    (1/max (dist x y) (1/(2:ℝ)^N))^τ else 0
theorem sum_pencilFiberEnergy (N : ℕ) (τ : ℝ) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) :
    (∑ l ∈ P.biUnion T, pencilFiberEnergy N τ P T l) =
      ∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)*
        (1/max (dist x y) (1/(2:ℝ)^N))^τ := by
  unfold pencilFiberEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have he (l : Space 2) :
      (if l ∈ T x ∧ l ∈ T y then (1/max (dist x y) (1/(2:ℝ)^N))^τ else 0) =
      (if l ∈ T x ∩ T y then (1:ℝ) else 0)*(1/max (dist x y) (1/(2:ℝ)^N))^τ := by
    by_cases hlx : l ∈ T x <;> by_cases hly : l ∈ T y <;> simp [hlx,hly]
  simp_rw [he]
  rw [← Finset.sum_mul,sum_tube_membership (P.biUnion T) (T x ∩ T y)
    (fun l hl => Finset.mem_biUnion.mpr ⟨x,hx,(Finset.mem_inter.mp hl).1⟩)]
theorem nonnegative_power_le_one_add {a u v : ℝ} (ha : 0 < a)
    (hu : 0 ≤ u) (huv : u ≤ v) : a^u ≤ 1+a^v := by
  by_cases hsmall : a ≤ 1
  · exact (Real.rpow_le_one ha.le hsmall hu).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hsmall)) huv).trans
      (le_add_of_nonneg_left (by norm_num))
theorem common_tube_weighted_bound {δ s t K M : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (P Q : Finset (Space 2)) (x y : Space 2)
    (hx : |x 0| ≤ 1) (hchart : InBoundedLineChart P)
    (hincx : ∀ l ∈ P, TubeIncident δ x l) (hincy : ∀ l ∈ Q, TubeIncident δ y l)
    (hreg : NormalizedFiniteBallBound δ s K P) (hcard : (P.card:ℝ) ≤ M) :
    ((P ∩ Q).card:ℝ)*(1/max (dist x y) δ)^(t-s) ≤
      (K*(80*δ)^s*M)*(1+2*(1/max (dist x y) δ)^t) := by
  let a := 1/max (dist x y) δ
  have ha : 0 < a := one_div_pos.mpr (hδ.trans_le (le_max_right _ _))
  have hk := intersect_tube_power_bound hδ hδ1 hs hK P Q x y hx hchart hincx hincy hreg
  have hkm : (K*(80*δ)^s*(P.card:ℝ)) ≤ K*(80*δ)^s*M :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  have hpower : a^(t-s)*(1+a^s) ≤ 1+2*a^t := by
    have hlo := nonnegative_power_le_one_add ha (sub_nonneg.mpr hst)
      (show t-s ≤ t by linarith only [hs])
    have he : a^(t-s)*a^s = a^t := by
      rw [← Real.rpow_add ha]
      congr 1
      ring
    rw [mul_add,mul_one,he]
    linarith only [hlo]
  calc
    _ ≤ ((K*(80*δ)^s*(P.card:ℝ))*(1+a^s))*a^(t-s) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ ((K*(80*δ)^s*M)*(1+a^s))*a^(t-s) := by gcongr
    _ = (K*(80*δ)^s*M)*(a^(t-s)*(1+a^s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
theorem pencil_fiber_energy_average (N : ℕ) {s t K M : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    (∑ l ∈ P.biUnion T, pencilFiberEnergy N (t-s) P T l) ≤
      (K*(80*(1/(2:ℝ)^N))^s*M)*(1+2*K*planarCriticalConstant N t)*(P.card:ℝ)^2 := by
  let δ := 1/(2:ℝ)^N
  let C := K*(80*δ)^s*M
  let k := fun x y : Space 2 => (1/max (dist x y) δ)^t
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have ht : 0 ≤ t := hs.trans hst
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpotential : (∑ x ∈ P, ∑ y ∈ P, k x y) ≤
      K*planarCriticalConstant N t*(P.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _x ∈ P, K*planarCriticalConstant N t*(P.card:ℝ) :=
        Finset.sum_le_sum fun x _ => finite_dyadic_critical_potential_real P x N hK ht hPball
      _ = _ := by simp; ring
  rw [sum_pencilFiberEnergy]
  calc
    _ ≤ ∑ x ∈ P, ∑ y ∈ P, C*(1+2*k x y) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact common_tube_weighted_bound hδ hδ1 hs hst hK hM (T x) (T y) x y
        (hPchart x hx).1 (hT x hx).1 (hT x hx).2.2.2 (hT y hy).2.2.2
        (hT x hx).2.1 (hT x hx).2.2.1
    _ = C*((P.card:ℝ)^2+2*(∑ x ∈ P, ∑ y ∈ P, k x y)) := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        mul_one,← Finset.mul_sum]
      ring
    _ ≤ C*((P.card:ℝ)^2+2*(K*planarCriticalConstant N t*(P.card:ℝ)^2)) := by gcongr
    _ = _ := by dsimp [C]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteEnergyRegularity
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem finite_planar_energy_regular_subset (N : ℕ) {τ B : ℝ}
    (hτ : 0 ≤ τ) (hB : 0 < B) (P : Finset (Space 2)) (hP : P.Nonempty)
    (henergy : (∑ x ∈ P, ∑ y ∈ P,
      (1/max (dist x y) (1/(2:ℝ)^N))^τ) ≤ B*(P.card:ℝ)^2) :
    ∃ S ⊆ P, S.Nonempty ∧ (P.card:ℝ)/2 ≤ (S.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) τ (4*B*(2:ℝ)^τ) S := by
  let δ := 1/(2:ℝ)^N
  let k := fun x y : Space 2 => (1/max (dist x y) δ)^τ
  let f := fun x => ∑ y ∈ P, k x y
  let S := P.filter fun x => f x ≤ 2*(B*(P.card:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hb : 0 < B*(P.card:ℝ) := mul_pos hB hPc
  have hf (x : Space 2) : 0 ≤ f x := Finset.sum_nonneg fun y _ => by dsimp [k]; positivity
  have hhalf : (P.card:ℝ)/2 ≤ (S.card:ℝ) := by
    apply finite_low_half P f hb (fun x _ => hf x)
    change (∑ x ∈ P, ∑ y ∈ P, k x y) ≤ _
    convert henergy using 1
    ring
  have hSc : 0 < (S.card:ℝ) := by linarith only [hhalf,hPc]
  have hS : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hSc)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  refine ⟨S,hSP,hS,hhalf,?_⟩
  intro u r hr _
  have hr0 : 0 < r := hδ.trans_le hr
  let F := S.filter fun x => dist x u ≤ r
  by_cases hF : F.Nonempty
  · obtain ⟨x,hxF⟩ := hF
    obtain ⟨hxS,hxu⟩ := Finset.mem_filter.mp hxF
    have hfx : f x ≤ 2*(B*(P.card:ℝ)) := (Finset.mem_filter.mp hxS).2
    have hweight (y : Space 2) (hyF : y ∈ F) : 1 ≤ (2*r)^τ*k x y := by
      have hyu := (Finset.mem_filter.mp hyF).2
      have hd : dist x y ≤ 2*r := by
        have hh := dist_triangle x u y
        rw [dist_comm u y] at hh
        linarith only [hh,hxu,hyu]
      have hmax : max (dist x y) δ ≤ 2*r := max_le hd (by linarith only [hr,hδ])
      have hmaxpos : 0 < max (dist x y) δ := hδ.trans_le (le_max_right _ _)
      have hbase : 1 ≤ (2*r)*(1/max (dist x y) δ) := by
        rw [mul_one_div]
        exact (le_div_iff₀ hmaxpos).2 (by simpa only [one_mul] using hmax)
      dsimp [k]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.one_le_rpow hbase hτ
    have hcount : (F.card:ℝ) ≤ (2*r)^τ*f x := by
      calc
        _ = ∑ _y ∈ F, (1:ℝ) := by simp
        _ ≤ ∑ y ∈ F, (2*r)^τ*k x y := Finset.sum_le_sum hweight
        _ = (2*r)^τ*∑ y ∈ F, k x y := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hSP)
            (fun y _ _ => by dsimp [k]; positivity)) (by positivity)
    calc
      _ ≤ (2*r)^τ*f x := hcount
      _ ≤ (2*r)^τ*(2*(B*(P.card:ℝ))) := mul_le_mul_of_nonneg_left hfx (by positivity)
      _ ≤ (2*r)^τ*(2*(B*(2*(S.card:ℝ)))) := by gcongr; linarith only [hhalf]
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le]; ring
  · change (F.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity
public noncomputable def pencilFiber (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : Finset (Space 2) :=
  P.filter fun x => l ∈ T x
theorem pencilFiber_card (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) :
    ((pencilFiber P T l).card:ℝ) = tubeDegree P T l := by
  simp only [pencilFiber,tubeDegree,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]
theorem pencilFiber_energy (N : ℕ) (τ : ℝ) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) :
    (∑ x ∈ pencilFiber P T l, ∑ y ∈ pencilFiber P T l,
      (1/max (dist x y) (1/(2:ℝ)^N))^τ) = pencilFiberEnergy N τ P T l := by
  simp only [pencilFiber,pencilFiberEnergy,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : l ∈ T x <;> simp [hx]
theorem pencil_fiber_regular_subset (N : ℕ) {τ B : ℝ}
    (hτ : 0 ≤ τ) (hB : 0 < B) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2)
    (hdegree : 0 < tubeDegree P T l)
    (henergy : pencilFiberEnergy N τ P T l ≤ B*(tubeDegree P T l)^2) :
    ∃ S ⊆ P, S.Nonempty ∧ tubeDegree P T l/2 ≤ (S.card:ℝ) ∧
      (∀ x ∈ S, l ∈ T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) τ (4*B*(2:ℝ)^τ) S := by
  have hF : (pencilFiber P T l).Nonempty := by
    apply Finset.card_pos.mp
    have hc : (0:ℝ) < (pencilFiber P T l).card := by
      rw [pencilFiber_card]
      exact hdegree
    exact Nat.cast_pos.mp hc
  obtain ⟨S,hSF,hS,hhalf,hreg⟩ := finite_planar_energy_regular_subset N hτ hB
    (pencilFiber P T l) hF (by simpa only [pencilFiber_energy,pencilFiber_card] using henergy)
  exact ⟨S,hSF.trans (Finset.filter_subset _ _),hS,
    by simpa only [pencilFiber_card] using hhalf,
    fun x hx => (Finset.mem_filter.mp (hSF hx)).2,hreg⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PencilEnergyPruning
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem high_energy_incidence_bound (U : Finset (Space 2)) (f g : Space 2 → ℝ)
    {Q E H : ℝ} (hQ : 0 ≤ Q) (hg : ∀ l ∈ U, 0 ≤ g l)
    (hE : (∑ l ∈ U, g l) ≤ E) (hH : (∑ l ∈ U, (f l)^2) ≤ H) :
    Q*(∑ l ∈ U.filter (fun l => Q < g l), f l)^2 ≤ E*H := by
  let B := U.filter fun l => Q < g l
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hH
  have hc : Q*(B.card:ℝ) ≤ E := by
    calc
      _ = ∑ _l ∈ B, Q := by simp; ring
      _ ≤ ∑ l ∈ B, g l := Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.le
      _ ≤ ∑ l ∈ U, g l := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun l hl _ => hg l hl)
      _ ≤ E := hE
  have hs : (∑ l ∈ B, f l)^2 ≤ (B.card:ℝ)*H := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun l _ _ => sq_nonneg (f l))).trans hH) (Nat.cast_nonneg _))
  calc
    _ ≤ Q*((B.card:ℝ)*H) := mul_le_mul_of_nonneg_left hs hQ
    _ = (Q*(B.card:ℝ))*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hH0
theorem sum_pencil_intersection (P B : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) :
    (∑ x ∈ P, ((T x ∩ B).card:ℝ)) = ∑ l ∈ B, tubeDegree P T l := by
  unfold tubeDegree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext l
  simp only [Finset.mem_inter,Finset.mem_filter,and_comm]
theorem prune_high_energy_pencils (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (g : Space 2 → ℝ)
    {m Q E H : ℝ} (hP : P.Nonempty) (hm : 0 < m) (hQ : 0 < Q)
    (hcard : ∀ x ∈ P, m ≤ ((T x).card:ℝ))
    (hg : ∀ l ∈ P.biUnion T, 0 ≤ g l)
    (hE : (∑ l ∈ P.biUnion T, g l) ≤ E)
    (hH : (∑ l ∈ P.biUnion T, (tubeDegree P T l)^2) ≤ H)
    (hbudget : 16*E*H ≤ Q*(m*(P.card:ℝ))^2) :
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ)/2 ≤ (R.card:ℝ) ∧
      ∀ x ∈ R, m/2 ≤ ((T x |>.filter fun l => g l ≤ Q).card:ℝ) := by
  let U := P.biUnion T
  let B := U.filter fun l => Q < g l
  let bad := fun x => ((T x ∩ B).card:ℝ)
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hI0 : 0 ≤ ∑ l ∈ B, tubeDegree P T l :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun x _ => by split <;> norm_num
  have hweighted := high_energy_incidence_bound U (tubeDegree P T) g hQ.le hg hE hH
  have hI : (∑ l ∈ B, tubeDegree P T l) ≤ m*(P.card:ℝ)/4 := by
    have hh : Q*(16*(∑ l ∈ B, tubeDegree P T l)^2) ≤ Q*(m*(P.card:ℝ))^2 := by
      calc
        _ = 16*(Q*(∑ l ∈ B, tubeDegree P T l)^2) := by ring
        _ ≤ 16*(E*H) := mul_le_mul_of_nonneg_left hweighted (by norm_num)
        _ ≤ _ := by nlinarith only [hbudget]
    have hh' := (mul_le_mul_iff_right₀ hQ).mp hh
    have hmP : 0 < m*(P.card:ℝ) := mul_pos hm hPc
    nlinarith only [hh',hI0,hmP]
  have hsum : (∑ x ∈ P, bad x) ≤ (m/4)*(P.card:ℝ) := by
    rw [show (∑ x ∈ P, bad x) = ∑ l ∈ B, tubeDegree P T l from sum_pencil_intersection P B T]
    nlinarith only [hI]
  let R := P.filter fun x => bad x ≤ 2*(m/4)
  have hhalf : (P.card:ℝ)/2 ≤ (R.card:ℝ) :=
    finite_low_half P bad (by positivity) (fun x _ => Nat.cast_nonneg _) hsum
  have hRc : 0 < (R.card:ℝ) := by linarith only [hhalf,hPc]
  refine ⟨R,Finset.filter_subset _ _,Finset.card_pos.mp (Nat.cast_pos.mp hRc),hhalf,?_⟩
  intro x hx
  obtain ⟨hxP,hxb⟩ := Finset.mem_filter.mp hx
  have he : T x ∩ B = (T x).filter fun l => ¬ g l ≤ Q := by
    ext l
    simp only [B,U,Finset.mem_inter,Finset.mem_filter,not_le]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,Finset.mem_biUnion.mpr ⟨x,hxP,h.1⟩,h.2⟩
  have hp : (((T x).filter fun l => g l ≤ Q).card:ℝ) + bad x = (T x).card := by
    dsimp [bad]
    rw [he]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T x) (fun l => g l ≤ Q)
  linarith only [hp,hxb,hcard x hxP]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenPacketSelection
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem weighted_dyadic_size_band (P : Finset (Space 2))
    (b : Space 2 → ℕ) (w : Space 2 → ℝ) (M : ℕ)
    (hb : ∀ x ∈ P, 0 < b x ∧ b x ≤ M)
    (hW : 0 < ∑ x ∈ P, w x) :
    let J := Nat.log 2 M+1
    ∃ k : ℕ, ∃ B ⊆ P, B.Nonempty ∧
      (∑ x ∈ P, w x) ≤ (J:ℝ)*(∑ x ∈ B, w x) ∧
      ∀ x ∈ B, 2^k ≤ b x ∧ b x < 2^(k+1) := by
  let J := Nat.log 2 M+1
  let f := fun x => Nat.log 2 (b x)
  let W := ∑ x ∈ P, w x
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hmap : ∀ x ∈ P, f x ∈ Finset.range J := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hb x hx).2))
  have hdiv : (Finset.range J).card • (W/(J:ℝ)) ≤ W := by
    simp only [Finset.card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hJ.ne']
  obtain ⟨k,_,hk⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmap
    (show (Finset.range J).Nonempty from ⟨0,Finset.mem_range.mpr (by dsimp [J]; omega)⟩) hdiv
  let B := P.filter fun x => f x = k
  have hsum : W ≤ (J:ℝ)*(∑ x ∈ B, w x) := by
    simpa only [mul_comm] using (div_le_iff₀ hJ).mp hk
  have hB : B.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,mul_zero] at hsum
    exact hW.not_ge hsum
  refine ⟨k,B,Finset.filter_subset _ _,hB,hsum,?_⟩
  intro x hx
  obtain ⟨hxP,hxk⟩ := Finset.mem_filter.mp hx
  dsimp [f] at hxk
  rw [← hxk]
  exact ⟨Nat.pow_log_le_self 2 (hb x hxP).1.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
theorem freeze_coarse_packet_sizes (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (b : Space 2 → ℕ) (D : ℕ)
    {m M : ℝ} (hP : P.Nonempty) (hm : 0 < m) (hM : 0 < M)
    (hcard : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M)
    (hb : ∀ l ∈ P.biUnion T, 0 < b l ∧ b l ≤ D) :
    let J := Nat.log 2 D+1
    ∃ k : ℕ, ∃ B ⊆ P.biUnion T, B.Nonempty ∧
      (∀ l ∈ B, 2^k ≤ b l ∧ b l < 2^(k+1)) ∧
      ∃ R ⊆ P, R.Nonempty ∧ m*(P.card:ℝ)/(2*(J:ℝ)*M) ≤ (R.card:ℝ) ∧
        ∀ x ∈ R, m/(2*(J:ℝ)) ≤ ((T x ∩ B).card:ℝ) := by
  let J := Nat.log 2 D+1
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hI : m*(P.card:ℝ) ≤ ∑ l ∈ P.biUnion T, tubeDegree P T l := by
    rw [sum_tubeDegree]
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hcard x hx).1
  obtain ⟨k,B,hBU,hB,hmass,hband⟩ := weighted_dyadic_size_band (P.biUnion T) b
    (tubeDegree P T) D hb ((mul_pos hm hPc).trans_le hI)
  have hretained : m*(P.card:ℝ)/(J:ℝ) ≤ ∑ x ∈ P, ((T x ∩ B).card:ℝ) := by
    rw [sum_pencil_intersection]
    apply (div_le_iff₀ hJ).2
    simpa only [mul_comm] using hI.trans hmass
  obtain ⟨R,hRP,hR,hsize,hlarge⟩ := finite_large_weight_subset P
    (fun x => ((T x ∩ B).card:ℝ)) hP (div_pos (mul_pos hm hPc) hJ) hM
    (fun x hx => (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
      (hcard x hx).2) hretained
  refine ⟨k,B,hBU,hB,hband,R,hRP,hR,?_,?_⟩
  · convert hsize using 1
    dsimp [J]
    field_simp
  · intro x hx
    have hh := hlarge x hx
    convert hh using 1
    dsimp [J]
    field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PlanarBaselineIncidence
section
namespace OAI
namespace Falconer
open Set
open scoped BigOperators
open scoped Classical
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PencilSecondMoment
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem pencil_second_moment_bound (N : ℕ) {s t K M : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    (∑ l ∈ P.biUnion T, (tubeDegree P T l)^2) ≤
      (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)*(P.card:ℝ)^2 := by
  let δ := 1/(2:ℝ)^N
  let C := K*(80*δ)^s*M
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hrow (x : Space 2) (hx : x ∈ P) :
      (∑ y ∈ P, ((T x ∩ T y).card:ℝ)) ≤ C*(1+K*planarPotentialConstant s t)*(P.card:ℝ) := by
    have hM : 0 ≤ M := (Nat.cast_nonneg (T x).card).trans (hT x hx).2.2.1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpot := finite_dyadic_truncated_potential_real P x N hK hs hst hPball
    calc
      _ ≤ ∑ y ∈ P, C*(1+(1/max (dist x y) δ)^s) := by
        apply Finset.sum_le_sum
        intro y hy
        apply (intersect_tube_power_bound hδ hδ1 hs hK (T x) (T y) x y
          (hPchart x hx).1 (hT x hx).1 (hT x hx).2.2.2
          (hT y hy).2.2.2 (hT x hx).2.1).trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT x hx).2.2.1
          (by positivity)) (by positivity)
      _ = C*((P.card:ℝ)+∑ y ∈ P, (1/max (dist x y) δ)^s) := by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [← Finset.mul_sum]
        ring
      _ ≤ C*((P.card:ℝ)+K*planarPotentialConstant s t*(P.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpot) hC
      _ = _ := by ring
  rw [sum_tubeDegree_sq]
  calc
    _ ≤ ∑ _x ∈ P, C*(1+K*planarPotentialConstant s t)*(P.card:ℝ) :=
      Finset.sum_le_sum hrow
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; dsimp [C]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.VariableBaselineIncidence
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem planar_variable_baseline_incidence (N : ℕ) {s t K m M : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    m^2 ≤ ((P.biUnion T).card:ℝ)*
      ((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)) := by
  let C := (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)
  have hI : m*(P.card:ℝ) ≤ ∑ x ∈ P, ((T x).card:ℝ) := by
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hT x hx).1
  have hH := pencil_second_moment_bound N hs hst hK P T hPchart hPball
    (fun x hx => ⟨(hT x hx).2.2.1,(hT x hx).2.2.2.1,(hT x hx).2.1,(hT x hx).2.2.2.2⟩)
  have hh : (m*(P.card:ℝ))^2 ≤ ((P.biUnion T).card:ℝ)*(C*(P.card:ℝ)^2) := by
    calc
      _ ≤ (∑ x ∈ P, ((T x).card:ℝ))^2 :=
        (sq_le_sq₀ (by positivity) (Finset.sum_nonneg fun x _ => Nat.cast_nonneg _)).2 hI
      _ ≤ ((P.biUnion T).card:ℝ)*(∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card:ℝ)) :=
        tube_union_second_moment P T
      _ = ((P.biUnion T).card:ℝ)*(∑ l ∈ P.biUnion T, (tubeDegree P T l)^2) := by
        rw [sum_tubeDegree_sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hPc)).1
  exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
theorem packet_size_from_variable_incidence (N : ℕ) {s t K m M n B : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 ≤ m) (hM : 0 ≤ M) (hn : 0 ≤ n)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (b : Space 2 → ℕ) (hb : ∀ l ∈ P.biUnion T, n ≤ (b l:ℝ))
    (htotal : (∑ l ∈ P.biUnion T, (b l:ℝ)) ≤ B) :
    n*m^2 ≤ B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)) := by
  let C := (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)
  have hC : 0 ≤ C := by
    have hp := planarPotentialConstant_pos hst
    have hk : 0 ≤ K := zero_le_one.trans hK
    dsimp [C]
    positivity
  have hc : n*((P.biUnion T).card:ℝ) ≤ B := by
    calc
      _ = ∑ _l ∈ P.biUnion T, n := by simp; ring
      _ ≤ ∑ l ∈ P.biUnion T, (b l:ℝ) := Finset.sum_le_sum hb
      _ ≤ _ := htotal
  calc
    _ ≤ n*(((P.biUnion T).card:ℝ)*C) := mul_le_mul_of_nonneg_left
      (planar_variable_baseline_incidence N hs hst hK hm P T hP hPchart hPball hT) hn
    _ = (n*((P.biUnion T).card:ℝ))*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hC
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarsePencilSize
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem uniform_pencil_size_band {δ t K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty) :
    let J := Nat.log 2 (P.biUnion T).card+1
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ (J:ℝ)*(R.card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*(J:ℝ)) R ∧
      ∀ x ∈ R, (2:ℝ)^k ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*(2:ℝ)^k := by
  obtain ⟨k,R,hRP,hR,hmass,hband⟩ := weighted_dyadic_size_band P
    (fun x => (T x).card) (fun _ => 1) (P.biUnion T).card (fun x hx =>
      ⟨(hT x hx).card_pos,Finset.card_le_card (Finset.subset_biUnion_of_mem T hx)⟩)
    (by simpa using (Nat.cast_pos.mpr hP.card_pos : (0:ℝ) < P.card))
  have hsize : (P.card:ℝ) ≤ (Nat.log 2 (P.biUnion T).card+1:ℕ)*(R.card:ℝ) := by
    simpa using hmass
  refine ⟨k,R,hRP,hR,hsize,normalized_finite_ball_bound_subset hδ hK hRP hsize hPball,?_⟩
  intro x hx
  have hlo : (2:ℝ)^k ≤ ((T x).card:ℝ) := by exact_mod_cast (hband x hx).1
  have hup : ((T x).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hband x hx).2
  exact ⟨hlo,by simpa only [pow_succ,mul_comm] using hup.le⟩
theorem comparable_pencil_size_upper (N : ℕ) {s t K m L : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 < m) (_hL : 0 ≤ L)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*m ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ L) :
    m ≤ 2*L*K*(80*(1/(2:ℝ)^N))^s*(1+K*planarPotentialConstant s t) := by
  have hp := planarPotentialConstant_pos hst
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hb := planar_variable_baseline_incidence N hs hst hK hm.le P T hP hPchart hPball hT
  have hh : m^2 ≤ L*((K*(80*(1/(2:ℝ)^N))^s*(2*m))*(1+K*planarPotentialConstant s t)) :=
    hb.trans (mul_le_mul_of_nonneg_right hunion (by positivity))
  apply (mul_le_mul_iff_left₀ hm).1
  nlinarith only [hh]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenPacketRegularity
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem freeze_regular_packets {δ s t K m M : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hm : 0 < m) (hM : 0 < M)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
      NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, TubeIncident δ x l)
    (b : Space 2 → ℕ) (D : ℕ) (hb : ∀ l ∈ P.biUnion T, 0 < b l ∧ b l ≤ D) :
    let J := Nat.log 2 D+1
    let F := 2*(J:ℝ)*M/m
    ∃ k : ℕ, ∃ B ⊆ P.biUnion T, B.Nonempty ∧
      (∀ l ∈ B, 2^k ≤ b l ∧ b l < 2^(k+1)) ∧
      ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ F*(R.card:ℝ) ∧
        NormalizedFiniteBallBound δ t (K*F) R ∧
        ∀ x ∈ R, (T x ∩ B).Nonempty ∧ m/(2*(J:ℝ)) ≤ ((T x ∩ B).card:ℝ) ∧
          InBoundedLineChart (T x ∩ B) ∧ FiniteSeparatedAt δ (T x ∩ B) ∧
          NormalizedFiniteBallBound δ s (K*F) (T x ∩ B) ∧
          ∀ l ∈ T x ∩ B, TubeIncident δ x l := by
  let J := Nat.log 2 D+1
  let F := 2*(J:ℝ)*M/m
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨k,B,hBU,hB,hband,R,hRP,hR,hsize,hlarge⟩ := freeze_coarse_packet_sizes
    P T b D hP hm hM (fun x hx => ⟨(hT x hx).1,(hT x hx).2.1⟩) hb
  have hPsize : (P.card:ℝ) ≤ F*(R.card:ℝ) := by
    have hh := (div_le_iff₀ (show 0 < 2*(J:ℝ)*M by positivity)).1 hsize
    calc
      _ ≤ (2*(J:ℝ)*M)*(R.card:ℝ)/m := (le_div_iff₀ hm).2 (by nlinarith only [hh])
      _ = _ := by dsimp [F]; ring
  refine ⟨k,B,hBU,hB,hband,R,hRP,hR,hPsize,
    normalized_finite_ball_bound_subset hδ.le hK hRP hPsize hPball,?_⟩
  intro x hx
  have hxP := hRP hx
  have ht := hT x hxP
  have hcard : 0 < ((T x ∩ B).card:ℝ) := (div_pos hm (by positivity)).trans_le (hlarge x hx)
  have hTsize : ((T x).card:ℝ) ≤ F*((T x ∩ B).card:ℝ) := by
    calc
      _ ≤ M := ht.2.1
      _ = F*(m/(2*(J:ℝ))) := by dsimp [F]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge x hx) hF.le
  refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp hcard),hlarge x hx,
    (fun l hl => ht.2.2.1 l (Finset.mem_inter.mp hl).1),
    finiteSeparatedAt_subset Finset.inter_subset_left ht.2.2.2.1,
    normalized_finite_ball_bound_subset hδ.le hK Finset.inter_subset_left hTsize ht.2.2.2.2.1,
    fun l hl => ht.2.2.2.2.2 l (Finset.mem_inter.mp hl).1⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenCoarseConfiguration
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem frozen_coarse_configuration {δ s t K m M : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hm : 0 < m) (hM : 0 < M)
    (P : Finset (Space 2)) (T G : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
      NormalizedFiniteBallBound δ s K (T x) ∧ ∀ l ∈ T x, TubeIncident δ x l)
    (D : ℕ) (hG : ∀ a ∈ P.biUnion T, (G a).Nonempty ∧ (G a).card ≤ D) :
    let J := Nat.log 2 D+1
    let F := 2*(J:ℝ)*M/m
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ F*(R.card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*F) R ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ x ∈ R, U x ⊆ T x ∧ (U x).Nonempty ∧
          m/(2*(J:ℝ)) ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ M ∧
          InBoundedLineChart (U x) ∧ FiniteSeparatedAt δ (U x) ∧
          NormalizedFiniteBallBound δ s (K*F) (U x) ∧ ∀ l ∈ U x, TubeIncident δ x l) ∧
        R.biUnion U ⊆ P.biUnion T ∧
        (∑ a ∈ R.biUnion U, ((G a).card:ℝ)) ≤ ∑ a ∈ P.biUnion T, ((G a).card:ℝ) ∧
        ∃ k : ℕ, ∀ a ∈ R.biUnion U, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1) := by
  obtain ⟨k,B,hBU,_,hband,R,hRP,hR,hsize,hRball,hU⟩ := freeze_regular_packets
    hδ hK hm hM P T hP hPball hT (fun a => (G a).card) D
    (fun a ha => ⟨(hG a ha).1.card_pos,(hG a ha).2⟩)
  let U := fun x => T x ∩ B
  have hcover : R.biUnion U ⊆ P.biUnion T := by
    intro a ha
    obtain ⟨x,hx,ha⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨x,hRP hx,(Finset.mem_inter.mp ha).1⟩
  refine ⟨R,hRP,hR,hsize,hRball,U,?_,hcover,?_,k,?_⟩
  · intro x hx
    obtain ⟨hne,hlo,hchart,hsep,hball,hinc⟩ := hU x hx
    exact ⟨Finset.inter_subset_left,hne,hlo,
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (hT x (hRP hx)).2.1,
      hchart,hsep,hball,hinc⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg hcover (fun a _ _ => Nat.cast_nonneg _)
  · intro a ha
    obtain ⟨x,_,ha⟩ := Finset.mem_biUnion.mp ha
    exact hband a (Finset.mem_inter.mp ha).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.ComparableFrozenPencils
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem comparable_frozen_pencils {δ s t K : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T G : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
      FiniteSeparatedAt δ (T x) ∧ NormalizedFiniteBallBound δ s K (T x) ∧
      ∀ l ∈ T x, TubeIncident δ x l)
    (D : ℕ) (hG : ∀ a ∈ P.biUnion T, (G a).Nonempty ∧ (G a).card ≤ D) :
    let J₁ := Nat.log 2 (P.biUnion T).card+1
    let J₂ := Nat.log 2 D+1
    let F := 4*(J₁:ℝ)*(J₂:ℝ)
    ∃ m : ℝ, 0 < m ∧ ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ F*(R.card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*F) R ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ x ∈ R, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*m ∧
          U x ⊆ T x ∧ (U x).Nonempty ∧
          m/(2*(J₂:ℝ)) ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ 2*m ∧
          InBoundedLineChart (U x) ∧ FiniteSeparatedAt δ (U x) ∧
          NormalizedFiniteBallBound δ s (K*F) (U x) ∧
          ∀ l ∈ U x, TubeIncident δ x l) ∧
        R.biUnion U ⊆ P.biUnion T ∧
        (∑ a ∈ R.biUnion U, ((G a).card:ℝ)) ≤ ∑ a ∈ P.biUnion T, ((G a).card:ℝ) ∧
        ∃ k : ℕ, ∀ a ∈ R.biUnion U, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1) := by
  let J₁ := Nat.log 2 (P.biUnion T).card+1
  let J₂ := Nat.log 2 D+1
  let F := 4*(J₁:ℝ)*(J₂:ℝ)
  have hJ₁ : 1 ≤ (J₁:ℝ) := by dsimp [J₁]; exact_mod_cast Nat.le_add_left 1 _
  have hJ₂ : 0 < (J₂:ℝ) := by dsimp [J₂]; positivity
  have hK0 := zero_le_one.trans hK
  have hKJ : 0 ≤ K*(J₁:ℝ) := by positivity
  obtain ⟨j,Q,hQP,hQ,hsize,hQball,hband⟩ := uniform_pencil_size_band hδ.le hK0 P T hP hPball
    (fun x hx => (hT x hx).1)
  let m : ℝ := 2^j
  have hm : 0 < m := by dsimp [m]; positivity
  have hTQ (x : Space 2) (hx : x ∈ Q) : m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ 2*m ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
      NormalizedFiniteBallBound δ s (K*(J₁:ℝ)) (T x) ∧ ∀ l ∈ T x, TubeIncident δ x l := by
    refine ⟨(hband x hx).1,(hband x hx).2,(hT x (hQP hx)).2.1,(hT x (hQP hx)).2.2.1,?_,
      (hT x (hQP hx)).2.2.2.2⟩
    intro z r hr hr1
    exact ((hT x (hQP hx)).2.2.2.1 z r hr hr1).trans (by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hδ.le.trans hr) _)
      exact le_mul_of_one_le_right hK0 hJ₁)
  have hQT : Q.biUnion T ⊆ P.biUnion T := Finset.biUnion_subset_biUnion_of_subset_left T hQP
  obtain ⟨R,hRQ,hR,hsizeR,hRb,U,hU,hUT,hGsum,k,hGband⟩ := frozen_coarse_configuration hδ hKJ hm
    (mul_pos (by norm_num) hm) Q T G hQ hQball hTQ D (fun a ha => hG a (hQT ha))
  have he : 2*(J₂:ℝ)*(2*m)/m = 4*(J₂:ℝ) := by field_simp; ring
  rw [he] at hsizeR hRb hU
  have hconst : (K*(J₁:ℝ))*(4*(J₂:ℝ)) = K*F := by dsimp [F]; ring
  rw [hconst] at hRb hU
  refine ⟨m,hm,R,hRQ.trans hQP,hR,?_,hRb,U,?_,hUT.trans hQT,?_,k,hGband⟩
  · calc
      (P.card:ℝ) ≤ (J₁:ℝ)*(Q.card:ℝ) := hsize
      _ ≤ (J₁:ℝ)*((4*(J₂:ℝ))*(R.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hsizeR (zero_le_one.trans hJ₁)
      _ = _ := by ring
  · intro x hx
    obtain ⟨hsub,hne,hlo,hup,hchart,hsep,hball,hinc⟩ := hU x hx
    exact ⟨(hband x (hRQ hx)).1,(hband x (hRQ hx)).2,hsub,hne,hlo,hup,hchart,hsep,hball,hinc⟩
  · exact hGsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hQT (fun _ _ _ => Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FinePacketCounts
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
public noncomputable def fineCoarsePacket (Δ : ℝ) (C : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (a : Space 2) : Finset (Space 2) :=
  (C.biUnion T).filter fun l =>
    ∃ c ∈ C, l ∈ T c ∧ roundedIncidentLine Δ c (l 0) = a
theorem fineCoarsePacket_nonempty {Δ : ℝ} (C : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) {a : Space 2}
    (ha : a ∈ C.biUnion fun c => (T c).image (fun l => roundedIncidentLine Δ c (l 0))) :
    (fineCoarsePacket Δ C T a).Nonempty := by
  obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨l,hl,he⟩ := Finset.mem_image.mp ha
  exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c,hc,hl⟩,c,hc,hl,he⟩⟩
theorem fineCoarsePacket_card_le (Δ : ℝ) (C : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (a : Space 2) :
    (fineCoarsePacket Δ C T a).card ≤ (C.biUnion T).card :=
  Finset.card_filter_le _ _
theorem sum_fineCoarsePacket_card {Δ : ℝ} (hΔ : 0 < Δ)
    (C : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hc : ∀ c ∈ C, |c 0| ≤ 1)
    (hres : ∀ c ∈ C, ∀ l ∈ T c, |c 1-l 0*c 0-l 1| ≤ 4*Δ) :
    (∑ a ∈ C.biUnion (fun c => (T c).image (fun l => roundedIncidentLine Δ c (l 0))),
      (fineCoarsePacket Δ C T a).card) ≤ 13*(C.biUnion T).card := by
  let V := C.biUnion fun c => (T c).image (fun l => roundedIncidentLine Δ c (l 0))
  have hswap : (∑ a ∈ V, (fineCoarsePacket Δ C T a).card) =
      ∑ l ∈ C.biUnion T, (V.filter fun a =>
        ∃ c ∈ C, l ∈ T c ∧ roundedIncidentLine Δ c (l 0) = a).card := by
    simp only [fineCoarsePacket,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  calc
    _ ≤ ∑ _l ∈ C.biUnion T, 13 := by
      apply Finset.sum_le_sum
      intro l _
      have hsub : (V.filter fun a => ∃ c ∈ C, l ∈ T c ∧
          roundedIncidentLine Δ c (l 0) = a) ⊆ roundedStripCandidates Δ (l 0) (l 1) 6 := by
        intro a ha
        obtain ⟨_,c,hcC,hl,he⟩ := Finset.mem_filter.mp ha
        rw [← he]
        exact roundedIncidentLine_mem_candidates hΔ c (hc c hcC) (hres c hcC l hl) 6 (by norm_num)
      exact (Finset.card_le_card hsub).trans (roundedStripCandidates_card_le Δ (l 0) (l 1) 6)
    _ = _ := by simp; omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.OriginalCoarsePackets
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem original_coarse_packets {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (P C : Finset (Space 2)) (V T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2)
    (hnear : ∀ p ∈ P, dist p (q p) ≤ ρ)
    (hCchart : ∀ c ∈ C, |c 0| ≤ 1)
    (hV : ∀ p ∈ P, ∀ l ∈ V p, |l 0| ≤ 1 ∧ TubeIncident δ p l)
    (hT : ∀ c ∈ C, T c ⊆ ((P.filter fun p => q p = c).biUnion V).image
      (fun l => roundedIncidentLine ρ c (l 0))) :
    let U := fun c => (P.filter fun p => q p = c).biUnion V
    let G := fineCoarsePacket ρ C U
    (∀ a ∈ C.biUnion T, (G a).Nonempty) ∧
    (∀ a, G a ⊆ P.biUnion V) ∧
    (∀ c ∈ C, ∀ p ∈ P, q p = c → ∀ l ∈ V p,
      l ∈ G (roundedIncidentLine ρ c (l 0))) ∧
    (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ) ∧
    ((C.biUnion T).card:ℝ) ≤ 13*(((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) := by
  let U := fun c => (P.filter fun p => q p = c).biUnion V
  let W := C.biUnion fun c => (U c).image (fun l => roundedIncidentLine ρ c (l 0))
  have hUU : C.biUnion U ⊆ P.biUnion V := by
    intro l hl
    obtain ⟨c,_,hlc⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,hlp⟩ := Finset.mem_biUnion.mp hlc
    exact Finset.mem_biUnion.mpr ⟨p,(Finset.mem_filter.mp hp).1,hlp⟩
  have hTW : C.biUnion T ⊆ W := by
    intro a ha
    obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨c,hc,hT c hc ha⟩
  have hres : ∀ c ∈ C, ∀ l ∈ U c, |c 1-l 0*c 0-l 1| ≤ 4*ρ := by
    intro c _ l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    have hc : dist p c ≤ ρ := by simpa only [hpc] using hnear p hp
    exact moved_point_residual hδ hρ hδρ p c l hc (hV p hp l hl).1 (hV p hp l hl).2
  refine ⟨fun a ha => fineCoarsePacket_nonempty C U (hTW ha),?_,?_,?_,?_⟩
  · intro a
    exact (Finset.filter_subset _ _).trans hUU
  · intro c hc p hp hpc l hl
    have hlU : l ∈ U c := Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpc⟩,hl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c,hc,hlU⟩,c,hc,hlU,rfl⟩
  · calc
      _ ≤ ∑ a ∈ W, ((fineCoarsePacket ρ C U a).card:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTW (fun a _ _ => Nat.cast_nonneg _)
      _ ≤ 13*((C.biUnion U).card:ℝ) := by
        exact_mod_cast sum_fineCoarsePacket_card hρ C U hCchart hres
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hUU)) (by norm_num)
  · calc
      _ ≤ (W.card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hTW)
      _ ≤ 13*(((C.biUnion U).image (coarsePlanarRound ρ)).card:ℝ) :=
        incident_coarse_union_card hρ C U hCchart hres
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hUU))) (by norm_num)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RetainedCoarseIncidences
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem retain_coarse_incidences {δ s t K m M H B b : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hm : 0 < m) (hM : 0 < M)
    (hH : 0 < H) (hB : 0 < B) (hb : 0 < b)
    (P D : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2)
    (hP : P.Nonempty) (hD : b ≤ (D.card:ℝ))
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hT : ∀ p ∈ P, m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (T p))
    (hw : ∀ a ∈ D, (∑ p ∈ P, ((T p).card:ℝ)) ≤
      H*B*(coarsePencilWeight P T q a:ℝ)) :
    let E := H*B/b
    let F := 2*E*M/m
    let V := fun p => (T p).filter fun l => q l ∈ D
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ F*(R.card:ℝ) ∧
      NormalizedFiniteBallBound δ t (K*F) R ∧
      ∀ p ∈ R, V p ⊆ T p ∧ m/(2*E) ≤ ((V p).card:ℝ) ∧
        ((V p).card:ℝ) ≤ M ∧ NormalizedFiniteBallBound δ s (K*F) (V p) := by
  let E := H*B/b
  let F := 2*E*M/m
  let V := fun p => (T p).filter fun l => q l ∈ D
  have hE : 0 < E := by dsimp [E]; positivity
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  let I := ∑ p ∈ P, ((T p).card:ℝ)
  have hIlow : m*(P.card:ℝ) ≤ I := by
    calc
      _ = ∑ _p ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun p hp => (hT p hp).1
  have hI0 : 0 ≤ I := (mul_pos hm hPc).le.trans hIlow
  have hsum : b*I ≤ (H*B)*∑ a ∈ D, (coarsePencilWeight P T q a:ℝ) := by
    calc
      _ ≤ (D.card:ℝ)*I := mul_le_mul_of_nonneg_right hD hI0
      _ = ∑ _a ∈ D, I := by simp
      _ ≤ ∑ a ∈ D, H*B*(coarsePencilWeight P T q a:ℝ) := Finset.sum_le_sum hw
      _ = _ := by rw [Finset.mul_sum]
  have hcounts : (∑ a ∈ D, (coarsePencilWeight P T q a:ℝ)) =
      ∑ p ∈ P, ((V p).card:ℝ) := by
    exact_mod_cast sum_coarsePencilWeight P D T q
  have hretain : (m/E)*(P.card:ℝ) ≤ ∑ p ∈ P, ((V p).card:ℝ) := by
    have hrel : I ≤ E*∑ p ∈ P, ((V p).card:ℝ) := by
      rw [hcounts] at hsum
      calc
        I ≤ ((H*B)*∑ p ∈ P, ((V p).card:ℝ))/b :=
          (le_div_iff₀ hb).2 (by simpa only [mul_comm I b] using hsum)
        _ = _ := by dsimp [E]; ring
    calc
      (m/E)*(P.card:ℝ) = (m*(P.card:ℝ))/E := by ring
      _ ≤ _ := (div_le_iff₀ hE).2 (by simpa only [mul_comm E] using hIlow.trans hrel)
  obtain ⟨R,hRP,hR,hRsize,hRV⟩ := finite_large_weight_subset P
    (fun p => ((V p).card:ℝ)) hP (mul_pos (div_pos hm hE) hPc) hM
    (fun p hp => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hT p hp).2.1) hretain
  have hsize : (P.card:ℝ) ≤ F*(R.card:ℝ) := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num) hM)).1 hRsize
    have hh' := mul_le_mul_of_nonneg_left hh hE.le
    have hc : m*(P.card:ℝ) ≤ (2*E*M)*(R.card:ℝ) := by
      exact (le_of_eq (by rw [← mul_assoc, mul_comm E, div_mul_cancel₀ _ hE.ne'])).trans (hh'.trans_eq (by ring))
    calc
      (P.card:ℝ) = (m*(P.card:ℝ))/m := by field_simp
      _ ≤ ((2*E*M)*(R.card:ℝ))/m := div_le_div_of_nonneg_right hc hm.le
      _ = _ := by dsimp [F]; ring
  refine ⟨R,hRP,hR,hsize,normalized_finite_ball_bound_subset hδ hK hRP hsize hPball,?_⟩
  intro p hp
  have hlo : m/(2*E) ≤ ((V p).card:ℝ) := by
    have hh := hRV p hp
    convert hh using 1
    field_simp
  have hcard : ((T p).card:ℝ) ≤ F*((V p).card:ℝ) := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num) hE)).1 hlo
    have hh' := mul_le_mul_of_nonneg_left hh hM.le
    apply (hT p (hRP hp)).2.1.trans
    have hc : m*M ≤ (2*E*M)*((V p).card:ℝ) := by
      exact (le_of_eq (by ring)).trans (hh'.trans_eq (by ring))
    calc
      M = (m*M)/m := by field_simp
      _ ≤ ((2*E*M)*((V p).card:ℝ))/m := div_le_div_of_nonneg_right hc hm.le
      _ = _ := by dsimp [F]; ring
  exact ⟨Finset.filter_subset _ _,hlo,
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hT p (hRP hp)).2.1,
    normalized_finite_ball_bound_subset hδ hK (Finset.filter_subset _ _) hcard
      (hT p (hRP hp)).2.2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.UniformFrozenCells
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem uniform_frozen_cells {δ ρ s K m M : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hδρ : δ ≤ ρ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hm : 0 < m) (hM : 0 < M)
    (P C : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (q : Space 2 → Space 2) (hC : C.Nonempty) (hCP : C ⊆ P.image q)
    (hnear : ∀ p ∈ P, dist p (q p) ≤ ρ)
    (hchart : ∀ c ∈ C, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4)
    (hV : ∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) :
    let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
    let Jg := Nat.log 2 (P.biUnion V).card+1
    let S := fun c => P.filter fun p => q p = c
    ∃ L E F : ℝ, 0 < L ∧ L ≤ 20*(Jg:ℝ)^2 ∧ E = 8*(Jv:ℝ)*(Jg:ℝ) ∧ F = 2*E*M/m ∧
      ∃ w : ℝ, 0 < w ∧ ∃ R ⊆ C, R.Nonempty ∧ (C.card:ℝ) ≤ L*(R.card:ℝ) ∧
      ∃ U A : Space 2 → Finset (Space 2),
      let W := fun p => (V p).filter fun l => roundedIncidentLine ρ (q p) (l 0) ∈ U (q p)
      let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
      (∀ c ∈ R,
        w/(2*(Jg:ℝ)) ≤ ((U c).card:ℝ) ∧ ((U c).card:ℝ) ≤ 2*w ∧
        InBoundedLineChart (U c) ∧ FiniteSeparatedAt ρ (U c) ∧
        NormalizedFiniteBallBound ρ s ((2*(K*7^s)*(Jv:ℝ))*L) (U c) ∧
        (∀ a ∈ U c, TubeIncident ρ c a) ∧
        A c ⊆ S c ∧ (A c).Nonempty ∧ ((S c).card:ℝ) ≤ F*((A c).card:ℝ) ∧
        ∀ p ∈ A c, W p ⊆ V p ∧ m/(2*E) ≤ ((W p).card:ℝ) ∧
          ((W p).card:ℝ) ≤ M ∧ NormalizedFiniteBallBound δ s (K*F) (W p) ∧
          ∀ l ∈ W p, ∃ a ∈ U c, l ∈ G a) ∧
      (∑ a ∈ R.biUnion U, ((G a).card:ℝ)) ≤ 13*((P.biUnion V).card:ℝ) ∧
      (∃ k : ℕ, ∀ a ∈ R.biUnion U, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1)) ∧
      ((∀ a : ℝ, |a| ≤ 1/2 → |lineGridRound ρ a| ≤ 1/2) →
        ∀ c ∈ R, ∀ a ∈ U c, |a 0| ≤ 1/2) := by
  let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  let Jg := Nat.log 2 (P.biUnion V).card+1
  let S := fun c => P.filter fun p => q p = c
  let ql := fun c (l : Space 2) => roundedIncidentLine ρ c (l 0)
  let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
  have hJv : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJg : 0 < (Jg:ℝ) := by dsimp [Jg]; positivity
  have hS (c : Space 2) (hc : c ∈ C) : (S c).Nonempty := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (hCP hc)
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
  have hVne (p : Space 2) (hp : p ∈ P) : (V p).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le (hV p hp).1))
  obtain ⟨T,hT⟩ := coarse_cell_pencils hδ.le hρ hρ1 hδρ hs hK P C V q hCP hnear hchart
    (fun p hp => ⟨hVne p hp,(hV p hp).2.2.1,(hV p hp).2.2.2⟩)
  obtain ⟨hGne,_,hGmem,hGsum,hTsum⟩ := original_coarse_packets hδ.le hρ hδρ P C V T q hnear
    (fun c hc => (hchart c hc).1.trans (by norm_num))
    (fun p hp l hl => ⟨((hV p hp).2.2.2 l hl).1.trans (by norm_num),((hV p hp).2.2.2 l hl).2⟩)
    (fun c hc => (hT c hc).1)
  let Kc := 2*(K*7^s)*(Jv:ℝ)
  have hJv1 : 1 ≤ (Jv:ℝ) := by dsimp [Jv]; exact_mod_cast Nat.le_add_left 1 _
  have hKc : 1 ≤ Kc := by
    have h7 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 7) hs
    have h1 : 1 ≤ K*7^s := by
      simpa using mul_le_mul hK h7 (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
    dsimp [Kc]
    nlinarith only [mul_le_mul h1 hJv1 (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ K*7^s)]
  have hCball : NormalizedFiniteBallBound ρ 0 Kc C := by
    intro z r _ _
    simp only [Real.rpow_zero,mul_one]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hKc)
  have hGmax : ∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card := by
    intro a ha
    exact ⟨hGne a ha,(fineCoarsePacket_card_le _ _ _ _).trans (Finset.card_le_card (by
      intro l hl
      obtain ⟨c,_,hl⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_biUnion.mpr ⟨p,(Finset.mem_filter.mp hp).1,hl⟩))⟩
  obtain ⟨w,hw,R,hRC,hR,hmass,_,U,hU,_,hsum,k,hband⟩ := comparable_frozen_pencils
    hρ hKc C T G hC hCball (fun c hc => ⟨(hT c hc).2.1,(hT c hc).2.2.1,
      (hT c hc).2.2.2.1,(hT c hc).2.2.2.2.1,fun a ha => ((hT c hc).2.2.2.2.2.1 a ha).1⟩)
    (P.biUnion V).card hGmax
  let L := 4*((Nat.log 2 (C.biUnion T).card+1:ℕ):ℝ)*(Jg:ℝ)
  let E := 8*(Jv:ℝ)*(Jg:ℝ)
  let F := 2*E*M/m
  have hL : 0 < L := by dsimp [L]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hcoarse : (C.biUnion T).card ≤ 13*(P.biUnion V).card := by
    exact_mod_cast hTsum.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr Finset.card_image_le) (by norm_num : (0:ℝ) ≤ 13))
  have hpow : (P.biUnion V).card < 2^Jg := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlt : (C.biUnion T).card < 2^(Jg+4) := by
    calc
      _ ≤ 13*(P.biUnion V).card := hcoarse
      _ ≤ 16*(P.biUnion V).card := Nat.mul_le_mul_right _ (by norm_num)
      _ < 16*2^Jg := Nat.mul_lt_mul_of_pos_left hpow (by norm_num)
      _ = _ := by rw [pow_add]; norm_num; ring
  have hlog : Nat.log 2 (C.biUnion T).card+1 ≤ 5*Jg := by
    have hh := Nat.log_lt_of_lt_pow' (by omega : Jg+4 ≠ 0) hlt
    have hj : 1 ≤ Jg := by dsimp [Jg]; omega
    omega
  have hLbound : L ≤ 20*(Jg:ℝ)^2 := by
    dsimp [L]
    have hh : ((Nat.log 2 (C.biUnion T).card+1:ℕ):ℝ) ≤ 5*(Jg:ℝ) := by exact_mod_cast hlog
    calc
      _ ≤ 4*(5*(Jg:ℝ))*(Jg:ℝ) := by gcongr
      _ = _ := by ring
  have he : (2*(Jv:ℝ))*(2*w)/(w/(2*(Jg:ℝ))) = E := by dsimp [E]; field_simp; ring
  have hzero (c : Space 2) : NormalizedFiniteBallBound δ 0 K (S c) := by
    intro z r _ _
    simp only [Real.rpow_zero,mul_one]
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
  have hretain (c : Space 2) (hc : c ∈ R) := retain_coarse_incidences (H := 2*(Jv:ℝ)) (B := 2*w) (b := w/(2*(Jg:ℝ))) hδ.le
    (zero_le_one.trans hK) hm hM (mul_pos (by norm_num) hJv) (mul_pos (by norm_num) hw)
    (div_pos hw (mul_pos (by norm_num) hJg)) (S c) (U c) V (ql c)
    (hS c (hRC hc)) (hU c hc).2.2.2.2.1 (hzero c)
    (fun p hp => ⟨(hV p (Finset.mem_filter.mp hp).1).1,(hV p (Finset.mem_filter.mp hp).1).2.1,
      (hV p (Finset.mem_filter.mp hp).1).2.2.1⟩) (by
        intro a ha
        have haT := (hU c hc).2.2.1 ha
        have hh := ((hT c (hRC hc)).2.2.2.2.2.1 a haT).2
        exact hh.trans (by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (hU c hc).2.1 (by positivity)))
  let A := fun c => if hc : c ∈ R then (hretain c hc).choose else ∅
  refine ⟨L,E,F,hL,hLbound,rfl,rfl,w,hw,R,hRC,hR,hmass,U,A,?_,hsum.trans hGsum,
    ⟨k,hband⟩,?_⟩
  · intro c hc
    have ha := (hretain c hc).choose_spec
    have hA : A c = (hretain c hc).choose := dif_pos hc
    rw [← hA] at ha
    rw [he] at ha
    refine ⟨(hU c hc).2.2.2.2.1,(hU c hc).2.2.2.2.2.1,
      (hU c hc).2.2.2.2.2.2.1,(hU c hc).2.2.2.2.2.2.2.1,
      (hU c hc).2.2.2.2.2.2.2.2.1,(hU c hc).2.2.2.2.2.2.2.2.2,
      ha.1,ha.2.1,ha.2.2.1,?_⟩
    intro p hp
    have hpc := (Finset.mem_filter.mp (ha.1 hp)).2
    simp only [hpc]
    obtain ⟨hsub,hlo,hup,hball⟩ := ha.2.2.2.2 p hp
    refine ⟨hsub,hlo,hup,hball,?_⟩
    intro l hl
    have hlV := hsub hl
    refine ⟨ql c l,(Finset.mem_filter.mp hl).2,?_⟩
    exact hGmem c (hRC hc) p (Finset.mem_filter.mp (ha.1 hp)).1 hpc l hlV
  · intro hround c hc a ha
    have haT := (hU c hc).2.2.1 ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ((hT c (hRC hc)).1 haT)
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    exact hround (l 0) (((hV p (Finset.mem_filter.mp hp).1).2.2.2 l hl).1)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketRepresentativeBand
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem packet_representative_band {δ ρ s K C : ℝ}
    (hρ : 0 < ρ) (hδρ : δ ≤ ρ) (hs : 0 ≤ s) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (T : Finset (Space 2)) (hT : T.Nonempty) (q : Space 2 → Space 2)
    (hnear : ∀ l ∈ T, dist l (q l) ≤ C*ρ)
    (hball : NormalizedFiniteBallBound δ s K T) (D : ℕ) (hD : T.card ≤ D) :
    let J := Nat.log 2 D+1
    ∃ k : ℕ, k < J ∧ ∃ A ⊆ T.image q, A.Nonempty ∧
      NormalizedFiniteBallBound ρ s (2*(K*(C+1)^s)*(J:ℝ)) A ∧
      (T.card:ℝ) ≤ (J:ℝ)*(∑ a ∈ A, (((T.filter fun l => q l = a).card):ℝ)) ∧
      ∀ a ∈ A, 2^k ≤ (T.filter fun l => q l = a).card ∧
        (T.filter fun l => q l = a).card < 2^(k+1) := by
  let w := fun a => (T.filter fun l => q l = a).card
  have htotal : (∑ a ∈ T.image q, (w a:ℝ)) = (T.card:ℝ) := by
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T (T.image q) q |>.trans (by
      congr 1
      exact Finset.filter_eq_self.mpr fun l hl => Finset.mem_image_of_mem q hl)
  have hwb : ∀ a ∈ T.image q, 0 < w a ∧ w a ≤ D := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩,
      (Finset.card_filter_le _ _).trans hD⟩
  have hwr : ∀ z r, ρ ≤ r → r ≤ 1 →
      (∑ a ∈ (T.image q).filter (fun a => dist a z ≤ r), (w a:ℝ)) ≤
        (K*(C+1)^s)*r^s*(∑ a ∈ T.image q, (w a:ℝ)) := by
    have hh := coarse_pencil_weight_ball_mul hρ hδρ hs hK hC
      {0} (fun _ => T) q (fun _ _ l hl => hnear l hl) (fun _ _ => hball)
    simpa only [Finset.singleton_biUnion,coarsePencilWeight,Finset.sum_singleton] using hh
  obtain ⟨k,A,hA,hne,hweight,hband,hreg⟩ := weighted_dyadic_regular_subset hρ.le
    (by positivity : 0 ≤ K*(C+1)^s) (T.image q) w (hT.image q) D hwb hwr
  refine ⟨k,?_,A,hA,hne,hreg,?_,hband⟩
  · obtain ⟨a,ha⟩ := hne
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ((hband a ha).1.trans (hwb a (hA ha)).2))
  · rwa [htotal] at hweight
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.LocalDirectionPackets
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem local_direction_packet_refinement {δ ρ s K : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hδρ : δ ≤ ρ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPsmall : ∀ p ∈ P, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4)
    (hT : ∀ p ∈ P, (T p).Nonempty ∧ NormalizedFiniteBallBound δ s K (T p) ∧
      ∀ l ∈ T p, |l 0| ≤ 1/2 ∧ TubeIncident ρ p l)
    (D : ℕ) (hD : ∀ p ∈ P, (T p).card ≤ D) :
    let J := Nat.log 2 D+1
    let q := fun p l : Space 2 => roundedIncidentLine ρ p (l 0)
    ∃ k : ℕ, ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ) ≤ (J:ℝ)*(R.card:ℝ) ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ p ∈ R, U p ⊆ (T p).image (q p) ∧ (U p).Nonempty ∧
          InBoundedLineChart (U p) ∧ FiniteSeparatedAt ρ (U p) ∧
          NormalizedFiniteBallBound ρ s (2*(K*7^s)*(J:ℝ)) (U p) ∧
          (∀ a ∈ U p, TubeIncident ρ p a) ∧
          (T p).card ≤ J*((T p).filter fun l => q p l ∈ U p).card ∧
          (T p).card ≤ J*(2*2^k)*(U p).card ∧
          2^k*(U p).card ≤ (T p).card ∧
          ∀ a ∈ U p, 2^k ≤ ((T p).filter fun l => q p l = a).card ∧
            ((T p).filter fun l => q p l = a).card < 2^(k+1)) ∧
        (2:ℝ)^k*((R.biUnion U).card:ℝ) ≤ 13*((P.biUnion T).card:ℝ) := by
  let J := Nat.log 2 D+1
  let q := fun p l : Space 2 => roundedIncidentLine ρ p (l 0)
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hlocal (p : Space 2) (hp : p ∈ P) :
      ∃ k : ℕ, k < J ∧ ∃ A ⊆ (T p).image (q p), A.Nonempty ∧
        NormalizedFiniteBallBound ρ s (2*(K*7^s)*(J:ℝ)) A ∧
        ((T p).card:ℝ) ≤ (J:ℝ)*(∑ a ∈ A, (((T p).filter fun l => q p l = a).card:ℝ)) ∧
        ∀ a ∈ A, 2^k ≤ ((T p).filter fun l => q p l = a).card ∧
          ((T p).filter fun l => q p l = a).card < 2^(k+1) := by
    have hn : ∀ l ∈ T p, dist l (q p l) ≤ 6*ρ := by
      intro l hl
      have ht := (hT p hp).2.2 l hl
      apply rounded_incident_near_line hρ p l ((hPsmall p hp).1.trans (by norm_num))
      exact (tube_residual_le hρ.le (ht.1.trans (by norm_num)) ht.2).trans (by linarith)
    simpa only [show (6:ℝ)+1=7 by norm_num] using
      packet_representative_band hρ hδρ hs hK (C := 6) (by norm_num)
        (T p) (hT p hp).1 (q p) hn (hT p hp).2.1 D (hD p hp)
  let level := fun p => if hp : p ∈ P then (hlocal p hp).choose else 0
  let U := fun p => if hp : p ∈ P then ((hlocal p hp).choose_spec.2).choose else ∅
  have hlevel (p : Space 2) (hp : p ∈ P) : level p < J := by
    simpa only [level,dif_pos hp] using (hlocal p hp).choose_spec.1
  have hdata (p : Space 2) (hp : p ∈ P) : U p ⊆ (T p).image (q p) ∧ (U p).Nonempty ∧
      NormalizedFiniteBallBound ρ s (2*(K*7^s)*(J:ℝ)) (U p) ∧
      ((T p).card:ℝ) ≤ (J:ℝ)*(∑ a ∈ U p, (((T p).filter fun l => q p l = a).card:ℝ)) ∧
      ∀ a ∈ U p, 2^(level p) ≤ ((T p).filter fun l => q p l = a).card ∧
        ((T p).filter fun l => q p l = a).card < 2^(level p+1) := by
    simpa only [level,U,dif_pos hp] using ((hlocal p hp).choose_spec.2).choose_spec
  have hmap : ∀ p ∈ P, level p ∈ Finset.range J := fun p hp => Finset.mem_range.mpr (hlevel p hp)
  have hdiv : (Finset.range J).card • ((P.card:ℝ)/(J:ℝ)) ≤ (P.card:ℝ) := by
    simp only [Finset.card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hJ.ne']
  obtain ⟨k,_,hk⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) hmap (show (Finset.range J).Nonempty from ⟨0,Finset.mem_range.mpr (by dsimp [J]; omega)⟩) hdiv
  let R := P.filter fun p => level p = k
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hR : R.Nonempty := by
    apply Finset.card_pos.mp
    exact Nat.cast_pos.mp ((div_pos (Nat.cast_pos.mpr hP.card_pos) hJ).trans_le hk)
  have hmass : (P.card:ℝ) ≤ (J:ℝ)*(R.card:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hJ).mp hk
  have hband (p : Space 2) (hp : p ∈ R) (a : Space 2) (ha : a ∈ U p) :
      2^k ≤ ((T p).filter fun l => q p l = a).card ∧
        ((T p).filter fun l => q p l = a).card < 2^(k+1) := by
    simpa only [(Finset.mem_filter.mp hp).2] using (hdata p (hRP hp)).2.2.2.2 a ha
  have hUsub : R.biUnion U ⊆ P.biUnion (fun p => (T p).image (q p)) := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨p,hRP hp,(hdata p (hRP hp)).1 ha⟩
  refine ⟨k,R,hRP,hR,hmass,U,?_,?_⟩
  · intro p hp
    obtain ⟨hsub,hne,hreg,hweight,_⟩ := hdata p (hRP hp)
    have hsum : (∑ a ∈ U p, ((T p).filter fun l => q p l = a).card) =
        ((T p).filter fun l => q p l ∈ U p).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    have hw : (T p).card ≤ J*(∑ a ∈ U p, ((T p).filter fun l => q p l = a).card) := by
      exact_mod_cast hweight
    refine ⟨hsub,hne,?_,?_,hreg,?_,by rwa [hsum] at hw,?_,?_,hband p hp⟩
    · intro a ha
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp (hsub ha)
      exact roundedIncidentLine_in_chart hρ hρ1 p (hPsmall p (hRP hp)).1
        (hPsmall p (hRP hp)).2 (l 0) ((hT p (hRP hp)).2.2 l hl).1
    · exact finiteSeparatedAt_subset hsub (roundedIncidentLine_family_separated hρ p
        (fun l : Space 2 => l 0) (T p))
    · intro a ha
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp (hsub ha)
      exact roundedIncidentLine_incident hρ p (l 0)
    · apply hw.trans
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ _a ∈ U p, 2*2^k := Finset.sum_le_sum fun a ha => by
          have hh := (hband p hp a ha).2
          rw [pow_succ] at hh
          omega
        _ = _ := by simp; ring
    · calc
        _ = ∑ _a ∈ U p, 2^k := by simp; ring
        _ ≤ ∑ a ∈ U p, ((T p).filter fun l => q p l = a).card :=
          Finset.sum_le_sum fun a ha => (hband p hp a ha).1
        _ = _ := hsum
        _ ≤ _ := Finset.card_filter_le _ _
  · have hlower : 2^k*(R.biUnion U).card ≤
        ∑ a ∈ R.biUnion U, (fineCoarsePacket ρ P T a).card := by
      calc
        _ = ∑ _a ∈ R.biUnion U, 2^k := by simp; ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
          apply ((hband p hp a ha).1).trans
          apply Finset.card_le_card
          intro l hl
          obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hRP hp,hl⟩,p,hRP hp,hl,he⟩
    have hres : ∀ p ∈ P, ∀ l ∈ T p, |p 1-l 0*p 0-l 1| ≤ 4*ρ := by
      intro p hp l hl
      have ht := (hT p hp).2.2 l hl
      exact (tube_residual_le hρ.le (ht.1.trans (by norm_num)) ht.2).trans (by linarith)
    have htotal := sum_fineCoarsePacket_card hρ P T
      (fun p hp => (hPsmall p hp).1.trans (by norm_num)) hres
    have hh := hlower.trans ((Finset.sum_le_sum_of_subset_of_nonneg hUsub
      (fun _ _ _ => Nat.zero_le _)).trans htotal)
    exact_mod_cast hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalCellLines
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def localCellLine (Δ y a : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0) ((l 0*y+l 1-a)/Δ)
public noncomputable def unlocalCellLine (Δ y a : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0) (Δ*l 1-l 0*y+a)
theorem localCellLine_leftInverse {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ) :
    Function.LeftInverse (unlocalCellLine Δ y a) (localCellLine Δ y a) := by
  intro l
  ext i
  fin_cases i
  · rfl
  · change Δ*((l 0*y+l 1-a)/Δ)-l 0*y+a = l 1
    field_simp
    ring
theorem localCellLine_injective {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ) :
    Function.Injective (localCellLine Δ y a) :=
  (localCellLine_leftInverse hΔ y a).injective
theorem unlocalCellLine_dist {Δ y a : ℝ} (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hy : |y| ≤ 1) (l m : Space 2) :
    dist (unlocalCellLine Δ y a l) (unlocalCellLine Δ y a m) ≤ 3*dist l m := by
  have h0 : |l 0-m 0| ≤ dist l m := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le l m 0
  have h1 : |l 1-m 1| ≤ dist l m := by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le l m 1
  have hb : |(Δ*l 1-l 0*y+a)-(Δ*m 1-m 0*y+a)| ≤ 2*dist l m := by
    calc
      _ = |Δ*(l 1-m 1)-(l 0-m 0)*y| := by congr 1; ring
      _ ≤ |Δ*(l 1-m 1)|+|(l 0-m 0)*y| := abs_sub _ _
      _ = Δ*|l 1-m 1|+|l 0-m 0| * |y| := by rw [abs_mul,abs_mul,abs_of_nonneg hΔ]
      _ ≤ 1*dist l m+dist l m*1 := by gcongr
      _ = _ := by ring
  exact (rowPoint_dist_le_sum (dist_nonneg (x := l) (y := m))
    (by positivity) h0 hb).trans_eq (by ring)
theorem localCellLine_regular {δ Δ s K y a : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hy : |y| ≤ 1)
    (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (T : Finset (Space 2)) (hT : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound Δ s (K*3^s) (T.image (localCellLine Δ y a)) := by
  intro z r hr _
  have hr0 : 0 ≤ r := hΔ.le.trans hr
  let w := unlocalCellLine Δ y a z
  have hsub : (T.image (localCellLine Δ y a)).filter (fun l => dist l z ≤ r) ⊆
      (T.filter (fun l => dist l w ≤ 3*r)).image (localCellLine Δ y a) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    have hh := unlocalCellLine_dist (a := a) hΔ.le hΔ1 hy (localCellLine Δ y a m) z
    rw [localCellLine_leftInverse hΔ y a m] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlr (by norm_num))
  rw [Finset.card_image_of_injective _ (localCellLine_injective hΔ y a)]
  calc
    _ ≤ ((T.filter (fun l => dist l w ≤ 3*r)).card:ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ ≤ K*(3*r)^s*(T.card:ℝ) := normalized_ball_bound_all_radii hs hK hT w (3*r)
      (hδΔ.trans (by linarith only [hr,hr0]))
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr0]; ring
theorem localCellLine_residual {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ)
    (p l : Space 2) :
    localPacketPoint Δ y a p 1-localCellLine Δ y a l 0*localPacketPoint Δ y a p 0-
      localCellLine Δ y a l 1 = (p 1-l 0*p 0-l 1)/Δ := by
  change (p 1-a)/Δ-l 0*((p 0-y)/Δ)-(l 0*y+l 1-a)/Δ = _
  field_simp
  ring
theorem localCellLine_incident {δ Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ)
    (p l : Space 2) (hi : TubeIncident δ p l) :
    TubeIncident (δ/Δ) (localPacketPoint Δ y a p) (localCellLine Δ y a l) := by
  unfold TubeIncident at hi ⊢
  rw [localCellLine_residual hΔ,abs_div,abs_of_pos hΔ]
  change (|p 1-l 0*p 0-l 1|/Δ)/Real.sqrt (1+(l 0)^2) ≤ δ/Δ
  calc
    _ = (|p 1-l 0*p 0-l 1|/Real.sqrt (1+(l 0)^2))/Δ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hi hΔ.le
theorem localCellLine_chart {Δ y a : ℝ} (hΔ : 0 < Δ) (hΔsmall : Δ ≤ 1/8)
    (p l : Space 2) (hp0 : |p 0-y| ≤ Δ/4) (hp1 : |p 1-a| ≤ Δ/4)
    (hl0 : |l 0| ≤ 1/2) (hi : TubeIncident (Δ^2) p l) :
    |localCellLine Δ y a l 0| ≤ 1 ∧ |localCellLine Δ y a l 1| ≤ 1 := by
  have hres := tube_residual_le (sq_nonneg Δ) (hl0.trans (by norm_num)) hi
  have hb : |l 0*y+l 1-a| ≤ Δ/4+Δ/8+2*Δ^2 := by
    calc
      _ = |(p 1-a)-l 0*(p 0-y)-(p 1-l 0*p 0-l 1)| := by congr 1; ring
      _ ≤ |(p 1-a)-l 0*(p 0-y)|+|p 1-l 0*p 0-l 1| := abs_sub _ _
      _ ≤ (|p 1-a|+|l 0*(p 0-y)|)+|p 1-l 0*p 0-l 1| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ Δ/4+(1/2)*(Δ/4)+2*Δ^2 := by rw [abs_mul]; gcongr
      _ = _ := by ring
  refine ⟨hl0.trans (by norm_num),?_⟩
  change |(l 0*y+l 1-a)/Δ| ≤ 1
  rw [abs_div,abs_of_pos hΔ,div_le_one hΔ]
  exact hb.trans (by nlinarith only [hΔsmall,mul_nonneg hΔ.le (sub_nonneg.mpr hΔsmall)])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalLineResolution
section
namespace OAI
namespace Falconer
open scoped Classical
theorem localCellLine_regular_at {δ Δ ρ s K y a : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hy : |y| ≤ 1)
    (hρ : 0 < ρ) (hδρ : δ ≤ ρ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (T : Finset (Space 2)) (hT : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound ρ s (K*3^s) (T.image (localCellLine Δ y a)) := by
  intro z r hr _
  have hr0 : 0 ≤ r := hρ.le.trans hr
  let w := unlocalCellLine Δ y a z
  have hsub : (T.image (localCellLine Δ y a)).filter (fun l => dist l z ≤ r) ⊆
      (T.filter (fun l => dist l w ≤ 3*r)).image (localCellLine Δ y a) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    have hh := unlocalCellLine_dist (a := a) hΔ.le hΔ1 hy (localCellLine Δ y a m) z
    rw [localCellLine_leftInverse hΔ y a m] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlr (by norm_num))
  rw [Finset.card_image_of_injective _ (localCellLine_injective hΔ y a)]
  calc
    _ ≤ ((T.filter (fun l => dist l w ≤ 3*r)).card:ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ ≤ K*(3*r)^s*(T.card:ℝ) := normalized_ball_bound_all_radii hs hK hT w (3*r)
      (hδρ.trans (by linarith only [hr,hr0]))
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr0]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RescaledCellPackets
section
namespace OAI
namespace Falconer
open scoped Classical
theorem rescaled_cell_packet_refinement {δ Δ s t K KP y a m M : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ1 : δ/Δ ≤ 1/2)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hy : |y| ≤ 1)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hcell : ∀ p ∈ P, |p 0-y| ≤ Δ/4 ∧ |p 1-a| ≤ Δ/4)
    (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound (δ/Δ) t KP
      (P.image (localPacketPoint Δ y a)))
    (hT : ∀ p ∈ P, (T p).Nonempty ∧ m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (T p) ∧
      ∀ l ∈ T p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l)
    (D : ℕ) (hD : ∀ p ∈ P, (T p).card ≤ D) :
    let J := Nat.log 2 D+1
    ∃ k : ℕ, ∃ Q ⊆ P.image (localPacketPoint Δ y a), Q.Nonempty ∧
      (P.card:ℝ) ≤ (J:ℝ)*(Q.card:ℝ) ∧
      (∀ p ∈ Q, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4) ∧
      FiniteSeparatedAt (δ/Δ) Q ∧ NormalizedFiniteBallBound (δ/Δ) t (KP*(J:ℝ)) Q ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ p ∈ Q, (U p).Nonempty ∧ InBoundedLineChart (U p) ∧
          FiniteSeparatedAt (δ/Δ) (U p) ∧
          NormalizedFiniteBallBound (δ/Δ) s (2*((K*3^s)*7^s)*(J:ℝ)) (U p) ∧
          (∀ l ∈ U p, TubeIncident (δ/Δ) p l) ∧
          m/(2*(J:ℝ)*(2:ℝ)^k) ≤ ((U p).card:ℝ) ∧
          ((U p).card:ℝ) ≤ M/(2:ℝ)^k) ∧
        (2:ℝ)^k*((Q.biUnion U).card:ℝ) ≤ 13*((P.biUnion T).card:ℝ) ∧
        ((∀ a : ℝ, |a| ≤ 1/2 → |lineGridRound (δ/Δ) a| ≤ 1/2) →
          ∀ p ∈ Q, ∀ l ∈ U p, |l 0| ≤ 1/2) := by
  let ρ := δ/Δ
  let F := localPacketPoint Δ y a
  let L := localCellLine Δ y a
  let G := fun z : Space 2 => Δ • z+rowPoint y a
  let P' := P.image F
  let V := fun z => (T (G z)).image L
  let J := Nat.log 2 D+1
  have hρ : 0 < ρ := div_pos hδ hΔ
  have hδρ : δ ≤ ρ := by
    apply (le_div_iff₀ hΔ).2
    nlinarith only [hΔ1,hδ]
  have hG (p : Space 2) : G (F p) = p := by
    apply localPacketPoint_injective hΔ y a
    exact localPacketPoint_inverse hΔ y a (F p)
  have hV (p : Space 2) : V (F p) = (T p).image L := by
    dsimp only [V]
    rw [hG]
  have hVc (p : Space 2) : (V (F p)).card = (T p).card := by
    rw [hV,Finset.card_image_of_injective _ (localCellLine_injective hΔ y a)]
  have hP' : P'.Nonempty := hP.image F
  have hsmall : ∀ p ∈ P', |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4 := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    constructor
    · change |(p 0-y)/Δ| ≤ 1/4
      rw [abs_div,abs_of_pos hΔ]
      exact (div_le_iff₀ hΔ).2 (by linarith only [(hcell p hp).1])
    · change |(p 1-a)/Δ| ≤ 1/4
      rw [abs_div,abs_of_pos hΔ]
      exact (div_le_iff₀ hΔ).2 (by linarith only [(hcell p hp).2])
  have hK' : 1 ≤ K*3^s := by
    have hh := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 3) hs
    nlinarith only [hK,hh,mul_le_mul hK hh (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)]
  have hVdata : ∀ z ∈ P', (V z).Nonempty ∧ NormalizedFiniteBallBound δ s (K*3^s) (V z) ∧
      ∀ l ∈ V z, |l 0| ≤ 1/2 ∧ TubeIncident ρ z l := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [hV]
    refine ⟨(hT p hp).1.image L,?_,?_⟩
    · exact localCellLine_regular_at hΔ hΔ1 hy hδ le_rfl hs hK (T p) (hT p hp).2.2.2.1
    · intro l hl
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨((hT p hp).2.2.2.2 b hb).1,
        localCellLine_incident hΔ y a p b ((hT p hp).2.2.2.2 b hb).2⟩
  have hVD : ∀ z ∈ P', (V z).card ≤ D := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [hVc]
    exact hD p hp
  obtain ⟨k,Q,hQP',hQ,hmass,U,hU,hunion⟩ := local_direction_packet_refinement
    hρ hρ1 hδρ hs hK' P' V hP' hsmall hVdata D hVD
  have hPcard : P'.card = P.card := Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)
  have hP'sep : FiniteSeparatedAt ρ P' := by
    intro z hz w hw hzw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    rw [localPacketPoint_dist hΔ]
    exact div_le_div_of_nonneg_right (hPsep p hp q hq (fun he => hzw (congrArg F he))) hΔ.le
  have hVU : P'.biUnion V ⊆ (P.biUnion T).image L := by
    intro l hl
    obtain ⟨z,hz,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [hV] at hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem L (Finset.mem_biUnion.mpr ⟨p,hp,hb⟩)
  have hVUcard : ((P'.biUnion V).card:ℝ) ≤ ((P.biUnion T).card:ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hVU).trans Finset.card_image_le)
  refine ⟨k,Q,hQP',hQ,by simpa only [hPcard] using hmass,
    fun p hp => hsmall p (hQP' hp),finiteSeparatedAt_subset hQP' hP'sep,
    normalized_finite_ball_bound_subset hρ.le hKP hQP' hmass hPball,U,?_,
    hunion.trans (mul_le_mul_of_nonneg_left hVUcard (by norm_num)),?_⟩
  · intro z hz
    obtain ⟨p,hp,hpEq⟩ := Finset.mem_image.mp (hQP' hz)
    have hsize : m ≤ ((V z).card:ℝ) ∧ ((V z).card:ℝ) ≤ M := by
      rw [← hpEq,hVc]
      exact ⟨(hT p hp).2.1,(hT p hp).2.2.1⟩
    obtain ⟨_,hne,hchart,hsep,hball,hinc,_,hlo,hhi,_⟩ := hU z hz
    refine ⟨hne,hchart,hsep,hball,hinc,?_,?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < 2*(J:ℝ)*(2:ℝ)^k)).2
      have hh : ((V z).card:ℝ) ≤ (J:ℝ)*(2*(2:ℝ)^k)*((U z).card:ℝ) := by exact_mod_cast hlo
      nlinarith only [hsize.1,hh]
    · apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).2
      have hh : (2:ℝ)^k*((U z).card:ℝ) ≤ ((V z).card:ℝ) := by exact_mod_cast hhi
      nlinarith only [hh,hsize.2]
  · intro hround z hz l hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ((hU z hz).1 hl)
    exact hround (b 0) (((hVdata z (hQP' hz)).2.2 b hb).1)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LocalCellIncidence
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem local_cell_variable_incidence (N : ℕ) {s t K m M y a : ℝ}
    (hN : 3 ≤ N) (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hy : |y| ≤ 1) (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hP : P.Nonempty)
    (hcell : ∀ p ∈ P, |p 0-y| ≤ (1/(2:ℝ)^N)/4 ∧ |p 1-a| ≤ (1/(2:ℝ)^N)/4)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K
      (P.image (localPacketPoint (1/(2:ℝ)^N) y a)))
    (hT : ∀ p ∈ P, m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^N)^2) s K (T p) ∧
      ∀ l ∈ T p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^N)^2) p l) :
    m^2 ≤ ((P.biUnion T).card:ℝ)*
      (((K*3^s)*(80*(1/(2:ℝ)^N))^s*M)*(1+(K*3^s)*planarPotentialConstant s t)) := by
  let Δ := 1/(2:ℝ)^N
  let F := localPacketPoint Δ y a
  let L := localCellLine Δ y a
  let R := P.image F
  let V := fun q => (T (Δ • q+rowPoint y a)).image L
  let C := K*3^s
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hΔsmall : Δ ≤ 1/8 := by
    change 1/(2:ℝ)^N ≤ 1/8
    have hp : (2:ℝ)^3 ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hN
    norm_num at hp
    exact (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)).2 hp
  have hΔ1 : Δ ≤ 1 := hΔsmall.trans (by norm_num)
  have hinv (p : Space 2) : Δ • F p+rowPoint y a = p := by
    apply localPacketPoint_injective hΔ y a
    exact localPacketPoint_inverse hΔ y a (F p)
  have hV (p : Space 2) : V (F p) = (T p).image L := by
    change (T (Δ • F p+rowPoint y a)).image L = _
    rw [hinv]
  have hC : 1 ≤ C := by
    have hh : 1 ≤ (3:ℝ)^s := Real.one_le_rpow (by norm_num) hs
    dsimp [C]
    nlinarith only [hh,hK]
  have hKC : K ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_right (zero_le_one.trans hK) (Real.one_le_rpow (by norm_num) hs)
  have hRb : NormalizedFiniteBallBound Δ t C R := by
    intro z r hr hr1
    exact (hPball z r hr hr1).trans (by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg (hΔ.le.trans hr) _))
  have hRchart : InBoundedLineChart R := localPacketPoint_chart hΔ P (fun p hp =>
    ⟨(hcell p hp).1.trans (by linarith only [hΔ]),
      (hcell p hp).2.trans (by linarith only [hΔ])⟩)
  have hdata (q : Space 2) (hq : q ∈ R) :
      m ≤ ((V q).card:ℝ) ∧ ((V q).card:ℝ) ≤ M ∧ InBoundedLineChart (V q) ∧
      NormalizedFiniteBallBound Δ s C (V q) ∧ ∀ l ∈ V q, TubeIncident Δ q l := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [hV]
    have hcard : ((T p).image L).card = (T p).card :=
      Finset.card_image_of_injective _ (localCellLine_injective hΔ y a)
    refine ⟨by simpa only [hcard] using (hT p hp).1,
      by simpa only [hcard] using (hT p hp).2.1,?_,?_,?_⟩
    · intro l hl
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
      exact localCellLine_chart hΔ hΔsmall p b (hcell p hp).1 (hcell p hp).2
        ((hT p hp).2.2.2 b hb).1 ((hT p hp).2.2.2 b hb).2
    · exact localCellLine_regular hΔ hΔ1 hy (by nlinarith only [hΔ1,hΔ]) hs hK
        (T p) (hT p hp).2.2.1
    · intro l hl
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
      have hi := localCellLine_incident hΔ y a p b ((hT p hp).2.2.2 b hb).2
      change TubeIncident (Δ^2/Δ) (F p) (L b) at hi
      simpa only [sq, mul_div_cancel_right₀ _ hΔ.ne'] using hi
  have hU : R.biUnion V ⊆ (P.biUnion T).image L := by
    intro l hl
    obtain ⟨q,hq,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [hV] at hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hb⟩)
  have hcount : ((R.biUnion V).card:ℝ) ≤ ((P.biUnion T).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hU).trans Finset.card_image_le
  have hconst : 0 ≤ (C*(80*Δ)^s*M)*(1+C*planarPotentialConstant s t) := by
    obtain ⟨p,hp⟩ := hP
    have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hT p hp).2.1
    have hpot := planarPotentialConstant_pos hst
    have hc0 := zero_le_one.trans hC
    positivity
  exact (planar_variable_baseline_incidence N hs hst hC hm R V (hP.image F)
    hRchart hRb hdata).trans (mul_le_mul_of_nonneg_right hcount hconst)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketScaleCombination
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem finite_packet_scale_combination {m B H J n : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hn : 0 ≤ n)
    (A D F U : Finset (Space 2)) (G : Space 2 → Finset (Space 2))
    (hDA : D ⊆ A) (hD : (D.card:ℝ) ≤ H)
    (hcover : F ⊆ D.biUnion G)
    (hband : ∀ a ∈ A, n ≤ ((G a).card:ℝ) ∧ ((G a).card:ℝ) ≤ 2*n)
    (htotal : (∑ a ∈ A, ((G a).card:ℝ)) ≤ J*(U.card:ℝ))
    (hlocal : m^2 ≤ (F.card:ℝ)*B) :
    m^2*(A.card:ℝ) ≤ 2*J*(U.card:ℝ)*H*B := by
  have hF : (F.card:ℝ) ≤ 2*n*H := by
    calc
      _ ≤ ∑ a ∈ D, ((G a).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ D, 2*n := Finset.sum_le_sum fun a ha => (hband a (hDA ha)).2
      _ = 2*n*(D.card:ℝ) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hA : n*(A.card:ℝ) ≤ J*(U.card:ℝ) := by
    calc
      _ = ∑ _a ∈ A, n := by simp; ring
      _ ≤ ∑ a ∈ A, ((G a).card:ℝ) := Finset.sum_le_sum fun a ha => (hband a ha).1
      _ ≤ _ := htotal
  calc
    _ ≤ ((2*n*H)*B)*(A.card:ℝ) :=
      mul_le_mul_of_nonneg_right (hlocal.trans (mul_le_mul_of_nonneg_right hF hB))
        (Nat.cast_nonneg _)
    _ = 2*(n*(A.card:ℝ))*H*B := by ring
    _ ≤ 2*(J*(U.card:ℝ))*H*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num)) hH) hB
    _ = _ := by ring
theorem local_cell_packet_scale_combination (N : ℕ) {s t K m M y a H J n : ℝ}
    (hN : 3 ≤ N) (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 ≤ m)
    (hH : 0 ≤ H) (hn : 0 ≤ n) (hy : |y| ≤ 1)
    (P A D U : Finset (Space 2)) (T G : Space 2 → Finset (Space 2))
    (hP : P.Nonempty)
    (hcell : ∀ p ∈ P, |p 0-y| ≤ (1/(2:ℝ)^N)/4 ∧ |p 1-a| ≤ (1/(2:ℝ)^N)/4)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K
      (P.image (localPacketPoint (1/(2:ℝ)^N) y a)))
    (hT : ∀ p ∈ P, m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^N)^2) s K (T p) ∧
      ∀ l ∈ T p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^N)^2) p l)
    (hDA : D ⊆ A) (hD : (D.card:ℝ) ≤ H)
    (hcover : ∀ p ∈ P, ∀ l ∈ T p, ∃ b ∈ D, l ∈ G b)
    (hband : ∀ b ∈ A, n ≤ ((G b).card:ℝ) ∧ ((G b).card:ℝ) ≤ 2*n)
    (htotal : (∑ b ∈ A, ((G b).card:ℝ)) ≤ J*(U.card:ℝ)) :
    m^2*(A.card:ℝ) ≤ 2*J*(U.card:ℝ)*H*
      (((K*3^s)*(80*(1/(2:ℝ)^N))^s*M)*(1+(K*3^s)*planarPotentialConstant s t)) := by
  have hM : 0 ≤ M := by
    obtain ⟨p,hp⟩ := hP
    exact (Nat.cast_nonneg _).trans (hT p hp).2.1
  have hpot := planarPotentialConstant_pos hst
  have hk0 := zero_le_one.trans hK
  apply finite_packet_scale_combination (by positivity) hH hn A D (P.biUnion T) U G
    hDA hD ?_ hband htotal
    (local_cell_variable_incidence N hN hs hst hK hm hy P T hP hcell hPball hT)
  intro l hl
  obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨b,hb,hlb⟩ := hcover p hp l hl
  exact Finset.mem_biUnion.mpr ⟨b,hb,hlb⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenPacketProduct
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem frozen_packet_card_product {n H M : ℝ}
    (hn : 0 < n) (_hH : 0 ≤ H) (hM : 0 ≤ M)
    (A B F V : Finset (Space 2)) (G : Space 2 → Finset (Space 2))
    (hBA : B ⊆ A) (hB : (B.card:ℝ) ≤ M) (hF : F ⊆ B.biUnion G)
    (hband : ∀ a ∈ A, n ≤ ((G a).card:ℝ) ∧ ((G a).card:ℝ) ≤ 2*n)
    (htotal : (∑ a ∈ A, ((G a).card:ℝ)) ≤ H*(V.card:ℝ)) :
    (A.card:ℝ)*(F.card:ℝ) ≤ 2*H*M*(V.card:ℝ) := by
  have hlocal : (F.card:ℝ) ≤ 2*n*M := by
    calc
      _ ≤ ∑ a ∈ B, ((G a).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card hF).trans Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ B, 2*n := Finset.sum_le_sum fun a ha => (hband a (hBA ha)).2
      _ = 2*n*(B.card:ℝ) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  have hglobal : n*(A.card:ℝ) ≤ H*(V.card:ℝ) := by
    calc
      _ = ∑ _a ∈ A, n := by simp; ring
      _ ≤ ∑ a ∈ A, ((G a).card:ℝ) := Finset.sum_le_sum fun a ha => (hband a ha).1
      _ ≤ _ := htotal
  calc
    _ ≤ (A.card:ℝ)*(2*n*M) := mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg _)
    _ = 2*M*(n*(A.card:ℝ)) := by ring
    _ ≤ 2*M*(H*(V.card:ℝ)) := mul_le_mul_of_nonneg_left hglobal (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RescaledScaleProduct
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem rescaled_cell_scale_product {δ Δ s t K KP y a m M n H MC mc : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ1 : δ/Δ ≤ 1/2)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hy : |y| ≤ 1)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hcell : ∀ p ∈ P, |p 0-y| ≤ Δ/4 ∧ |p 1-a| ≤ Δ/4)
    (hPsep : FiniteSeparatedAt δ P)
    (hPball : NormalizedFiniteBallBound (δ/Δ) t KP
      (P.image (localPacketPoint Δ y a)))
    (hT : ∀ p ∈ P, (T p).Nonempty ∧ m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (T p) ∧
      ∀ l ∈ T p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l)
    (D : ℕ) (hD : ∀ p ∈ P, (T p).card ≤ D)
    (hm : 0 < m) (hmc : 0 < mc) (hn : 0 < n) (hH : 0 ≤ H) (hMC : 0 ≤ MC)
    (A B V : Finset (Space 2)) (G : Space 2 → Finset (Space 2))
    (hBA : B ⊆ A) (hB : (B.card:ℝ) ≤ MC)
    (hcover : ∀ p ∈ P, ∀ l ∈ T p, ∃ b ∈ B, l ∈ G b)
    (hband : ∀ b ∈ A, n ≤ ((G b).card:ℝ) ∧ ((G b).card:ℝ) ≤ 2*n)
    (htotal : (∑ b ∈ A, ((G b).card:ℝ)) ≤ H*(V.card:ℝ)) :
    let J := Nat.log 2 D+1
    ∃ k : ℕ, ∃ Q ⊆ P.image (localPacketPoint Δ y a), Q.Nonempty ∧
      (P.card:ℝ) ≤ (J:ℝ)*(Q.card:ℝ) ∧
      (∀ p ∈ Q, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4) ∧
      FiniteSeparatedAt (δ/Δ) Q ∧ NormalizedFiniteBallBound (δ/Δ) t (KP*(J:ℝ)) Q ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ p ∈ Q, (U p).Nonempty ∧ InBoundedLineChart (U p) ∧
          FiniteSeparatedAt (δ/Δ) (U p) ∧
          NormalizedFiniteBallBound (δ/Δ) s (2*((K*3^s)*7^s)*(J:ℝ)) (U p) ∧
          (∀ l ∈ U p, TubeIncident (δ/Δ) p l) ∧
          m/(2*(J:ℝ)*(2:ℝ)^k) ≤ ((U p).card:ℝ) ∧
          ((U p).card:ℝ) ≤ M/(2:ℝ)^k) ∧
        ((A.card:ℝ)/mc)*(((Q.biUnion U).card:ℝ)/(m/(2*(J:ℝ)*(2:ℝ)^k))) ≤
          (52*(J:ℝ)*H*(MC/mc))*((V.card:ℝ)/m) ∧
        ((∀ a : ℝ, |a| ≤ 1/2 → |lineGridRound (δ/Δ) a| ≤ 1/2) →
          ∀ p ∈ Q, ∀ l ∈ U p, |l 0| ≤ 1/2) := by
  obtain ⟨k,Q,hQP,hQ,hmass,hsmall,hsep,hball,U,hU,hlocal,hslopes⟩ :=
    rescaled_cell_packet_refinement hδ hΔ hΔ1 hρ1 hs hK hKP hy P T hP hcell hPsep hPball hT D hD
  refine ⟨k,Q,hQP,hQ,hmass,hsmall,hsep,hball,U,hU,?_,hslopes⟩
  let J := Nat.log 2 D+1
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hF : P.biUnion T ⊆ B.biUnion G := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨b,hb,hl⟩ := hcover p hp l hl
    exact Finset.mem_biUnion.mpr ⟨b,hb,hl⟩
  have hprod := frozen_packet_card_product hn hH hMC A B (P.biUnion T) V G hBA hB hF hband htotal
  have hraw : (A.card:ℝ)*((2:ℝ)^k*((Q.biUnion U).card:ℝ)) ≤ 26*H*MC*(V.card:ℝ) := calc
    _ ≤ (A.card:ℝ)*(13*((P.biUnion T).card:ℝ)) := mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg _)
    _ = 13*((A.card:ℝ)*((P.biUnion T).card:ℝ)) := by ring
    _ ≤ 13*(2*H*MC*(V.card:ℝ)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by ring
  have hfactor : 0 ≤ 2*(J:ℝ)/(mc*m) := by positivity
  calc
    _ = ((A.card:ℝ)*((2:ℝ)^k*((Q.biUnion U).card:ℝ)))*(2*(J:ℝ)/(mc*m)) := by field_simp; ring
    _ ≤ (26*H*MC*(V.card:ℝ))*(2*(J:ℝ)/(mc*m)) := mul_le_mul_of_nonneg_right hraw hfactor
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.UniformScaleCombination
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem uniform_scale_combination {δ ρ s t K KP m M : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/4) (hδρ : δ ≤ ρ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hm : 0 < m) (hM : 0 < M)
    (P C : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (q : Space 2 → Space 2) (hC : C.Nonempty) (hCP : C ⊆ P.image q)
    (hnear : ∀ p ∈ P, dist p (q p) ≤ ρ)
    (hchart : ∀ c ∈ C, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4)
    (hPsep : FiniteSeparatedAt δ P)
    (hPball : ∀ c ∈ C, NormalizedFiniteBallBound (δ/(4*ρ)) t KP
      ((P.filter fun p => q p = c).image (localPacketPoint (4*ρ) (c 0) (c 1))))
    (hV : ∀ p ∈ P, m ≤ ((V p).card:ℝ) ∧ ((V p).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound δ s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) :
    let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
    let Jg := Nat.log 2 (P.biUnion V).card+1
    let S := fun c => P.filter fun p => q p = c
    ∃ L E F w : ℝ, 0 < L ∧ L ≤ 20*(Jg:ℝ)^2 ∧ E = 8*(Jv:ℝ)*(Jg:ℝ) ∧
      F = 2*E*M/m ∧ 0 < w ∧
      ∃ R ⊆ C, R.Nonempty ∧ (C.card:ℝ) ≤ L*(R.card:ℝ) ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ c ∈ R, w/(2*(Jg:ℝ)) ≤ ((U c).card:ℝ) ∧ ((U c).card:ℝ) ≤ 2*w ∧
          InBoundedLineChart (U c) ∧ FiniteSeparatedAt ρ (U c) ∧
          NormalizedFiniteBallBound ρ s ((2*(K*7^s)*(Jv:ℝ))*L) (U c) ∧
          ∀ a ∈ U c, TubeIncident ρ c a) ∧
        ((∀ a : ℝ, |a| ≤ 1/2 → |lineGridRound ρ a| ≤ 1/2) →
          ∀ c ∈ R, ∀ a ∈ U c, |a 0| ≤ 1/2) ∧
        ∀ c ∈ R, ∃ j : ℕ, ∃ Q ⊆ (S c).image (localPacketPoint (4*ρ) (c 0) (c 1)),
          Q.Nonempty ∧ ((S c).card:ℝ) ≤ (F*(Jg:ℝ))*(Q.card:ℝ) ∧
          (∀ p ∈ Q, |p 0| ≤ 1/4 ∧ |p 1| ≤ 1/4) ∧
          FiniteSeparatedAt (δ/(4*ρ)) Q ∧
          NormalizedFiniteBallBound (δ/(4*ρ)) t ((KP*F)*(Jg:ℝ)) Q ∧
          ∃ T : Space 2 → Finset (Space 2),
            (∀ p ∈ Q, (T p).Nonempty ∧ InBoundedLineChart (T p) ∧
              FiniteSeparatedAt (δ/(4*ρ)) (T p) ∧
              NormalizedFiniteBallBound (δ/(4*ρ)) s (2*(((K*F)*3^s)*7^s)*(Jg:ℝ)) (T p) ∧
              (∀ l ∈ T p, TubeIncident (δ/(4*ρ)) p l) ∧
              (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j) ≤ ((T p).card:ℝ) ∧
              ((T p).card:ℝ) ≤ M/(2:ℝ)^j) ∧
            (((R.biUnion U).card:ℝ)/(w/(2*(Jg:ℝ))))*
              (((Q.biUnion T).card:ℝ)/((m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j))) ≤
                (43264*(Jv:ℝ)*(Jg:ℝ)^3)*(((P.biUnion V).card:ℝ)/m) ∧
            ((∀ a : ℝ, |a| ≤ 1/2 → |lineGridRound (δ/(4*ρ)) a| ≤ 1/2) →
              ∀ p ∈ Q, ∀ l ∈ T p, |l 0| ≤ 1/2) := by
  let Jv := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  let Jg := Nat.log 2 (P.biUnion V).card+1
  let S := fun c => P.filter fun p => q p = c
  obtain ⟨L,E,F,hL,hLb,hEeq,hFeq,w,hw,R,hRC,hR,hcount,U,A,hdata,hGsum,⟨k,hGband⟩,hslopes⟩ :=
    uniform_frozen_cells hδ hρ (hρ1.trans (by norm_num)) hδρ hs hK hm hM P C V q hC hCP hnear hchart hV
  let W := fun p => (V p).filter fun l => roundedIncidentLine ρ (q p) (l 0) ∈ U (q p)
  let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
  have hJv : 0 < (Jv:ℝ) := by dsimp [Jv]; positivity
  have hJg : 0 < (Jg:ℝ) := by dsimp [Jg]; positivity
  have hE : 0 < E := by rw [hEeq]; positivity
  have hF : 0 < F := by rw [hFeq]; positivity
  refine ⟨L,E,F,w,hL,hLb,hEeq,hFeq,hw,R,hRC,hR,hcount,U,?_,hslopes,?_⟩
  · intro c hc
    obtain ⟨hl,hu,hch,hsep,hreg,hinc,_⟩ := hdata c hc
    exact ⟨hl,hu,hch,hsep,hreg,hinc⟩
  intro c hc
  obtain ⟨_,hUmax,_,_,_,_,hAS,hA,hAmass,hfine⟩ := hdata c hc
  have hAP : A c ⊆ P := hAS.trans (Finset.filter_subset _ _)
  have hF1 : 1 ≤ F := by
    have ha : 0 < ((A c).card:ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hs : ((A c).card:ℝ) ≤ ((S c).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAS)
    nlinarith only [ha,hs,hAmass]
  have hKF : 1 ≤ K*F := by
    simpa using mul_le_mul hK hF1 (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
  have hpoint : NormalizedFiniteBallBound (δ/(4*ρ)) t (KP*F)
      ((A c).image (localPacketPoint (4*ρ) (c 0) (c 1))) := by
    have himass : (((S c).image (localPacketPoint (4*ρ) (c 0) (c 1))).card:ℝ) ≤
        F*(((A c).image (localPacketPoint (4*ρ) (c 0) (c 1))).card:ℝ) := by
      simpa only [Finset.card_image_of_injective _ (localPacketPoint_injective (by positivity : 0 < 4*ρ) _ _)] using hAmass
    exact normalized_finite_ball_bound_subset (by positivity) hKP (Finset.image_subset_image hAS) himass (hPball c (hRC hc))
  have hcell : ∀ p ∈ A c, |p 0-c 0| ≤ (4*ρ)/4 ∧ |p 1-c 1| ≤ (4*ρ)/4 := by
    intro p hp
    have hh : dist p c ≤ ρ := by simpa only [(Finset.mem_filter.mp (hAS hp)).2] using hnear p (hAP hp)
    constructor
    · exact (show |p 0-c 0| ≤ dist p c by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 0).trans (by linarith only [hh])
    · exact (show |p 1-c 1| ≤ dist p c by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 1).trans (by linarith only [hh])
  have hWdata : ∀ p ∈ A c, (W p).Nonempty ∧ m/(2*E) ≤ ((W p).card:ℝ) ∧
      ((W p).card:ℝ) ≤ M ∧ NormalizedFiniteBallBound δ s (K*F) (W p) ∧
      ∀ l ∈ W p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l := by
    intro p hp
    obtain ⟨hsub,hlo,hup,hreg,_⟩ := hfine p hp
    exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < m/(2*E)).trans_le hlo)),
      hlo,hup,hreg,fun l hl => (hV p (hAP hp)).2.2.2 l (hsub hl)⟩
  have hWD : ∀ p ∈ A c, (W p).card ≤ (P.biUnion V).card := by
    intro p hp
    exact Finset.card_le_card (((hfine p hp).1).trans (Finset.subset_biUnion_of_mem V (hAP hp)))
  have hGbandR : ∀ b ∈ R.biUnion U, (2:ℝ)^k ≤ ((G b).card:ℝ) ∧ ((G b).card:ℝ) ≤ 2*(2:ℝ)^k := by
    intro b hb
    have hh := hGband b hb
    constructor
    · exact_mod_cast hh.1
    · have hi : ((G b).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast hh.2
      simpa only [pow_succ,mul_comm] using hi.le
  obtain ⟨j,Q,hQA,hQ,hsize,hsmall,hsep,hreg,T,hT,hproduct,hlocalSlopes⟩ := rescaled_cell_scale_product
    hδ (by positivity : 0 < 4*ρ) (by linarith only [hρ1])
    ((div_le_iff₀ (by positivity : 0 < 4*ρ)).2 (by linarith only [hδρ,hρ])) hs hKF
    (mul_nonneg hKP hF.le) ((hchart c (hRC hc)).1.trans (by norm_num)) (A c) W hA hcell
    (finiteSeparatedAt_subset hAP hPsep) hpoint hWdata (P.biUnion V).card hWD
    (by positivity : 0 < m/(2*E)) (by positivity : 0 < w/(2*(Jg:ℝ)))
    (by positivity : 0 < (2:ℝ)^k) (by norm_num : (0:ℝ) ≤ 13) (by positivity : 0 ≤ 2*w)
    (R.biUnion U) (U c) (P.biUnion V) G (Finset.subset_biUnion_of_mem U hc) hUmax
    (fun p hp l hl => (hfine p hp).2.2.2.2 l hl) hGbandR hGsum
  refine ⟨j,Q,hQA.trans (Finset.image_subset_image hAS),hQ,?_,hsmall,hsep,hreg,T,hT,?_,hlocalSlopes⟩
  · calc
      _ ≤ F*((A c).card:ℝ) := hAmass
      _ ≤ F*((Jg:ℝ)*(Q.card:ℝ)) := mul_le_mul_of_nonneg_left hsize hF.le
      _ = _ := by ring
  · convert hproduct using 1
    rw [hEeq]
    field_simp
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.EndpointScaleProduct
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
open scoped Classical
theorem quarter_endpoint_scale_product {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ C.image (List.take a)) {s t K KP m M : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (hKP : 0 ≤ KP) (hm : 0 < m) (hM : 0 < M)
    (hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) t KP (quarterEndpointSet Q C c b r))
    (V : Space 2 → Finset (Space 2))
    (hV : ∀ x ∈ quarterEndpointSet Q C a b p₀,
      m ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ M ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-a+2)) s K (V x) ∧
      ∀ l ∈ V x, |l 0| ≤ 1/2 ∧ TubeIncident (1/(2:ℝ)^(b-a+2)) x l) :
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    let ρ := 1/(2:ℝ)^(c-a+2)
    let δ' := 1/(2:ℝ)^(b-c+2)
    let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
    let Jg := Nat.log 2 (P.biUnion V).card+1
    ∃ L E F w : ℝ, 0 < L ∧ L ≤ 20*(Jg:ℝ)^2 ∧ E = 8*(Jv:ℝ)*(Jg:ℝ) ∧
      F = 2*E*M/m ∧ 0 < w ∧ ∃ R ⊆ D, R.Nonempty ∧ (D.card:ℝ) ≤ L*(R.card:ℝ) ∧
      ∃ U : Space 2 → Finset (Space 2),
        (∀ z ∈ R, w/(2*(Jg:ℝ)) ≤ ((U z).card:ℝ) ∧ ((U z).card:ℝ) ≤ 2*w ∧
          InBoundedLineChart (U z) ∧ FiniteSeparatedAt ρ (U z) ∧
          NormalizedFiniteBallBound ρ s ((2*(K*7^s)*(Jv:ℝ))*L) (U z) ∧
          ∀ l ∈ U z, |l 0| ≤ 1/2 ∧ TubeIncident ρ z l) ∧
        ∀ r ∈ prefixChildren C a c p₀, quarterEndpointPoint Q a p₀ r ∈ R →
          ∃ j : ℕ, ∃ P' ⊆ quarterEndpointSet Q C c b r,
            P'.Nonempty ∧ ((quarterEndpointSet Q C c b r).card:ℝ) ≤ (F*(Jg:ℝ))*(P'.card:ℝ) ∧
            (∀ x ∈ P', |x 0| ≤ 1/4 ∧ |x 1| ≤ 1/4) ∧ FiniteSeparatedAt δ' P' ∧
            NormalizedFiniteBallBound δ' t ((KP*F)*(Jg:ℝ)) P' ∧
            ∃ T : Space 2 → Finset (Space 2),
              (∀ x ∈ P', (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
                FiniteSeparatedAt δ' (T x) ∧
                NormalizedFiniteBallBound δ' s (2*(((K*F)*3^s)*7^s)*(Jg:ℝ)) (T x) ∧
                (∀ l ∈ T x, |l 0| ≤ 1/2 ∧ TubeIncident δ' x l) ∧
                (m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j) ≤ ((T x).card:ℝ) ∧
                ((T x).card:ℝ) ≤ M/(2:ℝ)^j) ∧
              (((R.biUnion U).card:ℝ)/(w/(2*(Jg:ℝ))))*
                (((P'.biUnion T).card:ℝ)/((m/(2*E))/(2*(Jg:ℝ)*(2:ℝ)^j))) ≤
                  (43264*(Jv:ℝ)*(Jg:ℝ)^3)*(((P.biUnion V).card:ℝ)/m) := by
  let P := quarterEndpointSet Q C a b p₀
  let D := quarterEndpointSet Q C a c p₀
  let δ := 1/(2:ℝ)^(b-a+2)
  let ρ := 1/(2:ℝ)^(c-a+2)
  let Jv := Nat.log 2 (∑ x ∈ P, (V x).card)+1
  let Jg := Nat.log 2 (P.biUnion V).card+1
  obtain ⟨q,hD,himage,hnear,hsmall,hsep,hlocal,hfibers,hδ,hρ,hρ1,hδρ⟩ :=
    quarter_endpoint_scale_inputs hac hcb Q hQ C hC hbN p₀ hp₀ hball
  obtain ⟨L,E,F,w,hL,hLb,hE,hF,hw,R,hRD,hR,hmass,U,hU,hUslope,hcells⟩ :=
    uniform_scale_combination hδ hρ hρ1 hδρ hs hK hKP hm hM P D V q hD
      (show D ⊆ P.image q from himage.subset) hnear hsmall hsep hlocal hV
  refine ⟨L,E,F,w,hL,hLb,hE,hF,hw,R,hRD,hR,hmass,U,?_,?_⟩
  · intro z hz
    obtain ⟨hlo,hhi,hch,hsp,hb,hinc⟩ := hU z hz
    refine ⟨hlo,hhi,hch,hsp,hb,?_⟩
    intro l hl
    exact ⟨hUslope (fun x hx => lineGridRound_dyadic_half (c-a+1) hx) z hz l hl,hinc l hl⟩
  · intro r hr hrR
    obtain ⟨j,P',hsub,hP',hcount,hch,hsp,hb,T,hT,hproduct,hTslope⟩ := hcells _ hrR
    have heq := hfibers r hr
    have hcard : ((P.filter fun x => q x = quarterEndpointPoint Q a p₀ r).card:ℝ) =
        ((quarterEndpointSet Q C c b r).card:ℝ) := by
      rw [← heq,Finset.card_image_of_injective _ (localPacketPoint_injective (by positivity) _ _)]
    rw [heq] at hsub
    rw [hcard] at hcount
    have hmesh : δ/(4*ρ) = 1/(2:ℝ)^(b-c+2) := dyadic_endpoint_local_mesh hac hcb
    rw [hmesh] at hsp hb hT
    refine ⟨j,P',hsub,hP',hcount,hch,hsp,hb,T,?_,hproduct⟩
    intro x hx
    obtain ⟨hne,hchart,hseparated,hregular,hinc,hlo,hhi⟩ := hT x hx
    refine ⟨hne,hchart,hseparated,hregular,?_,hlo,hhi⟩
    intro l hl
    refine ⟨hTslope ?_ x hx l hl,hinc l hl⟩
    intro u hu
    rw [hmesh]
    exact lineGridRound_dyadic_half (b-c+1) hu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointSelectionLift
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
open scoped Classical
theorem quarter_endpoint_subset_paths {N a b : ℕ}
    (Q : DyadicCube 2) (hQ : 0 < Q.side) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (P : Finset (Space 2)) (hP : P ⊆ quarterEndpointSet Q C a b p₀) :
    ∃ D ⊆ prefixChildren C a b p₀,
      D.image (quarterEndpointPoint Q a p₀) = P ∧ D.card = P.card := by
  let F := quarterEndpointPoint Q a p₀
  let D := (prefixChildren C a b p₀).filter (fun r => F r ∈ P)
  have hD : D ⊆ prefixChildren C a b p₀ := Finset.filter_subset _ _
  have he : D.image F = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hr).2
    · intro hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (hP hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr,hx⟩)
  have hinj : Set.InjOn F (D:Set (CellPath 2)) := by
    apply (quarterEndpointPoint_injOn Q hQ a p₀).mono
    intro r hr
    exact planar_prefix_image_take_cubePaths hC hbN (prefixChildren_mem_image (hD hr))
  refine ⟨D,hD,he,?_⟩
  rw [← he,Finset.card_image_iff.mpr hinj]
theorem blockClass_lift_endpoint_selection {N : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ) (p : CellPath 2)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (p₀ : CellPath 2)
    (D : Finset (CellPath 2))
    (hD : D ⊆ prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀)
    (hDne : D.Nonempty) {H : ℝ} (hH : 0 ≤ H)
    (hsize : ((prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(D.card:ℝ)) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let E := (prefixFiber C (blockDepth N B i) p₀).filter
      (fun r => r.take (blockDepth N B j) ∈ D)
    E ⊆ prefixFiber C (blockDepth N B i) p₀ ∧ E.Nonempty ∧
      ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤
        (H*(2:ℝ)^j)*(E.card:ℝ) ∧ E.image (List.take (blockDepth N B j)) = D := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  let A := prefixFiber C (blockDepth N B i) p₀
  let E := A.filter (fun r => r.take (blockDepth N B j) ∈ D)
  let u : ℝ := blockProduct L (blockLabel L N B f K) N B j p
  have hu : 0 < u := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
  have hfiber (q : CellPath 2) (hq : q ∈ D) :
      A.filter (fun r => r.take (blockDepth N B j) = q) =
        prefixFiber C (blockDepth N B j) q :=
    prefixFiber_parent_filter (blockDepth_antitone N B hji) (hD hq)
  have hcount : (E.card:ℝ) = ∑ q ∈ D, ((prefixFiber C (blockDepth N B j) q).card:ℝ) := by
    have he := Finset.sum_card_fiberwise_eq_card_filter A D (List.take (blockDepth N B j))
    rw [show A.filter (fun x => x.take (blockDepth N B j) ∈ D) = E from rfl] at he
    rw [← he]
    push_cast
    apply Finset.sum_congr rfl
    intro q hq
    rw [hfiber q hq]
  have hbounds (q : CellPath 2) (hq : q ∈ prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀) :
      u ≤ ((prefixFiber C (blockDepth N B j) q).card:ℝ) ∧
        ((prefixFiber C (blockDepth N B j) q).card:ℝ) ≤ (2:ℝ)^j*u := by
    dsimp only [C,u]
    exact_mod_cast blockClass_leaf_count hL B f K p (hji.trans hi) (prefixChildren_mem_image hq)
  have hElow : (D.card:ℝ)*u ≤ (E.card:ℝ) := by
    rw [hcount]
    calc
      _ = ∑ _q ∈ D, u := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hbounds q (hD hq)).1
  have hE : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Nat.cast_pos.mpr hDne.card_pos) hu).trans_le hElow))
  have hupper := (prefix_children_mass_bounds C (blockDepth_antitone N B hji) p₀ hbounds).2
  refine ⟨Finset.filter_subset _ _,hE,?_,?_⟩
  · calc
      _ ≤ ((prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ)*((2:ℝ)^j*u) := hupper
      _ ≤ (H*(D.card:ℝ))*((2:ℝ)^j*u) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = (H*(2:ℝ)^j)*((D.card:ℝ)*u) := by ring
      _ ≤ (H*(2:ℝ)^j)*(E.card:ℝ) := mul_le_mul_of_nonneg_left hElow (by positivity)
  · ext q
    constructor
    · intro hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hr).2
    · intro hq
      obtain ⟨r,hr,he⟩ := Finset.mem_image.mp (hD hq)
      exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,by rwa [he]⟩,he⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParentPrefixRetention
section
namespace OAI
namespace Falconer.Regularization
open scoped Classical
theorem blockClass_parent_prefix_retention {N a : ℕ}
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a r)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a r).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    {i : ℕ} (hi : i ≤ K) (ha : a ≤ blockDepth N B i) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i))) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤
      (M*(2:ℝ)^(2*i))*((prefixFiber S (blockDepth N B i) p₀).card:ℝ) := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
  let C₀ := prefixFiber C a r
  have hC₀ : C₀ ⊆ C := Finset.filter_subset _ _
  have hprefix (u : CellPath 2) (hu : u ∈ C₀.image (List.take (blockDepth N B i))) :
      prefixFiber C₀ (blockDepth N B i) u = prefixFiber C (blockDepth N B i) u :=
    prefixFiber_parent_filter ha hu
  have hret := prefix_fiber_local_retention
    (b := (blockProduct L (blockLabel L N B f K) N B i p:ℝ))
    C₀ S (blockDepth N B i) hsub hM
    (by positivity : 0 ≤ (2:ℝ)^i) (by positivity : 0 ≤ (2:ℝ)^i)
    (Nat.cast_nonneg (blockProduct L' (blockLabel L' N B g K) N B i q)) hmass
    (fun u hu => by
      rw [hprefix u hu]
      exact_mod_cast blockClass_leaf_count hL B f K p hi (Finset.image_subset_image hC₀ hu))
    (fun u hu => by exact_mod_cast blockClass_leaf_count hL' B g K q hi hu) hp₀
  rw [hprefix p₀ (Finset.image_subset_image hsub hp₀)] at hret
  convert hret using 1
  rw [show 2*i = i+i by omega,pow_add]
  ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarTreeUniformization
section
namespace OAI
namespace Falconer.Regularization
open scoped Classical
theorem planar_blockLabel_card_le {L : Finset (CellPath 2)} {N : ℕ}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ) :
    (L.image (blockLabel L N B f K)).card ≤ (2*B+1)^K*(L.image f).card := by
  induction K with
  | zero => simp [blockLabel]
  | succ K ih =>
    have hs := extendLabel_card_le (blockDepth_antitone N B (Nat.le_succ K))
      (Nat.sub_le N (K*B)) hL (blockLabel L N B f K)
    have hb : 2*(blockDepth N B K-blockDepth N B (K+1))+1 ≤ 2*B+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (blockDepth_gap N B K)) 1
    calc
      _ ≤ (2*B+1)*(L.image (blockLabel L N B f K)).card :=
        hs.trans (Nat.mul_le_mul_right _ hb)
      _ ≤ (2*B+1)*((2*B+1)^K*(L.image f).card) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl
theorem exists_large_planar_block_class {L : Finset (CellPath 2)} {N : ℕ}
    (hL : L ⊆ cubePaths 2 N) (hLne : L.Nonempty) (B K : ℕ) :
    let F := blockLabel L N B (fun _ => []) K
    ∃ p ∈ L, L.card ≤ (2*B+1)^K*(classLeaves L F (F p)).card := by
  dsimp only
  let F := blockLabel L N B (fun _ => []) K
  obtain ⟨T,hT,hmax⟩ := (L.image F).exists_max_image
    (fun T => (classLeaves L F T).card) (hLne.image F)
  obtain ⟨p,hp,hpT⟩ := Finset.mem_image.mp hT
  refine ⟨p,hp,?_⟩
  have hc : (L.image F).card ≤ (2*B+1)^K := by
    have h := planar_blockLabel_card_le hL B (fun _ => []) K
    have hi : (L.image (fun _ : CellPath 2 => ([] : List ℕ))).card ≤ 1 :=
      Finset.card_le_one.mpr (by intro a ha b hb; simp_all)
    exact h.trans ((Nat.mul_le_mul_left _ hi).trans_eq (Nat.mul_one _))
  calc
    L.card = ∑ t ∈ L.image F, (classLeaves L F t).card := by
      simpa only [classLeaves] using Finset.card_eq_sum_card_image F L
    _ ≤ ∑ _t ∈ L.image F, (classLeaves L F T).card := Finset.sum_le_sum hmax
    _ = (L.image F).card*(classLeaves L F T).card := by simp
    _ ≤ (2*B+1)^K*(classLeaves L F T).card := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← hpT]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RefinedEndpointSelection
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_refine_endpoint_selection {N : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ) (p : CellPath 2)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (p₀ : CellPath 2)
    (D : Finset (CellPath 2))
    (hD : D ⊆ prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀)
    (hDne : D.Nonempty) {H : ℝ} (hH : 0 ≤ H)
    (hsize : ((prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(D.card:ℝ)) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let M := (H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K
    ∃ E ⊆ prefixFiber C (blockDepth N B i) p₀, E ⊆ cubePaths 2 N ∧
      E.image (List.take (blockDepth N B j)) = D ∧
      ∃ q ∈ E,
        let T := classLeaves E (blockLabel E N B (fun _ => []) K)
          (blockLabel E N B (fun _ => []) K q)
        T ⊆ E ∧ T.Nonempty ∧
          ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤ M*(T.card:ℝ) ∧
          ∀ k, k ≤ K → blockDepth N B i ≤ blockDepth N B k →
            ∀ r ∈ T.image (List.take (blockDepth N B k)),
              ((prefixFiber C (blockDepth N B k) r).card:ℝ) ≤
                (M*(2:ℝ)^(2*k))*((prefixFiber T (blockDepth N B k) r).card:ℝ) := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  let E := (prefixFiber C (blockDepth N B i) p₀).filter
    (fun r => r.take (blockDepth N B j) ∈ D)
  obtain ⟨hEsub,hEne,hEmass,hEimage⟩ :=
    blockClass_lift_endpoint_selection hL B f K p hji hi p₀ D hD hDne hH hsize
  have hEN : E ⊆ cubePaths 2 N :=
    hEsub.trans ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hL))
  obtain ⟨q,hq,hregular⟩ := exists_large_planar_block_class hEN hEne B K
  let T := classLeaves E (blockLabel E N B (fun _ => []) K)
    (blockLabel E N B (fun _ => []) K q)
  have hTsub : T ⊆ E := Finset.filter_subset _ _
  have hTne : T.Nonempty := ⟨q,by simp [T,classLeaves,hq]⟩
  have hreg : (E.card:ℝ) ≤ ((2*B+1:ℕ):ℝ)^K*(T.card:ℝ) := by exact_mod_cast hregular
  have hmass : ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤
      ((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K)*(T.card:ℝ) := by
    calc
      _ ≤ (H*(2:ℝ)^j)*(E.card:ℝ) := hEmass
      _ ≤ (H*(2:ℝ)^j)*(((2*B+1:ℕ):ℝ)^K*(T.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hreg (by positivity)
      _ = _ := by ring
  refine ⟨E,hEsub,hEN,hEimage,q,hq,hTsub,hTne,hmass,?_⟩
  intro k hk hik r hr
  exact blockClass_parent_prefix_retention hL hEN B f (fun _ => []) K p q p₀
    (hTsub.trans hEsub) (by positivity) hmass hk hik hr
theorem blockClass_refine_quarter_endpoint_subset {N : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ) (p : CellPath 2)
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (p₀ : CellPath 2)
    (P : Finset (Space 2)) (hP : P.Nonempty)
    (hsub : P ⊆ quarterEndpointSet Q
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀)
    {H : ℝ} (hH : 0 ≤ H)
    (hsize : ((quarterEndpointSet Q
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(P.card:ℝ)) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let M := (H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K
    ∃ E ⊆ prefixFiber C (blockDepth N B i) p₀, E ⊆ cubePaths 2 N ∧
      ∃ q ∈ E,
        let T := classLeaves E (blockLabel E N B (fun _ => []) K)
          (blockLabel E N B (fun _ => []) K q)
        T ⊆ E ∧ T.Nonempty ∧
          ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤ M*(T.card:ℝ) ∧
          quarterEndpointSet Q T (blockDepth N B i) (blockDepth N B j) p₀ ⊆ P := by
  let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
  have hCN : C ⊆ cubePaths 2 N := (Finset.filter_subset _ _).trans hL
  obtain ⟨D,hD,himage,hcard⟩ := quarter_endpoint_subset_paths Q
    (by rw [hQ]; norm_num) C hCN (Nat.sub_le _ _) p₀ P hsub
  have hDne : D.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hP.card_pos)
  have hcount := (quarterEndpointSet_geometry Q hQ C hCN
    (blockDepth_antitone N B hji) (Nat.sub_le _ _) p₀).1
  have hsizeD : ((prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤
      H*(D.card:ℝ) := by
    have hh : ((quarterEndpointSet Q C (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤
        H*(P.card:ℝ) := hsize
    simpa only [hcount,hcard] using hh
  obtain ⟨E,hE,hEN,hED,q,hq,hT,hTne,hmass,_⟩ :=
    blockClass_refine_endpoint_selection hL B f K p hji hi p₀ D hD hDne hH hsizeD
  let T := classLeaves E (blockLabel E N B (fun _ => []) K)
    (blockLabel E N B (fun _ => []) K q)
  refine ⟨E,hE,hEN,q,hq,hT,hTne,hmass,?_⟩
  have hprefix : prefixFiber T (blockDepth N B i) p₀ = T :=
    Finset.filter_eq_self.mpr fun r hr => (Finset.mem_filter.mp (hE (hT hr))).2
  change ((prefixFiber T (blockDepth N B i) p₀).image (List.take (blockDepth N B j))).image
    (quarterEndpointPoint Q (blockDepth N B i) p₀) ⊆ P
  rw [hprefix,← himage,← hED]
  exact Finset.image_subset_image (Finset.image_subset_image hT)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParentRefinedEndpointSelection
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_parent_refine_quarter_endpoint_subset {N a₀ : ℕ}
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q r₀ : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      prefixFiber (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)) a₀ r₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((prefixFiber (classLeaves L (blockLabel L N B f K)
      (blockLabel L N B f K p)) a₀ r₀).card:ℝ) ≤
        M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) (ha₀ : a₀ ≤ blockDepth N B i) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
    (P : Finset (Space 2)) (hP : P.Nonempty)
    (hPsub : P ⊆ quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀)
    {H : ℝ} (hH : 0 ≤ H)
    (hsize : ((quarterEndpointSet Q
      (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
      (blockDepth N B i) (blockDepth N B j) p₀).card:ℝ) ≤ H*(P.card:ℝ)) :
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let M' := (M*(2:ℝ)^(2*i))*((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K)
    ∃ E ⊆ prefixFiber S (blockDepth N B i) p₀, E ⊆ cubePaths 2 N ∧
      E ⊆ prefixFiber C (blockDepth N B i) p₀ ∧ ∃ u ∈ E,
        let T := classLeaves E (blockLabel E N B (fun _ => []) K)
          (blockLabel E N B (fun _ => []) K u)
        T ⊆ E ∧ T.Nonempty ∧
          ((prefixFiber C (blockDepth N B i) p₀).card:ℝ) ≤ M'*(T.card:ℝ) ∧
          quarterEndpointSet Q T (blockDepth N B i) (blockDepth N B j) p₀ ⊆ P := by
  obtain ⟨E,hE,hEN,u,hu,hT,hTne,hmassT,hTP⟩ :=
    blockClass_refine_quarter_endpoint_subset hL' B g K q Q hQ hji hi p₀ P hP hPsub hH hsize
  have hEC := hE.trans (Finset.filter_subset_filter _ (hsub.trans (Finset.filter_subset _ _)))
  have hparent := blockClass_parent_prefix_retention hL hL' B f g K p q r₀
    hsub hM hmass hi ha₀ hp₀
  refine ⟨E,hE,hEN,hEC,u,hu,hT,hTne,?_,hTP⟩
  calc
    _ ≤ (M*(2:ℝ)^(2*i))*
        ((prefixFiber (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q))
          (blockDepth N B i) p₀).card:ℝ) := hparent
    _ ≤ (M*(2:ℝ)^(2*i))*(((H*(2:ℝ)^j)*((2*B+1:ℕ):ℝ)^K)*
        ((classLeaves E (blockLabel E N B (fun _ => []) K)
          (blockLabel E N B (fun _ => []) K u)).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hmassT (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketLogBounds
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem bounded_planar_card_dyadic (N : ℕ) (P : Finset (Space 2))
    (hP : InBoundedLineChart P) (hsep : FiniteSeparatedAt (1/(2:ℝ)^N) P) :
    P.card ≤ 2^(2*N+5) := by
  have hball : ∀ p ∈ P, dist p 0 ≤ 2 := by
    intro p hp
    have hd := planar_dist_le_coordinate_sum p 0
    simp only [PiLp.zero_apply,sub_zero] at hd
    linarith only [hd,(hP p hp).1,(hP p hp).2]
  have hb := separated_ball_card P 0 (by positivity : 0 < 1/(2:ℝ)^N)
    (by norm_num : (0:ℝ) ≤ 2) hsep hball
  have hpow : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hcalc : (2*(2:ℝ)/(1/2^N)+1)^2 ≤ (2:ℝ)^(2*N+5) := by
    calc
      _ = (4*(2:ℝ)^N+1)^2 := by field_simp; ring
      _ ≤ (5*(2:ℝ)^N)^2 := by gcongr; linarith only [hpow]
      _ ≤ 32*((2:ℝ)^N)^2 := by nlinarith only [sq_nonneg ((2:ℝ)^N)]
      _ = _ := by
        rw [show 2*N = N*2 by omega,pow_add,pow_mul]
        norm_num
        ring
  exact_mod_cast hb.trans hcalc
theorem packet_log_of_card_bound {m a : ℕ} (h : m ≤ 2^a) :
    Nat.log 2 m+1 ≤ a+1 :=
  Nat.add_le_add_right ((Nat.log_le_clog 2 m).trans (Nat.clog_le_of_le_pow h)) 1
theorem packet_incidence_log {a b : ℕ} (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (hP : P.card ≤ 2^a)
    (hT : (P.biUnion T).card ≤ 2^b) :
    Nat.log 2 (∑ p ∈ P, (T p).card)+1 ≤ a+b+1 := by
  apply packet_log_of_card_bound
  calc
    _ ≤ ∑ _p ∈ P, 2^b := Finset.sum_le_sum fun p hp =>
      (Finset.card_le_card (Finset.subset_biUnion_of_mem T hp)).trans hT
    _ = P.card*2^b := by simp
    _ ≤ 2^a*2^b := Nat.mul_le_mul_right _ hP
    _ = _ := (pow_add _ _ _).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UniformScaleBudgets
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem separated_pencil_configuration_logs (N : ℕ)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (hP : InBoundedLineChart P) (hPsep : FiniteSeparatedAt (1/(2:ℝ)^N) P)
    (hV : ∀ x ∈ P, InBoundedLineChart (V x) ∧ FiniteSeparatedAt (1/(2:ℝ)^N) (V x)) :
    Nat.log 2 (∑ x ∈ P, (V x).card)+1 ≤ 4*N+11 ∧
      Nat.log 2 (P.biUnion V).card+1 ≤ 4*N+11 := by
  have hPcard := bounded_planar_card_dyadic N P hP hPsep
  have hsum : ∑ x ∈ P, (V x).card ≤ 2^(4*N+10) := by
    calc
      _ ≤ ∑ _x ∈ P, 2^(2*N+5) := Finset.sum_le_sum fun x hx =>
        bounded_planar_card_dyadic N (V x) (hV x hx).1 (hV x hx).2
      _ = P.card*2^(2*N+5) := by simp
      _ ≤ 2^(2*N+5)*2^(2*N+5) := Nat.mul_le_mul_right _ hPcard
      _ = _ := by rw [← pow_add]; congr 1; omega
  constructor
  · simpa only [Nat.add_assoc] using packet_log_of_card_bound hsum
  · have hcard : (P.biUnion V).card ≤ 2^(4*N+10) := Finset.card_biUnion_le.trans hsum
    simpa only [Nat.add_assoc] using packet_log_of_card_bound hcard
theorem uniform_scale_cost_bounds {α β H L E F K KP R s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hH : 0 ≤ H) (hαH : α ≤ H) (hβH : β ≤ H)
    (hL : 0 ≤ L) (hLb : L ≤ 20*β^2) (hE : E = 8*α*β) (hF : F = 2*E*R)
    (hK : 0 ≤ K) (hKP : 0 ≤ KP) (hR : 0 ≤ R) (hs : s ≤ 1) :
    L ≤ 20*H^2 ∧ E ≤ 8*H^2 ∧ F ≤ 16*R*H^2 ∧
      (2*(K*7^s)*α)*L ≤ 280*K*H^3 ∧
      2*(((K*F)*3^s)*7^s)*β ≤ 672*K*R*H^3 ∧
      (KP*F)*β ≤ 16*KP*R*H^3 ∧
      4*E*β*R ≤ 32*R*H^3 ∧
      43264*α*β^3 ≤ 43264*H^4 := by
  have h7 : (7:ℝ)^s ≤ 7 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7) hs
  have h3 : (3:ℝ)^s ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hs
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hLH : L ≤ 20*H^2 := hLb.trans (by gcongr)
  have hEH : E ≤ 8*H^2 := by rw [hE]; nlinarith only [mul_le_mul hαH hβH hβ hH]
  have hFH : F ≤ 16*R*H^2 := by
    rw [hF]
    calc
      _ ≤ 2*(8*H^2)*R := by gcongr
      _ = _ := by ring
  refine ⟨hLH,hEH,hFH,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ (2*(K*7)*H)*(20*H^2) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(((K*(16*R*H^2))*3)*7)*H := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (KP*(16*R*H^2))*H := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 4*(8*H^2)*H*R := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 43264*H*H^3 := by gcongr
      _ = _ := by ring
theorem rescaled_pencil_size_ratio {m M E β : ℝ}
    (hm : 0 < m) (hE : 0 < E) (hβ : 0 < β) (j : ℕ) :
    (M/(2:ℝ)^j)/((m/(2*E))/(2*β*(2:ℝ)^j)) = 4*E*β*(M/m) := by
  field_simp
  ring
theorem coarse_pencil_size_ratio {w β : ℝ} (hw : 0 < w) (hβ : 0 < β) :
    (2*w)/(w/(2*β)) = 4*β := by
  field_simp
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceProductChain
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem pencil_union_ratio_one_le {m : ℝ} (hm : 0 < m)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hV : ∀ x ∈ P, m ≤ ((V x).card:ℝ)) :
    1 ≤ ((P.biUnion V).card:ℝ)/m := by
  classical
  obtain ⟨x,hx⟩ := hP
  apply (le_div_iff₀ hm).2
  simpa only [one_mul] using (hV x hx).trans
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_biUnion_of_mem V hx)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.UpperBlockBracket
section
namespace OAI
namespace Falconer.Regularization
theorem blockDepth_upper_bracket {N B i j n : ℕ} (hji : j ≤ i)
    (hlo : blockDepth N B i ≤ n) (hhi : n ≤ blockDepth N B j) :
    ∃ k, j ≤ k ∧ k ≤ i ∧ n ≤ blockDepth N B k ∧ blockDepth N B k ≤ n+B := by
  have hex : ∃ r, r ≤ i-j ∧ n ≤ blockDepth N B (i-r) :=
    ⟨i-j,le_rfl,by simpa only [Nat.sub_sub_self hji] using hhi⟩
  let r := Nat.find hex
  have hr : r ≤ i-j ∧ n ≤ blockDepth N B (i-r) := Nat.find_spec hex
  refine ⟨i-r,by omega,by omega,hr.2,?_⟩
  by_cases hz : r = 0
  · simp only [hz,Nat.sub_zero]
    omega
  · have hr0 : 0 < r := Nat.pos_of_ne_zero hz
    have hprev : blockDepth N B (i-r+1) < n := by
      by_contra hn
      have hmin := Nat.find_min hex (show r-1 < r by omega)
      apply hmin
      refine ⟨by omega,?_⟩
      have he : i-(r-1) = i-r+1 := by omega
      simpa only [he] using (le_of_not_gt hn)
    have hgap := blockDepth_gap N B (i-r)
    have hord := blockDepth_antitone N B (Nat.le_succ (i-r))
    omega
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointMidscaleCover
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_retained_midscale_cover {N : ℕ} (hN : 0 < N)
    {L L' : Finset (CellPath 2)} (hL : L ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
    {n : ℕ} (hn : 3 ≤ n) (hlen : blockDepth N B j-blockDepth N B i = 2*n)
    {t A : ℝ} (ht : 0 ≤ t)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := blockEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    ((Z.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤
      (49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A)))/(1/(2:ℝ)^n)^t := by
  have hab := blockDepth_antitone N B hji
  have hmid : blockDepth N B i+n+3 ≤ blockDepth N B j := by omega
  obtain ⟨k,hjk,hki,hlo,hup⟩ := blockDepth_upper_bracket hji
    (show blockDepth N B i ≤ blockDepth N B i+n+3 by omega) hmid
  have hscale : (1/(2:ℝ)^(blockDepth N B k))/(1/(2:ℝ)^(blockDepth N B i)) ≤
      1/(2:ℝ)^(n+3) := by
    rw [dyadic_relative_mesh _ _ (blockDepth_antitone N B hki)]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc := blockClass_retained_endpoint_cover hL B f g K p q hsub Q hQ hi hp₀ hN
    hjk hki (by positivity : 0 < 1/(2:ℝ)^(n+3)) hscale (hprofile k hjk hki)
  have hdist : (blockDepth N B k:ℝ)-(blockDepth N B i:ℝ) ≤ (n:ℝ)+3+B := by
    have hc : blockDepth N B k ≤ blockDepth N B i+n+3+B := hup
    have hc' : (blockDepth N B k:ℝ) ≤ (blockDepth N B i:ℝ)+n+3+B := by exact_mod_cast hc
    linarith only [hc']
  calc
    _ ≤ 49*((2:ℝ)^i*(2:ℝ)^(t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A)) := hc
    _ ≤ 49*((2:ℝ)^i*(2:ℝ)^(t*((n:ℝ)+3+B)+A)) := by gcongr; norm_num
    _ = (49*((2:ℝ)^i*(2:ℝ)^(t*((B:ℝ)+3)+A)))/(1/(2:ℝ)^n)^t := by
      apply (eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos (by positivity) t))).2
      rw [dyadic_inverse_power_eq]
      calc
        _ = 49*((2:ℝ)^i*((2:ℝ)^(t*((n:ℝ)+3+B)+A)*(2:ℝ)^(-t*(n:ℝ)))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; congr 3; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SampledRowCardinality
section
namespace OAI
namespace Falconer
theorem half_power_rpow_exp (N : ℕ) (s : ℝ) :
    ((1/2:ℝ)^N)^s = Real.exp (-s*(N:ℝ)*Real.log 2) := by
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  congr 1
  ring
theorem sampled_row_cardinality_bounds (N : ℕ) {s ε : ℝ} (hs : 0 ≤ s)
    (hD : 2 ≤ Real.exp (ε*(N:ℝ)*Real.log 2)) :
    let α := (1/2:ℝ)^N
    let D := Real.exp (ε*(N:ℝ)*Real.log 2)
    ((Nat.ceil (α^(-s)):ℕ):ℝ) ≤ Real.exp ((s+ε)*(N:ℝ)*Real.log 2) ∧
      ∀ m : ℝ, 1 ≤ D*α^s*m → Real.exp ((s-ε)*(N:ℝ)*Real.log 2) ≤ m := by
  dsimp only
  let α := (1/2:ℝ)^N
  let D := Real.exp (ε*(N:ℝ)*Real.log 2)
  let L := Real.exp ((s-ε)*(N:ℝ)*Real.log 2)
  let U := Real.exp ((s+ε)*(N:ℝ)*Real.log 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hαs : 0 < α^s := Real.rpow_pos_of_pos hα _
  have hU : U*α^s = D := by
    change Real.exp ((s+ε)*(N:ℝ)*Real.log 2)*((1/2:ℝ)^N)^s = _
    rw [half_power_rpow_exp,← Real.exp_add]
    congr 1
    ring
  have hL : (D*α^s)*L = 1 := by
    change (Real.exp (ε*(N:ℝ)*Real.log 2)*((1/2:ℝ)^N)^s)*
      Real.exp ((s-ε)*(N:ℝ)*Real.log 2) = 1
    rw [half_power_rpow_exp,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  constructor
  · have hh := (sampling_ceil_size hα hα1 hs).2.2
    apply (mul_le_mul_iff_left₀ hαs).1
    change ((Nat.ceil (α^(-s)):ℕ):ℝ)*α^s ≤ U*α^s
    rw [hU]
    exact hh.trans hD
  · intro m hm
    have hc : 0 < D*α^s := mul_pos (Real.exp_pos _) hαs
    apply (mul_le_mul_iff_right₀ hc).1
    change (D*α^s)*L ≤ (D*α^s)*m
    rwa [hL]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedGainBudget
section
namespace OAI
namespace Falconer
theorem normalized_regular_gain_budget {κ θ A : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1/100) (hθ : 0 < θ) (hA : 0 ≤ A) :
    ∃ ε γ η : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < γ ∧ 0 < η ∧ 0 < N0 ∧
      γ*(κ/2) = 4*η ∧ ∀ n : ℕ, N0 ≤ n+2 →
        let δ := 1/(2:ℝ)^(2*n)
        let K := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
        let E := Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2)
        K ≤ E ∧ δ^(-(γ+η)) ≤ E ∧ 2*A*K^3 ≤ δ^(-3*η) := by
  let γ := θ/8
  let η := γ*κ/8
  let ε := min (min θ 1) (η/20)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hε : 0 < ε := lt_min (lt_min hθ zero_lt_one) (by positivity)
  have hεθ : ε ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hεsmall : 3*ε ≤ η := by
    have he : ε ≤ η/20 := min_le_right _ _
    linarith only [he,hη]
  have hηlow : γ+η ≤ θ/2 := by
    dsimp [γ,η]
    nlinarith only [hκ1,hθ]
  obtain ⟨N1,hN1,hconst⟩ := dyadic_quadratic_loss hη (show 0 ≤ 2*A by positivity)
  refine ⟨ε,γ,η,max 4 N1,hε,(min_le_left _ _).trans (min_le_right _ _),hγ,hη,
    lt_of_lt_of_le (by norm_num : 0 < 4) (le_max_left _ _),?_,?_⟩
  · dsimp [η]
    ring
  intro n hn
  dsimp only
  have hn1 : 1 ≤ n := by have := (le_max_left 4 N1).trans hn; omega
  have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hmR : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by gcongr
  have hE : (1/(2:ℝ)^(2*n))^(-(γ+η)) ≤
      Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by
    rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    have hg := mul_le_mul_of_nonneg_right hηlow (show 0 ≤ 2*(n:ℝ) by positivity)
    apply mul_le_mul_of_nonneg_right _ hlog
    nlinarith only [hg,hθ]
  refine ⟨hK,hE,?_⟩
  have hfixed : 2*A ≤ Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ (hconst (n+2) ((le_max_right _ _).trans hn))
    have hsq : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hmR])
    nlinarith only [hsq,hA]
  have hexp : (Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2))^3 =
      Real.exp ((3*ε)*((n+2:ℕ):ℝ)*Real.log 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  calc
    _ ≤ Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2)*
        Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := by
      apply mul_le_mul hfixed _ (Real.exp_pos _).le (Real.exp_pos _).le
      gcongr
    _ = Real.exp ((2*η)*((n+2:ℕ):ℝ)*Real.log 2) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1/(2:ℝ)^(2*n))^(-3*η) := by
      rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
      apply Real.exp_le_exp.mpr
      push_cast
      apply mul_le_mul_of_nonneg_right _ hlog
      have hnR1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hnR1)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SquashGainBudget
section
namespace OAI
namespace Falconer
theorem squash_gain_budget {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ ε ≤ 1 ∧ 0 < N0 ∧ ∀ n : ℕ, N0 ≤ n+2 →
      20736*Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2) ≤
        Real.exp (θ*((n+3:ℕ):ℝ)*Real.log 2) ∧
      81 ≤ (1/(2:ℝ)^(2*n))^(-η/2) := by
  let ε := min (θ/2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  obtain ⟨N1,_,hconst⟩ := dyadic_quadratic_loss
    (lt_min (half_pos hθ) (half_pos hη)) (by norm_num : (0:ℝ) ≤ 20736)
  refine ⟨ε,max 4 N1,hε,min_le_right _ _,lt_of_lt_of_le (by norm_num : 0 < 4) (le_max_left _ _),?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by have := (le_max_left 4 N1).trans hn; omega
  have hnR : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hmR : 0 ≤ ((n+2:ℕ):ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfixed : 20736 ≤ Real.exp ((min (θ/2) (η/2))*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ (hconst (n+2) ((le_max_right _ _).trans hn))
    have hs : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by linarith only [hmR])
    nlinarith only [hs]
  have hfirst : 20736 ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply hfixed.trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hmR) hlog
  have hsecond : 81 ≤ Real.exp ((η/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply (show (81:ℝ) ≤ 20736 by norm_num).trans (hfixed.trans _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hmR) hlog
  constructor
  · calc
      _ ≤ Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2)*
          Real.exp ((θ/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
        apply mul_le_mul hfirst _ (Real.exp_pos _).le (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hmR) hlog
      _ = Real.exp (θ*((n+2:ℕ):ℝ)*Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        gcongr
        norm_num
  · apply hsecond.trans
    rw [show (1/(2:ℝ)^(2*n)) = (1/(2:ℝ))^(2*n) by rw [div_pow,one_pow],half_power_rpow_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    apply mul_le_mul_of_nonneg_right _ hlog
    have hnR2 : (2:ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hnR2)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CoarseFreezingBudget
section
namespace OAI
namespace Falconer
theorem coarse_comparable_size_bound {ρ κ s t K L m D : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (_hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hD : 80 ≤ D) (hK : 0 ≤ K) (hKD : K ≤ D^6)
    (_hL : 0 ≤ L) (hLD : L ≤ D/(ρ^s)^2) (hH : projectionGapConstant κ ≤ D)
    (hm : m ≤ 2*L*K*(80*ρ)^s*(1+K*planarPotentialConstant s t)) :
    2*m ≤ D^20/ρ^s := by
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hρs : 0 < ρ^s := Real.rpow_pos_of_pos hρ _
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hpD : planarPotentialConstant s t ≤ D := (planarPotentialConstant_gap hκ hs1 hgap).trans hH
  have hD7 : 1 ≤ D^7 := one_le_pow₀ hD1
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 80) hs1
  have hpot : 1+K*planarPotentialConstant s t ≤ 2*D^7 := by
    calc
      _ ≤ 1+D^6*D := by gcongr
      _ ≤ _ := by nlinarith only [hD7]
  have h640 : 640 ≤ D^6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80) hD 6
    norm_num at hh
    linarith only [hh]
  calc
    2*m ≤ 2*(2*L*K*(80*ρ)^s*(1+K*planarPotentialConstant s t)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = 4*L*K*((80:ℝ)^s*ρ^s)*(1+K*planarPotentialConstant s t) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hρ.le]
      ring
    _ ≤ 4*(D/(ρ^s)^2)*D^6*(80*ρ^s)*(2*D^7) := by gcongr
    _ = 640*D^14/ρ^s := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hρs.le
      calc
        _ ≤ D^6*D^14 := mul_le_mul_of_nonneg_right h640 (pow_nonneg hD0 _)
        _ = _ := by ring
theorem coarse_weight_scale_bound {Δ s B D : ℝ}
    (hΔ : 0 < Δ) (hs1 : s ≤ 1) (hD : 80 ≤ D)
    (hB : B ≤ D^20/(Δ/8)^s) : B ≤ D^21/Δ^s := by
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have h8 : (8:ℝ)^s ≤ D := by
    have hh : (8:ℝ)^s ≤ 8 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs1
    exact hh.trans (by linarith only [hD])
  calc
    B ≤ D^20/(Δ/8)^s := hB
    _ = D^20*(8:ℝ)^s/Δ^s := by
      rw [Real.div_rpow hΔ.le (by norm_num : (0:ℝ) ≤ 8),div_div_eq_mul_div]
    _ ≤ D^20*D/Δ^s := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8 (pow_nonneg hD0 _)) hΔs.le
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularCoarseCells
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_coarse_cells {δ Δ t K : ℝ}
    (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (hP : P.Nonempty) (q : Space 2 → Space 2)
    (hnear : ∀ x ∈ P, dist x (q x) ≤ Δ)
    (hball : NormalizedFiniteBallBound δ t K P) :
    let J := Nat.log 2 P.card+1
    ∃ k : ℕ, ∃ C ⊆ P.image q, C.Nonempty ∧
      NormalizedFiniteBallBound Δ t (2*(K*(2:ℝ)^t)*(J:ℝ)) C ∧
      (P.card:ℝ) ≤ (J:ℝ)*∑ c ∈ C, ((P.filter fun x => q x = c).card:ℝ) ∧
      ∀ c ∈ C, 2^k ≤ (P.filter fun x => q x = c).card ∧
        (P.filter fun x => q x = c).card < 2^(k+1) := by
  let w := fun c => (P.filter fun x => q x = c).card
  have hw (c : Space 2) (hc : c ∈ P.image q) : 0 < w c ∧ w c ≤ P.card := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩,Finset.card_filter_le _ _⟩
  have htotal : (∑ c ∈ P.image q, (w c:ℝ)) = (P.card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_image q P).symm
  have hb : ∀ z r, Δ ≤ r → r ≤ 1 →
      (∑ c ∈ (P.image q).filter (fun c => dist c z ≤ r), (w c:ℝ)) ≤
        (K*(2:ℝ)^t)*r^t*(∑ c ∈ P.image q, (w c:ℝ)) := by
    have hh := coarse_pencil_weight_ball hΔ hδΔ ht hK ({0}:Finset (Space 2))
      (fun _ => P) q (fun _ _ x hx => hnear x hx) (fun _ _ => hball)
    simpa only [coarsePencilWeight,Finset.singleton_biUnion,Finset.sum_singleton] using hh
  obtain ⟨k,C,hCP,hC,hmass,hband,hreg⟩ := weighted_dyadic_regular_subset hΔ.le
    (show 0 ≤ K*(2:ℝ)^t by positivity) (P.image q) w (hP.image q) P.card hw hb
  refine ⟨k,C,hCP,hC,hreg,?_,hband⟩
  rwa [htotal] at hmass
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyCellRegularity
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem heavy_cells_local_regular {δ Δ t K J : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (P C : Finset (Space 2)) (S : Space 2 → Finset (Space 2)) (k : ℕ)
    (hPball : NormalizedFiniteBallBound δ t K P)
    (hS : ∀ c ∈ C, S c ⊆ P ∧ 2^k ≤ (S c).card ∧ (S c).card < 2^(k+1))
    (hmass : (P.card:ℝ) ≤ J*(∑ c ∈ C, ((S c).card:ℝ))) :
    ∀ c ∈ C, (S c).Nonempty ∧
      NormalizedFiniteBallBound (δ/Δ) t
        ((K*(2*J*(C.card:ℝ)))*Δ^t) ((S c).image (localPacketPoint Δ (c 0) (c 1))) := by
  have hsum : (∑ c ∈ C, ((S c).card:ℝ)) ≤ (2*(2:ℝ)^k)*(C.card:ℝ) := by
    calc
      _ ≤ ∑ _c ∈ C, 2*(2:ℝ)^k := Finset.sum_le_sum fun c hc => by
        have hh : ((S c).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hS c hc).2.2
        simpa only [pow_succ,mul_comm] using hh.le
      _ = _ := by simp; ring
  intro c hc
  have hlo : (2:ℝ)^k ≤ ((S c).card:ℝ) := by exact_mod_cast (hS c hc).2.1
  have hSc : 0 < ((S c).card:ℝ) := (by positivity : (0:ℝ) < 2^k).trans_le hlo
  have hsize : (P.card:ℝ) ≤ (2*J*(C.card:ℝ))*((S c).card:ℝ) := by
    calc
      _ ≤ J*(∑ c ∈ C, ((S c).card:ℝ)) := hmass
      _ ≤ J*((2*(2:ℝ)^k)*(C.card:ℝ)) := mul_le_mul_of_nonneg_left hsum hJ
      _ = (2*J*(C.card:ℝ))*(2:ℝ)^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  exact ⟨Finset.card_pos.mp (Nat.cast_pos.mp hSc),local_packet_subset_regular
    hδ hΔ hΔ1 hK (c 0) (c 1) P (S c) (hS c hc).1 hsize hPball⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyPacketCells
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem heavy_regular_packet_cells {Δ ρ t K H : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ : 0 < ρ) (hδρ : Δ^2 ≤ ρ) (hρΔ : ρ ≤ Δ)
    (ht : 0 ≤ t) (ht1 : t ≤ 2) (hK : 1 ≤ K) (_hH : 0 ≤ H)
    (P : Finset (Space 2)) (hP : P.Nonempty) (q : Space 2 → Space 2)
    (hnear : ∀ p ∈ P, dist p (q p) ≤ ρ)
    (hball : NormalizedFiniteBallBound (Δ^2) t K P)
    (hcover : ((P.image q).card:ℝ) ≤ H/Δ^t) :
    let J := Nat.log 2 P.card+1
    let S := fun c => P.filter fun p => q p = c
    ∃ k : ℕ, ∃ C ⊆ P.image q, C.Nonempty ∧
      NormalizedFiniteBallBound ρ t (8*K*(J:ℝ)) C ∧
      (P.card:ℝ) ≤ (J:ℝ)*(∑ c ∈ C, ((S c).card:ℝ)) ∧
      ∀ c ∈ C, S c ⊆ P ∧ (S c).Nonempty ∧
        2^k ≤ (S c).card ∧ (S c).card < 2^(k+1) ∧
        (∀ p ∈ S c, |p 0-c 0| ≤ Δ ∧ |p 1-c 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t (2*K*(J:ℝ)*H)
          ((S c).image (localPacketPoint Δ (c 0) (c 1))) := by
  let J := Nat.log 2 P.card+1
  let S := fun c => P.filter fun p => q p = c
  have hJ : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hΔt : 0 < Δ^t := Real.rpow_pos_of_pos hΔ _
  obtain ⟨k,C,hCP,hC,hCball,hmass,hband⟩ := regular_coarse_cells hρ hδρ ht hK P hP q hnear hball
  have hlocal := heavy_cells_local_regular (pow_pos hΔ 2) hΔ hΔ1 hK0 hJ P C S k hball
    (fun c hc => ⟨Finset.filter_subset _ _,hband c hc⟩) hmass
  have hCsize : (C.card:ℝ) ≤ H/Δ^t :=
    (Nat.cast_le.mpr (Finset.card_le_card hCP)).trans hcover
  have hCloss : (K*(2*(J:ℝ)*(C.card:ℝ)))*Δ^t ≤ 2*K*(J:ℝ)*H := by
    have hh := (le_div_iff₀ hΔt).1 hCsize
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*K*(J:ℝ) by positivity)
    nlinarith only [hh']
  have h2 : (2:ℝ)^t ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 4 := by norm_num
  refine ⟨k,C,hCP,hC,?_,hmass,?_⟩
  · intro z r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    have hconstant : 2*(K*(2:ℝ)^t)*(J:ℝ) ≤ 8*K*(J:ℝ) := by
      calc
        _ ≤ 2*(K*4)*(J:ℝ) := by gcongr
        _ = _ := by ring
    exact (hCball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
  · intro c hc
    refine ⟨Finset.filter_subset _ _,(hlocal c hc).1,(hband c hc).1,(hband c hc).2,?_,?_⟩
    · intro p hp
      have hh := hnear p (Finset.mem_filter.mp hp).1
      rw [(Finset.mem_filter.mp hp).2] at hh
      exact ⟨(show |p 0-c 0| ≤ dist p c by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 0).trans
        (hh.trans hρΔ),
        (show |p 1-c 1| ≤ dist p c by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 1).trans
          (hh.trans hρΔ)⟩
    · have hscale : Δ^2/Δ = Δ := by field_simp
      have hb := (hlocal c hc).2
      rw [hscale] at hb
      intro z r hr hr1
      exact (hb z r hr hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCloss (Real.rpow_nonneg (hΔ.le.trans hr) _)) (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularCoarsePreparation
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_coarse_preparation (n : ℕ) {s t K D : ℝ}
    (hn : 3 ≤ n) (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 2)
    (hK : 1 ≤ K) (hKD : K ≤ D) (hD : 80 ≤ D) (h13 : 13*K ≤ D)
    (P : Finset (Space 2)) (V : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : ∀ p ∈ P, |p 0| ≤ 1/8 ∧ |p 1| ≤ 1/8)
    (hPball : NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) t K P)
    (hV : ∀ p ∈ P, (V p).Nonempty ∧
      NormalizedFiniteBallBound ((1/(2:ℝ)^n)^2) s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident ((1/(2:ℝ)^n)^2) p l)
    (hJp : (Nat.log 2 P.card+1:ℕ) ≤ D)
    (hJv : (Nat.log 2 (∑ p ∈ P, (V p).card)+1:ℕ) ≤ D)
    (hpoint : ((P.image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤ K/(1/(2:ℝ)^n)^t)
    (hline : (((P.biUnion V).image (coarsePlanarRound (1/(2:ℝ)^(n+3)))).card:ℝ) ≤
      K/((1/(2:ℝ)^(n+3))^s)^2)
    (hsize : ((P.biUnion V).card:ℝ) ≤ K/((1/(2:ℝ)^n)^s)^4) :
    let Δ := 1/(2:ℝ)^n
    let ρ := 1/(2:ℝ)^(n+3)
    let S := fun c => P.filter fun p => coarsePlanarRound ρ p = c
    let J := Nat.log 2 (∑ p ∈ P, (V p).card)+1
    ∃ C ⊆ P.image (coarsePlanarRound ρ), C.Nonempty ∧ InBoundedLineChart C ∧
      FiniteSeparatedAt ρ C ∧ NormalizedFiniteBallBound ρ t (D^5) C ∧
      (∀ c ∈ C, (S c).Nonempty ∧
        (∀ p ∈ S c, |p 0-c 0| ≤ Δ ∧ |p 1-c 1| ≤ Δ) ∧
        NormalizedFiniteBallBound Δ t (D^5) ((S c).image (localPacketPoint Δ (c 0) (c 1)))) ∧
      ∃ T : Space 2 → Finset (Space 2),
        (∀ c ∈ C, (T c).Nonempty ∧ InBoundedLineChart (T c) ∧ FiniteSeparatedAt ρ (T c) ∧
          NormalizedFiniteBallBound ρ s (D^5) (T c) ∧
          ∀ a ∈ T c, TubeIncident ρ c a ∧
            ((∑ p ∈ S c, (V p).card):ℝ) ≤ 2*(J:ℝ)*((T c).card:ℝ)*
              (coarsePencilWeight (S c) V (fun l => roundedIncidentLine ρ c (l 0)) a:ℝ)) ∧
        ((C.biUnion T).card:ℝ) ≤ D/(ρ^s)^2 ∧
        ((C.biUnion T).card:ℝ) ≤ 13*((P.biUnion V).card:ℝ) ∧
        let G := fineCoarsePacket ρ C (fun c => (S c).biUnion V)
        (∀ a ∈ C.biUnion T, (G a).Nonempty ∧ (G a).card ≤ (P.biUnion V).card) ∧
        (∑ a ∈ C.biUnion T, ((G a).card:ℝ)) ≤ D/(Δ^s)^4 ∧
        (∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, l ∈ G (roundedIncidentLine ρ c (l 0))) ∧
        (∀ c ∈ C, ∀ p ∈ S c, ∀ l ∈ V p, dist l (roundedIncidentLine ρ c (l 0)) ≤ Δ) := by
  let Δ := 1/(2:ℝ)^n
  let ρ := 1/(2:ℝ)^(n+3)
  let q := coarsePlanarRound ρ
  let S := fun c => P.filter fun p => q p = c
  let Jp := Nat.log 2 P.card+1
  let J := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hscale : ρ = Δ/8 := by dsimp [ρ,Δ]; rw [pow_add]; norm_num; ring
  have hΔ8 : Δ ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    norm_num at hh
    exact hh
  have hΔ1 : Δ ≤ 1 := hΔ8.trans (by norm_num)
  have hρΔ : ρ ≤ Δ := by rw [hscale]; linarith only [hΔ]
  have hρ8 : ρ ≤ 1/8 := hρΔ.trans hΔ8
  have hδρ : Δ^2 ≤ ρ := by rw [hscale]; nlinarith only [hΔ8,hΔ]
  have hnear : ∀ p ∈ P, dist p (q p) ≤ ρ := fun p _ => coarsePlanarRound_near hρ p
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hD35 : D^3 ≤ D^5 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD45 : D^4 ≤ D^5 := pow_le_pow_right₀ hD1 (by norm_num)
  have hquad (a : ℝ) (ha : a ≤ D) : a*D^2 ≤ D^3 := by
    calc
      _ ≤ D*D^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = _ := by ring
  have hcube : 2*D^3 ≤ D^5 := by
    calc
      _ ≤ D*D^3 := mul_le_mul_of_nonneg_right (by linarith only [hD]) (pow_nonneg hD0 _)
      _ = D^4 := by ring
      _ ≤ _ := hD45
  have hcp : 8*K*(Jp:ℝ) ≤ D^5 := by
    calc
      _ ≤ 8*D*D := by gcongr
      _ = 8*D^2 := by ring
      _ ≤ D^3 := hquad 8 (by linarith only [hD])
      _ ≤ _ := hD35
  have hcl : 2*K*(Jp:ℝ)*K ≤ D^5 := by
    calc
      _ ≤ 2*D*D*D := by gcongr
      _ = 2*D^3 := by ring
      _ ≤ _ := hcube
  have h7 : (7:ℝ)^s ≤ 7 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7) hs1
  have hct : 2*(K*(7:ℝ)^s)*(J:ℝ) ≤ D^5 := by
    calc
      _ ≤ 2*(D*7)*D := by gcongr
      _ = 14*D^2 := by ring
      _ ≤ D^3 := hquad 14 (by linarith only [hD])
      _ ≤ _ := hD35
  have hqchart : ∀ c ∈ P.image q, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4 := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    have bound (i : Fin 2) (hi : |p i| ≤ 1/8) : |q p i| ≤ 1/4 := by
      have hd : |q p i-p i| ≤ ρ := (show |q p i-p i| ≤ dist (q p) p by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le (q p) p i).trans
          (by simpa only [dist_comm] using hnear p hp)
      calc
        _ = |(q p i-p i)+p i| := by congr 1; ring
        _ ≤ |q p i-p i|+|p i| := abs_add_le _ _
        _ ≤ 1/4 := by linarith only [hd,hi,hρ8]
    exact ⟨bound 0 (hPchart p hp).1,bound 1 (hPchart p hp).2⟩
  obtain ⟨_,C,hCsub,hC,hCball,_,hcell⟩ := heavy_regular_packet_cells hΔ hΔ1 hρ hδρ hρΔ
    ht ht1 hK (zero_le_one.trans hK) P hP q hnear hPball hpoint
  have hCchart : InBoundedLineChart C := fun c hc =>
    ⟨((hqchart c (hCsub hc)).1.trans (by norm_num)),((hqchart c (hCsub hc)).2.trans (by norm_num))⟩
  have hCsep := finiteSeparatedAt_subset hCsub (coarsePlanarRound_separated hρ P)
  obtain ⟨T,hT⟩ := coarse_cell_pencils (sq_nonneg Δ) hρ (hρ8.trans (by norm_num)) hδρ hs hK P C V q
    hCsub hnear (fun c hc => hqchart c (hCsub hc)) hV
  obtain ⟨hGne,hGsub,hGmem,hGsum,hTsum⟩ := original_coarse_packets (sq_nonneg Δ) hρ hδρ P C V T q
    hnear (fun c hc => (hCchart c hc).1)
    (fun p hp l hl => ⟨((hV p hp).2.2 l hl).1.trans (by norm_num),(hV p hp).2.2 l hl |>.2⟩)
    (fun c hc => (hT c hc).1)
  refine ⟨C,hCsub,hC,hCchart,hCsep,?_,?_,T,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z r hr hr1
    exact (hCball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg (hρ.le.trans hr) _)) (Nat.cast_nonneg _))
  · intro c hc
    obtain ⟨_,hne,_,_,hrect,hball⟩ := hcell c hc
    refine ⟨hne,hrect,?_⟩
    intro z r hr hr1
    exact (hball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcl (Real.rpow_nonneg (hΔ.le.trans hr) _)) (Nat.cast_nonneg _))
  · intro c hc
    obtain ⟨_,hne,hchart,hsep,hball,hinc,_⟩ := hT c hc
    refine ⟨hne,hchart,hsep,?_,hinc⟩
    intro z r hr hr1
    exact (hball z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hct (Real.rpow_nonneg (hρ.le.trans hr) _)) (Nat.cast_nonneg _))
  · calc
      _ ≤ 13*(((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) := hTsum
      _ ≤ 13*(K/(ρ^s)^2) := mul_le_mul_of_nonneg_left hline (by norm_num)
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h13 (sq_nonneg _)
  · exact hTsum.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_image_le : (((P.biUnion V).image (coarsePlanarRound ρ)).card:ℝ) ≤ (P.biUnion V).card)
      (by norm_num))
  · exact fun a ha => ⟨hGne a ha,Finset.card_le_card (hGsub a)⟩
  · calc
      _ ≤ 13*((P.biUnion V).card:ℝ) := hGsum
      _ ≤ 13*(K/(Δ^s)^4) := mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h13 (pow_nonneg (Real.rpow_nonneg hΔ.le s) _)
  · exact fun c hc p hp l hl => hGmem c hc p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 l hl
  · intro c hc p hp l hl
    have hh := (hT c hc).2.2.2.2.2.2 p hp l hl
    exact hh.trans (by rw [hscale]; linarith only [hΔ])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SmallUnionLogs
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem small_union_card_dyadic (n : ℕ) {ε s : ℝ} (hε : ε ≤ 1) (hs : s ≤ 1)
    (m : ℕ) (hm : (m:ℝ) ≤ Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4) :
    m ≤ 2^(5*n+2) := by
  have hpow : (1/(2:ℝ)^n)^s = Real.exp (-s*(n:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp n s
  have hbound : Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4 ≤
      (2:ℝ)^(5*n+2) := by
    rw [hpow,← Real.exp_nat_mul,← Real.exp_sub]
    have heq : (2:ℝ)^(5*n+2) = Real.exp (((5*n+2:ℕ):ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_right hε (show 0 ≤ ((n+2:ℕ):ℝ) by positivity)
    have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at he ⊢
    nlinarith only [mul_le_mul_of_nonneg_right he hlog.le,mul_le_mul_of_nonneg_right hs' hlog.le]
  exact_mod_cast hm.trans hbound
theorem small_union_selection_logs (n : ℕ) {ε s : ℝ} (hε : ε ≤ 1) (hs : s ≤ 1)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hP : InBoundedLineChart P) (hsep : FiniteSeparatedAt ((1/(2:ℝ)^n)^2) P)
    (hsmall : ((P.biUnion T).card:ℝ) ≤
      Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)/((1/(2:ℝ)^n)^s)^4) :
    Nat.log 2 P.card+1 ≤ 4*n+6 ∧
    Nat.log 2 (P.biUnion T).card+1 ≤ 5*n+3 ∧
    Nat.log 2 (∑ p ∈ P, (T p).card)+1 ≤ 9*n+8 := by
  have hscale : (1/(2:ℝ)^n)^2 = 1/(2:ℝ)^(2*n) := by
    rw [div_pow,one_pow,show 2*n = n*2 by omega,pow_mul]
  have hp := bounded_planar_card_dyadic (2*n) P hP (hscale ▸ hsep)
  have hu := small_union_card_dyadic n hε hs (P.biUnion T).card hsmall
  refine ⟨?_,?_,?_⟩
  · convert packet_log_of_card_bound hp using 1
    omega
  · simpa only [Nat.add_assoc] using packet_log_of_card_bound hu
  · convert packet_incidence_log P T hp hu using 1
    omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketPolynomialLoss
section
namespace OAI
namespace Falconer
theorem packet_polynomial_loss {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ ε : ℝ, ∃ N0 : ℕ, 0 < ε ∧ 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let E := Real.exp (ε*(N:ℝ)*Real.log 2)
      let D := Real.exp (θ*(N:ℝ)*Real.log 2)
      1 ≤ E ∧ 100 ≤ D ∧ 16*E^5 ≤ D ∧ C*((N:ℝ)+1)^2*E^48 ≤ D := by
  let A := 100+16+C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N0,hN0,hpoly⟩ := dyadic_quadratic_loss (by positivity : 0 < θ/2) hA
  refine ⟨θ/96,N0,by positivity,hN0,?_⟩
  intro N hN
  dsimp only
  let E := Real.exp ((θ/96)*(N:ℝ)*Real.log 2)
  let D := Real.exp (θ*(N:ℝ)*Real.log 2)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpoly1 : (1:ℝ) ≤ ((N:ℝ)+1)^2 := by
    have hh : (1:ℝ) ≤ (N:ℝ)+1 := by
      have := Nat.cast_nonneg (α := ℝ) N
      linarith
    exact one_le_pow₀ hh
  have hE48 : E^48 = Real.exp ((θ/2)*(N:ℝ)*Real.log 2) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcost : A*((N:ℝ)+1)^2*E^48 ≤ D := by
    calc
      _ ≤ Real.exp ((θ/2)*(N:ℝ)*Real.log 2)*E^48 :=
        mul_le_mul_of_nonneg_right (hpoly N hN) (pow_nonneg hE0 _)
      _ = D := by rw [hE48,← Real.exp_add]; congr 1; ring
  have h48 : (1:ℝ) ≤ E^48 := one_le_pow₀ hE
  have h5 : E^5 ≤ E^48 := pow_le_pow_right₀ hE (by norm_num)
  refine ⟨hE,?_,?_,?_⟩
  · apply le_trans _ hcost
    calc
      (100:ℝ) ≤ A := by dsimp [A]; linarith only [hC]
      _ ≤ A*((N:ℝ)+1)^2 := le_mul_of_one_le_right hA hpoly1
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hA (sq_nonneg _)) h48
  · apply le_trans _ hcost
    calc
      16*E^5 ≤ 16*E^48 := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ ≤ A*E^48 := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith only [hC]) (pow_nonneg hE0 _)
      _ ≤ _ := by
        have hh := le_mul_of_one_le_right hA hpoly1
        exact mul_le_mul_of_nonneg_right hh (pow_nonneg hE0 _)
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith : C ≤ A) (sq_nonneg _))
      (pow_nonneg hE0 _)).trans hcost
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketGrowthGap
section
namespace OAI
namespace Falconer
theorem packet_growth_gap {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ ε0 : ℝ, ∃ N0 : ℕ, 0 < ε0 ∧ 0 < N0 ∧
      ∀ (n : ℕ) (ε s B : ℝ), N0 ≤ n+2 → 0 ≤ ε → ε ≤ ε0 → 0 ≤ s →
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2) ≤ B →
      B ≤ C*(Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2))^6/((1/(2:ℝ)^n)^s)^2 → False := by
  obtain ⟨ε0,N0,hε0,hN0,hcost⟩ := packet_polynomial_loss (by positivity : 0 < η/2) hC
  refine ⟨ε0,N0,hε0,hN0,?_⟩
  intro n ε s B hn hε hεup hs hlo hup
  let E := Real.exp (ε*((n+2:ℕ):ℝ)*Real.log 2)
  let E0 := Real.exp (ε0*((n+2:ℕ):ℝ)*Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdepth : (0:ℝ) < (n+2:ℕ) := by positivity
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hEE : E ≤ E0 := Real.exp_le_exp.mpr (by gcongr)
  have hE6 : E^6 ≤ E0^48 := (pow_le_pow_left₀ (Real.exp_pos _).le hEE _).trans
    (pow_le_pow_right₀ (hE.trans hEE) (by norm_num))
  have hc := (hcost (n+2) hn).2.2.2
  have hpoly : (1:ℝ) ≤ (((n+2:ℕ):ℝ)+1)^2 := one_le_pow₀ (by
    have := Nat.cast_nonneg (α := ℝ) (n+2)
    linarith)
  have hCE : C*E^6 ≤ Real.exp ((η/2)*((n+2:ℕ):ℝ)*Real.log 2) := by
    apply le_trans _ hc
    calc
      C*E^6 ≤ C*E0^48 := mul_le_mul_of_nonneg_left hE6 hC
      _ ≤ C*((((n+2:ℕ):ℝ)+1)^2)*E0^48 := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hpoly) (pow_nonneg (Real.exp_pos _).le _)
  have hstrict : C*E^6 < Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) := hCE.trans_lt
    (Real.exp_lt_exp.mpr (by nlinarith only [mul_pos (mul_pos hη hdepth) hlog]))
  have hpow : (1/(2:ℝ)^n)^s = Real.exp (-s*(n:ℝ)*Real.log 2) := by
    simpa only [div_pow,one_pow] using half_power_rpow_exp n s
  have heq : Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 =
      Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2+4*s*Real.log 2) := by
    rw [hpow,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  have hscale : 0 < ((1/(2:ℝ)^n)^s)^2 := by positivity
  have hlower : Real.exp (η*((n+2:ℕ):ℝ)*Real.log 2) ≤
      Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 := by
    rw [heq]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have hupper : Real.exp ((2*s+η)*((n+2:ℕ):ℝ)*Real.log 2)*((1/(2:ℝ)^n)^s)^2 ≤ C*E^6 :=
    (mul_le_mul_of_nonneg_right hlo hscale.le).trans ((le_div_iff₀ hscale).1 hup)
  exact hstrict.not_ge (hlower.trans hupper)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenPacketUpper
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem frozen_packet_card_upper (N k : ℕ) {s t K m M B : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 < m) (hM : 0 ≤ M)
    (P : Finset (Space 2)) (T G : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hband : ∀ a ∈ P.biUnion T, 2^k ≤ (G a).card ∧ (G a).card < 2^(k+1))
    (htotal : (∑ a ∈ P.biUnion T, ((G a).card:ℝ)) ≤ B) :
    ∀ a ∈ P.biUnion T, ((G a).card:ℝ) ≤
      2*B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 := by
  have hb := packet_size_from_variable_incidence N hs hst hK hm.le hM
    (show 0 ≤ (2:ℝ)^k by positivity) P T hP hPchart hPball hT (fun a => (G a).card)
    (fun a ha => by exact_mod_cast (hband a ha).1) htotal
  intro a ha
  have hu : ((G a).card:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hband a ha).2
  have hk : (2:ℝ)^k ≤ B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 :=
    (le_div_iff₀ (sq_pos_of_pos hm)).2 hb
  calc
    _ ≤ 2*(2:ℝ)^k := by simpa only [pow_succ,mul_comm] using hu.le
    _ ≤ 2*(B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2) :=
      mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = _ := by ring
theorem frozen_packet_upper_power (N : ℕ) {κ s t K m M B E Δ : ℝ}
    (hκ : 0 < κ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : κ ≤ t-s)
    (hK : 0 ≤ K) (hKup : K ≤ E) (_hm : 0 < m) (hM : 0 ≤ M)
    (hMup : M ≤ E/(1/(2:ℝ)^N)^s) (hmlo : 1/(E*(1/(2:ℝ)^N)^s) ≤ m)
    (_hB : 0 ≤ B) (hBup : B ≤ E/(Δ^s)^4)
    (hE : 1 ≤ E) (hΔ : 0 < Δ) (hρΔ : 1/(2:ℝ)^N ≤ Δ) :
    2*B*((K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t))/m^2 ≤
      (160*(1+projectionGapConstant κ))*E^6/(Δ^s)^2 := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hρ : 0 < 1/(2:ℝ)^N := by positivity
  have hρs : 0 < (1/(2:ℝ)^N)^s := Real.rpow_pos_of_pos hρ _
  have hΔs : 0 < Δ^s := Real.rpow_pos_of_pos hΔ _
  have hscale : (1/(2:ℝ)^N)^s ≤ Δ^s := Real.rpow_le_rpow hρ.le hρΔ hs
  have hst : s < t := by linarith only [hκ,hgap]
  have hp := planarPotentialConstant_pos hst
  have hH := projectionGapConstant_pos hκ
  have h80 : (80:ℝ)^s ≤ 80 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 80) hs1
  have hA : K*(80*(1/(2:ℝ)^N))^s*M ≤ 80*E^2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) hρ.le]
    calc
      _ ≤ E*(80*(1/(2:ℝ)^N)^s)*(E/(1/(2:ℝ)^N)^s) := by gcongr
      _ = _ := by field_simp
  have hpot : 1+K*planarPotentialConstant s t ≤ (1+projectionGapConstant κ)*E := by
    calc
      _ ≤ 1+E*projectionGapConstant κ := by
        gcongr
        exact planarPotentialConstant_gap hκ hs1 hgap
      _ ≤ _ := by nlinarith only [hE]
  calc
    _ ≤ 2*(E/(Δ^s)^4)*((80*E^2)*((1+projectionGapConstant κ)*E))/
        (1/(E*(1/(2:ℝ)^N)^s))^2 := by gcongr
    _ = (160*(1+projectionGapConstant κ))*E^6*((1/(2:ℝ)^N)^s)^2/(Δ^s)^4 := by field_simp; ring
    _ ≤ (160*(1+projectionGapConstant κ))*E^6*(Δ^s)^2/(Δ^s)^4 := by gcongr
    _ = _ := by field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RegularEnergyPencils
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
public noncomputable def pencilEnergyBudget (N : ℕ) (s t K M : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  (K*(80*(1/(2:ℝ)^N))^s*M)*(1+2*K*planarCriticalConstant N t)*(P.card:ℝ)^2
public noncomputable def pencilMomentBudget (N : ℕ) (s t K M : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  (K*(80*(1/(2:ℝ)^N))^s*M)*(1+K*planarPotentialConstant s t)*(P.card:ℝ)^2
public noncomputable def pencilEnergyCutoff (N : ℕ) (s t K M m : ℝ)
    (P : Finset (Space 2)) : ℝ :=
  16*pencilEnergyBudget N s t K M P*pencilMomentBudget N s t K M P /
    (m*(P.card:ℝ))^2
theorem prune_pencil_fiber_energy (N : ℕ) {s t K M m : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 < m)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l) :
    let Q := pencilEnergyCutoff N s t K M m P
    ∃ R ⊆ P, R.Nonempty ∧ (P.card:ℝ)/2 ≤ (R.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t (2*K) R ∧
      ∀ x ∈ R,
        m/2 ≤ (((T x).filter fun l => pencilFiberEnergy N (t-s) P T l ≤ Q).card:ℝ) ∧
        NormalizedFiniteBallBound (1/(2:ℝ)^N) s (K*(2*M/m))
          ((T x).filter fun l => pencilFiberEnergy N (t-s) P T l ≤ Q) := by
  let Q := pencilEnergyCutoff N s t K M m P
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  obtain ⟨p,hp⟩ := hP.exists_mem
  have hM : 0 < M := hm.trans_le ((hT p hp).1.trans (hT p hp).2.1)
  have hpot : 0 < planarPotentialConstant s t := planarPotentialConstant_pos hst
  have hcrit : 0 < planarCriticalConstant N t := by unfold planarCriticalConstant; positivity
  have hE : 0 < pencilEnergyBudget N s t K M P := by unfold pencilEnergyBudget; positivity
  have hH : 0 < pencilMomentBudget N s t K M P := by unfold pencilMomentBudget; positivity
  have hQ : 0 < Q := by dsimp [Q,pencilEnergyCutoff]; positivity
  have hgeom : ∀ x ∈ P, InBoundedLineChart (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ((T x).card:ℝ) ≤ M ∧ ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l :=
    fun x hx => ⟨(hT x hx).2.2.1,(hT x hx).2.2.2.1,(hT x hx).2.1,(hT x hx).2.2.2.2⟩
  have hbudget : 16*pencilEnergyBudget N s t K M P*pencilMomentBudget N s t K M P ≤
      Q*(m*(P.card:ℝ))^2 := by
    dsimp [Q,pencilEnergyCutoff]
    rw [div_mul_cancel₀ _ (by positivity : (m*(P.card:ℝ))^2 ≠ 0)]
  obtain ⟨R,hRP,hR,hhalf,hgood⟩ := prune_high_energy_pencils P T
    (pencilFiberEnergy N (t-s) P T) hP hm hQ (fun x hx => (hT x hx).1)
    (fun l _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split <;> positivity)
    (pencil_fiber_energy_average N hs hst.le hK hM.le P T hPchart hPball hgeom)
    (pencil_second_moment_bound N hs hst hK P T hPchart hPball hgeom) hbudget
  refine ⟨R,hRP,hR,hhalf,?_,?_⟩
  · simpa only [mul_comm K 2] using normalized_finite_ball_bound_subset
      (by positivity : 0 ≤ 1/(2:ℝ)^N) hK0.le hRP
      (show (P.card:ℝ) ≤ 2*(R.card:ℝ) by linarith only [hhalf]) hPball
  · intro x hx
    refine ⟨hgood x hx,?_⟩
    apply normalized_finite_ball_bound_subset (by positivity : 0 ≤ 1/(2:ℝ)^N)
      hK0.le (Finset.filter_subset _ _) _ (hT x (hRP hx)).2.2.2.1
    calc
      _ ≤ M := (hT x (hRP hx)).2.1
      _ = (2*M/m)*(m/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgood x hx) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SelectedRegularFiber
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem pencilFiberEnergy_mono (N : ℕ) (τ : ℝ)
    (P R : Finset (Space 2)) (T U : Space 2 → Finset (Space 2))
    (hRP : R ⊆ P) (hUT : ∀ x ∈ R, U x ⊆ T x) (l : Space 2) :
    pencilFiberEnergy N τ R U l ≤ pencilFiberEnergy N τ P T l := by
  unfold pencilFiberEnergy
  apply (Finset.sum_le_sum_of_subset_of_nonneg hRP (fun x _ _ =>
    Finset.sum_nonneg fun y _ => by split <;> positivity)).trans'
  apply Finset.sum_le_sum
  intro x hx
  apply (Finset.sum_le_sum_of_subset_of_nonneg hRP (fun y _ _ => by split <;> positivity)).trans'
  apply Finset.sum_le_sum
  intro y hy
  by_cases h : l ∈ U x ∧ l ∈ U y
  · rw [if_pos h,if_pos ⟨hUT x hx h.1,hUT y hy h.2⟩]
  · rw [if_neg h]
    split <;> positivity
theorem regular_fiber_of_pencil_degree (N : ℕ) {τ m L Q : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hL : 0 < L) (hQ : 0 < Q)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hcard : ∀ x ∈ P, m ≤ ((T x).card:ℝ))
    (hunion : ((P.biUnion T).card:ℝ) ≤ L)
    (henergy : ∀ l ∈ P.biUnion T, pencilFiberEnergy N τ P T l ≤ Q) :
    ∃ l ∈ P.biUnion T, ∃ S ⊆ P, S.Nonempty ∧
      m*(P.card:ℝ)/(2*L) ≤ (S.card:ℝ) ∧ (∀ x ∈ S, l ∈ T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) τ
        (4*Q*(L/(m*(P.card:ℝ)))^2*(2:ℝ)^τ) S := by
  let V := P.biUnion T
  let D := m*(P.card:ℝ)/L
  let B := Q*(L/(m*(P.card:ℝ)))^2
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hI : m*(P.card:ℝ) ≤ ∑ l ∈ V, tubeDegree P T l := by
    rw [sum_tubeDegree]
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hcard
  have hV : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hI
    exact (mul_pos hm hPc).not_ge hI
  have hmean : (∑ _l ∈ V, D) ≤ ∑ l ∈ V, tubeDegree P T l := by
    calc
      _ = D*(V.card:ℝ) := by simp; ring
      _ ≤ D*L := mul_le_mul_of_nonneg_left hunion hD.le
      _ = m*(P.card:ℝ) := by dsimp [D]; field_simp
      _ ≤ _ := hI
  obtain ⟨l,hl,hdegree⟩ := Finset.exists_le_of_sum_le hV hmean
  have hBD : B*D^2 = Q := by dsimp [B,D]; field_simp
  have henergy' : pencilFiberEnergy N τ P T l ≤ B*(tubeDegree P T l)^2 := by
    calc
      _ ≤ Q := henergy l hl
      _ = B*D^2 := hBD.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le_sq₀ hD.le (hD.le.trans hdegree) |>.2 hdegree) hB.le
  obtain ⟨S,hSP,hS,hhalf,hinc,hreg⟩ := pencil_fiber_regular_subset N hτ hB P T l
    (hD.trans_le hdegree) henergy'
  refine ⟨l,hl,S,hSP,hS,?_,hinc,?_⟩
  · calc
      _ = D/2 := by dsimp [D]; ring
      _ ≤ tubeDegree P T l/2 := by gcongr
      _ ≤ _ := hhalf
  · convert hreg using 1
    dsimp [B]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GeometricRegularFiber
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem geometric_regular_fiber (N : ℕ) {s t K M m L : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hm : 0 < m) (hL : 0 < L)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t K P)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ NormalizedFiniteBallBound (1/(2:ℝ)^N) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^N) x l)
    (hunion : ((P.biUnion T).card:ℝ) ≤ L) :
    ∃ l ∈ P.biUnion T, ∃ S ⊆ P, S.Nonempty ∧
      m*(P.card:ℝ)/(8*L) ≤ (S.card:ℝ) ∧ (∀ x ∈ S, l ∈ T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) (t-s)
        (4*pencilEnergyCutoff N s t K M m P*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s)) S := by
  let Q := pencilEnergyCutoff N s t K M m P
  let U := fun x => (T x).filter fun l => pencilFiberEnergy N (t-s) P T l ≤ Q
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨p,hp⟩ := hP.exists_mem
  have hM : 0 < M := hm.trans_le ((hT p hp).1.trans (hT p hp).2.1)
  have hpot : 0 < planarPotentialConstant s t := planarPotentialConstant_pos hst
  have hcrit : 0 < planarCriticalConstant N t := by unfold planarCriticalConstant; positivity
  have hQ : 0 < Q := by
    dsimp [Q,pencilEnergyCutoff,pencilEnergyBudget,pencilMomentBudget]
    positivity
  obtain ⟨R,hRP,hR,hhalf,_,hgood⟩ := prune_pencil_fiber_energy N hs hst hK hm
    P T hP hPchart hPball hT
  have hUR : R.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hRP hx,(Finset.mem_filter.mp hl).1⟩
  have hRcard : 0 < (R.card:ℝ) := Nat.cast_pos.mpr hR.card_pos
  obtain ⟨l,hl,S,hSR,hS,hsize,hinc,hreg⟩ := regular_fiber_of_pencil_degree N
    (sub_nonneg.mpr hst.le) (show 0 < m/2 by positivity) hL hQ R U hR
    (fun x hx => (hgood x hx).1)
    ((Nat.cast_le.mpr (Finset.card_le_card hUR)).trans hunion) (by
      intro l hl
      obtain ⟨x,hx,hlx⟩ := Finset.mem_biUnion.mp hl
      exact (pencilFiberEnergy_mono N (t-s) P R T U hRP
        (fun _ _ => Finset.filter_subset _ _) l).trans (Finset.mem_filter.mp hlx).2)
  refine ⟨l,hUR hl,S,hSR.trans hRP,hS,?_,?_,?_⟩
  · apply le_trans _ hsize
    apply (div_le_div_iff₀ (by positivity : 0 < 8*L) (by positivity : 0 < 2*L)).2
    have hh := mul_le_mul_of_nonneg_left hhalf hm.le
    nlinarith only [hh,hL]
  · exact fun x hx => (Finset.mem_filter.mp (hinc x hx)).1
  · have hd : m*(P.card:ℝ)/4 ≤ (m/2)*(R.card:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hhalf hm.le
      linarith only [hh]
    have hratio : L/((m/2)*(R.card:ℝ)) ≤ 4*L/(m*(P.card:ℝ)) := by
      calc
        _ ≤ L/(m*(P.card:ℝ)/4) := div_le_div_of_nonneg_left hL.le (by positivity) hd
        _ = _ := by field_simp
    have hC : 4*Q*(L/((m/2)*(R.card:ℝ)))^2*(2:ℝ)^(t-s) ≤
        4*Q*(4*L/(m*(P.card:ℝ)))^2*(2:ℝ)^(t-s) := by gcongr
    intro z r hr hr1
    have hr0 : 0 ≤ r := (show 0 ≤ 1/(2:ℝ)^N by positivity).trans hr
    exact (hreg z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr0 _)) (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.GoodPencilDirections
section
namespace OAI
namespace Falconer
open scoped Classical
theorem scalarBallMass_neg (I : Finset ℝ) (u r : ℝ) :
    scalarBallMass (I.image Neg.neg) u r = scalarBallMass I (-u) r := by
  unfold scalarBallMass
  rw [Finset.filter_image,Finset.card_image_of_injective _ neg_injective]
  congr 2
  apply Finset.filter_congr
  intro x _
  have he : |-x-u| = |x-(-u)| := by
    rw [show -x-u = -(x-(-u)) by ring,abs_neg]
  rw [he]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarserPencilDirections
section
namespace OAI
namespace Falconer
open scoped Classical
theorem good_pencil_projection_directions_coarser (N : ℕ) {s t K KP : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hKP : 1 ≤ KP)
    (p : Space 2) (hp : |p 0| ≤ 1) (T : Finset (Space 2)) (hT : T.Nonempty)
    (hsep : FiniteSeparatedAt (1/(2:ℝ)^(N+3)) T) (hchart : InBoundedLineChart T)
    (hinc : ∀ l ∈ T, TubeIncident (1/(2:ℝ)^(N+3)) p l)
    (hreg : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s K T)
    (P : Finset (Space 2)) (hP : P.Nonempty) (hPchart : InBoundedLineChart P)
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t KP P) :
    ∃ U ⊆ T, U.Nonempty ∧ (T.card:ℝ) ≤ 50*(U.card:ℝ) ∧
      FiniteSeparatedAt (1/(2:ℝ)^(N+3)) U ∧ InBoundedLineChart U ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s (50*K) U ∧
      ∀ l ∈ U, planarProjectionEnergy N s (-l 0) P ≤
        2*projectionEnergyBudget N s t (25*K*(4:ℝ)^s) KP*(P.card:ℝ)^2 := by
  let I := T.image (fun l => l 0)
  let D := I.image Neg.neg
  have hδ : 0 < 1/(2:ℝ)^(N+3) := by positivity
  have hKI : 1 ≤ 25*K*(4:ℝ)^s := by
    have h4 : (1:ℝ) ≤ (4:ℝ)^s := Real.one_le_rpow (by norm_num) hs
    have hm := mul_le_mul hK h4 (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
    nlinarith only [hm]
  have hscale : 1/(2:ℝ)^(N+3) ≤ 1/(2:ℝ)^N := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hDcard : D.card = I.card := Finset.card_image_of_injective _ neg_injective
  have hDbound : ∀ c ∈ D, |c| ≤ 1 := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
    simpa only [abs_neg] using (hchart l hl).1
  have hDball : ∀ u r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass D u r ≤ (25*K*(4:ℝ)^s)*r^s*(D.card:ℝ) := by
    intro u r hr hr1
    change scalarBallMass (I.image Neg.neg) u r ≤ _
    rw [scalarBallMass_neg,hDcard]
    exact pencil_slope_regular hδ hs hK p hp T hsep hchart hinc hreg (-u) r (hscale.trans hr) hr1
  obtain ⟨J,hJD,hhalf,henergy⟩ := good_projection_directions N hs hst hKI hKP
    D P hP hDbound hPchart hDball hPball
  let U := T.filter (fun l => -l 0 ∈ J)
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have hJU : J ⊆ U.image (fun l => -l 0) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hJD hc)
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hc⟩,rfl⟩
  have hJUcard : (J.card:ℝ) ≤ (U.card:ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hJU).trans Finset.card_image_le)
  have hTcard := pencil_slope_card hδ p T hsep hchart hinc
  have hloss : (T.card:ℝ) ≤ 50*(U.card:ℝ) := by
    change (T.card:ℝ) ≤ 25*(I.card:ℝ) at hTcard
    rw [hDcard] at hhalf
    linarith only [hhalf,hTcard,hJUcard]
  have hUne : U.Nonempty := by
    have htpos : 0 < (T.card:ℝ) := Nat.cast_pos.mpr hT.card_pos
    apply Finset.card_pos.mp
    exact Nat.cast_pos.mp (show 0 < (U.card:ℝ) by linarith only [htpos,hloss])
  refine ⟨U,hUT,hUne,hloss,finiteSeparatedAt_subset hUT hsep,
    (fun l hl => hchart l (hUT hl)),?_,?_⟩
  · simpa only [mul_comm K 50] using normalized_finite_ball_bound_subset hδ.le
      (zero_le_one.trans hK) hUT hloss hreg
  · intro l hl
    exact henergy (-l 0) (Finset.mem_filter.mp hl).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketGoodRegularFiber
section
namespace OAI
namespace Falconer
open scoped Classical
theorem packet_good_regular_fiber (N : ℕ) {s t K KP m M L : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hK : 1 ≤ K) (hKP : 1 ≤ KP)
    (hm : 0 < m) (hL : 0 < L)
    (C : Finset (Space 2)) (T Q : Space 2 → Finset (Space 2)) (hC : C.Nonempty)
    (hCchart : InBoundedLineChart C)
    (hCball : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) t K C)
    (hT : ∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(N+3)) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^(N+3)) x l)
    (hQ : ∀ x ∈ C, (Q x).Nonempty ∧ InBoundedLineChart (Q x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t KP (Q x))
    (hunion : ((C.biUnion T).card:ℝ) ≤ L) :
    ∃ l ∈ C.biUnion T, ∃ S ⊆ C, S.Nonempty ∧
      m*(C.card:ℝ)/(400*L) ≤ (S.card:ℝ) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) (t-s)
        (4*pencilEnergyCutoff (N+3) s t (50*K) M (m/50) C*
          (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s)) S ∧
      ∀ x ∈ S, l ∈ T x ∧
        planarProjectionEnergy N s (-l 0) (Q x) ≤
          2*projectionEnergyBudget N s t (25*K*(4:ℝ)^s) KP*((Q x).card:ℝ)^2 := by
  have hchoice (x : Space 2) (hx : x ∈ C) := good_pencil_projection_directions_coarser N hs hst
    hK hKP x (hCchart x hx).1 (T x)
    (Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le (hT x hx).1)))
    (hT x hx).2.2.2.1 (hT x hx).2.2.1 (hT x hx).2.2.2.2.2
    (hT x hx).2.2.2.2.1 (Q x) (hQ x hx).1 (hQ x hx).2.1 (hQ x hx).2.2
  let U := fun x => if hx : x ∈ C then Classical.choose (hchoice x hx) else ∅
  have hU (x : Space 2) (hx : x ∈ C) :
      U x ⊆ T x ∧ (U x).Nonempty ∧ ((T x).card:ℝ) ≤ 50*((U x).card:ℝ) ∧
      FiniteSeparatedAt (1/(2:ℝ)^(N+3)) (U x) ∧ InBoundedLineChart (U x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s (50*K) (U x) ∧
      ∀ l ∈ U x, planarProjectionEnergy N s (-l 0) (Q x) ≤
        2*projectionEnergyBudget N s t (25*K*(4:ℝ)^s) KP*((Q x).card:ℝ)^2 := by
    simpa only [U,dif_pos hx] using Classical.choose_spec (hchoice x hx)
  have hUU : C.biUnion U ⊆ C.biUnion T := by
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x,hx,(hU x hx).1 hl⟩
  have hK' : 1 ≤ 50*K := by linarith only [hK]
  have hCb : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) t (50*K) C := by
    intro z r hr hr1
    have hr0 : 0 ≤ r := (show 0 ≤ 1/(2:ℝ)^(N+3) by positivity).trans hr
    exact (hCball z r hr hr1).trans (by
      gcongr
      linarith only [hK])
  obtain ⟨l,hl,S,hSC,hS,hsize,hinc,hreg⟩ := geometric_regular_fiber (N+3) hs hst hK'
    (show 0 < m/50 by positivity) hL C U hC hCchart hCb (by
      intro x hx
      have hu := hU x hx
      refine ⟨?_,?_,hu.2.2.2.2.1,hu.2.2.2.2.2.1,?_⟩
      · have hh := (hT x hx).1
        linarith only [hh,hu.2.2.1]
      · exact (Nat.cast_le.mpr (Finset.card_le_card hu.1)).trans (hT x hx).2.1
      · exact fun a ha => (hT x hx).2.2.2.2.2 a (hu.1 ha))
    ((Nat.cast_le.mpr (Finset.card_le_card hUU)).trans hunion)
  refine ⟨l,hUU hl,S,hSC,hS,?_,hreg,?_⟩
  · convert hsize using 1
    ring
  · intro x hx
    exact ⟨(hU x (hSC hx)).1 (hinc x hx),(hU x (hSC hx)).2.2.2.2.2.2 l (hinc x hx)⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RegularCoordinateRows
section
namespace OAI
namespace Falconer
open scoped Classical
theorem regular_coordinate_rows {δ τ K : ℝ} (hδ : 0 < δ)
    (hτ : 0 ≤ τ) (hK : 1 ≤ K) (l : Space 2) (hl : |l 0| ≤ 1)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hchart : InBoundedLineChart S)
    (hsep : FiniteSeparatedAt δ S) (hinc : ∀ p ∈ S, TubeIncident δ p l)
    (hreg : NormalizedFiniteBallBound δ τ K S) :
    let Y := S.image fun p => p 0
    Y.Nonempty ∧ (S.card:ℝ) ≤ 25*(Y.card:ℝ) ∧
      (∀ u r : ℝ, δ ≤ r → r ≤ 1 →
        scalarBallMass Y u r ≤ (25*K*(4:ℝ)^τ)*r^τ*(Y.card:ℝ)) ∧
      ∃ c : ℝ → Space 2, ∀ y ∈ Y, c y ∈ S ∧ c y 0 = y ∧ |y| ≤ 1 := by
  let Y := S.image fun p => p 0
  have hrep (y : ℝ) (hy : y ∈ Y) : ∃ p ∈ S, p 0 = y := Finset.mem_image.mp hy
  let c := fun y => if hy : y ∈ Y then Classical.choose (hrep y hy) else 0
  refine ⟨hS.image _,tube_point_coordinate_card hδ l hl S hsep hinc,
    tube_point_coordinates_regular hδ hτ hK l hl S hsep hinc hreg,c,?_⟩
  intro y hy
  have hh := Classical.choose_spec (hrep y hy)
  have he : c y = Classical.choose (hrep y hy) := dif_pos hy
  refine ⟨he ▸ hh.1,he ▸ hh.2,?_⟩
  rw [← hh.2]
  exact (hchart _ hh.1).1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GoodCoarseRows
section
namespace OAI
namespace Falconer
open scoped Classical
theorem good_coarse_rows (N : ℕ) {s t K KP m M L R τ : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hτ1 : τ ≤ 1) (hτ : τ ≤ t-s)
    (hK : 1 ≤ K) (hKP : 1 ≤ KP) (hm : 0 < m) (hL : 0 < L) (hR : 1 ≤ R)
    (C : Finset (Space 2)) (T Q : Space 2 → Finset (Space 2)) (hC : C.Nonempty)
    (hCchart : InBoundedLineChart C)
    (hCsep : FiniteSeparatedAt (1/(2:ℝ)^(N+3)) C)
    (hCball : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) t K C)
    (hT : ∀ x ∈ C, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      InBoundedLineChart (T x) ∧ FiniteSeparatedAt (1/(2:ℝ)^(N+3)) (T x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) s K (T x) ∧
      ∀ l ∈ T x, TubeIncident (1/(2:ℝ)^(N+3)) x l)
    (hQ : ∀ x ∈ C, (Q x).Nonempty ∧ InBoundedLineChart (Q x) ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^N) t KP (Q x))
    (hunion : ((C.biUnion T).card:ℝ) ≤ L)
    (hbudget : 4*pencilEnergyCutoff (N+3) s t (50*K) M (m/50) C*
      (4*L/((m/50)*(C.card:ℝ)))^2*(2:ℝ)^(t-s) ≤ R) :
    ∃ l ∈ C.biUnion T, ∃ Y : Finset ℝ, Y.Nonempty ∧
      m*(C.card:ℝ)/(10000*L) ≤ (Y.card:ℝ) ∧
      (∀ u r : ℝ, 1/(2:ℝ)^(N+3) ≤ r → r ≤ 1 →
        scalarBallMass Y u r ≤ (100*R)*r^τ*(Y.card:ℝ)) ∧
      ∃ c : ℝ → Space 2, ∀ y ∈ Y,
        c y ∈ C ∧ c y 0 = y ∧ |y| ≤ 1 ∧ l ∈ T (c y) ∧
        planarProjectionEnergy N s (-l 0) (Q (c y)) ≤
          2*projectionEnergyBudget N s t (25*K*(4:ℝ)^s) KP*((Q (c y)).card:ℝ)^2 := by
  obtain ⟨l,hl,S,hSC,hS,hsize,hreg,hgood⟩ := packet_good_regular_fiber N hs hst hK hKP
    hm hL C T Q hC hCchart hCball hT hQ hunion
  have hregR : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) (t-s) R S := by
    intro z r hr hr1
    exact (hreg z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg ((by positivity : 0 ≤ 1/(2:ℝ)^(N+3)).trans hr) _))
      (Nat.cast_nonneg _))
  let v := min (t-s) 1
  have hv : 0 ≤ v := le_min (sub_nonneg.mpr hst.le) zero_le_one
  have hτv : τ ≤ v := le_min hτ hτ1
  have hregU : NormalizedFiniteBallBound (1/(2:ℝ)^(N+3)) v R S := by
    intro z r hr hr1
    have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^(N+3)).trans_le hr
    exact (hregR z r hr hr1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1
        (min_le_left _ _)) (zero_le_one.trans hR)) (Nat.cast_nonneg _))
  obtain ⟨x,hx,hlx⟩ := Finset.mem_biUnion.mp hl
  have hl0 : |l 0| ≤ 1 := ((hT x hx).2.2.1 l hlx).1
  obtain ⟨hY,hcard,hYball,c,hc⟩ := regular_coordinate_rows
    (by positivity : 0 < 1/(2:ℝ)^(N+3)) hv hR l hl0 S hS
    (fun x hx => hCchart x (hSC hx)) (finiteSeparatedAt_subset hSC hCsep)
    (fun x hx => (hT x (hSC hx)).2.2.2.2.2 l (hgood x hx).1) hregU
  refine ⟨l,hl,S.image (fun p => p 0),hY,?_,?_,c,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 10000*L)).2
    have hh := (div_le_iff₀ (by positivity : 0 < 400*L)).1 hsize
    have hh' := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 400*L by positivity)
    nlinarith only [hh,hh']
  · intro u r hr hr1
    have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^(N+3)).trans_le hr
    have h4 : (4:ℝ)^v ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 4) (min_le_right (t-s) (1:ℝ))
    have hp : r^v ≤ r^τ := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hτv
    calc
      _ ≤ (25*R*(4:ℝ)^v)*r^v*((S.image fun p => p 0).card:ℝ) := hYball u r hr hr1
      _ ≤ (25*R*4)*r^τ*((S.image fun p => p 0).card:ℝ) := by gcongr
      _ = _ := by ring
  · intro y hy
    have hh := hc y hy
    exact ⟨hSC hh.1,hh.2.1,hh.2.2,(hgood (c y) hh.1).1,(hgood (c y) hh.1).2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuantitativePacketPoints
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem quantitative_packet_points {δ Δ s K m M J B : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hm : 0 < m) (hM : 0 < M) (hJ : 0 < J) (hB : 0 < B)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (q : Space 2 → Space 2) (a : Space 2)
    (hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ Δ)
    (hT : ∀ x ∈ P, m ≤ ((T x).card:ℝ) ∧ ((T x).card:ℝ) ≤ M ∧
      FiniteSeparatedAt δ (T x) ∧ NormalizedFiniteBallBound δ s K (T x) ∧
      ∀ l ∈ T x, |l 0| ≤ 1 ∧ TubeIncident δ x l)
    (hweight : ((∑ x ∈ P, (T x).card):ℝ) ≤ 2*J*B*(coarsePencilWeight P T q a:ℝ)) :
    ∃ A ⊆ P, A.Nonempty ∧
      (m/(4*J*B*(K*Δ^s*M)))*(P.card:ℝ) ≤ (A.card:ℝ) ∧
      ∀ x ∈ A,
        let U := (T x).filter fun l => q l = a
        U.Nonempty ∧ m/(4*J*B) ≤ (U.card:ℝ) ∧ (U.card:ℝ) ≤ K*Δ^s*M ∧
        FiniteSeparatedAt δ U ∧ NormalizedFiniteBallBound δ s (K*(4*J*B*M/m)) U ∧
        ∀ l ∈ U, |l 0| ≤ 1 ∧ |l 0-a 0| ≤ Δ ∧ |l 1-a 1| ≤ Δ ∧ TubeIncident δ x l := by
  let H := m*(P.card:ℝ)/(2*J*B)
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hH : 0 < H := by dsimp [H]; positivity
  have hI : m*(P.card:ℝ) ≤ ((∑ x ∈ P, (T x).card):ℝ) := by
    calc
      _ = ∑ _x ∈ P, m := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => (hT x hx).1
  have hHw : H ≤ (coarsePencilWeight P T q a:ℝ) :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith only [hI,hweight])
  obtain ⟨A,hAP,hA,hsize,hlarge⟩ := coarse_packet_points hΔ hδΔ hs hK hM hH P T hP q a hnear
    (fun x hx => (hT x hx).2.2.2.1) (fun x hx => (hT x hx).2.1) hHw
  have hlow (x : Space 2) (hx : x ∈ A) :
      m/(4*J*B) ≤ (((T x).filter fun l => q l = a).card:ℝ) := by
    convert hlarge x hx using 1
    dsimp [H]
    field_simp
    norm_num
  have hup (x : Space 2) (hx : x ∈ A) :
      (((T x).filter fun l => q l = a).card:ℝ) ≤ K*Δ^s*M := by
    have hsub : (T x).filter (fun l => q l = a) ⊆ (T x).filter (fun l => dist l a ≤ Δ) := by
      intro l hl
      obtain ⟨hlT,hla⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hlT,by simpa only [hla] using hnear x (hAP hx) l hlT⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      ((normalized_ball_bound_all_radii hs hK (hT x (hAP hx)).2.2.2.1 a Δ hδΔ).trans
        (mul_le_mul_of_nonneg_left (hT x (hAP hx)).2.1 (by positivity)))
  refine ⟨A,hAP,hA,?_,?_⟩
  · convert hsize using 1
    dsimp [H]
    field_simp
    ring
  · intro x hx
    dsimp only
    have hl := hlow x hx
    have hUc : 0 < (((T x).filter fun l => q l = a).card:ℝ) := (by positivity : 0 < m/(4*J*B)).trans_le hl
    have hratio : ((T x).card:ℝ) ≤ (4*J*B*M/m)*(((T x).filter fun l => q l = a).card:ℝ) := by
      calc
        _ ≤ M := (hT x (hAP hx)).2.1
        _ = (4*J*B*M/m)*(m/(4*J*B)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    refine ⟨Finset.card_pos.mp (Nat.cast_pos.mp hUc),hl,hup x hx,
      finiteSeparatedAt_subset (Finset.filter_subset _ _) (hT x (hAP hx)).2.2.1,
      normalized_finite_ball_bound_subset hδ.le (zero_le_one.trans hK)
        (Finset.filter_subset _ _) hratio (hT x (hAP hx)).2.2.2.1,?_⟩
    intro l hl
    obtain ⟨hlT,hla⟩ := Finset.mem_filter.mp hl
    have hd : dist l a ≤ Δ := by simpa only [hla] using hnear x (hAP hx) l hlT
    exact ⟨((hT x (hAP hx)).2.2.2.2 l hlT).1,
      (show |l 0-a 0| ≤ dist l a by simpa only [Real.dist_eq] using PiLp.dist_apply_le l a 0).trans hd,
      (show |l 1-a 1| ≤ dist l a by simpa only [Real.dist_eq] using PiLp.dist_apply_le l a 1).trans hd,
      ((hT x (hAP hx)).2.2.2.2 l hlT).2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketCentering
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def packetCenterPoint (c b : ℝ) (p : Space 2) : Space 2 :=
  rowPoint (p 0) (p 1+c*p 0-b)
public noncomputable def packetCenterLine (c b : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (l 0+c) (l 1-b)
theorem packetCenterPoint_inverse (c b : ℝ) (p : Space 2) :
    packetCenterPoint (-c) (-b) (packetCenterPoint c b p) = p := by
  ext i
  fin_cases i
  · rfl
  · change p 1+c*p 0-b+(-c)*p 0-(-b) = p 1
    ring
theorem packetCenterLine_inverse (c b : ℝ) (l : Space 2) :
    packetCenterLine (-c) (-b) (packetCenterLine c b l) = l := by
  ext i
  fin_cases i
  · change l 0+c+(-c) = l 0
    ring
  · change l 1-b-(-b) = l 1
    ring
theorem packetCenterLine_injective (c b : ℝ) :
    Function.Injective (packetCenterLine c b) :=
  Function.LeftInverse.injective (packetCenterLine_inverse c b)
theorem packetCenterLine_dist (c b : ℝ) (l m : Space 2) :
    dist (packetCenterLine c b l) (packetCenterLine c b m) = dist l m := by
  have he (l : Space 2) : packetCenterLine c b l = l+rowPoint c (-b) := by
    ext i
    fin_cases i
    · rfl
    · change l 1-b = l 1+(-b)
      ring
  rw [he l,he m,dist_add_right]
theorem packetCenterLine_card (c b : ℝ) (T : Finset (Space 2)) :
    (T.image (packetCenterLine c b)).card = T.card :=
  Finset.card_image_of_injective _ (packetCenterLine_injective c b)
theorem packetCenterLine_separated {δ c b : ℝ} (T : Finset (Space 2))
    (hT : FiniteSeparatedAt δ T) : FiniteSeparatedAt δ (T.image (packetCenterLine c b)) := by
  intro l hl m hm hne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
  rw [packetCenterLine_dist]
  exact hT p hp q hq (fun h => hne (congrArg _ h))
theorem packetCenterLine_regular {δ s K c b : ℝ} (T : Finset (Space 2))
    (hT : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound δ s K (T.image (packetCenterLine c b)) := by
  intro z r hr hr1
  let w := packetCenterLine (-c) (-b) z
  have hw : packetCenterLine c b w = z := by
    simpa only [neg_neg] using packetCenterLine_inverse (-c) (-b) z
  have hsub : (T.image (packetCenterLine c b)).filter (fun l => dist l z ≤ r) ⊆
      (T.filter (fun l => dist l w ≤ r)).image (packetCenterLine c b) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    rwa [← hw,packetCenterLine_dist] at hlr
  rw [packetCenterLine_card]
  exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans
    (hT w r hr hr1)
theorem packetCenter_residual (c b : ℝ) (p l : Space 2) :
    packetCenterPoint c b p 1-packetCenterLine c b l 0*packetCenterPoint c b p 0-
      packetCenterLine c b l 1 = p 1-l 0*p 0-l 1 := by
  change p 1+c*p 0-b-(l 0+c)*p 0-(l 1-b) = _
  ring
theorem packetCenter_residual_le {δ c b : ℝ} (hδ : 0 ≤ δ)
    (p l : Space 2) (hslope : |l 0| ≤ 1) (hi : TubeIncident δ p l) :
    |packetCenterPoint c b p 1-packetCenterLine c b l 0*packetCenterPoint c b p 0-
      packetCenterLine c b l 1| ≤ 2*δ := by
  rw [packetCenter_residual]
  exact tube_residual_le hδ hslope hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TubePacketDilation
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def packetLineDilate (Δ : ℝ) (l : Space 2) : Space 2 := Δ⁻¹ • l
theorem packetLineDilate_apply (Δ : ℝ) (l : Space 2) (i : Fin 2) :
    packetLineDilate Δ l i = l i/Δ := by
  change Δ⁻¹*l i = l i/Δ
  rw [div_eq_mul_inv,mul_comm]
theorem packetLineDilate_dist {Δ : ℝ} (hΔ : 0 < Δ) (l m : Space 2) :
    dist (packetLineDilate Δ l) (packetLineDilate Δ m) = dist l m/Δ := by
  rw [packetLineDilate,packetLineDilate,dist_smul₀,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hΔ),div_eq_mul_inv,mul_comm]
theorem packetLineDilate_inverse {Δ : ℝ} (hΔ : 0 < Δ) (z : Space 2) :
    packetLineDilate Δ (Δ • z) = z := by
  simp only [packetLineDilate,smul_smul,inv_mul_cancel₀ hΔ.ne',one_smul]
theorem packetLineDilate_injective {Δ : ℝ} (hΔ : 0 < Δ) :
    Function.Injective (packetLineDilate Δ) := by
  intro l m h
  have hd : dist l m/Δ = 0 := by rw [← packetLineDilate_dist hΔ,h,dist_self]
  exact dist_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right hΔ.ne')
theorem packetLineDilate_card {Δ : ℝ} (hΔ : 0 < Δ) (S : Finset (Space 2)) :
    (S.image (packetLineDilate Δ)).card = S.card :=
  Finset.card_image_of_injective _ (packetLineDilate_injective hΔ)
theorem packetLineDilate_separated {δ Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Space 2)) (hsep : FiniteSeparatedAt δ S) :
    FiniteSeparatedAt (δ/Δ) (S.image (packetLineDilate Δ)) := by
  intro l hl m hm hlm
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
  rw [packetLineDilate_dist hΔ]
  exact div_le_div_of_nonneg_right
    (hsep x hx y hy (fun h => hlm (congrArg _ h))) hΔ.le
theorem packetLineDilate_chart {Δ : ℝ} (hΔ : 0 < Δ) (S : Finset (Space 2))
    (hS : ∀ l ∈ S, |l 0| ≤ Δ ∧ |l 1| ≤ Δ) :
    InBoundedLineChart (S.image (packetLineDilate Δ)) := by
  intro l hl
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
  constructor
  · rw [packetLineDilate_apply,abs_div,abs_of_pos hΔ]
    exact (div_le_one hΔ).2 (hS m hm).1
  · rw [packetLineDilate_apply,abs_div,abs_of_pos hΔ]
    exact (div_le_one hΔ).2 (hS m hm).2
theorem packetLineDilate_regular {δ Δ s K : ℝ} (hδ : 0 < δ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (S : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ s K S) :
    NormalizedFiniteBallBound (δ/Δ) s (K*Δ^s) (S.image (packetLineDilate Δ)) := by
  intro z r hr hr1
  have hr0 : 0 < r := (div_pos hδ hΔ).trans_le hr
  have hδr : δ ≤ Δ*r := by nlinarith only [(div_le_iff₀ hΔ).1 hr]
  have hΔr : Δ*r ≤ 1 := (mul_le_mul hΔ1 hr1 hr0.le (by norm_num)).trans_eq (by norm_num)
  have hsub : (S.image (packetLineDilate Δ)).filter (fun l => dist l z ≤ r) ⊆
      (S.filter (fun l => dist l (Δ • z) ≤ Δ*r)).image (packetLineDilate Δ) := by
    intro l hl
    obtain ⟨hl,hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    have he := packetLineDilate_dist hΔ m (Δ • z)
    rw [packetLineDilate_inverse hΔ] at he
    rw [he] at hlr
    nlinarith only [(div_le_iff₀ hΔ).1 hlr]
  have hc : (((S.image (packetLineDilate Δ)).filter (fun l => dist l z ≤ r)).card:ℝ) ≤
      ((S.filter (fun l => dist l (Δ • z) ≤ Δ*r)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [packetLineDilate_card hΔ]
  calc
    _ ≤ ((S.filter (fun l => dist l (Δ • z) ≤ Δ*r)).card:ℝ) := hc
    _ ≤ K*(Δ*r)^s*(S.card:ℝ) := hreg _ _ hδr hΔr
    _ = _ := by rw [Real.mul_rpow hΔ.le hr0.le]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PacketRowPencils
section
namespace OAI
namespace Falconer
open scoped Classical
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PacketResidualRows
section
namespace OAI
namespace Falconer
open scoped Classical
theorem packet_raw_common_row {Δ y : ℝ} (hΔ : 0 < Δ)
    (p l : Space 2) (hslope : |l 0| ≤ Δ) (hrow : |p 0-y| ≤ Δ)
    (hres : |p 1-l 0*p 0-l 1| ≤ 2*Δ^2) :
    TubeIncident (3*Δ) (rowPoint y (p 1/Δ)) (packetLineDilate Δ l) := by
  have hprod : |l 0*(p 0-y)| ≤ Δ^2 := by
    rw [abs_mul]
    have hh := mul_le_mul hslope hrow (abs_nonneg _) hΔ.le
    nlinarith only [hh]
  have hnum : |p 1-l 0*y-l 1| ≤ 3*Δ^2 := by
    have he : p 1-l 0*y-l 1 = (p 1-l 0*p 0-l 1)+l 0*(p 0-y) := by ring
    rw [he]
    have hh := (abs_add_le (p 1-l 0*p 0-l 1) (l 0*(p 0-y))).trans (add_le_add hres hprod)
    nlinarith only [hh]
  have he : rowPoint y (p 1/Δ) 1-packetLineDilate Δ l 0*rowPoint y (p 1/Δ) 0-
      packetLineDilate Δ l 1 = (p 1-l 0*y-l 1)/Δ := by
    simp only [rowPoint_zero,rowPoint_one,packetLineDilate_apply]
    ring
  have hden : 1 ≤ Real.sqrt (1+(packetLineDilate Δ l 0)^2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith only [sq_nonneg (packetLineDilate Δ l 0)]
  have hdiv : |p 1-l 0*y-l 1|/Δ ≤ 3*Δ :=
    (div_le_iff₀ hΔ).2 (by nlinarith only [hnum])
  unfold TubeIncident
  rw [he,abs_div,abs_of_pos hΔ]
  apply (div_le_iff₀ (zero_lt_one.trans_le hden)).2
  exact hdiv.trans (le_mul_of_one_le_right (by positivity) hden)
theorem packet_row_pencil_lift_residual {Δ s K m M : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (P S : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hrep : ∀ x ∈ P, ∃ p ∈ S, p 1 = Δ*x 1 ∧ |p 0-x 0| ≤ Δ)
    (hT : ∀ p ∈ S, FiniteSeparatedAt (Δ^2) (T p) ∧
      NormalizedFiniteBallBound (Δ^2) s K (T p) ∧
      m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      ∀ l ∈ T p, |l 0| ≤ Δ ∧ |l 1| ≤ Δ ∧ |p 1-l 0*p 0-l 1| ≤ 2*Δ^2) :
    ∃ U : Space 2 → Finset (Space 2),
      P.biUnion U ⊆ (S.biUnion T).image (packetLineDilate Δ) ∧
      ((P.biUnion U).card:ℝ) ≤ ((S.biUnion T).card:ℝ) ∧
      ∀ x ∈ P, InBoundedLineChart (U x) ∧ FiniteSeparatedAt Δ (U x) ∧
        NormalizedFiniteBallBound Δ s (K*Δ^s) (U x) ∧
        m ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ M ∧
        ∀ l ∈ U x, TubeIncident (3*Δ) x l := by
  let rep : {x // x ∈ P} → Space 2 := fun x => Classical.choose (hrep x.val x.property)
  have hrep' (x : Space 2) (hx : x ∈ P) :
      rep ⟨x,hx⟩ ∈ S ∧ (rep ⟨x,hx⟩) 1 = Δ*x 1 ∧
        |(rep ⟨x,hx⟩) 0-x 0| ≤ Δ := Classical.choose_spec (hrep x hx)
  let U : Space 2 → Finset (Space 2) := fun x =>
    if hx : x ∈ P then (T (rep ⟨x,hx⟩)).image (packetLineDilate Δ) else ∅
  have hU (x : Space 2) (hx : x ∈ P) :
      U x = (T (rep ⟨x,hx⟩)).image (packetLineDilate Δ) := dif_pos hx
  have hsub : P.biUnion U ⊆ (S.biUnion T).image (packetLineDilate Δ) := by
    intro l hl
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    rw [hU x hx] at hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨a,
      Finset.mem_biUnion.mpr ⟨rep ⟨x,hx⟩,(hrep' x hx).1,ha⟩,rfl⟩
  refine ⟨U,hsub,?_,?_⟩
  · have hc := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
    rwa [packetLineDilate_card hΔ] at hc
  · intro x hx
    let p := rep ⟨x,hx⟩
    have hp := hrep' x hx
    obtain ⟨hsep,hreg,hlo,hup,hgeom⟩ := hT p hp.1
    have hscale : Δ^2/Δ = Δ := by field_simp
    have hxrow : rowPoint (x 0) (p 1/Δ) = x := by
      ext i
      fin_cases i
      · rfl
      · change p 1/Δ = x 1
        rw [hp.2.1]
        field_simp
    rw [hU x hx]
    refine ⟨packetLineDilate_chart hΔ (T p) (fun l hl =>
      ⟨(hgeom l hl).1,(hgeom l hl).2.1⟩),?_,?_,?_,?_,?_⟩
    · simpa only [hscale] using packetLineDilate_separated hΔ (T p) hsep
    · simpa only [hscale] using packetLineDilate_regular (sq_pos_of_pos hΔ)
        hΔ hΔ1 (T p) hreg
    · simpa only [packetLineDilate_card hΔ] using hlo
    · simpa only [packetLineDilate_card hΔ] using hup
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
      have hh := packet_raw_common_row hΔ p a (hgeom a ha).1 hp.2.2 (hgeom a ha).2.2
      rwa [hxrow] at hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CenteredPacketPencils
section
namespace OAI
namespace Falconer
open scoped Classical
theorem centered_packet_pencil_lift {Δ s K m M c b : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (P S : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hrep : ∀ x ∈ P, ∃ p ∈ S, p 1+c*p 0-b = Δ*x 1 ∧ |p 0-x 0| ≤ Δ)
    (hT : ∀ p ∈ S, FiniteSeparatedAt (Δ^2) (T p) ∧
      NormalizedFiniteBallBound (Δ^2) s K (T p) ∧
      m ≤ ((T p).card:ℝ) ∧ ((T p).card:ℝ) ≤ M ∧
      ∀ l ∈ T p, |l 0| ≤ 1 ∧ |l 0+c| ≤ Δ ∧ |l 1-b| ≤ Δ ∧ TubeIncident (Δ^2) p l) :
    ∃ U : Space 2 → Finset (Space 2),
      ((P.biUnion U).card:ℝ) ≤ ((S.biUnion T).card:ℝ) ∧
      ∀ x ∈ P, InBoundedLineChart (U x) ∧ FiniteSeparatedAt Δ (U x) ∧
        NormalizedFiniteBallBound Δ s (K*Δ^s) (U x) ∧
        m ≤ ((U x).card:ℝ) ∧ ((U x).card:ℝ) ≤ M ∧
        ∀ l ∈ U x, TubeIncident (3*Δ) x l := by
  let S' := S.image (packetCenterPoint c b)
  let T' := fun p => (T (packetCenterPoint (-c) (-b) p)).image (packetCenterLine c b)
  have hrep' : ∀ x ∈ P, ∃ p ∈ S', p 1 = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
    intro x hx
    obtain ⟨p,hp,h1,h0⟩ := hrep x hx
    exact ⟨packetCenterPoint c b p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,h1,h0⟩
  have hT' : ∀ p ∈ S', FiniteSeparatedAt (Δ^2) (T' p) ∧
      NormalizedFiniteBallBound (Δ^2) s K (T' p) ∧
      m ≤ ((T' p).card:ℝ) ∧ ((T' p).card:ℝ) ≤ M ∧
      ∀ l ∈ T' p, |l 0| ≤ Δ ∧ |l 1| ≤ Δ ∧ |p 1-l 0*p 0-l 1| ≤ 2*Δ^2 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hsep,hreg,hlo,hup,hgeom⟩ := hT q hq
    simp only [T',packetCenterPoint_inverse]
    refine ⟨packetCenterLine_separated (T q) hsep,
      packetCenterLine_regular (T q) hreg,?_,?_,?_⟩
    · simpa only [packetCenterLine_card] using hlo
    · simpa only [packetCenterLine_card] using hup
    · intro l hl
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨(hgeom k hk).2.1,(hgeom k hk).2.2.1,
        packetCenter_residual_le (sq_nonneg Δ) q k (hgeom k hk).1 (hgeom k hk).2.2.2⟩
  obtain ⟨U,_,hcard,hU⟩ := packet_row_pencil_lift_residual hΔ hΔ1 P S' T' hrep' hT'
  have hunion : S'.biUnion T' = (S.biUnion T).image (packetCenterLine c b) := by
    simp only [S',T',Finset.image_biUnion,packetCenterPoint_inverse,Finset.biUnion_image]
  rw [hunion,packetCenterLine_card] at hcard
  exact ⟨U,hcard,hU⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarScalarGrid
section
namespace OAI
namespace Falconer
public noncomputable def scalarGridFloor (δ x : ℝ) : ℝ := δ*(⌊x/δ⌋:ℝ)
 theorem scalarGridFloor_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x-scalarGridFloor δ x| ≤ δ := by
  have h0 := (le_div_iff₀ hδ).1 (Int.floor_le (x/δ))
  have h1 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (x/δ))
  unfold scalarGridFloor
  rw [abs_of_nonneg (by nlinarith : 0 ≤ x-δ*(⌊x/δ⌋:ℝ))]
  nlinarith
 theorem scalarGridFloor_injective {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (fun k : ℤ => δ*(k:ℝ)) := by
  intro k l h
  exact Int.cast_injective (mul_left_cancel₀ hδ h)
 theorem scalarGridFloor_card {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ) :
    (X.image (scalarGridFloor δ)).card = (scalarCells δ X).card := by
  have he : X.image (scalarGridFloor δ) = (scalarCells δ X).image (fun k : ℤ => δ*(k:ℝ)) := by
    change X.image (fun x => δ*(⌊x/δ⌋:ℝ)) = _
    simp only [scalarCells,Finset.image_image,Function.comp_def]
  rw [he,Finset.card_image_of_injective _ (scalarGridFloor_injective hδ.ne')]
 theorem scalarGridFloor_separated {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ) :
    ∀ x ∈ X.image (scalarGridFloor δ), ∀ y ∈ X.image (scalarGridFloor δ),
      x ≠ y → δ ≤ |x-y| := by
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have hfloor : ⌊a/δ⌋ ≠ ⌊b/δ⌋ := by
    intro h
    exact hne (by simp only [scalarGridFloor,h])
  have hInt : (1:ℤ) ≤ |⌊a/δ⌋-⌊b/δ⌋| := by
    have hh : (0:ℤ) < |⌊a/δ⌋-⌊b/δ⌋| := abs_pos.mpr (sub_ne_zero.mpr hfloor)
    omega
  have hR : (1:ℝ) ≤ |(⌊a/δ⌋:ℝ)-(⌊b/δ⌋:ℝ)| := by exact_mod_cast hInt
  unfold scalarGridFloor
  rw [← mul_sub,abs_mul,abs_of_pos hδ]
  nlinarith
public noncomputable def planarGridFloor (δ : ℝ) (x : Space 2) : Space 2 :=
  rowPoint (scalarGridFloor δ (x 0)) (scalarGridFloor δ (x 1))
 theorem planarGridFloor_apply (δ : ℝ) (x : Space 2) (i : Fin 2) :
    planarGridFloor δ x i = scalarGridFloor δ (x i) := by
  fin_cases i <;> rfl
 theorem planarGridFloor_error {δ : ℝ} (hδ : 0 < δ) (x : Space 2) :
    dist x (planarGridFloor δ x) ≤ 2*δ := by
  have hh := planar_dist_le_coordinate_sum x (planarGridFloor δ x)
  change dist x (planarGridFloor δ x) ≤
    |x 0-scalarGridFloor δ (x 0)|+|x 1-scalarGridFloor δ (x 1)| at hh
  linarith [scalarGridFloor_error hδ (x 0),scalarGridFloor_error hδ (x 1)]
 theorem planarGridFloor_injOn {δ σ : ℝ} (hσ : 0 < σ) (hsmall : 4*σ < δ)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    Set.InjOn (planarGridFloor σ) (G:Set (Space 2)) := by
  intro x hx y hy he
  by_contra hne
  have hh := dist_triangle x (planarGridFloor σ x) y
  rw [he,dist_comm (planarGridFloor σ y) y] at hh
  have hxerr := planarGridFloor_error hσ x
  have hyerr := planarGridFloor_error hσ y
  rw [he] at hxerr
  have hdist : dist x y ≤ 4*σ := by
    linarith
  exact (not_lt_of_ge (hsep x hx y hy hne)) (hdist.trans_lt hsmall)
 theorem planarGridFloor_card {δ σ : ℝ} (hσ : 0 < σ) (hsmall : 4*σ < δ)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    (G.image (planarGridFloor σ)).card = G.card :=
  Finset.card_image_of_injOn (planarGridFloor_injOn hσ hsmall G hsep)
 theorem planarGridFloor_coordinate_card {δ : ℝ} (hδ : 0 < δ)
    (G : Finset (Space 2)) (i : Fin 2) :
    ((G.image (planarGridFloor δ)).image (fun x => x i)).card =
      (scalarCells δ (G.image (fun x => x i))).card := by
  have he : (G.image (planarGridFloor δ)).image (fun x => x i) =
      (G.image (fun x => x i)).image (scalarGridFloor δ) := by
    simp only [Finset.image_image,Function.comp_def,planarGridFloor_apply]
  rw [he,scalarGridFloor_card hδ]
 theorem planarGridFloor_coordinate_separated {δ : ℝ} (hδ : 0 < δ)
    (G : Finset (Space 2)) (i : Fin 2) :
    ∀ x ∈ (G.image (planarGridFloor δ)).image (fun p => p i),
      ∀ y ∈ (G.image (planarGridFloor δ)).image (fun p => p i), x ≠ y → δ ≤ |x-y| := by
  have he : (G.image (planarGridFloor δ)).image (fun x => x i) =
      (G.image (fun x => x i)).image (scalarGridFloor δ) := by
    simp only [Finset.image_image,Function.comp_def,planarGridFloor_apply]
  rw [he]
  exact scalarGridFloor_separated hδ _
 theorem planarGridFloor_separated {δ : ℝ} (hδ : 0 < δ) (G : Finset (Space 2)) :
    FiniteSeparatedAt δ (G.image (planarGridFloor δ)) := by
  intro x hx y hy hne
  by_contra hn
  have hd : dist x y < δ := lt_of_not_ge hn
  apply hne
  ext i
  have hx' : x i ∈ (G.image (planarGridFloor δ)).image (fun p => p i) := Finset.mem_image_of_mem _ hx
  have hy' : y i ∈ (G.image (planarGridFloor δ)).image (fun p => p i) := Finset.mem_image_of_mem _ hy
  by_contra hneq
  have hs := planarGridFloor_coordinate_separated hδ G i _ hx' _ hy' hneq
  have hh : |x i-y i| ≤ dist x y := by simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteNearbyImages
section
namespace OAI
namespace Falconer
open scoped Classical
theorem separated_near_cover_card {δ : ℝ} (hδ : 0 < δ)
    (S V : Finset (Space 2)) (hsep : FiniteSeparatedAt δ S)
    (hcover : ∀ x ∈ S, ∃ y ∈ V, dist x y ≤ 9*δ) :
    (S.card:ℝ) ≤ 361*(V.card:ℝ) := by
  have hcount (y : Space 2) (_hy : y ∈ V) :
      ((S.filter fun x => dist x y ≤ 9*δ).card:ℝ) ≤ 361 := by
    have hh := separated_ball_card (S.filter fun x => dist x y ≤ 9*δ) y hδ
      (show 0 ≤ 9*δ by positivity)
      (fun x hx z hz hne => hsep x (Finset.mem_filter.mp hx).1 z
        (Finset.mem_filter.mp hz).1 hne)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have he : 2*(9*δ)/δ+1 = (19:ℝ) := by field_simp; ring
    norm_num only [he, Nat.cast_ofNat, Nat.reducePow] at hh
    exact hh
  have hh := selected_points_card_lower S id V hcover hcount
  simpa only [id_eq,mul_comm] using hh
theorem nearby_image_card {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (Space 2)) (f : Space 2 → Space 2)
    (hsep : FiniteSeparatedAt δ S) (hnear : ∀ x ∈ S, dist x (f x) ≤ 9*δ) :
    (S.card:ℝ) ≤ 361*((S.image f).card:ℝ) :=
  separated_near_cover_card hδ S (S.image f) hsep
    (fun x hx => ⟨f x,Finset.mem_image_of_mem f hx,hnear x hx⟩)
theorem nearby_image_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (S : Finset (Space 2)) (f : Space 2 → Space 2)
    (hsep : FiniteSeparatedAt δ S) (hnear : ∀ x ∈ S, dist x (f x) ≤ 9*δ)
    (hreg : NormalizedFiniteBallBound δ s K S) :
    NormalizedFiniteBallBound δ s (361*K*(10:ℝ)^s) (S.image f) := by
  intro z r hr _
  have hr0 : 0 < r := hδ.trans_le hr
  have hsub : (S.image f).filter (fun y => dist y z ≤ r) ⊆
      (S.filter (fun x => dist x z ≤ 10*r)).image f := by
    intro y hy
    obtain ⟨hy,hyr⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := (dist_triangle x (f x) z).trans (add_le_add (hnear x hx) hyr)
    linarith only [hh,hr]
  have hsize := nearby_image_card hδ S f hsep hnear
  calc
    _ ≤ ((S.filter fun x => dist x z ≤ 10*r).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ K*(10*r)^s*(S.card:ℝ) :=
      normalized_ball_bound_all_radii hs hK hreg z (10*r) (by linarith only [hr,hδ])
    _ ≤ K*(10*r)^s*(361*((S.image f).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) hr0.le]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RoundedRowPencils
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def rowAdjustedRaw (δ : ℝ) (p l : Space 2) : Space 2 :=
  rowPoint (l 0) (p 1-scalarGridFloor δ (l 0)*p 0)
public noncomputable def rowAdjustedLine (δ : ℝ) (p l : Space 2) : Space 2 :=
  planarGridFloor δ (rowAdjustedRaw δ p l)
@[simp] theorem rowAdjustedLine_zero (δ : ℝ) (p l : Space 2) :
    rowAdjustedLine δ p l 0 = scalarGridFloor δ (l 0) := rfl
@[simp] theorem rowAdjustedLine_one (δ : ℝ) (p l : Space 2) :
    rowAdjustedLine δ p l 1 = scalarGridFloor δ (p 1-scalarGridFloor δ (l 0)*p 0) := rfl
theorem rowAdjustedLine_residual {δ : ℝ} (hδ : 0 < δ) (p l : Space 2) :
    |p 1-rowAdjustedLine δ p l 0*p 0-rowAdjustedLine δ p l 1| ≤ δ := by
  simpa only [rowAdjustedLine_zero,rowAdjustedLine_one] using
    scalarGridFloor_error hδ (p 1-scalarGridFloor δ (l 0)*p 0)
theorem rowAdjustedLine_coordinate_error {δ : ℝ} (hδ : 0 < δ) (p l : Space 2)
    (hp : |p 0| ≤ 1) (hl : |l 0| ≤ 1) (hi : TubeIncident (3*δ) p l) :
    |l 0-rowAdjustedLine δ p l 0| ≤ δ ∧ |l 1-rowAdjustedLine δ p l 1| ≤ 8*δ := by
  have ha := scalarGridFloor_error hδ (l 0)
  have hb := scalarGridFloor_error hδ (p 1-scalarGridFloor δ (l 0)*p 0)
  have hres : |p 1-l 0*p 0-l 1| ≤ 6*δ := by
    have hh := tube_residual_le (show 0 ≤ 3*δ by positivity) hl hi
    linarith only [hh]
  have hmul : |(l 0-scalarGridFloor δ (l 0))*p 0| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul ha hp (abs_nonneg _) hδ.le).trans_eq (mul_one δ)
  have hu : |p 1-scalarGridFloor δ (l 0)*p 0-l 1| ≤ 7*δ := by
    have he : p 1-scalarGridFloor δ (l 0)*p 0-l 1 =
        (p 1-l 0*p 0-l 1)+(l 0-scalarGridFloor δ (l 0))*p 0 := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [hres,hmul])
  refine ⟨ha,?_⟩
  rw [rowAdjustedLine_one]
  have hh := abs_sub_le (l 1) (p 1-scalarGridFloor δ (l 0)*p 0)
    (scalarGridFloor δ (p 1-scalarGridFloor δ (l 0)*p 0))
  rw [abs_sub_comm (l 1) (p 1-scalarGridFloor δ (l 0)*p 0)] at hh
  exact hh.trans (by linarith only [hb,hu])
theorem rowAdjustedLine_near {δ : ℝ} (hδ : 0 < δ) (p l : Space 2)
    (hp : |p 0| ≤ 1) (hl : |l 0| ≤ 1) (hi : TubeIncident (3*δ) p l) :
    dist l (rowAdjustedLine δ p l) ≤ 9*δ := by
  obtain ⟨h0,h1⟩ := rowAdjustedLine_coordinate_error hδ p l hp hl hi
  exact (planar_dist_le_coordinate_sum _ _).trans (by linarith only [h0,h1])
theorem rowAdjustedLine_family_separated {δ : ℝ} (hδ : 0 < δ)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) :
    FiniteSeparatedAt δ (P.biUnion fun p => (T p).image (rowAdjustedLine δ p)) := by
  let U := P.biUnion fun p => (T p).image (rowAdjustedRaw δ p)
  have he : P.biUnion (fun p => (T p).image (rowAdjustedLine δ p)) =
      U.image (planarGridFloor δ) := by
    simp only [U,Finset.biUnion_image,Finset.image_image,Function.comp_def]
    rfl
  rw [he]
  exact planarGridFloor_separated hδ U
theorem rowAdjustedLine_family_card {δ : ℝ} (hδ : 0 < δ)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hp : ∀ p ∈ P, |p 0| ≤ 1)
    (hT : ∀ p ∈ P, ∀ l ∈ T p, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l) :
    ((P.biUnion fun p => (T p).image (rowAdjustedLine δ p)).card:ℝ) ≤
      361*((P.biUnion T).card:ℝ) := by
  apply separated_near_cover_card hδ _ _ (rowAdjustedLine_family_separated hδ P T)
  intro q hq
  obtain ⟨p,hpP,hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq
  refine ⟨l,Finset.mem_biUnion.mpr ⟨p,hpP,hl⟩,?_⟩
  rw [dist_comm]
  exact rowAdjustedLine_near hδ p l (hp p hpP) (hT p hpP l hl).1 (hT p hpP l hl).2
theorem rowAdjustedLine_pencil_card {δ : ℝ} (hδ : 0 < δ)
    (p : Space 2) (T : Finset (Space 2)) (hp : |p 0| ≤ 1)
    (hsep : FiniteSeparatedAt δ T)
    (hT : ∀ l ∈ T, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l) :
    (T.card:ℝ) ≤ 361*((T.image (rowAdjustedLine δ p)).card:ℝ) :=
  nearby_image_card hδ T _ hsep
    (fun l hl => rowAdjustedLine_near hδ p l hp (hT l hl).1 (hT l hl).2)
theorem rowAdjustedLine_pencil_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (p : Space 2) (T : Finset (Space 2))
    (hp : |p 0| ≤ 1) (hsep : FiniteSeparatedAt δ T)
    (hT : ∀ l ∈ T, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l)
    (hreg : NormalizedFiniteBallBound δ s K T) :
    NormalizedFiniteBallBound δ s (361*K*(10:ℝ)^s) (T.image (rowAdjustedLine δ p)) :=
  nearby_image_regular hδ hs hK T _ hsep
    (fun l hl => rowAdjustedLine_near hδ p l hp (hT l hl).1 (hT l hl).2) hreg
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.CommonRowNormalization
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def verticalQuarter (p : Space 2) : Space 2 := rowPoint (p 0) (p 1/4)
public noncomputable def verticalFour (p : Space 2) : Space 2 := rowPoint (p 0) (4*p 1)
@[simp] theorem verticalQuarter_zero (p : Space 2) : verticalQuarter p 0 = p 0 := rfl
@[simp] theorem verticalQuarter_one (p : Space 2) : verticalQuarter p 1 = p 1/4 := rfl
theorem verticalFour_verticalQuarter (p : Space 2) : verticalFour (verticalQuarter p) = p := by
  ext i
  fin_cases i
  · rfl
  · change 4*(p 1/4) = p 1
    ring
theorem verticalQuarter_injective : Function.Injective verticalQuarter :=
  Function.LeftInverse.injective verticalFour_verticalQuarter
theorem verticalQuarter_row_distance {p q : Space 2} (h : p 0 = q 0) :
    dist (verticalQuarter p) (verticalQuarter q) = dist p q/4 := by
  have hp : p = rowPoint (p 0) (p 1) := by ext i; fin_cases i <;> rfl
  have hq : q = rowPoint (p 0) (q 1) := by
    ext i
    fin_cases i
    · exact h.symm
    · rfl
  conv_rhs => rw [hp,hq,rowPoint_dist]
  change dist (rowPoint (p 0) (p 1/4)) (rowPoint (q 0) (q 1/4)) = _
  rw [← h,rowPoint_dist,← sub_div,abs_div]
  norm_num
theorem verticalQuarter_row_separated {δ y : ℝ} (P : Finset (Space 2))
    (hrow : ∀ p ∈ P, p 0 = y) (hsep : FiniteSeparatedAt δ P) :
    FiniteSeparatedAt (δ/4) (P.image verticalQuarter) := by
  intro p hp q hq hpq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
  rw [verticalQuarter_row_distance ((hrow x hx).trans (hrow z hz).symm)]
  exact div_le_div_of_nonneg_right
    (hsep x hx z hz (fun h => hpq (congrArg _ h))) (by norm_num)
theorem verticalQuarter_row_regular {δ s K y : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (P : Finset (Space 2))
    (hrow : ∀ p ∈ P, p 0 = y) (hreg : NormalizedFiniteBallBound δ s K P) :
    NormalizedFiniteBallBound (δ/4) s (K*(4:ℝ)^s) (P.image verticalQuarter) := by
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  have hsub : (P.image verticalQuarter).filter (fun p => dist p z ≤ r) ⊆
      (P.filter (fun p => dist p (rowPoint y (4*z 1)) ≤ 4*r)).image verticalQuarter := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    rw [row_dist_projection (hrow x hx)]
    have hh : |x 1/4-z 1| ≤ r :=
      (show |x 1/4-z 1| ≤ dist (verticalQuarter x) z by
        simpa only [Real.dist_eq,verticalQuarter_one] using PiLp.dist_apply_le (verticalQuarter x) z 1).trans hpr
    have he : |x 1-4*z 1| = 4*|x 1/4-z 1| := by
      rw [← abs_of_pos (by norm_num : (0:ℝ) < 4),← abs_mul]
      congr 1
      ring
    rw [he]
    linarith only [hh]
  have hc : (((P.image verticalQuarter).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((P.filter (fun p => dist p (rowPoint y (4*z 1)) ≤ 4*r)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ verticalQuarter_injective]
  calc
    _ ≤ ((P.filter (fun p => dist p (rowPoint y (4*z 1)) ≤ 4*r)).card:ℝ) := hc
    _ ≤ K*(4*r)^s*(P.card:ℝ) :=
      normalized_ball_bound_all_radii hs hK hreg _ _ (by linarith only [hr])
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
theorem quarter_adjusted_incident {δ : ℝ} (hδ : 0 < δ) (p l : Space 2) :
    TubeIncident (δ/4) (verticalQuarter p) (planarQuarter (rowAdjustedLine δ p l)) := by
  have hd : 1 ≤ Real.sqrt (1+(planarQuarter (rowAdjustedLine δ p l) 0)^2) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith only [sq_nonneg (planarQuarter (rowAdjustedLine δ p l) 0)]
  have he : verticalQuarter p 1-planarQuarter (rowAdjustedLine δ p l) 0*verticalQuarter p 0-
      planarQuarter (rowAdjustedLine δ p l) 1 =
      (p 1-rowAdjustedLine δ p l 0*p 0-rowAdjustedLine δ p l 1)/4 := by
    simp only [verticalQuarter_zero,verticalQuarter_one,planarQuarter_apply]
    ring
  unfold TubeIncident
  rw [he,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply (div_le_iff₀ (zero_lt_one.trans_le hd)).2
  exact (div_le_div_of_nonneg_right (rowAdjustedLine_residual hδ p l) (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) hd)
theorem quarter_adjusted_chart {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1/8)
    (p l : Space 2) (hp : |p 0| ≤ 1) (hl : |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hi : TubeIncident (3*δ) p l) :
    |planarQuarter (rowAdjustedLine δ p l) 0| ≤ 1 ∧
    |planarQuarter (rowAdjustedLine δ p l) 1| ≤ 1 := by
  obtain ⟨h0,h1⟩ := rowAdjustedLine_coordinate_error hδ p l hp hl.1 hi
  have h0' : |rowAdjustedLine δ p l 0| ≤ |l 0|+δ := by
    have hh := abs_sub_le (rowAdjustedLine δ p l 0) (l 0) 0
    simp only [sub_zero] at hh
    rw [abs_sub_comm (rowAdjustedLine δ p l 0) (l 0)] at hh
    linarith only [hh,h0]
  have h1' : |rowAdjustedLine δ p l 1| ≤ |l 1|+8*δ := by
    have hh := abs_sub_le (rowAdjustedLine δ p l 1) (l 1) 0
    simp only [sub_zero] at hh
    rw [abs_sub_comm (rowAdjustedLine δ p l 1) (l 1)] at hh
    linarith only [hh,h1]
  simp only [planarQuarter_apply,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  constructor <;> linarith only [h0',h1',hl.1,hl.2,hδsmall]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.NormalizedProductPencils
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def normalizedPencil (δ : ℝ) (p : Space 2) (S : Finset (Space 2)) :
    Finset (Space 2) := (S.image (rowAdjustedLine δ p)).image planarQuarter
public noncomputable def normalizedRowPencils (δ : ℝ) (T : Space 2 → Finset (Space 2))
    (p : Space 2) : Finset (Space 2) :=
  normalizedPencil δ (verticalFour p) (T (verticalFour p))
theorem normalizedPencil_card_upper (δ : ℝ) (p : Space 2) (S : Finset (Space 2)) :
    (normalizedPencil δ p S).card ≤ S.card :=
  Finset.card_image_le.trans Finset.card_image_le
theorem normalizedPencil_card_lower {δ : ℝ} (hδ : 0 < δ)
    (p : Space 2) (S : Finset (Space 2)) (hp : |p 0| ≤ 1)
    (hsep : FiniteSeparatedAt δ S)
    (hS : ∀ l ∈ S, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l) :
    (S.card:ℝ) ≤ 361*((normalizedPencil δ p S).card:ℝ) := by
  unfold normalizedPencil
  rw [Finset.card_image_of_injective _ planarQuarter_injective]
  exact rowAdjustedLine_pencil_card hδ p S hp hsep hS
theorem normalizedPencil_incident {δ : ℝ} (hδ : 0 < δ)
    (p : Space 2) (S : Finset (Space 2)) :
    ∀ l ∈ normalizedPencil δ p S, TubeIncident (δ/4) (verticalQuarter p) l := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
  exact quarter_adjusted_incident hδ p m
theorem normalizedPencil_chart {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1/8)
    (p : Space 2) (S : Finset (Space 2)) (hp : |p 0| ≤ 1)
    (hchart : InBoundedLineChart S) (hi : ∀ l ∈ S, TubeIncident (3*δ) p l) :
    InBoundedLineChart (normalizedPencil δ p S) := by
  intro l hl
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
  exact quarter_adjusted_chart hδ hδsmall p m hp (hchart m hm) (hi m hm)
theorem normalizedPencil_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (p : Space 2) (S : Finset (Space 2))
    (hp : |p 0| ≤ 1) (hsep : FiniteSeparatedAt δ S)
    (hchart : InBoundedLineChart S) (hi : ∀ l ∈ S, TubeIncident (3*δ) p l)
    (hreg : NormalizedFiniteBallBound δ s K S) :
    NormalizedFiniteBallBound (δ/4) s ((361*K*(10:ℝ)^s)*(4:ℝ)^s)
      (normalizedPencil δ p S) := by
  have hpow : 1 ≤ (10:ℝ)^s := Real.one_le_rpow (by norm_num) hs
  have hcost : 1 ≤ 361*K*(10:ℝ)^s := by
    have hh := mul_le_mul hK hpow (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
    nlinarith only [hh]
  apply planarQuarter_regular hδ hs hcost
  exact rowAdjustedLine_pencil_regular hδ hs hK p S hp hsep
    (fun l hl => ⟨(hchart l hl).1,hi l hl⟩) hreg
theorem normalizedRowPencils_union (δ : ℝ) (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) :
    (P.image verticalQuarter).biUnion (normalizedRowPencils δ T) =
      (P.biUnion fun p => (T p).image (rowAdjustedLine δ p)).image planarQuarter := by
  simp only [Finset.image_biUnion,normalizedRowPencils,verticalFour_verticalQuarter,
    normalizedPencil,Finset.biUnion_image]
theorem normalizedRowPencils_union_separated {δ : ℝ} (hδ : 0 < δ)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) :
    FiniteSeparatedAt (δ/4) ((P.image verticalQuarter).biUnion (normalizedRowPencils δ T)) := by
  rw [normalizedRowPencils_union]
  exact planarQuarter_separated _ (rowAdjustedLine_family_separated hδ P T)
theorem normalizedRowPencils_union_card {δ : ℝ} (hδ : 0 < δ)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hp : ∀ p ∈ P, |p 0| ≤ 1)
    (hT : ∀ p ∈ P, ∀ l ∈ T p, |l 0| ≤ 1 ∧ TubeIncident (3*δ) p l) :
    (((P.image verticalQuarter).biUnion (normalizedRowPencils δ T)).card:ℝ) ≤
      361*((P.biUnion T).card:ℝ) := by
  rw [normalizedRowPencils_union,Finset.card_image_of_injective _ planarQuarter_injective]
  exact rowAdjustedLine_family_card hδ P T hp hT
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRepeatedSums
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_nsum_floor (δ : ℝ) (X : Finset ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ n • X) :
    ∃ z ∈ n • scalarCells δ X, ∃ k : ℤ,
      0 ≤ k ∧ k ≤ (n : ℤ) ∧ ⌊x/δ⌋ = z+k := by
  classical
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst x
    exact ⟨0,by simp,0,by norm_num,by norm_num,by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨z,hz,k,hk0,hkn,hk⟩ := ih ha
    have hbq : ⌊b/δ⌋ ∈ scalarCells δ X := Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have hmem : z+⌊b/δ⌋ ∈ (n+1) • scalarCells δ X := by
      rw [succ_nsmul]
      exact Finset.add_mem_add hz hbq
    rw [add_div]
    rcases floor_add_carry (a/δ) (b/δ) with he | he
    · refine ⟨z+⌊b/δ⌋,hmem,k,hk0,by omega,?_⟩
      omega
    · refine ⟨z+⌊b/δ⌋,hmem,k+1,by omega,by omega,?_⟩
      omega
theorem scalar_signed_sum_cells_subset (δ : ℝ) (X : Finset ℝ) (m n : ℕ) :
    scalarCells δ (m • X-n • X) ⊆
      (m • scalarCells δ X-n • scalarCells δ X)+Finset.Icc (-(n : ℤ)-1) (m : ℤ) := by
  classical
  intro w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨z,hz,k,hk0,hkm,hk⟩ := scalar_nsum_floor δ X m ha
  obtain ⟨v,hv,l,hl0,hln,hl⟩ := scalar_nsum_floor δ X n hb
  rw [sub_div]
  rcases floor_sub_carry (a/δ) (b/δ) with he | he
  · apply Finset.mem_add.mpr
    exact ⟨z-v,Finset.sub_mem_sub hz hv,k-l,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · apply Finset.mem_add.mpr
    exact ⟨z-v,Finset.sub_mem_sub hz hv,k-l-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
theorem scalar_signed_sum_card (δ : ℝ) (X : Finset ℝ) (m n : ℕ) :
    (scalarCells δ (m • X-n • X)).card ≤
      (m+n+2)*(m • scalarCells δ X-n • scalarCells δ X).card := by
  classical
  have hc : (Finset.Icc (-(n : ℤ)-1) (m : ℤ)).card = m+n+2 := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ((m • scalarCells δ X-n • scalarCells δ X)+Finset.Icc (-(n : ℤ)-1) (m : ℤ)).card :=
      Finset.card_le_card (scalar_signed_sum_cells_subset δ X m n)
    _ ≤ (m • scalarCells δ X-n • scalarCells δ X).card*
        (Finset.Icc (-(n : ℤ)-1) (m : ℤ)).card := Finset.card_add_le
    _ = _ := by rw [hc,Nat.mul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPluennecke
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_pluennecke (δ : ℝ) (A B : Finset ℝ) (hA : A.Nonempty)
    {K : ℝ}
    (hsmall : ((scalarCells δ (A+B)).card : ℝ) ≤ K*(scalarCells δ A).card)
    (m n : ℕ) :
    ((scalarCells δ (m • B-n • B)).card : ℝ) ≤
      (m+n+2)*(2*K)^(m+n)*(scalarCells δ A).card := by
  have hAQ : (scalarCells δ A).Nonempty := Finset.image_nonempty.mpr hA
  have hAc : 0 < ((scalarCells δ A).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hAQ)
  have hR := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hAQ
    (scalarCells δ B) m n
  have hRR : ((m • scalarCells δ B-n • scalarCells δ B).card : ℝ) ≤
      (((scalarCells δ A+scalarCells δ B).card : ℝ)/(scalarCells δ A).card)^(m+n)*
        (scalarCells δ A).card := by
    have hReal := NNRat.cast_mono (K := ℝ) hR
    push_cast at hReal
    exact hReal
  have hsum : ((scalarCells δ A+scalarCells δ B).card : ℝ) ≤
      (2*K)*(scalarCells δ A).card := by
    have hc : ((scalarCells δ A+scalarCells δ B).card : ℝ) ≤
        2*((scalarCells δ (A+B)).card : ℝ) := by exact_mod_cast add_scalarCells_card δ A B
    nlinarith
  have hratio : ((scalarCells δ A+scalarCells δ B).card : ℝ)/(scalarCells δ A).card ≤
      2*K := (div_le_iff₀ hAc).2 hsum
  have hpow := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hAc.le) hratio (m+n)
  have hbound := hRR.trans (mul_le_mul_of_nonneg_right hpow hAc.le)
  have hcarry : ((scalarCells δ (m • B-n • B)).card : ℝ) ≤
      (m+n+2)*((m • scalarCells δ B-n • scalarCells δ B).card : ℝ) := by
    exact_mod_cast scalar_signed_sum_card δ B m n
  have hmn : (0 : ℝ) ≤ m+n+2 := by positivity
  exact hcarry.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound hmn)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarRuzsaCovering
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_ruzsa_covering {δ K : ℝ} (hδ : 0 < δ)
    (A B : Finset ℝ) (hB : B.Nonempty)
    (hsum : ((scalarCells δ (A+B)).card : ℝ) ≤ K*(scalarCells δ B).card) :
    ∃ F ⊆ A, (F.card : ℝ) ≤ 2*K ∧
      ∀ a ∈ A, ∃ f ∈ F, ∃ b ∈ B, ∃ c ∈ B, |a-(f+(b-c))| ≤ 2*δ := by
  classical
  have hsum' : ((scalarCells δ A+scalarCells δ B).card : ℝ) ≤
      (2*K)*(scalarCells δ B).card := by
    have hc : ((scalarCells δ A+scalarCells δ B).card : ℝ) ≤
        2*((scalarCells δ (A+B)).card : ℝ) := by exact_mod_cast add_scalarCells_card δ A B
    nlinarith
  obtain ⟨D,hDA,hD,hcover⟩ := Finset.ruzsa_covering_add
    (Finset.image_nonempty.mpr hB) hsum'
  let q : ℝ → ℤ := fun x => ⌊x/δ⌋
  let g := Function.invFunOn q (A : Set ℝ)
  have hg (d : ℤ) (hd : d ∈ D) : g d ∈ A ∧ q (g d) = d :=
    Function.invFunOn_pos (Finset.mem_image.mp (hDA hd))
  let F := D.image g
  have hFA : F ⊆ A := by
    rintro f hf
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hf
    exact (hg d hd).1
  have hF : (F.card : ℝ) ≤ 2*K :=
    (Nat.cast_le.mpr (Finset.card_image_le (s := D) (f := g))).trans hD
  refine ⟨F,hFA,hF,?_⟩
  intro a ha
  have hqa : q a ∈ scalarCells δ A := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  obtain ⟨d,hd,z,hz,he⟩ := Finset.mem_add.mp (hcover hqa)
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.mem_sub.mp hz
  obtain ⟨b,hb,hqb⟩ := Finset.mem_image.mp hu
  obtain ⟨c,hc,hqc⟩ := Finset.mem_image.mp hv
  refine ⟨g d,Finset.mem_image.mpr ⟨d,hd,rfl⟩,b,hb,c,hc,?_⟩
  have hqe : q a = q (g d)+q b-q c := by
    rw [(hg d hd).2]
    change q b = u at hqb
    change q c = v at hqc
    rw [hqb,hqc]
    omega
  have hqR : (q a : ℝ) = (q (g d) : ℝ)+(q b : ℝ)-(q c : ℝ) := by exact_mod_cast hqe
  have hqδ := congrArg (fun t : ℝ => t*δ) hqR
  have h0 (x : ℝ) : (q x : ℝ)*δ ≤ x := (le_div_iff₀ hδ).1 (Int.floor_le (x/δ))
  have h1 (x : ℝ) : x < ((q x : ℝ)+1)*δ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (x/δ))
  rw [abs_le]
  constructor <;> linarith [h0 a,h0 (g d),h0 b,h0 c,h1 a,h1 (g d),h1 b,h1 c]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientAdd
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_coefficient_add {δ K a b : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (X : Finset ℝ) (hX : X.Nonempty)
    (hdoubling : ((scalarCells δ (X+X)).card : ℝ) ≤ K*(scalarCells δ X).card)
    (ha : ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤ K*(scalarCells δ X).card)
    (hb : ((scalarCells δ (X+X.image (fun x => b*x))).card : ℝ) ≤ K*(scalarCells δ X).card) :
    ((scalarCells δ (X+X.image (fun x => (a+b)*x))).card : ℝ) ≤
      19712*K^7*(scalarCells δ X).card := by
  classical
  have ha' : ((scalarCells δ (X.image (fun x => a*x)+X)).card : ℝ) ≤
      K*(scalarCells δ X).card := by rw [add_comm]; exact ha
  have hb' : ((scalarCells δ (X.image (fun x => b*x)+X)).card : ℝ) ≤
      K*(scalarCells δ X).card := by rw [add_comm]; exact hb
  obtain ⟨Fa,_,hFa,hca⟩ := scalar_ruzsa_covering hδ (X.image fun x => a*x) X hX ha'
  obtain ⟨Fb,_,hFb,hcb⟩ := scalar_ruzsa_covering hδ (X.image fun x => b*x) X hX hb'
  let F := Fa+Fb
  let Z := 3 • X-2 • X
  have hcover : ∀ p ∈ X+X.image (fun x => (a+b)*x),
      ∃ f ∈ F, ∃ z ∈ Z, |p-(f+z)| ≤ (4 : ℕ)*δ := by
    intro p hp
    obtain ⟨x,hx,t,ht,rfl⟩ := Finset.mem_add.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨fa,hfa,u,hu,v,hv,hea⟩ := hca (a*y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    obtain ⟨fb,hfb,w,hw,z,hz,heb⟩ := hcb (b*y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    have h3 : x+u+w ∈ 3 • X := by
      have hmem := Finset.add_mem_add (Finset.add_mem_add hx hu) hw
      simpa only [show (3 : ℕ) = 2+1 from rfl,add_nsmul,one_nsmul,two_nsmul] using hmem
    have h2 : v+z ∈ 2 • X := by simpa only [two_nsmul] using Finset.add_mem_add hv hz
    refine ⟨fa+fb,Finset.add_mem_add hfa hfb,(x+u+w)-(v+z),Finset.sub_mem_sub h3 h2,?_⟩
    calc
      |x+(a+b)*y-(fa+fb+((x+u+w)-(v+z)))| =
          |(a*y-(fa+(u-v)))+(b*y-(fb+(w-z)))| := by congr 1; ring
      _ ≤ |a*y-(fa+(u-v))|+|b*y-(fb+(w-z))| := abs_add_le _ _
      _ ≤ (4 : ℕ)*δ := by norm_num; linarith
  have hcNat := scalarCells_translate_cover hδ (X+X.image (fun x => (a+b)*x)) F Z 4 hcover
  have hc : ((scalarCells δ (X+X.image (fun x => (a+b)*x))).card : ℝ) ≤
      22*(F.card : ℝ)*(scalarCells δ Z).card := by exact_mod_cast hcNat
  have hFc : (F.card : ℝ) ≤ (Fa.card : ℝ)*(Fb.card : ℝ) := by exact_mod_cast Finset.card_add_le (s := Fa) (t := Fb)
  have hF : (F.card : ℝ) ≤ 4*K^2 := by
    have hh := hFc.trans (mul_le_mul hFa hFb (Nat.cast_nonneg _) (by positivity))
    nlinarith
  have hZ : ((scalarCells δ Z).card : ℝ) ≤ 7*(2*K)^5*(scalarCells δ X).card := by
    have hz := scalar_pluennecke δ X X hX hdoubling 3 2
    norm_num only at hz
    exact hz
  calc
    _ ≤ 22*(F.card : ℝ)*(scalarCells δ Z).card := hc
    _ ≤ (22*(4*K^2))*(7*(2*K)^5*(scalarCells δ X).card) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hZ
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientMul
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_coefficient_mul {δ K a b : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (X : Finset ℝ) (hX : X.Nonempty) (M : ℕ) (haM : |a| ≤ M)
    (hdoubling : ((scalarCells δ (X+X)).card : ℝ) ≤ K*(scalarCells δ X).card)
    (ha : ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤ K*(scalarCells δ X).card)
    (hb : ((scalarCells δ (X+X.image (fun x => b*x))).card : ℝ) ≤ K*(scalarCells δ X).card) :
    ((scalarCells δ (X+X.image (fun x => (a*b)*x))).card : ℝ) ≤
      (3584*(4*(M : ℝ)+11))*K^8*(scalarCells δ X).card := by
  classical
  have ha' : ((scalarCells δ (X.image (fun x => a*x)+X)).card : ℝ) ≤
      K*(scalarCells δ X).card := by rw [add_comm]; exact ha
  have hb' : ((scalarCells δ (X.image (fun x => b*x)+X)).card : ℝ) ≤
      K*(scalarCells δ X).card := by rw [add_comm]; exact hb
  obtain ⟨Fa,_,hFa,hca⟩ := scalar_ruzsa_covering hδ (X.image fun x => a*x) X hX ha'
  obtain ⟨Fb,_,hFb,hcb⟩ := scalar_ruzsa_covering hδ (X.image fun x => b*x) X hX hb'
  let F := (Fb.image fun f => a*f)+Fa-Fa
  let Z := 3 • X-2 • X
  have hcover : ∀ p ∈ X+X.image (fun x => (a*b)*x),
      ∃ f ∈ F, ∃ z ∈ Z, |p-(f+z)| ≤ (2*M+4 : ℕ)*δ := by
    intro p hp
    obtain ⟨x,hx,t,ht,rfl⟩ := Finset.mem_add.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨fb,hfb,u,hu,v,hv,heb⟩ := hcb (b*y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    obtain ⟨f₁,hf₁,u₁,hu₁,v₁,hv₁,he₁⟩ := hca (a*u) (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    obtain ⟨f₂,hf₂,u₂,hu₂,v₂,hv₂,he₂⟩ := hca (a*v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
    have hf : a*fb+f₁-f₂ ∈ F := Finset.sub_mem_sub
      (Finset.add_mem_add (Finset.mem_image.mpr ⟨fb,hfb,rfl⟩) hf₁) hf₂
    have h3 : x+u₁+v₂ ∈ 3 • X := by
      have hm := Finset.add_mem_add (Finset.add_mem_add hx hu₁) hv₂
      simpa only [show (3 : ℕ) = 2+1 from rfl,add_nsmul,one_nsmul,two_nsmul] using hm
    have h2 : v₁+u₂ ∈ 2 • X := by simpa only [two_nsmul] using Finset.add_mem_add hv₁ hu₂
    refine ⟨a*fb+f₁-f₂,hf,(x+u₁+v₂)-(v₁+u₂),Finset.sub_mem_sub h3 h2,?_⟩
    have he₀ : |a*(b*y-(fb+(u-v)))| ≤ 2*(M : ℝ)*δ := by
      rw [abs_mul]
      have hh := mul_le_mul haM heb (abs_nonneg _) (Nat.cast_nonneg M)
      nlinarith
    have htri : |a*(b*y-(fb+(u-v)))+(a*u-(f₁+(u₁-v₁)))-(a*v-(f₂+(u₂-v₂)))| ≤
        |a*(b*y-(fb+(u-v)))|+|a*u-(f₁+(u₁-v₁))|+|a*v-(f₂+(u₂-v₂))| := by
      calc
        _ ≤ |a*(b*y-(fb+(u-v)))+(a*u-(f₁+(u₁-v₁)))|+
            |-(a*v-(f₂+(u₂-v₂)))| := by
          simpa only [sub_eq_add_neg] using abs_add_le
            (a*(b*y-(fb+(u-v)))+(a*u-(f₁+(u₁-v₁)))) (-(a*v-(f₂+(u₂-v₂))))
        _ ≤ _ := by
          rw [abs_neg]
          exact add_le_add (abs_add_le
            (a*(b*y-(fb+(u-v)))) (a*u-(f₁+(u₁-v₁)))) le_rfl
    have heq : x+(a*b)*y-((a*fb+f₁-f₂)+((x+u₁+v₂)-(v₁+u₂))) =
        a*(b*y-(fb+(u-v)))+(a*u-(f₁+(u₁-v₁)))-(a*v-(f₂+(u₂-v₂))) := by ring
    rw [heq]
    push_cast
    linarith
  have hcNat := scalarCells_translate_cover hδ (X+X.image (fun x => (a*b)*x)) F Z (2*M+4) hcover
  have hc : ((scalarCells δ (X+X.image (fun x => (a*b)*x))).card : ℝ) ≤
      (2*(4*(M : ℝ)+11))*(F.card : ℝ)*(scalarCells δ Z).card := by
    have hh : ((scalarCells δ (X+X.image (fun x => (a*b)*x))).card : ℝ) ≤
        2*(2*((2*(M : ℝ))+4)+3)*(F.card : ℝ)*(scalarCells δ Z).card := by exact_mod_cast hcNat
    convert hh using 1
    ring
  have hFc : (F.card : ℝ) ≤ (Fb.card : ℝ)*(Fa.card : ℝ)*(Fa.card : ℝ) := by
    have hn := (Finset.card_sub_le (s := (Fb.image fun f => a*f)+Fa) (t := Fa)).trans
      (Nat.mul_le_mul_right Fa.card ((Finset.card_add_le (s := Fb.image fun f => a*f) (t := Fa)).trans
        (Nat.mul_le_mul_right Fa.card (Finset.card_image_le (s := Fb)))))
    exact_mod_cast hn
  have hF : (F.card : ℝ) ≤ 8*K^3 := by
    have h1 := mul_le_mul hFb hFa (Nat.cast_nonneg Fa.card) (by positivity : 0 ≤ 2*K)
    have h2 := mul_le_mul h1 hFa (Nat.cast_nonneg Fa.card) (by positivity : 0 ≤ (2*K)*(2*K))
    exact hFc.trans (h2.trans_eq (by ring))
  have hZ : ((scalarCells δ Z).card : ℝ) ≤ 7*(2*K)^5*(scalarCells δ X).card := by
    have hz := scalar_pluennecke δ X X hX hdoubling 3 2
    norm_num only at hz
    exact hz
  calc
    _ ≤ (2*(4*(M : ℝ)+11))*(F.card : ℝ)*(scalarCells δ Z).card := hc
    _ ≤ ((2*(4*(M : ℝ)+11))*(8*K^3))*(7*(2*K)^5*(scalarCells δ X).card) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hF (by positivity)) hZ
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientNeg
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_coefficient_neg (δ a : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (X : Finset ℝ) (hX : X.Nonempty)
    (hdoubling : ((scalarCells δ (X+X)).card : ℝ) ≤ K*(scalarCells δ X).card)
    (ha : ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤ K*(scalarCells δ X).card) :
    ((scalarCells δ (X+X.image (fun x => (-a)*x))).card : ℝ) ≤
      8*K^2*(scalarCells δ X).card := by
  classical
  have he : X+X.image (fun x => (-a)*x) = X-X.image (fun x => a*x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sub.mpr ⟨x,hx,a*y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,by ring⟩
    · intro hz
      obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_add.mpr ⟨x,hx,(-a)*y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,by ring⟩
  rw [he]
  have hR := scalar_ruzsa_triangle δ X X (X.image fun x => a*x)
  have hRR : ((scalarCells δ (X-X.image (fun x => a*x))).card : ℝ)*(scalarCells δ X).card ≤
      8*((scalarCells δ (X+X)).card : ℝ)*(scalarCells δ (X.image (fun x => a*x)+X)).card := by
    exact_mod_cast hR
  have ha' : ((scalarCells δ (X.image (fun x => a*x)+X)).card : ℝ) ≤
      K*(scalarCells δ X).card := by rw [add_comm]; exact ha
  have hprod := mul_le_mul hdoubling ha' (Nat.cast_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _))
  have hAc : 0 < ((scalarCells δ X).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.image_nonempty.mpr hX))
  apply (mul_le_mul_iff_right₀ hAc).1
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientClosure
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarCoefficientClosure (S : Finset ℝ) : ℕ → Finset ℝ
  | 0 => S
  | n+1 => let T := scalarCoefficientClosure S n
    (T ∪ -T) ∪ ((T+T) ∪ (T*T))
public def scalarCoefficientRadius (M : ℕ) : ℕ → ℕ
  | 0 => M+1
  | n+1 => 2*(scalarCoefficientRadius M n)^2
theorem scalarCoefficientRadius_pos (M n : ℕ) : 0 < scalarCoefficientRadius M n := by
  induction n with
  | zero => simp [scalarCoefficientRadius]
  | succ n ih => simp only [scalarCoefficientRadius]; positivity
theorem scalarCoefficientClosure_bound (S : Finset ℝ) (M : ℕ)
    (hS : ∀ c ∈ S, |c| ≤ M) (n : ℕ) :
    ∀ c ∈ scalarCoefficientClosure S n, |c| ≤ scalarCoefficientRadius M n := by
  induction n with
  | zero =>
    intro c hc
    exact (hS c hc).trans (by simp [scalarCoefficientRadius])
  | succ n ih =>
    intro c hc
    let R : ℝ := scalarCoefficientRadius M n
    have hR : 1 ≤ R := by
      change (1 : ℝ) ≤ (scalarCoefficientRadius M n : ℝ)
      exact_mod_cast Nat.succ_le_of_lt (scalarCoefficientRadius_pos M n)
    have hrad : (scalarCoefficientRadius M (n+1) : ℝ) = 2*R^2 := by
      simp [scalarCoefficientRadius,R]
    rw [hrad]
    have hstep : R ≤ 2*R^2 := by nlinarith
    change c ∈ (scalarCoefficientClosure S n ∪ -scalarCoefficientClosure S n) ∪
      ((scalarCoefficientClosure S n+scalarCoefficientClosure S n) ∪
        (scalarCoefficientClosure S n*scalarCoefficientClosure S n)) at hc
    rcases Finset.mem_union.mp hc with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (ih c h).trans hstep
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_neg.mp h
        simpa only [abs_neg] using (ih x hx).trans hstep
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp h
        have haa := ih a ha
        have hbb := ih b hb
        exact (abs_add_le a b).trans (by change |a| ≤ R at haa; change |b| ≤ R at hbb; nlinarith)
      · obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp h
        rw [abs_mul]
        have hh := mul_le_mul (ih a ha) (ih b hb) (abs_nonneg _) (by positivity)
        exact hh.trans (by change R*R ≤ 2*R^2; nlinarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCoefficientBudget
section
namespace OAI
namespace Falconer
public def scalarCoefficientBudget (M : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => 32768*((scalarCoefficientRadius M n : ℝ)+4)*(scalarCoefficientBudget M K n)^8
 theorem scalar_coefficient_step_bounds (r : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    let C := 32768*((r : ℝ)+4)
    L ≤ C*L^8 ∧ 19712*L^7 ≤ C*L^8 ∧
      3584*(4*r+11)*L^8 ≤ C*L^8 ∧ 8*L^2 ≤ C*L^8 := by
  dsimp only
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hC : (19712 : ℝ) ≤ 32768*((r : ℝ)+4) := by nlinarith
  have hC1 : (1 : ℝ) ≤ 32768*((r : ℝ)+4) := by nlinarith
  have hC8 : (8 : ℝ) ≤ 32768*((r : ℝ)+4) := by nlinarith
  have hCm : 3584*(4*(r : ℝ)+11) ≤ 32768*((r : ℝ)+4) := by nlinarith
  have hpow1 : L ≤ L^8 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (8 : ℕ) by omega)
  have hpow7 := pow_le_pow_right₀ hL (show 7 ≤ (8 : ℕ) by omega)
  have hpow2 := pow_le_pow_right₀ hL (show 2 ≤ (8 : ℕ) by omega)
  refine ⟨hpow1.trans ?_,?_,?_,?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 (pow_nonneg (zero_le_one.trans hL) 8)
  · exact (mul_le_mul_of_nonneg_left hpow7 (by norm_num : (0 : ℝ) ≤ 19712)).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  · exact mul_le_mul_of_nonneg_right hCm (by positivity)
  · exact (mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 8)).trans
      (mul_le_mul_of_nonneg_right hC8 (by positivity))
 theorem scalarCoefficientBudget_one_le (M : ℕ) {K : ℝ} (hK : 1 ≤ K) (n : ℕ) :
    1 ≤ scalarCoefficientBudget M K n := by
  induction n with
  | zero => exact hK
  | succ n ih => exact ih.trans (scalar_coefficient_step_bounds (scalarCoefficientRadius M n) ih).1
 theorem scalarCoefficientBudget_zero_le (M : ℕ) {K : ℝ} (hK : 1 ≤ K) (n : ℕ) :
    K ≤ scalarCoefficientBudget M K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ih.trans (scalar_coefficient_step_bounds (scalarCoefficientRadius M n)
      (scalarCoefficientBudget_one_le M hK n)).1
 theorem scalarCoefficientBudget_factor (M : ℕ) (K : ℝ) (n : ℕ) :
    scalarCoefficientBudget M K n = scalarCoefficientBudget M 1 n*K^(8^n) := by
  induction n with
  | zero => simp [scalarCoefficientBudget]
  | succ n ih =>
    simp only [scalarCoefficientBudget,ih,mul_pow,← pow_mul,pow_succ]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarClosureProjections
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_closure_projections {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (X S : Finset ℝ) (hX : X.Nonempty) (M : ℕ)
    (hS : ∀ a ∈ S, |a| ≤ M)
    (hdoubling : ((scalarCells δ (X+X)).card : ℝ) ≤ K*(scalarCells δ X).card)
    (hproj : ∀ a ∈ S,
      ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤ K*(scalarCells δ X).card)
    (n : ℕ) :
    ∀ a ∈ scalarCoefficientClosure S n,
      ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤
        scalarCoefficientBudget M K n*(scalarCells δ X).card := by
  induction n with
  | zero => exact hproj
  | succ n ih =>
    intro a ha
    let L := scalarCoefficientBudget M K n
    let r := scalarCoefficientRadius M n
    have hL : 1 ≤ L := scalarCoefficientBudget_one_le M hK n
    have hD : ((scalarCells δ (X+X)).card : ℝ) ≤ L*(scalarCells δ X).card :=
      hdoubling.trans (mul_le_mul_of_nonneg_right (scalarCoefficientBudget_zero_le M hK n)
        (Nat.cast_nonneg _))
    have hstep := scalar_coefficient_step_bounds r hL
    change a ∈ (scalarCoefficientClosure S n ∪ -scalarCoefficientClosure S n) ∪
      ((scalarCoefficientClosure S n+scalarCoefficientClosure S n) ∪
        (scalarCoefficientClosure S n*scalarCoefficientClosure S n)) at ha
    change ((scalarCells δ (X+X.image (fun x => a*x))).card : ℝ) ≤
      (32768*((r : ℝ)+4)*L^8)*(scalarCells δ X).card
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (ih a ha).trans (mul_le_mul_of_nonneg_right hstep.1 (Nat.cast_nonneg _))
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_neg.mp ha
        exact (scalar_coefficient_neg δ b (zero_le_one.trans hL) X hX hD (ih b hb)).trans
          (mul_le_mul_of_nonneg_right hstep.2.2.2 (Nat.cast_nonneg _))
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp ha
        exact (scalar_coefficient_add hδ (zero_le_one.trans hL) X hX hD (ih b hb) (ih c hc)).trans
          (mul_le_mul_of_nonneg_right hstep.2.1 (Nat.cast_nonneg _))
      · obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp ha
        exact (scalar_coefficient_mul hδ (zero_le_one.trans hL) X hX r
          (scalarCoefficientClosure_bound S M hS n b hb) hD (ih b hb) (ih c hc)).trans
          (mul_le_mul_of_nonneg_right hstep.2.2.1 (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNetAmplification
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_interval_net_amplify {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/8)
    (A : Finset ℝ) (hzero : 0 ∈ A)
    (hnet : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ a ∈ A, |x-a| ≤ η) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ y ∈ A+A*A, |x-y| ≤ 5*η^2 := by
  classical
  obtain ⟨a,ha,haerr⟩ := hnet (4*η) (by positivity) (by linarith)
  have hab : 3*η ≤ a ∧ a ≤ 5*η := by
    rw [abs_le] at haerr
    constructor <;> linarith
  have ha0 : 0 < a := by linarith [hab.1]
  have hlocal (x u : ℝ) (hu : u ∈ A) (hxu : 0 ≤ x-u) (hxua : x-u ≤ a) :
      ∃ y ∈ A+A*A, |x-y| ≤ 5*η^2 := by
    obtain ⟨b,hb,hberr⟩ := hnet ((x-u)/a) (div_nonneg hxu ha0.le)
      ((div_le_one ha0).2 hxua)
    refine ⟨u+a*b,Finset.add_mem_add hu (Finset.mul_mem_mul ha hb),?_⟩
    calc
      |x-(u+a*b)| = |a*((x-u)/a-b)| := by congr 1; field_simp; ring
      _ = a*|(x-u)/a-b| := by rw [abs_mul,abs_of_pos ha0]
      _ ≤ a*η := mul_le_mul_of_nonneg_left hberr ha0.le
      _ ≤ 5*η^2 := by nlinarith [mul_le_mul_of_nonneg_right hab.2 hη.le]
  intro x hx0 hx1
  by_cases hxa : x ≤ a
  · exact hlocal x 0 hzero (by simpa using hx0) (by simpa using hxa)
  · obtain ⟨u,hu,herr⟩ := hnet (x-2*η) (by linarith [hab.1]) (by linarith)
    rw [abs_le] at herr
    exact hlocal x u hu (by linarith) (by linarith [hab.1])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarNetIteration
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalarCoefficientClosure_step (S : Finset ℝ) (n : ℕ) :
    scalarCoefficientClosure S n ⊆ scalarCoefficientClosure S (n+1) := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
 theorem scalarCoefficientClosure_sum_product (S : Finset ℝ) (n : ℕ) :
    scalarCoefficientClosure S n+scalarCoefficientClosure S n*scalarCoefficientClosure S n ⊆
      scalarCoefficientClosure S (n+2) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
  have ha' := scalarCoefficientClosure_step S n ha
  have hb' : b ∈ scalarCoefficientClosure S (n+1) :=
    Finset.mem_union_right _ (Finset.mem_union_right _ hb)
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.add_mem_add ha' hb'))
 theorem scalarCoefficientClosure_zero (S : Finset ℝ) (hzero : 0 ∈ S) (n : ℕ) :
    0 ∈ scalarCoefficientClosure S n := by
  induction n with
  | zero => exact hzero
  | succ n ih => exact scalarCoefficientClosure_step S n ih
public def scalarNetError (η : ℝ) : ℕ → ℝ
  | 0 => η
  | n+1 => 5*(scalarNetError η n)^2
 theorem scalarNetError_bounds {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/8) (n : ℕ) :
    0 < scalarNetError η n ∧ scalarNetError η n ≤ η := by
  induction n with
  | zero => exact ⟨hη,le_rfl⟩
  | succ n ih =>
    refine ⟨mul_pos (by norm_num : (0 : ℝ) < 5) (sq_pos_of_pos ih.1),?_⟩
    have he : 5*(scalarNetError η n)^2 ≤ scalarNetError η n := by nlinarith [ih.2]
    exact he.trans ih.2
 theorem scalarNetError_formula (η : ℝ) (n : ℕ) :
    scalarNetError η n = (5*η)^(2^n)/5 := by
  induction n with
  | zero => simp [scalarNetError]
  | succ n ih =>
    rw [scalarNetError,ih,show (2 : ℕ)^(n+1) = 2^n*2 by rw [pow_succ],pow_mul]
    ring
 theorem scalar_interval_net_iterate {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/8)
    (S : Finset ℝ) (hzero : 0 ∈ S)
    (hnet : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ a ∈ S, |x-a| ≤ η) (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ a ∈ scalarCoefficientClosure S (2*n),
      |x-a| ≤ scalarNetError η n := by
  induction n with
  | zero => simpa only [Nat.mul_zero,scalarCoefficientClosure,scalarNetError] using hnet
  | succ n ih =>
    intro x hx0 hx1
    obtain ⟨a,ha,hea⟩ := scalar_interval_net_amplify (scalarNetError_bounds hη hη1 n).1
      ((scalarNetError_bounds hη hη1 n).2.trans hη1) (scalarCoefficientClosure S (2*n))
      (scalarCoefficientClosure_zero S hzero _) ih x hx0 hx1
    refine ⟨a,?_,hea⟩
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact scalarCoefficientClosure_sum_product S (2*n) ha
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarDensitySelection
section
namespace OAI
namespace Falconer
 theorem scalar_maximal_density_interval_candidate {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (E : Finset ℝ) (hE : E.Nonempty) (hbound : ∀ x ∈ E, |x| ≤ 1) :
    ∃ z ∈ E, ∃ R : ℝ, δ ≤ R ∧ R ≤ 2 ∧ (z,R) ∈ scalarBallCandidates δ E ∧
      (E.filter fun x => |x-z| ≤ R).Nonempty ∧
      (E.card : ℝ)/2^κ ≤ scalarBallMass E z R/R^κ ∧
      ∀ u r : ℝ, δ ≤ r → scalarBallMass E u r ≤
        2^κ*(r/R)^κ*scalarBallMass E z R := by
  classical
  let f := fun p : ℝ × ℝ => scalarBallMass E p.1 p.2/p.2^κ
  obtain ⟨p,hp,hmax⟩ := (scalarBallCandidates δ E).exists_max_image f
    (scalarBallCandidates_nonempty δ hE)
  obtain ⟨hz,hRδ,hR2⟩ := scalarBallCandidate_bounds hδ1 E hbound hp
  have hR : 0 < p.2 := hδ.trans_le hRδ
  have hne : (E.filter fun x => |x-p.1| ≤ p.2).Nonempty := by
    refine ⟨p.1,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
    simpa only [sub_self,abs_zero] using hR.le
  refine ⟨p.1,hz,p.2,hRδ,hR2,hp,hne,?_,?_⟩
  · obtain ⟨x,hx⟩ := hE
    have hh := hmax (x,2) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
    simpa only [f,scalarBallMass_at_two E hbound hx] using hh
  · intro u r hdr
    have hr : 0 < r := hδ.trans_le hdr
    by_cases hnonempty : (E.filter fun x => |x-u| ≤ r).Nonempty
    · obtain ⟨q,hq,hqr,hcount⟩ := scalarBallMass_majorized_candidate hδ hdr E hnonempty
      have hqR : 0 < q.2 := hδ.trans_le (scalarBallCandidate_bounds hδ1 E hbound hq).2.1
      have hqmax := hmax q hq
      change scalarBallMass E q.1 q.2/q.2^κ ≤ scalarBallMass E p.1 p.2/p.2^κ at hqmax
      have hqcount : scalarBallMass E q.1 q.2 ≤
          (scalarBallMass E p.1 p.2/p.2^κ)*q.2^κ :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hqR κ)).1 hqmax
      have hp0 : 0 ≤ scalarBallMass E p.1 p.2/p.2^κ := by
        exact div_nonneg (scalarBallMass_nonneg E _ _) (Real.rpow_nonneg hR.le _)
      calc
        _ ≤ scalarBallMass E q.1 q.2 := hcount
        _ ≤ (scalarBallMass E p.1 p.2/p.2^κ)*q.2^κ := hqcount
        _ ≤ (scalarBallMass E p.1 p.2/p.2^κ)*(2*r)^κ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqR.le hqr hκ) hp0
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
            Real.div_rpow hr.le hR.le]
          ring
    · have he : scalarBallMass E u r = 0 := by
        unfold scalarBallMass
        rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
        simp
      rw [he]
      have hm := scalarBallMass_nonneg E p.1 p.2
      positivity
 theorem scalar_maximal_density_interval {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (E : Finset ℝ) (hE : E.Nonempty) (hbound : ∀ x ∈ E, |x| ≤ 1) :
    ∃ z ∈ E, ∃ R : ℝ, δ ≤ R ∧ R ≤ 2 ∧
      (E.filter fun x => |x-z| ≤ R).Nonempty ∧
      (E.card : ℝ)/2^κ ≤ scalarBallMass E z R/R^κ ∧
      ∀ u r : ℝ, δ ≤ r → scalarBallMass E u r ≤
        2^κ*(r/R)^κ*scalarBallMass E z R := by
  obtain ⟨z,hz,R,hRδ,hR2,_,hF,hmax,hlocal⟩ :=
    scalar_maximal_density_interval_candidate hδ hδ1 hκ E hE hbound
  exact ⟨z,hz,R,hRδ,hR2,hF,hmax,hlocal⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarDensityZoom
section
namespace OAI
namespace Falconer
 theorem scalar_maximal_density_zoom {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 ≤ κ) (E : Finset ℝ) (hE : E.Nonempty)
    (hbound : ∀ x ∈ E, |x| ≤ 1)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ |x-y|) :
    ∃ z ∈ E, ∃ R : ℝ, δ ≤ R ∧ R ≤ 2 ∧
      let F := E.filter fun x => |x-z| ≤ R
      let X := scalarZoom z R F
      X.Nonempty ∧ (R/2)^κ*(E.card : ℝ) ≤ (X.card : ℝ) ∧
      (∀ x ∈ X, |x| ≤ 1) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ/R ≤ |x-y|) ∧
      ∀ u r : ℝ, δ/R ≤ r → scalarBallMass X u r ≤ 2^κ*r^κ*(X.card : ℝ) := by
  classical
  obtain ⟨z,hz,R,hRδ,hR2,hF,hsize,hlocal⟩ :=
    scalar_maximal_density_interval hδ hδ1 hκ E hE hbound
  have hR : 0 < R := hδ.trans_le hRδ
  let F := E.filter fun x => |x-z| ≤ R
  let X := scalarZoom z R F
  have hcard : X.card = F.card := scalarZoom_card hR.ne' F
  refine ⟨z,hz,R,hRδ,hR2,Finset.image_nonempty.mpr hF,?_,?_,?_,?_⟩
  · change (R/2)^κ*(E.card : ℝ) ≤ (X.card : ℝ)
    rw [hcard]
    have hh := mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hR.le κ)
    have he : scalarBallMass E z R/R^κ*R^κ = (F.card : ℝ) := by
      change (F.card : ℝ)/R^κ*R^κ = _
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR κ).ne'
    rw [he] at hh
    calc
      _ = ((E.card : ℝ)/2^κ)*R^κ := by
        rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ _ := hh
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [abs_div,abs_of_pos hR]
    exact (div_le_one hR).2 (Finset.mem_filter.mp ha).2
  · exact scalarZoom_separated hR F (fun x hx y hy hxy =>
      hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  · intro u r hdr
    have hδr : δ ≤ R*r := by
      have hh := (div_le_iff₀ hR).1 hdr
      simpa only [mul_comm] using hh
    change scalarBallMass X u r ≤ _
    rw [show scalarBallMass X u r = scalarBallMass F (z+R*u) (R*r) from scalarZoom_ball_mass hR F u r]
    have hmono : scalarBallMass F (z+R*u) (R*r) ≤ scalarBallMass E (z+R*u) (R*r) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxF,hxB⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxF).1,hxB⟩
    have hh := hmono.trans (hlocal (z+R*u) (R*r) hδr)
    have hr : R*r/R = r := by field_simp
    rw [hr] at hh
    simpa only [X,scalarZoom_card hR.ne',scalarBallMass,F] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarDensityRadius
section
namespace OAI
namespace Falconer
 theorem scalar_density_radius_inequality {R θ K N m : ℝ}
    (hR : 0 < R) (hθ : 0 ≤ θ) (hK : 1 ≤ K) (hN : 0 < N)
    (hlower : N/(2:ℝ)^θ ≤ m/R^θ)
    (hupper : R ≤ 1 → m ≤ K*R^(2*θ)*N) :
    1 ≤ (2:ℝ)^θ*K*R^θ := by
  by_cases hR1 : R ≤ 1
  · have hp : 0 < R^θ := Real.rpow_pos_of_pos hR θ
    have htwo : 0 < (2:ℝ)^θ := by positivity
    have hl := (le_div_iff₀ hp).1 hlower
    have hl' := mul_le_mul_of_nonneg_left hl htwo.le
    have he : R^(2*θ) = (R^θ)^2 := by
      rw [show 2*θ = θ+θ by ring,Real.rpow_add hR,pow_two]
    have hu := hupper hR1
    rw [he] at hu
    have hu' := mul_le_mul_of_nonneg_left hu htwo.le
    have hlow : N*R^θ ≤ (2:ℝ)^θ*m := by
      have heq : (2:ℝ)^θ*(N/(2:ℝ)^θ*R^θ) = N*R^θ := by field_simp
      rwa [heq] at hl'
    have hh := hlow.trans hu'
    apply (mul_le_mul_iff_left₀ (mul_pos hN hp)).1
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
  · have hp : 1 ≤ R^θ := Real.one_le_rpow (le_of_not_ge hR1) hθ
    have ht : 1 ≤ (2:ℝ)^θ := Real.one_le_rpow (by norm_num) hθ
    have hh : 1 ≤ (2:ℝ)^θ*K := by nlinarith
    nlinarith
 theorem scalar_density_radius_lower {R θ K : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hK : 0 < K)
    (hbound : 1 ≤ (2:ℝ)^θ*K*R^θ) :
    (1/((2:ℝ)^θ*K))^(1/θ) ≤ R := by
  have hC : 0 < (2:ℝ)^θ*K := by positivity
  have hh : 1/((2:ℝ)^θ*K) ≤ R^θ := (div_le_iff₀ hC).2 (by nlinarith)
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1/((2:ℝ)^θ*K)) hh
    (by positivity : 0 ≤ 1/θ)
  have he : (R^θ)^(1/θ) = R := by
    rw [← Real.rpow_mul hR.le,mul_one_div_cancel hθ.ne',Real.rpow_one]
  rwa [he] at hp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGridFibers
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def scalarGridFiber (η z : ℝ) (E : Finset ℝ) (k : ℤ) : Finset ℝ :=
  E.filter fun x => ⌊(x-z)/η⌋ = k
 theorem scalarGridFiber_mono (η z : ℝ) {E F : Finset ℝ} (hEF : E ⊆ F) (k : ℤ) :
    scalarGridFiber η z E k ⊆ scalarGridFiber η z F k :=
  Finset.filter_subset_filter _ hEF
 theorem scalarGridFiber_small {η μ z : ℝ} (hη : 0 < η) (hημ : η ≤ μ)
    (E : Finset ℝ) (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → μ ≤ |x-y|) (k : ℤ) :
    (scalarGridFiber η z E k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxk⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hyk⟩ := Finset.mem_filter.mp hy
  by_contra hne
  have he := same_scalar_cell_dist_lt hη (hxk.trans hyk.symm)
  have hid : (x-z)-(y-z) = x-y := by ring
  rw [hid] at he
  exact (not_lt_of_ge ((hημ.trans (hsep x hx y hy hne)))) he
 theorem scalarGridFiber_double_subset (η z : ℝ) (E : Finset ℝ) (k : ℤ) :
    scalarGridFiber (2*η) z E k ⊆
      scalarGridFiber η z E (2*k) ∪ scalarGridFiber η z E (2*k+1) := by
  intro x hx
  obtain ⟨hx,hxk⟩ := Finset.mem_filter.mp hx
  have hid : (x-z)/(2*η) = ((x-z)/η)/2 := by ring
  rw [hid] at hxk
  have hf := Int.floor_div_natCast ((x-z)/η) 2
  norm_num only [Nat.cast_ofNat] at hf
  rw [hf] at hxk
  have he : ⌊(x-z)/η⌋ = 2*k ∨ ⌊(x-z)/η⌋ = 2*k+1 := by omega
  rcases he with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
 theorem scalarGridFiber_double_card (η z : ℝ) (E : Finset ℝ) (k : ℤ) :
    (scalarGridFiber (2*η) z E k).card ≤
      (scalarGridFiber η z E (2*k)).card+(scalarGridFiber η z E (2*k+1)).card :=
  (Finset.card_le_card (scalarGridFiber_double_subset η z E k)).trans (Finset.card_union_le _ _)
 theorem scalarGridFiber_wide {η z : ℝ} (hη : 2 < η) (E : Finset ℝ)
    (hE : ∀ x ∈ E, 0 ≤ x-z ∧ x-z ≤ 2) : scalarGridFiber η z E 0 = E := by
  apply Finset.filter_eq_self.mpr
  intro x hx
  have hη0 : 0 < η := by linarith
  apply Int.floor_eq_zero_iff.mpr
  exact ⟨div_nonneg (hE x hx).1 hη0.le,(div_lt_one hη0).2 ((hE x hx).2.trans_lt hη)⟩
 theorem scalar_grid_sum (η z : ℝ) (X : Finset ℝ) (f : ℤ → ℝ → ℝ) :
    (∑ k ∈ X.image (fun x => ⌊(x-z)/η⌋), ∑ x ∈ scalarGridFiber η z X k, f k x) =
      ∑ x ∈ X, f ⌊(x-z)/η⌋ x := by
  classical
  calc
    _ = ∑ k ∈ X.image (fun x => ⌊(x-z)/η⌋),
        ∑ x ∈ scalarGridFiber η z X k, f ⌊(x-z)/η⌋ x := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun x hx => Finset.mem_image_of_mem (fun x => ⌊(x-z)/η⌋) hx) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGridGrouping
section
namespace OAI
namespace Falconer
 theorem scalar_grid_grouping_of_small_cells {h z : ℝ} (hh : 0 < h)
    (E : Finset ℝ) (hE : ∀ x ∈ E, 0 ≤ x-z ∧ x-z ≤ 2)
    (M : ℕ) (hcard : 2*M ≤ E.card)
    (hsmall : ∀ k : ℤ, (scalarGridFiber h z E k).card < 2*M) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ,
      2*M ≤ (scalarGridFiber ((2:ℝ)^n*h) z E k).card ∧
      ∀ j : ℤ, (scalarGridFiber ((2:ℝ)^n*h) z E j).card ≤ 4*M := by
  classical
  let P := fun n : ℕ => ∃ k : ℤ, 2*M ≤ (scalarGridFiber ((2:ℝ)^n*h) z E k).card
  have hex : ∃ n, P n := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (Filter.eventually_gt_atTop (2/h))
    obtain ⟨n,hn⟩ := ht.exists
    have hw : 2 < (2:ℝ)^n*h := (div_lt_iff₀ hh).1 hn
    refine ⟨n,0,?_⟩
    rw [scalarGridFiber_wide hw E hE]
    exact hcard
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    obtain ⟨k,hk⟩ := hn
    rw [hnz,pow_zero,one_mul] at hk
    exact (not_lt_of_ge hk) (hsmall k)
  obtain ⟨k,hk⟩ := hn
  refine ⟨n,hn0,k,hk,?_⟩
  intro j
  have hprev : ¬ P (n-1) := Nat.find_min hex (by dsimp [n]; omega)
  have hsmall (q : ℤ) : (scalarGridFiber ((2:ℝ)^(n-1)*h) z E q).card < 2*M := by
    by_contra hq
    exact hprev ⟨q,le_of_not_gt hq⟩
  have he : (2:ℝ)^n*h = 2*((2:ℝ)^(n-1)*h) := by
    have hn_eq : n = (n-1)+1 := by omega
    conv_lhs => rw [hn_eq,pow_succ]
    ring
  rw [he]
  have hd := scalarGridFiber_double_card ((2:ℝ)^(n-1)*h) z E j
  have h1 := hsmall (2*j)
  have h2 := hsmall (2*j+1)
  omega
 theorem scalar_grid_grouping {h μ z : ℝ} (hh : 0 < h) (hhμ : h ≤ μ)
    (E : Finset ℝ) (hE : ∀ x ∈ E, 0 ≤ x-z ∧ x-z ≤ 2)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → μ ≤ |x-y|)
    (M : ℕ) (hM : 0 < M) (hcard : 2*M ≤ E.card) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ,
      2*M ≤ (scalarGridFiber ((2:ℝ)^n*h) z E k).card ∧
      ∀ j : ℤ, (scalarGridFiber ((2:ℝ)^n*h) z E j).card ≤ 4*M := by
  apply scalar_grid_grouping_of_small_cells hh E hE M hcard
  intro k
  have hs := scalarGridFiber_small (z := z) hh hhμ E hsep k
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPairGrouping
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem scalar_pair_grid_grouping {h μ z : ℝ} (hh : 0 < h) (hhμ : h ≤ μ)
    (X Y : Finset ℝ)
    (hXbound : ∀ x ∈ X, 0 ≤ x-z ∧ x-z ≤ 2)
    (hYbound : ∀ y ∈ Y, 0 ≤ y-z ∧ y-z ≤ 2)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → μ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → μ ≤ |x-y|)
    (M : ℕ) (hM : 2 ≤ M) (hcard : 2*M ≤ X.card) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ,
      (M ≤ (scalarGridFiber ((2:ℝ)^n*h) z X k).card ∨
       M ≤ (scalarGridFiber ((2:ℝ)^n*h) z Y k).card) ∧
      ∀ j : ℤ, (scalarGridFiber ((2:ℝ)^n*h) z X j).card ≤ 4*M ∧
        (scalarGridFiber ((2:ℝ)^n*h) z Y j).card ≤ 4*M := by
  have hEbound : ∀ x ∈ X ∪ Y, 0 ≤ x-z ∧ x-z ≤ 2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hXbound x hx
    · exact hYbound x hx
  have hEcard : 2*M ≤ (X ∪ Y).card := hcard.trans (Finset.card_le_card (Finset.subset_union_left))
  have hunion (η : ℝ) (k : ℤ) : scalarGridFiber η z (X ∪ Y) k =
      scalarGridFiber η z X k ∪ scalarGridFiber η z Y k := by
    exact Finset.filter_union _ _ _
  have hsmall (k : ℤ) : (scalarGridFiber h z (X ∪ Y) k).card < 2*M := by
    rw [hunion]
    have hu := Finset.card_union_le (scalarGridFiber h z X k) (scalarGridFiber h z Y k)
    have hx := scalarGridFiber_small (z := z) hh hhμ X hXsep k
    have hy := scalarGridFiber_small (z := z) hh hhμ Y hYsep k
    omega
  obtain ⟨n,hn,k,hk,hall⟩ := scalar_grid_grouping_of_small_cells hh (X ∪ Y) hEbound M hEcard hsmall
  refine ⟨n,hn,k,?_,?_⟩
  · rw [hunion] at hk
    have hu := Finset.card_union_le (scalarGridFiber ((2:ℝ)^n*h) z X k)
      (scalarGridFiber ((2:ℝ)^n*h) z Y k)
    omega
  · intro j
    constructor
    · exact (Finset.card_le_card (scalarGridFiber_mono _ _ Finset.subset_union_left _)).trans (hall j)
    · exact (Finset.card_le_card (scalarGridFiber_mono _ _ Finset.subset_union_right _)).trans (hall j)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDenseGroup
section
namespace OAI
namespace Falconer
 theorem scalar_pair_dense_group {μ r z : ℝ} (hμ : 0 < μ) (hr : 10*r ≤ μ)
    (X Y : Finset ℝ)
    (hXbound : ∀ x ∈ X, 0 ≤ x-z ∧ x-z ≤ 2)
    (hYbound : ∀ y ∈ Y, 0 ≤ y-z ∧ y-z ≤ 2)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → μ ≤ |x-y|)
    (hYsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → μ ≤ |x-y|)
    (M : ℕ) (hM : 2 ≤ M) (hcard : 2*M ≤ X.card) :
    ∃ η : ℝ, 0 < η ∧ 10*r ≤ η ∧ ∃ k : ℤ,
      (∀ j : ℤ, (scalarGridFiber η z X j).card ≤ 4*M ∧
        (scalarGridFiber η z Y j).card ≤ 4*M) ∧
      ((∃ F ⊆ scalarGridFiber η z X k, F.card = M) ∨
       (∃ F ⊆ scalarGridFiber η z Y k, F.card = M)) := by
  obtain ⟨n,hn,k,hk,hall⟩ := scalar_pair_grid_grouping (half_pos hμ) (by linarith : μ/2 ≤ μ)
    X Y hXbound hYbound hXsep hYsep M hM hcard
  have hp : (2:ℝ) ≤ (2:ℝ)^n := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ n by omega)
    simpa only [pow_one] using h
  have hη : μ ≤ (2:ℝ)^n*(μ/2) := by nlinarith
  refine ⟨(2:ℝ)^n*(μ/2),by positivity,hr.trans hη,k,hall,?_⟩
  rcases hk with hk | hk
  · exact Or.inl (Finset.exists_subset_card_eq hk)
  · exact Or.inr (Finset.exists_subset_card_eq hk)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterSums
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_cells_disjoint_of_centers {δ R c d : ℝ} (hδ : 0 < δ)
    (hR : δ ≤ R) (hcd : 5*R < |c-d|)
    (A B : Finset ℝ) (hA : ∀ x ∈ A, |x-c| ≤ 2*R)
    (hB : ∀ y ∈ B, |y-d| ≤ 2*R) :
    Disjoint (scalarCells δ A) (scalarCells δ B) := by
  apply Finset.disjoint_left.mpr
  intro k hkA hkB
  obtain ⟨x,hx,hxk⟩ := Finset.mem_image.mp hkA
  obtain ⟨y,hy,hyk⟩ := Finset.mem_image.mp hkB
  have hxy := same_scalar_cell_dist_lt hδ (hxk.trans hyk.symm)
  have ht : |c-d| ≤ |x-c|+|x-y|+|y-d| := by
    calc
      |c-d| = |(c-x)+(x-y)+(y-d)| := by congr 1; ring
      _ ≤ |c-x|+|x-y|+|y-d| := (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_sub_comm c x]
  have ha := hA x hx
  have hb := hB y hy
  linarith
 theorem scalar_cluster_sum_near {r b x y : ℝ} (hb : |b| ≤ 1)
    (A C : Finset ℝ) (hA : ∀ a ∈ A, |a-x| ≤ r)
    (hC : ∀ c ∈ C, |c-y| ≤ r) :
    ∀ z ∈ A+C.image (fun c => b*c), |z-(x+b*y)| ≤ 2*r := by
  intro z hz
  obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
  calc
    |(a+b*c)-(x+b*y)| = |(a-x)+b*(c-y)| := by congr 1; ring
    _ ≤ |a-x|+|b*(c-y)| := abs_add_le _ _
    _ = |a-x|+|b| * |c-y| := by rw [abs_mul]
    _ ≤ r+1*r := add_le_add (hA a ha) (mul_le_mul hb (hC c hc) (abs_nonneg _) (by norm_num))
    _ = 2*r := by ring
 theorem scalar_cluster_sums_cells {δ r b : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (B X Y : Finset ℝ) (hbB : b ∈ B) (hb : |b| ≤ 1)
    (hgood : b ∉ scalarBadClusterCoefficients B X Y (5*r))
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    (∑ p ∈ X ×ˢ Y, (scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card) ≤
      (scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  let W := fun p : ℝ × ℝ => scalarCells δ (U p.1+(V p.2).image (fun c => b*c))
  have hdis : ((X ×ˢ Y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)).PairwiseDisjoint W := by
    intro p hp q hq hpq
    have hc : 5*r < |(p.1+b*p.2)-(q.1+b*q.2)| := by
      by_contra hn
      apply hgood
      exact Finset.mem_filter.mpr ⟨hbB,p,hp,q,hq,hpq,le_of_not_gt hn⟩
    exact scalar_cells_disjoint_of_centers hδ hr hc _ _
      (scalar_cluster_sum_near hb _ _
        (hU p.1 (Finset.mem_product.mp hp).1) (hV p.2 (Finset.mem_product.mp hp).2))
      (scalar_cluster_sum_near hb _ _
        (hU q.1 (Finset.mem_product.mp hq).1) (hV q.2 (Finset.mem_product.mp hq).2))
  have hsub : (X ×ˢ Y).biUnion W ⊆
      scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c)) := by
    intro k hk
    obtain ⟨p,hp,hkp⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hkp
    obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨a+b*c,Finset.add_mem_add ?_ ?_,rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨p.1,(Finset.mem_product.mp hp).1,ha⟩
    · exact Finset.mem_image.mpr ⟨c,Finset.mem_biUnion.mpr
        ⟨p.2,(Finset.mem_product.mp hp).2,hc⟩,rfl⟩
  exact (Finset.card_biUnion hdis).symm.trans_le (Finset.card_le_card hsub)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarCorrelatedWeights
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem finite_correlated_product_mean {ι β : Type*} (I : Finset ι) (B : Finset β)
    (hB : B.Nonempty) (w : ι → β → ℝ) (ell : ι → ℝ)
    (hw : ∀ i ∈ I, ∀ b ∈ B, 0 < w i b)
    (hlog : ∀ i ∈ I, (B.card : ℝ)*ell i ≤ ∑ b ∈ B, Real.log (w i b)) :
    Real.exp (∑ i ∈ I, ell i) ≤
      (∑ b ∈ B, ∏ i ∈ I, w i b)/(B.card : ℝ) := by
  classical
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hp : ∀ b ∈ B, 0 < ∏ i ∈ I, w i b := fun b hb => Finset.prod_pos (fun i hi => hw i hi b hb)
  have hs : (B.card : ℝ)*(∑ i ∈ I, ell i) ≤
      ∑ b ∈ B, Real.log (∏ i ∈ I, w i b) := by
    calc
      _ = ∑ i ∈ I, (B.card : ℝ)*ell i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ I, ∑ b ∈ B, Real.log (w i b) := Finset.sum_le_sum hlog
      _ = ∑ b ∈ B, ∑ i ∈ I, Real.log (w i b) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun b hb => (Real.log_prod (fun i hi => (hw i hi b hb).ne')).symm)
  have he : (∑ i ∈ I, ell i) ≤
      (∑ b ∈ B, Real.log (∏ i ∈ I, w i b))/(B.card : ℝ) := by
    apply (le_div_iff₀ hn).2
    simpa only [mul_comm] using hs
  have hweight : ∑ _b ∈ B, 1/(B.card : ℝ) = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel hn.ne'
  have hj := convexOn_exp.map_sum_le
    (fun _b (_hb : _b ∈ B) => (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hn.le))
    hweight (fun b (_hb : b ∈ B) => Set.mem_univ (Real.log (∏ i ∈ I, w i b)))
  have hsumlog : (∑ b ∈ B, (1/(B.card : ℝ))*Real.log (∏ i ∈ I, w i b)) =
      (∑ b ∈ B, Real.log (∏ i ∈ I, w i b))/(B.card : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  simp only [smul_eq_mul] at hj
  rw [hsumlog] at hj
  have hexp : (∑ b ∈ B, (1/(B.card : ℝ))*Real.exp (Real.log (∏ i ∈ I, w i b))) =
      (∑ b ∈ B, ∏ i ∈ I, w i b)/(B.card : ℝ) := by
    calc
      _ = ∑ b ∈ B, (1/(B.card : ℝ))*(∏ i ∈ I, w i b) :=
        Finset.sum_congr rfl (fun b hb => by rw [Real.exp_log (hp b hb)])
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hexp] at hj
  exact (Real.exp_le_exp.mpr he).trans hj
public noncomputable def scalarCollisionWeight {β : Type*} (L : ℝ) (G : Finset β) (b : β) : ℝ :=
  if b ∈ G then L⁻¹ else 1
 theorem scalarCollisionWeight_pos {β : Type*} {L : ℝ} (hL : 0 < L) (G : Finset β) (b : β) :
    0 < scalarCollisionWeight L G b := by
  unfold scalarCollisionWeight
  split_ifs <;> positivity
 theorem scalarCollisionWeight_log_sum {β : Type*} (B G : Finset β) (hGB : G ⊆ B) (L : ℝ) :
    (∑ b ∈ B, Real.log (scalarCollisionWeight L G b)) = -(G.card : ℝ)*Real.log L := by
  classical
  have hf : B.filter (fun b => b ∈ G) = G := by ext b; simp only [Finset.mem_filter]; exact ⟨And.right,fun hb => ⟨hGB hb,hb⟩⟩
  calc
    _ = ∑ b ∈ B, if b ∈ G then -Real.log L else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hbg : b ∈ G <;> simp [scalarCollisionWeight,hbg,Real.log_inv]
    _ = ∑ _b ∈ B.filter (fun b => b ∈ G), -Real.log L := (Finset.sum_filter _ _).symm
    _ = _ := by rw [hf]; simp
 theorem scalarCollisionWeight_log_bound {β : Type*} (B G : Finset β)
    (hGB : G ⊆ B) {L p : ℝ} (hL : 1 ≤ L) (hcard : (G.card : ℝ) ≤ p*(B.card : ℝ)) :
    (B.card : ℝ)*(-p*Real.log L) ≤
      ∑ b ∈ B, Real.log (scalarCollisionWeight L G b) := by
  rw [scalarCollisionWeight_log_sum B G hGB]
  have h := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hL)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClusterWeights
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_cluster_one_column {δ r μ b : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) (hgap : 5*r < μ) (hb : |b| ≤ 1)
    (X Y : Finset ℝ) (y : ℝ) (hy : y ∈ Y)
    (hX : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → μ ≤ |x-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ c ∈ V y, |c-y| ≤ r) :
    (∑ x ∈ X, (scalarCells δ (U x+(V y).image (fun c => b*c))).card) ≤
      (scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  have hg : b ∉ scalarBadClusterCoefficients {b} X {y} (5*r) := by
    intro hbad
    obtain ⟨_,p,hp,q,hq,hpq,he⟩ := Finset.mem_filter.mp hbad
    obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hp
    obtain ⟨hqx,hqy⟩ := Finset.mem_product.mp hq
    have hpy' : p.2 = y := Finset.mem_singleton.mp hpy
    have hqy' : q.2 = y := Finset.mem_singleton.mp hqy
    have hx : p.1 ≠ q.1 := by intro heq; exact hpq (Prod.ext heq (hpy'.trans hqy'.symm))
    have hh := hX p.1 hpx q.1 hqx hx
    have hid : (p.1+b*p.2)-(q.1+b*q.2) = p.1-q.1 := by rw [hpy',hqy']; ring
    rw [hid] at he
    linarith
  have hs := scalar_cluster_sums_cells hδ hr {b} X {y} (Finset.mem_singleton_self b)
    hb hg U V hU (fun z hz => by simpa only [Finset.mem_singleton.mp hz] using hV)
  simp only [Finset.sum_product,Finset.sum_singleton,Finset.singleton_biUnion] at hs
  apply hs.trans
  apply Finset.card_le_card
  apply Finset.image_subset_image
  apply Finset.add_subset_add (Finset.Subset.refl _)
  apply Finset.image_subset_image
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨y,hy,hc⟩
 theorem scalar_cluster_fallback {δ r μ b : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) (hgap : 5*r < μ) (hb : |b| ≤ 1)
    (X Y : Finset ℝ)
    (hX : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → μ ≤ |x-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    (∑ p ∈ X ×ˢ Y, (scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card) ≤
      Y.card*(scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  rw [Finset.sum_product,Finset.sum_comm]
  calc
    _ ≤ ∑ _y ∈ Y, (scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card :=
      Finset.sum_le_sum (fun y hy => scalar_cluster_one_column hδ hr hgap hb X Y y hy hX U V hU (hV y hy))
    _ = _ := by simp
 theorem scalar_cluster_weighted_cells {δ r μ b : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) (hgap : 5*r < μ) (hb : |b| ≤ 1)
    (B X Y : Finset ℝ) (hbB : b ∈ B) (hY : Y.Nonempty)
    (hX : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → μ ≤ |x-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    scalarCollisionWeight (Y.card : ℝ) (scalarBadClusterCoefficients B X Y (5*r)) b *
      (∑ p ∈ X ×ˢ Y, ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
      ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
  by_cases hg : b ∈ scalarBadClusterCoefficients B X Y (5*r)
  · simp only [scalarCollisionWeight,if_pos hg]
    have hs : (∑ p ∈ X ×ˢ Y, ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
        (Y.card : ℝ)*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
      exact_mod_cast scalar_cluster_fallback hδ hr hgap hb X Y hX U V hU hV
    have hn : 0 < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
    calc
      _ ≤ (Y.card : ℝ)⁻¹*((Y.card : ℝ)*
          ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  · simp only [scalarCollisionWeight,if_neg hg,one_mul]
    exact_mod_cast scalar_cluster_sums_cells hδ hr B X Y hbB hb hg U V hU hV
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGroupGeometry
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem scalar_group_index_near {η δ r b x y u v z w : ℝ} {j k q : ℤ}
    (hη : 0 < η) (hδ : 0 < δ) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : ⌊(x-z)/η⌋ = k) (hy : ⌊(y-w)/η⌋ = j)
    (hu : |u-x| ≤ r) (hv : |v-y| ≤ r)
    (hq : ⌊(u+b*v)/δ⌋ = q) :
    k ∈ Finset.Icc (⌊((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η⌋-4)
      (⌊((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η⌋+4) := by
  have hx0 := Int.floor_le ((x-z)/η)
  have hx1 := Int.lt_floor_add_one ((x-z)/η)
  have hy0 := Int.floor_le ((y-w)/η)
  have hy1 := Int.lt_floor_add_one ((y-w)/η)
  rw [hx] at hx0 hx1
  rw [hy] at hy0 hy1
  have hxlo : (k:ℝ)*η ≤ x-z := (le_div_iff₀ hη).1 hx0
  have hxhi : x-z < ((k:ℝ)+1)*η := (div_lt_iff₀ hη).1 hx1
  have hylo : (j:ℝ)*η ≤ y-w := (le_div_iff₀ hη).1 hy0
  have hyhi : y-w < ((j:ℝ)+1)*η := (div_lt_iff₀ hη).1 hy1
  have hyres0 : 0 ≤ y-(w+(j:ℝ)*η) := by linarith
  have hyres1 : y-(w+(j:ℝ)*η) ≤ η := by linarith
  have hbys := mul_le_mul hb1 hyres1 hyres0 (by norm_num : (0:ℝ) ≤ 1)
  have hby0 := mul_nonneg hb0 hyres0
  rw [abs_le] at hu hv
  have hbvr := mul_le_mul_of_nonneg_left hv.2 hb0
  have hbvl := mul_le_mul_of_nonneg_left hv.1 hb0
  have hbr := mul_le_mul_of_nonneg_right hb1 (hδ.le.trans hδr)
  have hq0 := Int.floor_le ((u+b*v)/δ)
  have hq1 := Int.lt_floor_add_one ((u+b*v)/δ)
  rw [hq] at hq0 hq1
  have hqlo : (q:ℝ)*δ ≤ u+b*v := (le_div_iff₀ hδ).1 hq0
  have hqhi : u+b*v < ((q:ℝ)+1)*δ := (div_lt_iff₀ hδ).1 hq1
  let t : ℝ := ((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η
  have ht : t*η = (q:ℝ)*δ-z-b*(w+(j:ℝ)*η) := by
    dsimp [t]; field_simp
  have hl := Int.floor_le t
  have hh := Int.lt_floor_add_one t
  have hfl := mul_le_mul_of_nonneg_right hl hη.le
  have hfh := mul_lt_mul_of_pos_right hh hη
  have hkl : (⌊t⌋:ℝ)-4 ≤ (k:ℝ) := by
    apply (mul_le_mul_iff_right₀ hη).1
    nlinarith
  have hku : (k:ℝ) ≤ (⌊t⌋:ℝ)+4 := by
    apply (mul_le_mul_iff_right₀ hη).1
    nlinarith
  apply Finset.mem_Icc.mpr
  dsimp only [t] at hkl hku
  constructor
  · exact_mod_cast hkl
  · exact_mod_cast hku
 theorem finite_family_sum_card_le {α β : Type*} (I : Finset α) (Z : Finset β)
    (G : α → Finset β) (C : ℕ)
    (hsub : ∀ i ∈ I, G i ⊆ Z)
    (hmul : ∀ z ∈ Z, (I.filter fun i => z ∈ G i).card ≤ C) :
    (∑ i ∈ I, (G i).card) ≤ C*Z.card := by
  classical
  have he : (∑ i ∈ I, (G i).card) =
      ∑ z ∈ Z, (I.filter fun i => z ∈ G i).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := I) (t := Z) (fun i z => z ∈ G i)
    have hf (i : α) (hi : i ∈ I) : Z.bipartiteAbove (fun i z => z ∈ G i) i = G i := by
      ext z; simp only [Finset.mem_bipartiteAbove]; exact ⟨And.right,fun hz => ⟨hsub i hi hz,hz⟩⟩
    calc
      _ = ∑ i ∈ I, (Z.bipartiteAbove (fun i z => z ∈ G i) i).card :=
        Finset.sum_congr rfl (fun i hi => by rw [hf i hi])
      _ = _ := h
  rw [he]
  exact (Finset.sum_le_sum hmul).trans_eq (by simp [Nat.mul_comm])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupOverlap
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_group_projection_overlap {δ r η b z w : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (X Y : Finset ℝ) (j : ℤ) (hYgrid : ∀ y ∈ Y, ⌊(y-w)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r) (I : Finset ℤ) :
    (∑ k ∈ I, (scalarCells δ
      (((scalarGridFiber η z X k).biUnion U)+(Y.biUnion V).image (fun c => b*c))).card) ≤
      9*(scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  let G := fun k : ℤ => scalarCells δ
    (((scalarGridFiber η z X k).biUnion U)+(Y.biUnion V).image (fun c => b*c))
  let Z := scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))
  have hsub : ∀ k ∈ I, G k ⊆ Z := by
    intro k _ q hq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨x,hx,hax⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_image.mpr ⟨a+c,Finset.add_mem_add ?_ hc,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x,(Finset.mem_filter.mp hx).1,hax⟩
  apply finite_family_sum_card_le I Z G 9 hsub
  intro q _hq
  let l : ℤ := ⌊((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η⌋
  have hcontain : I.filter (fun k => q ∈ G k) ⊆ Finset.Icc (l-4) (l+4) := by
    intro k hk
    obtain ⟨_,hqk⟩ := Finset.mem_filter.mp hk
    obtain ⟨s,hs,hsq⟩ := Finset.mem_image.mp hqk
    obtain ⟨a,ha,bc,hbc,hs⟩ := Finset.mem_add.mp hs
    obtain ⟨c,hc,hbc⟩ := Finset.mem_image.mp hbc
    obtain ⟨x,hx,hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨y,hy,hcy⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hx,hxk⟩ := Finset.mem_filter.mp hx
    have hsum : s = a+b*c := by rw [← hbc] at hs; exact hs.symm
    have hqeq : ⌊(a+b*c)/δ⌋ = q := by rw [← hsum]; exact hsq
    exact scalar_group_index_near hη hδ hδr hrη hb0 hb1 hxk
      (hYgrid y hy) (hU x hx a hax) (hV y hy c hcy) hqeq
  have hi : (Finset.Icc (l-4) (l+4)).card = 9 := by
    rw [Int.card_Icc]
    have he : l+4+1-(l-4) = (9:ℤ) := by omega
    rw [he]; rfl
  simpa only [G] using (Finset.card_le_card hcontain).trans_eq hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupedWeights
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_grouped_weighted_cells {δ r μ η b z w : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hgap : 5*r < μ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (B X Y : Finset ℝ) (hbB : b ∈ B) (hYne : Y.Nonempty)
    (j : ℤ) (hYgrid : ∀ y ∈ Y, ⌊(y-w)/η⌋ = j)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r) :
    (∑ p ∈ X ×ˢ Y,
      scalarCollisionWeight (Y.card : ℝ)
        (scalarBadClusterCoefficients B (scalarGridFiber η z X ⌊(p.1-z)/η⌋) Y (5*r)) b *
        ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
      9*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
  let I := X.image (fun x => ⌊(x-z)/η⌋)
  let G := fun k => scalarGridFiber η z X k
  let W := fun k => scalarCollisionWeight (Y.card : ℝ) (scalarBadClusterCoefficients B (G k) Y (5*r)) b
  let Q := fun x y => ((scalarCells δ (U x+(V y).image (fun c => b*c))).card : ℝ)
  have hb : |b| ≤ 1 := by rwa [abs_of_nonneg hb0]
  have hk (k : ℤ) : W k*(∑ p ∈ G k ×ˢ Y, Q p.1 p.2) ≤
      ((scalarCells δ (((G k).biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
    exact scalar_cluster_weighted_cells hδ hδr hgap hb B (G k) Y hbB hYne
      (fun x hx x' hx' hne => hXsep x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1 hne)
      U V (fun x hx => hU x (Finset.mem_filter.mp hx).1) hV
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ I) => hk k)
  have he : (∑ k ∈ I, W k*(∑ p ∈ G k ×ˢ Y, Q p.1 p.2)) =
      ∑ p ∈ X ×ˢ Y, W ⌊(p.1-z)/η⌋*Q p.1 p.2 := by
    simp only [Finset.sum_product,Finset.mul_sum]
    exact scalar_grid_sum η z X (fun k x => ∑ y ∈ Y, W k*Q x y)
  rw [he] at hs
  have ho : (∑ k ∈ I, ((scalarCells δ (((G k).biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) ≤
      9*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
    exact_mod_cast scalar_group_projection_overlap hδ hη hδr hrη hb0 hb1 X Y j hYgrid U V hU hV I
  exact hs.trans ho
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarLogAverages
section
namespace OAI
namespace Falconer
public noncomputable def scalarAverage {β : Type*} (B : Finset β) (f : β → ℝ) : ℝ :=
  (∑ b ∈ B, f b)/(B.card : ℝ)
 theorem scalarAverage_mono {β : Type*} (B : Finset β) {f g : β → ℝ}
    (h : ∀ b ∈ B, f b ≤ g b) : scalarAverage B f ≤ scalarAverage B g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)
 theorem scalarAverage_const {β : Type*} (B : Finset β) (hB : B.Nonempty) (c : ℝ) :
    scalarAverage B (fun _ => c) = c := by
  have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  simp only [scalarAverage,Finset.sum_const,nsmul_eq_mul]
  field_simp
 theorem scalarAverage_add {β : Type*} (B : Finset β) (f g : β → ℝ) :
    scalarAverage B (fun b => f b+g b) = scalarAverage B f+scalarAverage B g := by
  simp only [scalarAverage,Finset.sum_add_distrib,add_div]
 theorem scalarAverage_sum {ι β : Type*} (I : Finset ι) (B : Finset β) (f : ι → β → ℝ) :
    scalarAverage B (fun b => ∑ i ∈ I, f i b) = ∑ i ∈ I, scalarAverage B (f i) := by
  simp only [scalarAverage,← Finset.sum_div]
  rw [Finset.sum_comm]
 theorem scalar_log_sum_ge {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ I, 0 < f i) :
    Real.log (I.card : ℝ)+scalarAverage I (fun i => Real.log (f i)) ≤
      Real.log (∑ i ∈ I, f i) := by
  have hn : 0 < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hw : ∑ _i ∈ I, 1/(I.card : ℝ) = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel hn.ne'
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _i (_hi : _i ∈ I) => (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hn.le))
    hw hf
  have hsum (g : ι → ℝ) : (∑ i ∈ I, (1/(I.card : ℝ))*g i) = scalarAverage I g := by
    rw [← Finset.mul_sum]
    unfold scalarAverage
    ring
  simp only [smul_eq_mul] at hj
  rw [hsum,hsum] at hj
  have hs : 0 < ∑ i ∈ I, f i := Finset.sum_pos hf hI
  have he : Real.log (scalarAverage I f) = Real.log (∑ i ∈ I, f i)-Real.log (I.card : ℝ) := by
    exact Real.log_div hs.ne' hn.ne'
  rw [he] at hj
  linarith
 theorem scalar_average_log_sum_ge {ι β : Type*} (I : Finset ι) (B : Finset β)
    (hI : I.Nonempty) (hB : B.Nonempty) (f : ι → β → ℝ)
    (hf : ∀ i ∈ I, ∀ b ∈ B, 0 < f i b) {a : ℝ}
    (ha : ∀ i ∈ I, a ≤ scalarAverage B (fun b => Real.log (f i b))) :
    Real.log (I.card : ℝ)+a ≤ scalarAverage B (fun b => Real.log (∑ i ∈ I, f i b)) := by
  have hj := scalarAverage_mono B (fun b hb =>
    scalar_log_sum_ge I hI (fun i => f i b) (fun i hi => hf i hi b hb))
  rw [scalarAverage_add,scalarAverage_const B hB] at hj
  have he : scalarAverage B (fun b => scalarAverage I (fun i => Real.log (f i b))) =
      scalarAverage I (fun i => scalarAverage B (fun b => Real.log (f i b))) := by
    unfold scalarAverage
    rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_comm]
    ring
  rw [he] at hj
  have hl := scalarAverage_mono I (fun i hi => ha i hi)
  rw [scalarAverage_const I hI] at hl
  linarith
 theorem scalar_average_weighted_branch {ι β : Type*} (I : Finset ι) (B : Finset β)
    (hI : I.Nonempty) (hB : B.Nonempty)
    (f : ι → β → ℝ) (w q : β → ℝ)
    (hf : ∀ i ∈ I, ∀ b ∈ B, 0 < f i b) (hw : ∀ b ∈ B, 0 < w b)
    (hstep : ∀ b ∈ B, w b*(∑ i ∈ I, f i b) ≤ q b)
    {a ell : ℝ} (ha : ∀ i ∈ I, a ≤ scalarAverage B (fun b => Real.log (f i b)))
    (hell : ell ≤ scalarAverage B (fun b => Real.log (w b))) :
    ell+Real.log (I.card : ℝ)+a ≤ scalarAverage B (fun b => Real.log (q b)) := by
  have hs := scalar_average_log_sum_ge I B hI hB f hf ha
  have hl := scalarAverage_mono B (fun b hb =>
    Real.log_le_log (mul_pos (hw b hb) (Finset.sum_pos (fun i hi => hf i hi b hb) hI)) (hstep b hb))
  have he : scalarAverage B (fun b => Real.log (w b*(∑ i ∈ I, f i b))) =
      scalarAverage B (fun b => Real.log (w b))+
        scalarAverage B (fun b => Real.log (∑ i ∈ I, f i b)) := by
    calc
      _ = scalarAverage B (fun b => Real.log (w b)+Real.log (∑ i ∈ I, f i b)) := by
        unfold scalarAverage
        congr 1
        exact Finset.sum_congr rfl (fun b hb => Real.log_mul (hw b hb).ne'
          (Finset.sum_pos (fun i hi => hf i hi b hb) hI).ne')
      _ = _ := scalarAverage_add B _ _
  rw [he] at hl
  linarith
 theorem scalar_average_weighted_children {ι β : Type*} (I : Finset ι) (B : Finset β)
    (hI : I.Nonempty) (hB : B.Nonempty) (f w : ι → β → ℝ) (q : β → ℝ)
    (hf : ∀ i ∈ I, ∀ b ∈ B, 0 < f i b)
    (hw : ∀ i ∈ I, ∀ b ∈ B, 0 < w i b)
    (hstep : ∀ b ∈ B, (∑ i ∈ I, w i b*f i b) ≤ q b)
    {a ell : ℝ} (ha : ∀ i ∈ I, a ≤ scalarAverage B (fun b => Real.log (f i b)))
    (hell : ∀ i ∈ I, ell ≤ scalarAverage B (fun b => Real.log (w i b))) :
    Real.log (I.card : ℝ)+ell+a ≤ scalarAverage B (fun b => Real.log (q b)) := by
  have ht : ∀ i ∈ I, ell+a ≤ scalarAverage B (fun b => Real.log (w i b*f i b)) := by
    intro i hi
    have he : scalarAverage B (fun b => Real.log (w i b*f i b)) =
        scalarAverage B (fun b => Real.log (w i b))+scalarAverage B (fun b => Real.log (f i b)) := by
      calc
        _ = scalarAverage B (fun b => Real.log (w i b)+Real.log (f i b)) := by
          unfold scalarAverage
          congr 1
          exact Finset.sum_congr rfl (fun b hb => Real.log_mul (hw i hi b hb).ne' (hf i hi b hb).ne')
        _ = _ := scalarAverage_add B _ _
    rw [he]
    exact add_le_add (hell i hi) (ha i hi)
  have hs := scalar_average_log_sum_ge I B hI hB (fun i b => w i b*f i b)
    (fun i hi b hb => mul_pos (hw i hi b hb) (hf i hi b hb)) ht
  have hq := scalarAverage_mono B (fun b hb => Real.log_le_log
    (Finset.sum_pos (fun i hi => mul_pos (hw i hi b hb) (hf i hi b hb)) hI) (hstep b hb))
  linarith
 theorem scalar_exp_average_log_le {β : Type*} (B : Finset β) (hB : B.Nonempty)
    (q : β → ℝ) (hq : ∀ b ∈ B, 0 < q b) :
    Real.exp (scalarAverage B (fun b => Real.log (q b))) ≤ scalarAverage B q := by
  have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  have he : (B.card : ℝ)*scalarAverage B (fun b => Real.log (q b)) =
      ∑ b ∈ B, Real.log (q b) := by
    unfold scalarAverage
    field_simp
  have hh := finite_correlated_product_mean ({0} : Finset ℕ) B hB
    (fun _ b => q b) (fun _ => scalarAverage B (fun b => Real.log (q b)))
    (fun _ _ b hb => hq b hb) (fun _ _ => le_of_eq he)
  simpa only [Finset.sum_singleton,Finset.prod_singleton,scalarAverage] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarTreeAmplification
section
namespace OAI
namespace Falconer
 theorem scalar_tree_log_growth {α β : Type*} (N : ℕ)
    (B : Finset β) (hB : B.Nonempty) (nodes : ℕ → Finset α)
    (children : ℕ → α → Finset α) (m : ℕ → ℕ) (ell : ℕ → ℝ)
    (q : ℕ → α → β → ℝ) (w : ℕ → α → β → ℝ)
    (hq : ∀ n ≤ N, ∀ x ∈ nodes n, ∀ b ∈ B, 0 < q n x b)
    (hleaf : ∀ x ∈ nodes 0, ∀ b ∈ B, 1 ≤ q 0 x b)
    (hchildren : ∀ n < N, ∀ x ∈ nodes (n+1), children n x ⊆ nodes n)
    (hchildne : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).Nonempty)
    (hcard : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).card = m n)
    (hw : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ b ∈ B, 0 < w n x b)
    (hwlog : ∀ n < N, ∀ x ∈ nodes (n+1),
      ell n ≤ scalarAverage B (fun b => Real.log (w n x b)))
    (hstep : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ b ∈ B,
      w n x b*(∑ y ∈ children n x, q n y b) ≤ q (n+1) x b) :
    ∀ n ≤ N, ∀ x ∈ nodes n,
      (∑ j ∈ Finset.range n, (ell j+Real.log (m j : ℝ))) ≤
        scalarAverage B (fun b => Real.log (q n x b)) := by
  intro n hn
  induction n with
  | zero =>
    intro x hx
    simp only [Finset.range_zero,Finset.sum_empty]
    have hh := scalarAverage_mono B (fun b hb => Real.log_nonneg (hleaf x hx b hb))
    rw [scalarAverage_const B hB 0] at hh
    exact hh
  | succ n ih =>
    intro x hx
    have hnN : n < N := by omega
    have hh := scalar_average_weighted_branch (children n x) B
      (hchildne n hnN x hx) hB (q n) (w n x) (q (n+1) x)
      (fun y hy b hb => hq n (by omega) y (hchildren n hnN x hx hy) b hb)
      (hw n hnN x hx) (hstep n hnN x hx)
      (fun y hy => ih (by omega) y (hchildren n hnN x hx hy)) (hwlog n hnN x hx)
    rw [hcard n hnN x hx] at hh
    rw [Finset.sum_range_succ]
    linarith
 theorem scalar_tree_average_growth {α β : Type*} (N : ℕ)
    (B : Finset β) (hB : B.Nonempty) (nodes : ℕ → Finset α)
    (children : ℕ → α → Finset α) (m : ℕ → ℕ) (ell : ℕ → ℝ)
    (q : ℕ → α → β → ℝ) (w : ℕ → α → β → ℝ)
    (hq : ∀ n ≤ N, ∀ x ∈ nodes n, ∀ b ∈ B, 0 < q n x b)
    (hleaf : ∀ x ∈ nodes 0, ∀ b ∈ B, 1 ≤ q 0 x b)
    (hchildren : ∀ n < N, ∀ x ∈ nodes (n+1), children n x ⊆ nodes n)
    (hchildne : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).Nonempty)
    (hcard : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).card = m n)
    (hw : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ b ∈ B, 0 < w n x b)
    (hwlog : ∀ n < N, ∀ x ∈ nodes (n+1),
      ell n ≤ scalarAverage B (fun b => Real.log (w n x b)))
    (hstep : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ b ∈ B,
      w n x b*(∑ y ∈ children n x, q n y b) ≤ q (n+1) x b)
    (x : α) (hx : x ∈ nodes N) :
    Real.exp (∑ j ∈ Finset.range N, (ell j+Real.log (m j : ℝ))) ≤
      scalarAverage B (q N x) := by
  have h := scalar_tree_log_growth N B hB nodes children m ell q w hq hleaf
    hchildren hchildne hcard hw hwlog hstep N le_rfl x hx
  exact (Real.exp_le_exp.mpr h).trans (scalar_exp_average_log_le B hB (q N x) (hq N le_rfl x hx))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPorousLevel
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_sum_cells_pos {δ b : ℝ} (A C : Finset ℝ)
    (hA : A.Nonempty) (hC : C.Nonempty) :
    0 < ((scalarCells δ (A+C.image (fun c => b*c))).card : ℝ) := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨c,hc⟩ := hC
  have hh : (scalarCells δ (A+C.image (fun c => b*c))).Nonempty :=
    ⟨⌊(a+b*c)/δ⌋,Finset.mem_image.mpr
      ⟨a+b*c,Finset.add_mem_add ha (Finset.mem_image.mpr ⟨c,hc,rfl⟩),rfl⟩⟩
  exact_mod_cast hh.card_pos
 theorem scalar_porous_level_log_gain {δ r μ K κ a : ℝ}
    (hδ : 0 < δ) (hr : δ ≤ r) (hμ : 0 < μ) (hgap : 5*r < μ)
    (hK : 0 ≤ K) (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hBbound : ∀ b ∈ B, |b| ≤ 1)
    (hX : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → μ ≤ |x-z|)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → μ ≤ |y-z|)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 →
      scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ z ∈ U x, |z-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ z ∈ V y, |z-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y,
      a ≤ scalarAverage B (fun b => Real.log
        ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log ((X.card : ℝ)*(Y.card : ℝ))+a-
      (((X.card : ℝ)*(Y.card : ℝ))^2*K*(5*r/μ)^κ)*Real.log (Y.card : ℝ) ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  classical
  have hr0 : 0 ≤ r := hδ.le.trans hr
  let G := scalarBadClusterCoefficients B X Y (5*r)
  let p : ℝ := ((X.card : ℝ)*(Y.card : ℝ))^2*K*(5*r/μ)^κ
  let w := scalarCollisionWeight (Y.card : ℝ) G
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hYn : 1 ≤ (Y.card : ℝ) := by exact_mod_cast hYne.card_pos
  have hgb : G ⊆ B := Finset.filter_subset _ _
  have hgc : (G.card : ℝ) ≤ p*(B.card : ℝ) := by
    have hh := scalar_bad_cluster_card hμ (by positivity : 0 ≤ 5*r) hgap hK
      hscale hscale1 B X Y hX hY hball
    convert hh using 1
    dsimp [p]
    ring
  have hell : -p*Real.log (Y.card : ℝ) ≤ scalarAverage B (fun b => Real.log (w b)) := by
    have hh := scalarCollisionWeight_log_bound B G hgb hYn hgc
    apply (le_div_iff₀ hn).2
    change (-p*Real.log (Y.card : ℝ))*(B.card : ℝ) ≤ _
    simpa only [mul_comm] using hh
  have hs := scalar_average_weighted_branch (X ×ˢ Y) B (hXne.product hYne) hB
    (fun p b => ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))
    w (fun b => ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ))
    (fun p hp b _ => scalar_sum_cells_pos _ _ (hUne p.1 (Finset.mem_product.mp hp).1)
      (hVne p.2 (Finset.mem_product.mp hp).2))
    (fun b _ => scalarCollisionWeight_pos (by linarith : 0 < (Y.card : ℝ)) G b)
    (fun b hb => scalar_cluster_weighted_cells hδ hr hgap (hBbound b hb)
      B X Y hb hYne hX U V hU hV) hchild hell
  rw [Finset.card_product,Nat.cast_mul] at hs
  dsimp [p] at hs
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupedGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_grouped_log_gain {δ r μ η z w K κ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hμ : 0 < μ) (hgap : 5*r < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBb : ∀ b ∈ B, 0 ≤ b ∧ b ≤ 1)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 →
      scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (L : ℕ) (hoccupancy : ∀ k : ℤ, (scalarGridFiber η z X k).card ≤ L)
    (j : ℤ) (hYgrid : ∀ y ∈ Y, ⌊(y-w)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y, a ≤ scalarAverage B (fun b => Real.log
      ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log ((X.card : ℝ)*(Y.card : ℝ))+a-Real.log 9-
      (((L:ℝ)*(Y.card : ℝ))^2*K*(5*r/μ)^κ)*Real.log (Y.card : ℝ) ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  classical
  let G := fun p : ℝ × ℝ => scalarBadClusterCoefficients B
    (scalarGridFiber η z X ⌊(p.1-z)/η⌋) Y (5*r)
  let p : ℝ := (((L:ℝ)*(Y.card : ℝ))^2*K*(5*r/μ)^κ)
  let W := fun x b => scalarCollisionWeight (Y.card : ℝ) (G x) b/9
  let Q := fun (x : ℝ × ℝ) (b : ℝ) => ((scalarCells δ (U x.1+(V x.2).image (fun c => b*c))).card : ℝ)
  let R := fun b => ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)
  have hr0 : 0 ≤ r := hδ.le.trans hδr
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hYn : 1 ≤ (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hwpos : ∀ x ∈ X ×ˢ Y, ∀ b ∈ B, 0 < W x b := by
    intro x _ b _
    exact div_pos (scalarCollisionWeight_pos (by linarith) (G x) b) (by norm_num)
  have hwlog : ∀ x ∈ X ×ˢ Y,
      -Real.log 9-p*Real.log (Y.card : ℝ) ≤ scalarAverage B (fun b => Real.log (W x b)) := by
    intro x _hx
    have hgb : G x ⊆ B := Finset.filter_subset _ _
    have hgc : ((G x).card : ℝ) ≤ p*(B.card : ℝ) := by
      have hh := scalar_bad_cluster_card hμ (by positivity : 0 ≤ 5*r) hgap hK hscale hscale1
        B (scalarGridFiber η z X ⌊(x.1-z)/η⌋) Y
        (fun u hu v hv huv => hXsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
        hYsep hball
      change ((G x).card : ℝ) ≤ _ at hh
      calc
        _ ≤ _ := hh
        _ ≤ p*(B.card : ℝ) := by
          dsimp [p]
          have hc : ((scalarGridFiber η z X ⌊(x.1-z)/η⌋).card : ℝ) ≤ (L:ℝ) := by
            exact_mod_cast hoccupancy ⌊(x.1-z)/η⌋
          have hmul := mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ (Y.card : ℝ) by positivity)
          have hsq := pow_le_pow_left₀
            (show (0:ℝ) ≤ ((scalarGridFiber η z X ⌊(x.1-z)/η⌋).card : ℝ)*(Y.card : ℝ) by positivity) hmul 2
          have hb := mul_le_mul_of_nonneg_right hsq
            (show (0:ℝ) ≤ K*(5*r/μ)^κ*(B.card : ℝ) by positivity)
          exact (le_of_eq (by ring)).trans (hb.trans_eq (by ring))
    have hmean : -p*Real.log (Y.card : ℝ) ≤
        scalarAverage B (fun b => Real.log (scalarCollisionWeight (Y.card : ℝ) (G x) b)) := by
      have hh := scalarCollisionWeight_log_bound B (G x) hgb hYn hgc
      apply (le_div_iff₀ hn).2
      change (-p*Real.log (Y.card : ℝ))*(B.card : ℝ) ≤ _
      simpa only [G,Q,R,mul_comm] using hh
    have he : scalarAverage B (fun b => Real.log (W x b)) =
        scalarAverage B (fun b => Real.log (scalarCollisionWeight (Y.card : ℝ) (G x) b))-Real.log 9 := by
      calc
        _ = scalarAverage B (fun b => Real.log (scalarCollisionWeight (Y.card : ℝ) (G x) b)+(-Real.log 9)) := by
          unfold scalarAverage
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          exact Real.log_div (scalarCollisionWeight_pos (by linarith) (G x) b).ne' (by norm_num)
        _ = _ := by rw [scalarAverage_add,scalarAverage_const B hB]; ring
    rw [he]
    linarith
  have hstep : ∀ b ∈ B, (∑ x ∈ X ×ˢ Y, W x b*Q x b) ≤ R b := by
    intro b hb
    have hh := scalar_grouped_weighted_cells (z := z) hδ hη hδr hrη hgap (hBb b hb).1 (hBb b hb).2
      B X Y hb hY j hYgrid hXsep U V hU hV
    have he : (∑ x ∈ X ×ˢ Y, W x b*Q x b) =
        (∑ x ∈ X ×ˢ Y, scalarCollisionWeight (Y.card : ℝ) (G x) b*Q x b)/9 := by
      dsimp only [W]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [he]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 9)).2
    simpa only [G,Q,R,mul_comm] using hh
  have h := scalar_average_weighted_children (X ×ˢ Y) B (hX.product hY) hB Q W R
    (fun x hx b _ => scalar_sum_cells_pos _ _ (hUne x.1 (Finset.mem_product.mp hx).1)
      (hVne x.2 (Finset.mem_product.mp hx).2)) hwpos hstep hchild hwlog
  rw [Finset.card_product,Nat.cast_mul] at h
  dsimp [p] at h
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupedHalfGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_grouped_half_gain {δ r μ η z w K κ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hμ : 0 < μ) (hgap : 5*r < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBb : ∀ b ∈ B, 0 ≤ b ∧ b ≤ 1)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ) (hM : 6561 ≤ M) (hYcard : Y.card = M)
    (hoccupancy : ∀ k : ℤ, (scalarGridFiber η z X k).card ≤ 4*M)
    (hsmall : 16*(M:ℝ)^4*K*(5*r/μ)^κ ≤ 1/4)
    (j : ℤ) (hYgrid : ∀ y ∈ Y, ⌊(y-w)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y, a ≤ scalarAverage B (fun b => Real.log
      ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log (X.card : ℝ)+(1/2 : ℝ)*Real.log (M:ℝ)+a ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  have hh := scalar_grouped_log_gain hδ hη hδr hrη hμ hgap hK hscale hscale1
    B X Y hB hX hY hBb hXsep hYsep hball (4*M) hoccupancy j hYgrid U V hUne hVne hU hV hchild
  rw [hYcard,Nat.cast_mul,Nat.cast_ofNat] at hh
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  rw [Real.log_mul hx.ne' hm.ne'] at hh
  have hbase : (9:ℝ)^4 ≤ (M:ℝ) := by exact_mod_cast hM
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 9^4) hbase
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hp := mul_le_mul_of_nonneg_right hsmall (Real.log_nonneg hm1)
  have he : ((4*(M:ℝ))*(M:ℝ))^2*K*(5*r/μ)^κ = 16*(M:ℝ)^4*K*(5*r/μ)^κ := by ring
  rw [he] at hh
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGroupReverseGeometry
section
namespace OAI
namespace Falconer
 theorem scalar_group_index_near_three {η δ r b x y u v z w : ℝ} {j k q : ℤ}
    (hη : 0 < η) (hδ : 0 < δ) (hδr : δ ≤ 3*r) (hrη : 10*r ≤ η)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 3)
    (hx : ⌊(x-z)/η⌋ = k) (hy : ⌊(y-w)/η⌋ = j)
    (hu : |u-x| ≤ r) (hv : |v-y| ≤ r)
    (hq : ⌊(u+b*v)/δ⌋ = q) :
    k ∈ Finset.Icc (⌊((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η⌋-8)
      (⌊((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η⌋+8) := by
  have hx0 := Int.floor_le ((x-z)/η)
  have hx1 := Int.lt_floor_add_one ((x-z)/η)
  have hy0 := Int.floor_le ((y-w)/η)
  have hy1 := Int.lt_floor_add_one ((y-w)/η)
  rw [hx] at hx0 hx1
  rw [hy] at hy0 hy1
  have hxlo : (k:ℝ)*η ≤ x-z := (le_div_iff₀ hη).1 hx0
  have hxhi : x-z < ((k:ℝ)+1)*η := (div_lt_iff₀ hη).1 hx1
  have hylo : (j:ℝ)*η ≤ y-w := (le_div_iff₀ hη).1 hy0
  have hyhi : y-w < ((j:ℝ)+1)*η := (div_lt_iff₀ hη).1 hy1
  have hyres0 : 0 ≤ y-(w+(j:ℝ)*η) := by linarith
  have hyres1 : y-(w+(j:ℝ)*η) ≤ η := by linarith
  have hbys := mul_le_mul hb1 hyres1 hyres0 (by norm_num : (0:ℝ) ≤ 3)
  have hby0 := mul_nonneg hb0 hyres0
  rw [abs_le] at hu hv
  have hbvr := mul_le_mul_of_nonneg_left hv.2 hb0
  have hbvl := mul_le_mul_of_nonneg_left hv.1 hb0
  have hbr := mul_le_mul_of_nonneg_right hb1 (by linarith : 0 ≤ r)
  have hq0 := Int.floor_le ((u+b*v)/δ)
  have hq1 := Int.lt_floor_add_one ((u+b*v)/δ)
  rw [hq] at hq0 hq1
  have hqlo : (q:ℝ)*δ ≤ u+b*v := (le_div_iff₀ hδ).1 hq0
  have hqhi : u+b*v < ((q:ℝ)+1)*δ := (div_lt_iff₀ hδ).1 hq1
  let t : ℝ := ((q:ℝ)*δ-z-b*(w+(j:ℝ)*η))/η
  have ht : t*η = (q:ℝ)*δ-z-b*(w+(j:ℝ)*η) := by
    dsimp [t]; field_simp
  have hl := Int.floor_le t
  have hh := Int.lt_floor_add_one t
  have hfl := mul_le_mul_of_nonneg_right hl hη.le
  have hfh := mul_lt_mul_of_pos_right hh hη
  have hkl : (⌊t⌋:ℝ)-8 ≤ (k:ℝ) := by
    apply (mul_le_mul_iff_right₀ hη).1
    nlinarith
  have hku : (k:ℝ) ≤ (⌊t⌋:ℝ)+8 := by
    apply (mul_le_mul_iff_right₀ hη).1
    nlinarith
  apply Finset.mem_Icc.mpr
  dsimp only [t] at hkl hku
  constructor
  · exact_mod_cast hkl
  · exact_mod_cast hku
 theorem scalar_group_reverse_index_near {η δ r b x y u v z w : ℝ} {j k q : ℤ}
    (hη : 0 < η) (hδ : 0 < δ) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hb0 : 1/3 ≤ b)
    (hx : ⌊(x-z)/η⌋ = j) (hy : ⌊(y-w)/η⌋ = k)
    (hu : |u-x| ≤ r) (hv : |v-y| ≤ r)
    (hq : ⌊(u+b*v)/δ⌋ = q) :
    k ∈ Finset.Icc (⌊((q:ℝ)*(δ/b)-w-(1/b)*(z+(j:ℝ)*η))/η⌋-8)
      (⌊((q:ℝ)*(δ/b)-w-(1/b)*(z+(j:ℝ)*η))/η⌋+8) := by
  have hb : 0 < b := by linarith
  have hr : 0 ≤ r := hδ.le.trans hδr
  have hi : 1/b ≤ (3:ℝ) := (div_le_iff₀ hb).2 (by linarith)
  have hd : δ/b ≤ 3*r := (div_le_iff₀ hb).2 (by nlinarith)
  have hid : (v+(1/b)*u)/(δ/b) = (u+b*v)/δ := by
    field_simp
    ring
  have hq' : ⌊(v+(1/b)*u)/(δ/b)⌋ = q := by rw [hid]; exact hq
  exact scalar_group_index_near_three hη (div_pos hδ hb) hd hrη
    (one_div_nonneg.mpr hb.le) hi hy hx hv hu hq'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupReverseOverlap
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_group_reverse_projection_overlap {δ r η b z w : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hb0 : 1/3 ≤ b)
    (X Y : Finset ℝ) (j : ℤ) (hXgrid : ∀ x ∈ X, ⌊(x-z)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r) (I : Finset ℤ) :
    (∑ k ∈ I, (scalarCells δ
      ((X.biUnion U)+((scalarGridFiber η w Y k).biUnion V).image (fun c => b*c))).card) ≤
      17*(scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  let G := fun k : ℤ => scalarCells δ
    ((X.biUnion U)+((scalarGridFiber η w Y k).biUnion V).image (fun c => b*c))
  let Z := scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))
  have hsub : ∀ k ∈ I, G k ⊆ Z := by
    intro k _ q hq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a,ha,bc,hbc,rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hbc
    obtain ⟨y,hy,hcy⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_image.mpr ⟨a+b*c,Finset.add_mem_add ha
      (Finset.mem_image.mpr ⟨c,Finset.mem_biUnion.mpr ⟨y,(Finset.mem_filter.mp hy).1,hcy⟩,rfl⟩),rfl⟩
  apply finite_family_sum_card_le I Z G 17 hsub
  intro q _hq
  let l : ℤ := ⌊((q:ℝ)*(δ/b)-w-(1/b)*(z+(j:ℝ)*η))/η⌋
  have hcontain : I.filter (fun k => q ∈ G k) ⊆ Finset.Icc (l-8) (l+8) := by
    intro k hk
    obtain ⟨_,hqk⟩ := Finset.mem_filter.mp hk
    obtain ⟨s,hs,hsq⟩ := Finset.mem_image.mp hqk
    obtain ⟨a,ha,bc,hbc,hs⟩ := Finset.mem_add.mp hs
    obtain ⟨c,hc,hbc⟩ := Finset.mem_image.mp hbc
    obtain ⟨x,hx,hax⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨y,hy,hcy⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨hy,hyk⟩ := Finset.mem_filter.mp hy
    have hsum : s = a+b*c := by rw [← hbc] at hs; exact hs.symm
    have hqeq : ⌊(a+b*c)/δ⌋ = q := by rw [← hsum]; exact hsq
    exact scalar_group_reverse_index_near hη hδ hδr hrη hb0
      (hXgrid x hx) hyk (hU x hx a hax) (hV y hy c hcy) hqeq
  have hi : (Finset.Icc (l-8) (l+8)).card = 17 := by
    rw [Int.card_Icc]
    have he : l+8+1-(l-8) = (17:ℤ) := by omega
    rw [he]; rfl
  simpa only [G] using (Finset.card_le_card hcontain).trans_eq hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarReverseWeights
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_cluster_one_row {δ r μ b : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hgap : 5*r < b*μ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (X Y : Finset ℝ) (x : ℝ) (hx : x ∈ X)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → μ ≤ |y-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    (∑ y ∈ Y, (scalarCells δ (U x+(V y).image (fun c => b*c))).card) ≤
      (scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  let G := fun y => scalarCells δ (U x+(V y).image (fun c => b*c))
  have hb : |b| ≤ 1 := by rwa [abs_of_nonneg hb0]
  have hd : (Y : Set ℝ).PairwiseDisjoint G := by
    intro y hy z hz hyz
    have hc : 5*r < |(x+b*y)-(x+b*z)| := by
      calc
        _ < b*μ := hgap
        _ ≤ b*|y-z| := mul_le_mul_of_nonneg_left (hY y hy z hz hyz) hb0
        _ = _ := by rw [show (x+b*y)-(x+b*z) = b*(y-z) by ring,abs_mul,abs_of_nonneg hb0]
    exact scalar_cells_disjoint_of_centers hδ hr hc _ _
      (scalar_cluster_sum_near hb _ _ hU (hV y hy))
      (scalar_cluster_sum_near hb _ _ hU (hV z hz))
  have hs : Y.biUnion G ⊆ scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c)) := by
    intro k hk
    obtain ⟨y,hy,hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨a,ha,v,hv,rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨a+b*c,Finset.add_mem_add
      (Finset.mem_biUnion.mpr ⟨x,hx,ha⟩)
      (Finset.mem_image.mpr ⟨c,Finset.mem_biUnion.mpr ⟨y,hy,hc⟩,rfl⟩),rfl⟩
  exact (Finset.card_biUnion hd).symm.trans_le (Finset.card_le_card hs)
 theorem scalar_cluster_reverse_fallback {δ r μ b : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hgap : 5*r < b*μ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (X Y : Finset ℝ)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → μ ≤ |y-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    (∑ p ∈ X ×ˢ Y, (scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card) ≤
      X.card*(scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card := by
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ _x ∈ X, (scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card :=
      Finset.sum_le_sum (fun x hx => scalar_cluster_one_row hδ hr hgap hb0 hb1 X Y x hx hY U V (hU x hx) hV)
    _ = _ := by simp
 theorem scalar_cluster_reverse_weighted_cells {δ r μ b : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hgap : 5*r < b*μ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (B X Y : Finset ℝ) (hbB : b ∈ B) (hX : X.Nonempty)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → μ ≤ |y-z|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ a ∈ U x, |a-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ c ∈ V y, |c-y| ≤ r) :
    scalarCollisionWeight (X.card : ℝ) (scalarBadClusterCoefficients B X Y (5*r)) b *
      (∑ p ∈ X ×ˢ Y, ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
      ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
  by_cases hg : b ∈ scalarBadClusterCoefficients B X Y (5*r)
  · simp only [scalarCollisionWeight,if_pos hg]
    have hs : (∑ p ∈ X ×ˢ Y, ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
        (X.card : ℝ)*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
      exact_mod_cast scalar_cluster_reverse_fallback hδ hr hgap hb0 hb1 X Y hY U V hU hV
    have hn : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
    calc
      _ ≤ (X.card : ℝ)⁻¹*((X.card : ℝ)*
          ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  · simp only [scalarCollisionWeight,if_neg hg,one_mul]
    have hb : |b| ≤ 1 := by rwa [abs_of_nonneg hb0]
    exact_mod_cast scalar_cluster_sums_cells hδ hr B X Y hbB hb hg U V hU hV
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarReverseGroupedWeights
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_reverse_grouped_weighted_cells {δ r μ η b z w : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hgap : 15*r < μ) (hb0 : 1/3 ≤ b) (hb1 : b ≤ 1)
    (B X Y : Finset ℝ) (hbB : b ∈ B) (hXne : X.Nonempty)
    (j : ℤ) (hXgrid : ∀ x ∈ X, ⌊(x-z)/η⌋ = j)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (U V : ℝ → Finset ℝ)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r) :
    (∑ p ∈ X ×ˢ Y,
      scalarCollisionWeight (X.card : ℝ)
        (scalarBadClusterCoefficients B X (scalarGridFiber η w Y ⌊(p.2-w)/η⌋) (5*r)) b *
        ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ)) ≤
      17*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
  let I := Y.image (fun y => ⌊(y-w)/η⌋)
  let G := fun k => scalarGridFiber η w Y k
  let W := fun k => scalarCollisionWeight (X.card : ℝ) (scalarBadClusterCoefficients B X (G k) (5*r)) b
  let Q := fun x y => ((scalarCells δ (U x+(V y).image (fun c => b*c))).card : ℝ)
  have hμ : 0 < μ := by have := hδ.trans_le hδr; linarith
  have hb : 0 ≤ b := by linarith
  have hbgap : 5*r < b*μ := by nlinarith
  have hk (k : ℤ) : W k*(∑ p ∈ X ×ˢ G k, Q p.1 p.2) ≤
      ((scalarCells δ ((X.biUnion U)+((G k).biUnion V).image (fun c => b*c))).card : ℝ) := by
    exact scalar_cluster_reverse_weighted_cells hδ hδr hbgap hb hb1 B X (G k) hbB hXne
      (fun y hy y' hy' hne => hYsep y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1 hne)
      U V hU (fun y hy => hV y (Finset.mem_filter.mp hy).1)
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ I) => hk k)
  have he : (∑ k ∈ I, W k*(∑ p ∈ X ×ˢ G k, Q p.1 p.2)) =
      ∑ p ∈ X ×ˢ Y, W ⌊(p.2-w)/η⌋*Q p.1 p.2 := by
    simp only [Finset.sum_product,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _hx
    exact scalar_grid_sum η w Y (fun k y => W k*Q x y)
  rw [he] at hs
  have ho : (∑ k ∈ I, ((scalarCells δ ((X.biUnion U)+((G k).biUnion V).image (fun c => b*c))).card : ℝ)) ≤
      17*((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ) := by
    exact_mod_cast scalar_group_reverse_projection_overlap hδ hη hδr hrη hb0 X Y j hXgrid U V hU hV I
  exact hs.trans ho
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarReverseGroupedGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_reverse_grouped_log_gain {δ r μ η z w K κ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hμ : 0 < μ) (hgap : 15*r < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (L : ℕ) (hoccupancy : ∀ k : ℤ, (scalarGridFiber η w Y k).card ≤ L)
    (j : ℤ) (hXgrid : ∀ x ∈ X, ⌊(x-z)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y, a ≤ scalarAverage B (fun b => Real.log
      ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log ((X.card : ℝ)*(Y.card : ℝ))+a-Real.log 17-
      (((X.card : ℝ)*(L:ℝ))^2*K*(5*r/μ)^κ)*Real.log (X.card : ℝ) ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  classical
  let G := fun p : ℝ × ℝ => scalarBadClusterCoefficients B X
    (scalarGridFiber η w Y ⌊(p.2-w)/η⌋) (5*r)
  let p : ℝ := (((X.card : ℝ)*(L:ℝ))^2*K*(5*r/μ)^κ)
  let W := fun x b => scalarCollisionWeight (X.card : ℝ) (G x) b/17
  let Q := fun (x : ℝ × ℝ) (b : ℝ) => ((scalarCells δ (U x.1+(V x.2).image (fun c => b*c))).card : ℝ)
  let R := fun b => ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)
  have hr0 : 0 ≤ r := hδ.le.trans hδr
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hXn : 1 ≤ (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hwpos : ∀ x ∈ X ×ˢ Y, ∀ b ∈ B, 0 < W x b := by
    intro x _ b _
    exact div_pos (scalarCollisionWeight_pos (by linarith) (G x) b) (by norm_num)
  have hwlog : ∀ x ∈ X ×ˢ Y,
      -Real.log 17-p*Real.log (X.card : ℝ) ≤ scalarAverage B (fun b => Real.log (W x b)) := by
    intro x _hx
    have hgb : G x ⊆ B := Finset.filter_subset _ _
    have hgc : ((G x).card : ℝ) ≤ p*(B.card : ℝ) := by
      have hh := scalar_bad_cluster_card hμ (by positivity : 0 ≤ 5*r) (by linarith : 5*r < μ)
        hK hscale hscale1 B X (scalarGridFiber η w Y ⌊(x.2-w)/η⌋) hXsep
        (fun u hu v hv huv => hYsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv) hball
      change ((G x).card : ℝ) ≤ _ at hh
      calc
        _ ≤ _ := hh
        _ ≤ p*(B.card : ℝ) := by
          dsimp [p]
          have hc : ((scalarGridFiber η w Y ⌊(x.2-w)/η⌋).card : ℝ) ≤ (L:ℝ) := by
            exact_mod_cast hoccupancy ⌊(x.2-w)/η⌋
          have hmul := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (X.card : ℝ) by positivity)
          have hsq := pow_le_pow_left₀
            (show (0:ℝ) ≤ (X.card : ℝ)*((scalarGridFiber η w Y ⌊(x.2-w)/η⌋).card : ℝ) by positivity) hmul 2
          have hb := mul_le_mul_of_nonneg_right hsq
            (show (0:ℝ) ≤ K*(5*r/μ)^κ*(B.card : ℝ) by positivity)
          exact (le_of_eq (by ring)).trans (hb.trans_eq (by ring))
    have hmean : -p*Real.log (X.card : ℝ) ≤
        scalarAverage B (fun b => Real.log (scalarCollisionWeight (X.card : ℝ) (G x) b)) := by
      have hh := scalarCollisionWeight_log_bound B (G x) hgb hXn hgc
      apply (le_div_iff₀ hn).2
      change (-p*Real.log (X.card : ℝ))*(B.card : ℝ) ≤ _
      simpa only [mul_comm] using hh
    have he : scalarAverage B (fun b => Real.log (W x b)) =
        scalarAverage B (fun b => Real.log (scalarCollisionWeight (X.card : ℝ) (G x) b))-Real.log 17 := by
      calc
        _ = scalarAverage B (fun b => Real.log (scalarCollisionWeight (X.card : ℝ) (G x) b)+(-Real.log 17)) := by
          unfold scalarAverage
          congr 1
          apply Finset.sum_congr rfl
          intro b hb
          exact Real.log_div (scalarCollisionWeight_pos (by linarith) (G x) b).ne' (by norm_num)
        _ = _ := by rw [scalarAverage_add,scalarAverage_const B hB]; ring
    rw [he]
    linarith
  have hstep : ∀ b ∈ B, (∑ x ∈ X ×ˢ Y, W x b*Q x b) ≤ R b := by
    intro b hb
    have hh := scalar_reverse_grouped_weighted_cells (w := w) hδ hη hδr hrη hgap
      (hBb b hb).1 (hBb b hb).2 B X Y hb hX j hXgrid hYsep U V hU hV
    have he : (∑ x ∈ X ×ˢ Y, W x b*Q x b) =
        (∑ x ∈ X ×ˢ Y, scalarCollisionWeight (X.card : ℝ) (G x) b*Q x b)/17 := by
      dsimp only [W]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [he]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 17)).2
    simpa only [G,Q,R,mul_comm] using hh
  have h := scalar_average_weighted_children (X ×ˢ Y) B (hX.product hY) hB Q W R
    (fun x hx b _ => scalar_sum_cells_pos _ _ (hUne x.1 (Finset.mem_product.mp hx).1)
      (hVne x.2 (Finset.mem_product.mp hx).2)) hwpos hstep hchild hwlog
  rw [Finset.card_product,Nat.cast_mul] at h
  dsimp [p] at h
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarReverseGroupedHalfGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_reverse_grouped_half_gain {δ r μ η z w K κ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδr : δ ≤ r) (hrη : 10*r ≤ η)
    (hμ : 0 < μ) (hgap : 15*r < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ) (hM : 83521 ≤ M) (hXcard : X.card = M)
    (hoccupancy : ∀ k : ℤ, (scalarGridFiber η w Y k).card ≤ 4*M)
    (hsmall : 16*(M:ℝ)^4*K*(5*r/μ)^κ ≤ 1/4)
    (j : ℤ) (hXgrid : ∀ x ∈ X, ⌊(x-z)/η⌋ = j)
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y, a ≤ scalarAverage B (fun b => Real.log
      ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log (Y.card : ℝ)+(1/2 : ℝ)*Real.log (M:ℝ)+a ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  have hh := scalar_reverse_grouped_log_gain hδ hη hδr hrη hμ hgap hK hscale hscale1
    B X Y hB hX hY hBb hXsep hYsep hball (4*M) hoccupancy j hXgrid U V hUne hVne hU hV hchild
  rw [hXcard,Nat.cast_mul,Nat.cast_ofNat] at hh
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hy : 0 < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  rw [Real.log_mul hm.ne' hy.ne'] at hh
  have hbase : (17:ℝ)^4 ≤ (M:ℝ) := by exact_mod_cast hM
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 17^4) hbase
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hp := mul_le_mul_of_nonneg_right hsmall (Real.log_nonneg hm1)
  have he : ((M:ℝ)*(4*(M:ℝ)))^2*K*(5*r/μ)^κ = 16*(M:ℝ)^4*K*(5*r/μ)^κ := by ring
  rw [he] at hh
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPorousGroupingGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem scalar_projection_log_mono (δ : ℝ) (B A C D E : Finset ℝ)
    (hA : A.Nonempty) (hC : C.Nonempty) (hAD : A ⊆ D) (hCE : C ⊆ E) :
    scalarAverage B (fun b => Real.log ((scalarCells δ (A+C.image (fun c => b*c))).card : ℝ)) ≤
      scalarAverage B (fun b => Real.log ((scalarCells δ (D+E.image (fun c => b*c))).card : ℝ)) := by
  apply scalarAverage_mono
  intro b _
  apply Real.log_le_log (scalar_sum_cells_pos A C hA hC)
  exact_mod_cast Finset.card_le_card (Finset.image_subset_image
    (Finset.add_subset_add hAD (Finset.image_subset_image hCE)))
 theorem scalar_porous_grouping_gain {δ r μ z K κ a : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hμ : 0 < μ) (hgap : 15*r < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ 5*r/μ) (hscale1 : 5*r/μ ≤ 1)
    (B X Y : Finset ℝ) (hB : B.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hXbound : ∀ x ∈ X, 0 ≤ x-z ∧ x-z ≤ 2)
    (hYbound : ∀ y ∈ Y, 0 ≤ y-z ∧ y-z ≤ 2)
    (hXsep : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → μ ≤ |x-x'|)
    (hYsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → μ ≤ |y-y'|)
    (hcard : X.card = Y.card)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ) (hM : 83521 ≤ M) (hMX : 2*M ≤ X.card)
    (hsmall : 16*(M:ℝ)^4*K*(5*r/μ)^κ ≤ 1/4)
    (U V : ℝ → Finset ℝ)
    (hUne : ∀ x ∈ X, (U x).Nonempty) (hVne : ∀ y ∈ Y, (V y).Nonempty)
    (hU : ∀ x ∈ X, ∀ u ∈ U x, |u-x| ≤ r)
    (hV : ∀ y ∈ Y, ∀ v ∈ V y, |v-y| ≤ r)
    (hchild : ∀ p ∈ X ×ˢ Y, a ≤ scalarAverage B (fun b => Real.log
      ((scalarCells δ (U p.1+(V p.2).image (fun c => b*c))).card : ℝ))) :
    Real.log (X.card : ℝ)+(1/2 : ℝ)*Real.log (M:ℝ)+a ≤
      scalarAverage B (fun b => Real.log
        ((scalarCells δ ((X.biUnion U)+(Y.biUnion V).image (fun c => b*c))).card : ℝ)) := by
  classical
  have hr : 0 < r := hδ.trans_le hδr
  obtain ⟨η,hη,hrη,j,hall,hF⟩ := scalar_pair_dense_group hμ (by linarith : 10*r ≤ μ)
    X Y hXbound hYbound hXsep hYsep M (by omega) hMX
  rcases hF with ⟨F,hF,hFc⟩ | ⟨F,hF,hFc⟩
  · have hFX : F ⊆ X := hF.trans (Finset.filter_subset _ _)
    have hFn : F.Nonempty := Finset.card_pos.mp (by rw [hFc]; omega)
    have hfgrid : ∀ x ∈ F, ⌊(x-z)/η⌋ = j := fun x hx => (Finset.mem_filter.mp (hF hx)).2
    have hg := scalar_reverse_grouped_half_gain hδ hη hδr hrη hμ hgap hK hscale hscale1
      B F Y hB hFn hY hBb
      (fun x hx x' hx' hne => hXsep x (hFX hx) x' (hFX hx') hne) hYsep hball M hM hFc
      (fun k => (hall k).2) hsmall j hfgrid U V (fun x hx => hUne x (hFX hx)) hVne
      (fun x hx => hU x (hFX hx)) hV
      (fun p hp => hchild p (Finset.mem_product.mpr ⟨hFX (Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2⟩))
    have hu : F.biUnion U ⊆ X.biUnion U := by
      intro u hu
      obtain ⟨x,hx,hux⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨x,hFX hx,hux⟩
    rw [← hcard] at hg
    exact hg.trans (scalar_projection_log_mono δ B _ _ _ _
      (hFn.biUnion fun x hx => hUne x (hFX hx)) (hY.biUnion hVne) hu (Finset.Subset.refl _))
  · have hFY : F ⊆ Y := hF.trans (Finset.filter_subset _ _)
    have hFn : F.Nonempty := Finset.card_pos.mp (by rw [hFc]; omega)
    have hfgrid : ∀ y ∈ F, ⌊(y-z)/η⌋ = j := fun y hy => (Finset.mem_filter.mp (hF hy)).2
    have hg := scalar_grouped_half_gain hδ hη hδr hrη hμ (by linarith : 5*r < μ) hK hscale hscale1
      B X F hB hX hFn (fun b hb => ⟨by linarith [(hBb b hb).1],(hBb b hb).2⟩)
      hXsep (fun y hy y' hy' hne => hYsep y (hFY hy) y' (hFY hy') hne) hball M (by omega) hFc
      (fun k => (hall k).1) hsmall j hfgrid U V hUne (fun y hy => hVne y (hFY hy)) hU
      (fun y hy => hV y (hFY hy))
      (fun p hp => hchild p (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1,hFY (Finset.mem_product.mp hp).2⟩))
    have hv : F.biUnion V ⊆ Y.biUnion V := by
      intro v hv
      obtain ⟨y,hy,hvy⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨y,hFY hy,hvy⟩
    exact hg.trans (scalar_projection_log_mono δ B _ _ _ _
      (hX.biUnion hUne) (hFn.biUnion fun y hy => hVne y (hFY hy)) (Finset.Subset.refl _) hv)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSeparatedTree
section
namespace OAI
namespace Falconer
public structure ScalarSeparatedTree (δ : ℝ) (N : ℕ) where
  nodes : ℕ → Finset ℝ
  children : ℕ → ℝ → Finset ℝ
  points : ℕ → ℝ → Finset ℝ
  branching : ℕ → ℕ
  radius : ℕ → ℝ
  gap : ℕ → ℝ
  branch_pos : ∀ n < N, 0 < branching n
  radius_ge : ∀ n < N, δ ≤ radius n
  gap_pos : ∀ n < N, 0 < gap n
  gap_gt : ∀ n < N, 5*radius n < gap n
  child_subset : ∀ n < N, ∀ x ∈ nodes (n+1), children n x ⊆ nodes n
  child_card : ∀ n < N, ∀ x ∈ nodes (n+1), (children n x).card = branching n
  child_sep : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ z ∈ children n x, y ≠ z → gap n ≤ |y-z|
  child_bound : ∀ n < N, ∀ x ∈ nodes (n+1), ∀ y ∈ children n x,
    ∀ a ∈ points n y, |a-y| ≤ radius n
  parent_eq : ∀ n < N, ∀ x ∈ nodes (n+1), points (n+1) x = (children n x).biUnion (points n)
  leaf_card : ∀ x ∈ nodes 0, (points 0 x).card = 1
 theorem ScalarSeparatedTree.child_nonempty {δ : ℝ} {N : ℕ} (T : ScalarSeparatedTree δ N)
    {n : ℕ} (hn : n < N) {x : ℝ} (hx : x ∈ T.nodes (n+1)) :
    (T.children n x).Nonempty := by
  rw [← Finset.card_pos,T.child_card n hn x hx]
  exact T.branch_pos n hn
 theorem ScalarSeparatedTree.points_card {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (T : ScalarSeparatedTree δ N) :
    ∀ n ≤ N, ∀ x ∈ T.nodes n,
      (T.points n x).card = ∏ j ∈ Finset.range n, T.branching j := by
  classical
  intro n hn
  induction n with
  | zero => intro x hx; simpa using T.leaf_card x hx
  | succ n ih =>
    intro x hx
    have hnN : n < N := by omega
    have hr0 : 0 < T.radius n := hδ.trans_le (T.radius_ge n hnN)
    have hd : (T.children n x : Set ℝ).PairwiseDisjoint (T.points n) := by
      intro y hy z hz hyz
      apply Finset.disjoint_left.mpr
      intro a hay haz
      have h1 := T.child_bound n hnN x hx y hy a hay
      have h2 := T.child_bound n hnN x hx z hz a haz
      have hs := T.child_sep n hnN x hx y hy z hz hyz
      have ht : |y-z| ≤ |a-y|+|a-z| := by
        calc
          |y-z| ≤ |y-a|+|a-z| := abs_sub_le _ _ _
          _ = _ := by rw [abs_sub_comm y a]
      have hg := T.gap_gt n hnN
      linarith
    rw [T.parent_eq n hnN x hx,Finset.card_biUnion hd]
    calc
      _ = ∑ _y ∈ T.children n x, ∏ j ∈ Finset.range n, T.branching j :=
        Finset.sum_congr rfl (fun y hy => ih (by omega) y (T.child_subset n hnN x hx hy))
      _ = _ := by simp [T.child_card n hnN x hx,Finset.prod_range_succ,Nat.mul_comm]
 theorem ScalarSeparatedTree.points_nonempty {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (T : ScalarSeparatedTree δ N) {n : ℕ} (hn : n ≤ N) {x : ℝ} (hx : x ∈ T.nodes n) :
    (T.points n x).Nonempty := by
  apply Finset.card_pos.mp
  rw [T.points_card hδ n hn x hx]
  exact Finset.prod_pos (fun j hj => T.branch_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupedTreeGain
section
namespace OAI
namespace Falconer
open scoped Pointwise
 theorem ScalarSeparatedTree.grouped_projection_log_gain {δ K κ : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) {N : ℕ} (T : ScalarSeparatedTree δ N)
    (hbound : ∀ n ≤ N, ∀ x ∈ T.nodes n, |x| ≤ 1)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ → ℕ) (hM : ∀ n < N, 83521 ≤ M n)
    (hbranch : ∀ n < N, 2*M n ≤ T.branching n)
    (hgap : ∀ n < N, 15*T.radius n < T.gap n)
    (hscale : ∀ n < N, δ ≤ 5*T.radius n/T.gap n)
    (hsmall : ∀ n < N, 16*(M n:ℝ)^4*K*(5*T.radius n/T.gap n)^κ ≤ 1/4) :
    ∀ n ≤ N, ∀ x ∈ T.nodes n, ∀ y ∈ T.nodes n,
      (∑ j ∈ Finset.range n, (Real.log (T.branching j : ℝ)+(1/2 : ℝ)*Real.log (M j : ℝ))) ≤
        scalarAverage B (fun b => Real.log ((scalarCells δ
          (T.points n x+(T.points n y).image (fun z => b*z))).card : ℝ)) := by
  have hbnd (n : ℕ) (hn : n ≤ N) (x : ℝ) (hx : x ∈ T.nodes n) :
      0 ≤ x-(-1) ∧ x-(-1) ≤ 2 := by
    have hh := abs_le.mp (hbound n hn x hx)
    constructor <;> linarith
  intro n hn
  induction n with
  | zero =>
    intro x hx y hy
    simp only [Finset.range_zero,Finset.sum_empty]
    have hpos (b : ℝ) : 0 < (scalarCells δ
        (T.points 0 x+(T.points 0 y).image (fun z => b*z))).card := by
      have hh := scalar_sum_cells_pos (δ := δ) (b := b) _ _
        (T.points_nonempty hδ (by omega) hx) (T.points_nonempty hδ (by omega) hy)
      exact_mod_cast hh
    have hh := scalarAverage_mono B (fun b _ => Real.log_nonneg
      (show (1 : ℝ) ≤ ((scalarCells δ
        (T.points 0 x+(T.points 0 y).image (fun z => b*z))).card : ℝ) by exact_mod_cast hpos b))
    simpa only [scalarAverage_const B hB 0] using hh
  | succ n ih =>
    intro x hx y hy
    have hnN : n < N := by omega
    have hxy : (T.children n x).card = (T.children n y).card := by
      rw [T.child_card n hnN x hx,T.child_card n hnN y hy]
    have hmx : 2*M n ≤ (T.children n x).card := by
      rw [T.child_card n hnN x hx]
      exact hbranch n hnN
    have hs1 : 5*T.radius n/T.gap n ≤ 1 :=
      (div_le_one (T.gap_pos n hnN)).2 (T.gap_gt n hnN).le
    have hs := scalar_porous_grouping_gain hδ (T.radius_ge n hnN) (T.gap_pos n hnN)
      (hgap n hnN) hK (hscale n hnN) hs1 B (T.children n x) (T.children n y)
      hB (T.child_nonempty hnN hx) (T.child_nonempty hnN hy) hBb
      (fun z hz => hbnd n (by omega) z (T.child_subset n hnN x hx hz))
      (fun z hz => hbnd n (by omega) z (T.child_subset n hnN y hy hz))
      (T.child_sep n hnN x hx) (T.child_sep n hnN y hy) hxy hball
      (M n) (hM n hnN) hmx (hsmall n hnN) (T.points n) (T.points n)
      (fun z hz => T.points_nonempty hδ (by omega) (T.child_subset n hnN x hx hz))
      (fun z hz => T.points_nonempty hδ (by omega) (T.child_subset n hnN y hy hz))
      (T.child_bound n hnN x hx) (T.child_bound n hnN y hy)
      (fun p hp => ih (by omega) p.1 (T.child_subset n hnN x hx (Finset.mem_product.mp hp).1)
        p.2 (T.child_subset n hnN y hy (Finset.mem_product.mp hp).2))
    rw [T.child_card n hnN x hx,← T.parent_eq n hnN x hx,← T.parent_eq n hnN y hy] at hs
    rw [Finset.sum_range_succ]
    linarith
 theorem ScalarSeparatedTree.grouped_projection_gain {δ K κ : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) {N : ℕ} (T : ScalarSeparatedTree δ N)
    (hbound : ∀ n ≤ N, ∀ x ∈ T.nodes n, |x| ≤ 1)
    (B : Finset ℝ) (hB : B.Nonempty) (hBb : ∀ b ∈ B, 1/3 ≤ b ∧ b ≤ 1)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 → scalarBallMass B u t ≤ K*t^κ*(B.card : ℝ))
    (M : ℕ → ℕ) (hM : ∀ n < N, 83521 ≤ M n)
    (hbranch : ∀ n < N, 2*M n ≤ T.branching n)
    (hgap : ∀ n < N, 15*T.radius n < T.gap n)
    (hscale : ∀ n < N, δ ≤ 5*T.radius n/T.gap n)
    (hsmall : ∀ n < N, 16*(M n:ℝ)^4*K*(5*T.radius n/T.gap n)^κ ≤ 1/4)
    (x : ℝ) (hx : x ∈ T.nodes N) (y : ℝ) (hy : y ∈ T.nodes N) :
    ∃ b ∈ B, ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) ≤
      ((scalarCells δ (T.points N x+(T.points N y).image (fun z => b*z))).card : ℝ) := by
  have hg := T.grouped_projection_log_gain hδ hK hbound B hB hBb hball M hM hbranch hgap hscale hsmall
    N le_rfl x hx y hy
  let q := fun b : ℝ => ((scalarCells δ
    (T.points N x+(T.points N y).image (fun z => b*z))).card : ℝ)
  have hq : ∀ b ∈ B, 0 < q b := fun b _ => scalar_sum_cells_pos _ _
    (T.points_nonempty hδ le_rfl hx) (T.points_nonempty hδ le_rfl hy)
  have hc : 0 < ((T.points N x).card : ℝ) := by exact_mod_cast (T.points_nonempty hδ le_rfl hx).card_pos
  have hlog : Real.log ((T.points N x).card : ℝ) =
      ∑ j ∈ Finset.range N, Real.log (T.branching j : ℝ) := by
    rw [T.points_card hδ N le_rfl x hx,Nat.cast_prod]
    exact Real.log_prod (fun j hj => by exact_mod_cast (T.branch_pos j (Finset.mem_range.mp hj)).ne')
  have he : Real.exp (∑ j ∈ Finset.range N,
      (Real.log (T.branching j : ℝ)+(1/2 : ℝ)*Real.log (M j : ℝ))) =
      ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← hlog,Real.exp_add,Real.exp_log hc]
  have hmean : ((T.points N x).card : ℝ)*Real.exp ((1/2 : ℝ)*(∑ j ∈ Finset.range N, Real.log (M j : ℝ))) ≤
      scalarAverage B q := by
    rw [← he]
    exact (Real.exp_le_exp.mpr hg).trans (scalar_exp_average_log_le B hB q hq)
  apply Finset.exists_le_of_sum_le hB
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hh := (le_div_iff₀ hn).1 hmean
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm,scalarAverage] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchingSuffix
section
namespace OAI
namespace Falconer
 theorem scalar_minimal_heavy_suffix (w : ℕ → ℝ) (theta : ℝ) (N : ℕ)
    (hheavy : theta*(N:ℝ) < ∑ i ∈ Finset.range N, w i) :
    ∃ r : ℕ, 0 < r ∧ r ≤ N ∧
      theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i ∧
      ∀ s < r, (∑ i ∈ Finset.Ico (N-s) N, w i) ≤ theta*(s:ℝ) := by
  let P := fun r : ℕ => theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i
  have hex : ∃ r, P r := by
    refine ⟨N,?_⟩
    simpa only [P,Nat.sub_self,Nat.Ico_zero_eq_range] using hheavy
  let r := Nat.find hex
  have hr : P r := Nat.find_spec hex
  have hrN : r ≤ N := Nat.find_min' hex (by
    simpa only [P,Nat.sub_self,Nat.Ico_zero_eq_range] using hheavy)
  have hr0 : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    simp only [P,hz,Nat.sub_zero,Finset.Ico_self,Finset.sum_empty,Nat.cast_zero,mul_zero,lt_self_iff_false] at hr
  refine ⟨r,hr0,hrN,hr,?_⟩
  intro s hs
  exact le_of_not_gt (Nat.find_min hex hs)
 theorem scalar_heavy_suffix_trim (w : ℕ → ℝ) (theta : ℝ) (N r t : ℕ)
    (hr : r ≤ N) (ht : t < r)
    (hheavy : theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i)
    (hminimal : ∀ s < r, (∑ i ∈ Finset.Ico (N-s) N, w i) ≤ theta*(s:ℝ)) :
    (∑ i ∈ Finset.Ico (N-t) N, w i) ≤ theta*(t:ℝ) ∧
      theta*((r-t:ℕ):ℝ) < ∑ i ∈ Finset.Ico (N-r) (N-t), w i := by
  have htail := hminimal t ht
  have hsum := Finset.sum_Ico_consecutive w (show N-r ≤ N-t by omega) (show N-t ≤ N by omega)
  have hcast : ((r-t:ℕ):ℝ) = (r:ℝ)-(t:ℝ) := Nat.cast_sub ht.le
  refine ⟨htail,?_⟩
  rw [hcast]
  nlinarith
 public def scalarBunchTrim (r : ℕ) : ℕ := if r ≤ 1000 then 0 else r/100
 theorem scalarBunchTrim_lt {r : ℕ} (hr : 0 < r) : scalarBunchTrim r < r := by
  unfold scalarBunchTrim
  split_ifs with h
  · exact hr
  · exact Nat.div_lt_self hr (by decide)
 theorem scalarBunchTrim_budget (r : ℕ) : 100*scalarBunchTrim r ≤ r := by
  unfold scalarBunchTrim
  split_ifs
  · omega
  · have hh := Nat.div_mul_le_self r 100
    omega
 theorem scalarBunchTrim_lower {r : ℕ} (hr : 1000 < r) : r ≤ 200*scalarBunchTrim r := by
  unfold scalarBunchTrim
  rw [if_neg (by omega)]
  have hmod := Nat.mod_lt r (by decide : 0 < 100)
  have hdiv := Nat.mod_add_div r 100
  omega
 theorem scalar_bunch_retained_weight (w : ℕ → ℝ) {theta : ℝ} (htheta : 0 ≤ theta)
    (N r : ℕ) (hr0 : 0 < r) (hr : r ≤ N)
    (hheavy : theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i)
    (hminimal : ∀ s < r, (∑ i ∈ Finset.Ico (N-s) N, w i) ≤ theta*(s:ℝ)) :
    (∑ i ∈ Finset.Ico (N-scalarBunchTrim r) N, w i) ≤ theta*(r:ℝ)/100 ∧
      (99/100:ℝ)*theta*(r:ℝ) <
        ∑ i ∈ Finset.Ico (N-r) (N-scalarBunchTrim r), w i := by
  have hh := scalar_heavy_suffix_trim w theta N r (scalarBunchTrim r) hr (scalarBunchTrim_lt hr0) hheavy hminimal
  have hb : 100*(scalarBunchTrim r:ℝ) ≤ (r:ℝ) := by exact_mod_cast scalarBunchTrim_budget r
  have hcost := mul_le_mul_of_nonneg_left hb htheta
  have hcast : ((r-scalarBunchTrim r:ℕ):ℝ) = (r:ℝ)-(scalarBunchTrim r:ℝ) :=
    Nat.cast_sub (scalarBunchTrim_lt hr0).le
  rw [hcast] at hh
  constructor <;> nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarBunchingLedger
section
namespace OAI
namespace Falconer
public structure ScalarBunch where
  start : ℕ
  cut : ℕ
  stop : ℕ
  start_lt_cut : start < cut
  cut_le_stop : cut ≤ stop
public inductive ScalarBunchChain : ℕ → ℕ → List ScalarBunch → Prop
  | nil (n : ℕ) : ScalarBunchChain n n []
  | cons (b : ScalarBunch) {lo : ℕ} {bs : List ScalarBunch}
      (h : ScalarBunchChain b.start lo bs) : ScalarBunchChain b.stop lo (b :: bs)
public structure ScalarBunchGood (w : ℕ → ℝ) (theta : ℝ) (b : ScalarBunch) : Prop where
  loss : (∑ i ∈ Finset.Ico b.cut b.stop, w i) ≤ theta*((b.stop-b.start:ℕ):ℝ)/100
  retained : (99/100:ℝ)*theta*((b.stop-b.start:ℕ):ℝ) ≤ ∑ i ∈ Finset.Ico b.start b.cut, w i
  trim_budget : 100*(b.stop-b.cut) ≤ b.stop-b.start
  gap : (b.stop = b.cut ∧ b.stop-b.start ≤ 1000) ∨ b.stop-b.start ≤ 200*(b.stop-b.cut)
 theorem scalar_minimal_heavy_suffix_of_exists (w : ℕ → ℝ) (theta : ℝ) (N : ℕ)
    (hex : ∃ r ≤ N, theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i) :
    ∃ r, 0 < r ∧ r ≤ N ∧ theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i ∧
      ∀ s < r, (∑ i ∈ Finset.Ico (N-s) N, w i) ≤ theta*(s:ℝ) := by
  let P := fun r : ℕ => r ≤ N ∧ theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i
  have hex' : ∃ r, P r := hex
  let r := Nat.find hex'
  have hr := Nat.find_spec hex'
  have hr0 : 0 < r := by
    by_contra hh
    have hz : r = 0 := by omega
    have hx := hr.2
    change theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i at hx
    simp only [hz,Nat.sub_zero,Finset.Ico_self,Finset.sum_empty,Nat.cast_zero,mul_zero,lt_self_iff_false] at hx
  refine ⟨r,hr0,hr.1,hr.2,?_⟩
  intro s hs
  have hh := Nat.find_min hex' hs
  exact le_of_not_gt (fun he => hh ⟨by omega,he⟩)
 theorem scalar_bunching_ledger (w : ℕ → ℝ) {theta : ℝ} (htheta : 0 ≤ theta) (N : ℕ) :
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain N lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood w theta b) ∧
      ∀ r ≤ lo, (∑ i ∈ Finset.Ico (lo-r) lo, w i) ≤ theta*(r:ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hex : ∃ r ≤ N, theta*(r:ℝ) < ∑ i ∈ Finset.Ico (N-r) N, w i
    · obtain ⟨r,hr0,hrN,hr,hmin⟩ := scalar_minimal_heavy_suffix_of_exists w theta N hex
      let t := scalarBunchTrim r
      have ht : t < r := scalarBunchTrim_lt hr0
      let b : ScalarBunch := ⟨N-r,N-t,N,by omega,by omega⟩
      have hlen : b.stop-b.start = r := by dsimp [b]; omega
      have htail : b.stop-b.cut = t := by dsimp [b]; omega
      have hgood : ScalarBunchGood w theta b := by
        have hw := scalar_bunch_retained_weight w htheta N r hr0 hrN hr hmin
        refine ⟨?_,?_,?_,?_⟩
        · simpa only [b,hlen] using hw.1
        · exact (show (99/100:ℝ)*theta*((b.stop-b.start:ℕ):ℝ) <
            ∑ i ∈ Finset.Ico b.start b.cut, w i from by simpa only [b,hlen] using hw.2).le
        · rw [hlen,htail]
          exact scalarBunchTrim_budget r
        · by_cases hrs : r ≤ 1000
          · left
            constructor
            · have ht0 : t = 0 := by simp [t,scalarBunchTrim,hrs]
              dsimp [b]
              omega
            · rwa [hlen]
          · right
            rw [hlen,htail]
            exact scalarBunchTrim_lower (by omega)
      obtain ⟨lo,bs,hchain,hgoods,hstop⟩ := ih (N-r) (by omega)
      refine ⟨lo,b :: bs,ScalarBunchChain.cons b hchain,?_,hstop⟩
      intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        exact hgood
      · exact hgoods c hc
    · refine ⟨N,[],ScalarBunchChain.nil N,by simp,?_⟩
      intro r hr
      exact le_of_not_gt (fun h => hex ⟨r,hr,h⟩)
 theorem ScalarBunchChain.start_le {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) : lo ≤ N := by
  induction h with
  | nil n => exact le_rfl
  | cons b h ih => exact ih.trans (b.start_lt_cut.le.trans b.cut_le_stop)
 theorem ScalarBunchChain.total_length {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) : (bs.map (fun b => b.stop-b.start)).sum = N-lo := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have horder : lo ≤ b.start := h.start_le
    have hb := b.start_lt_cut
    have hc := b.cut_le_stop
    omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchingTotals
section
namespace OAI
namespace Falconer
 theorem ScalarBunchChain.weight_partition {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) (w : ℕ → ℝ) :
    (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, w i)).sum +
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, w i)).sum =
        ∑ i ∈ Finset.Ico lo N, w i := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have hp := Finset.sum_Ico_consecutive w h.start_le
      (b.start_lt_cut.le.trans b.cut_le_stop)
    have hb := Finset.sum_Ico_consecutive w b.start_lt_cut.le b.cut_le_stop
    simp only [List.map_cons,List.sum_cons]
    linarith
 theorem ScalarBunchChain.total_trim {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) {w : ℕ → ℝ} {theta : ℝ}
    (hg : ∀ b ∈ bs, ScalarBunchGood w theta b) :
    100*(bs.map (fun b => b.stop-b.cut)).sum ≤ N-lo := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have hb := (hg b (by simp)).trim_budget
    have hi := ih (fun c hc => hg c (by simp [hc]))
    have ho := h.start_le
    have hc := b.cut_le_stop
    have ha := b.start_lt_cut
    simp only [List.map_cons,List.sum_cons]
    omega
 theorem ScalarBunchChain.total_loss {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) {w : ℕ → ℝ} {theta : ℝ}
    (hg : ∀ b ∈ bs, ScalarBunchGood w theta b) :
    (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, w i)).sum ≤
      theta*((N-lo:ℕ):ℝ)/100 := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have hb := (hg b (by simp)).loss
    have hi := ih (fun c hc => hg c (by simp [hc]))
    have he : ((b.stop-lo:ℕ):ℝ) = ((b.stop-b.start:ℕ):ℝ)+((b.start-lo:ℕ):ℝ) := by
      have ho := h.start_le
      have hc := b.cut_le_stop
      have ha := b.start_lt_cut
      exact_mod_cast (show b.stop-lo = (b.stop-b.start)+(b.start-lo) by omega)
    simp only [List.map_cons,List.sum_cons]
    rw [he]
    linarith
 theorem ScalarBunchChain.total_retained {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) {w : ℕ → ℝ} {theta : ℝ}
    (hg : ∀ b ∈ bs, ScalarBunchGood w theta b) :
    (99/100:ℝ)*theta*((N-lo:ℕ):ℝ) ≤
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, w i)).sum := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    have hb := (hg b (by simp)).retained
    have hi := ih (fun c hc => hg c (by simp [hc]))
    have he : ((b.stop-lo:ℕ):ℝ) = ((b.stop-b.start:ℕ):ℝ)+((b.start-lo:ℕ):ℝ) := by
      have ho := h.start_le
      have hc := b.cut_le_stop
      have ha := b.start_lt_cut
      exact_mod_cast (show b.stop-lo = (b.stop-b.start)+(b.start-lo) by omega)
    simp only [List.map_cons,List.sum_cons]
    rw [he]
    linarith
 theorem scalar_bunching_total_weights (w : ℕ → ℝ) {theta : ℝ} (htheta : 0 ≤ theta) (N : ℕ) :
    ∃ lo : ℕ, ∃ bs : List ScalarBunch, ScalarBunchChain N lo bs ∧
      (∀ b ∈ bs, ScalarBunchGood w theta b) ∧
      (∑ i ∈ Finset.range lo, w i) ≤ theta*(lo:ℝ) ∧
      (bs.map (fun b => ∑ i ∈ Finset.Ico b.cut b.stop, w i)).sum ≤ theta*((N-lo:ℕ):ℝ)/100 ∧
      (99/100:ℝ)*theta*((N-lo:ℕ):ℝ) ≤
        (bs.map (fun b => ∑ i ∈ Finset.Ico b.start b.cut, w i)).sum := by
  obtain ⟨lo,bs,h,hg,hs⟩ := scalar_bunching_ledger w htheta N
  refine ⟨lo,bs,h,hg,?_,h.total_loss hg,h.total_retained hg⟩
  simpa only [Nat.sub_self,Nat.Ico_zero_eq_range] using hs lo le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarIncrementSelection
section
namespace OAI
namespace Falconer
 theorem scalar_increment_selection {ι : Type*} {ε R : ℝ} (hε : 0 < ε)
    (I : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ I, |d i| ≤ R)
    (L J : ℕ) (hJ : 0 < J) (hR : R ≤ (L:ℝ)*ε)
    (hsize : (2*L+1)*J ≤ I.card) :
    ∃ F ⊆ I, F.card = J ∧ ∃ a ∈ F, ∀ i ∈ F, |d i-d a| < ε := by
  classical
  let C := Finset.Icc (-(L:ℤ)) (L:ℤ)
  let c := fun i => ⌊d i/ε⌋
  have hC : C.card = 2*L+1 := by
    dsimp [C]
    rw [Int.card_Icc]
    omega
  have hCn : C.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hc : ∀ i ∈ I, c i ∈ C := by
    intro i hi
    have hiR := abs_le.mp (hd i hi)
    have hlu : -(L:ℝ) ≤ d i/ε := (le_div_iff₀ hε).2 (by nlinarith)
    have huu : d i/ε ≤ (L:ℝ) := (div_le_iff₀ hε).2 (by linarith)
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      simpa only [Int.cast_neg,Int.cast_natCast] using hlu
    · have hh := (Int.floor_le (d i/ε)).trans huu
      exact_mod_cast hh
  have hsum : C.card • J ≤ ∑ _i ∈ I, (1:ℕ) := by
    simpa only [hC,nsmul_eq_mul,Finset.sum_const,smul_eq_mul,mul_one] using hsize
  obtain ⟨k,hk,hkJ⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hc hCn hsum
  have hj : J ≤ (I.filter fun i => c i = k).card := by simpa using hkJ
  obtain ⟨F,hF,hFc⟩ := Finset.exists_subset_card_eq hj
  have hFn : F.Nonempty := Finset.card_pos.mp (by rwa [hFc])
  obtain ⟨a,ha⟩ := hFn
  refine ⟨F,hF.trans (Finset.filter_subset _ _),hFc,a,ha,?_⟩
  intro i hi
  exact same_scalar_cell_dist_lt hε ((Finset.mem_filter.mp (hF hi)).2.trans
    (Finset.mem_filter.mp (hF ha)).2.symm)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPartialSums
section
namespace OAI
namespace Falconer
public noncomputable def scalarPartialSum (d : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, d i
 theorem scalar_partial_sum_error {ε a : ℝ} (d : ℕ → ℝ) (J j : ℕ) (hj : j ≤ J)
    (hd : ∀ i < J, |d i-a| ≤ ε) :
    |scalarPartialSum d j-(j:ℝ)*a| ≤ (j:ℝ)*ε := by
  have he : scalarPartialSum d j-(j:ℝ)*a = ∑ i ∈ Finset.range j, (d i-a) := by
    simp only [scalarPartialSum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.range j, |d i-a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, ε := Finset.sum_le_sum (fun i hi => hd i ((Finset.mem_range.mp hi).trans_le hj))
    _ = _ := by simp
 theorem scalar_partial_sum_pair {ε a : ℝ} (d : ℕ → ℝ) (J i j : ℕ)
    (hi : i ≤ J) (hj : j ≤ J) (hd : ∀ k < J, |d k-a| ≤ ε) :
    |(i:ℝ)-(j:ℝ)| * |a| ≤ |scalarPartialSum d i-scalarPartialSum d j|+((i:ℝ)+(j:ℝ))*ε := by
  have h1 := scalar_partial_sum_error d J i hi hd
  have h2 := scalar_partial_sum_error d J j hj hd
  have ht : |(i:ℝ)*a-(j:ℝ)*a| ≤
      |scalarPartialSum d i-(i:ℝ)*a|+|scalarPartialSum d i-scalarPartialSum d j|+
      |scalarPartialSum d j-(j:ℝ)*a| := by
    calc
      _ = |((i:ℝ)*a-scalarPartialSum d i)+
          (scalarPartialSum d i-scalarPartialSum d j)+(scalarPartialSum d j-(j:ℝ)*a)| := by congr 1; ring
      _ ≤ |(i:ℝ)*a-scalarPartialSum d i|+|scalarPartialSum d i-scalarPartialSum d j|+
          |scalarPartialSum d j-(j:ℝ)*a| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_sub_comm ((i:ℝ)*a) (scalarPartialSum d i)]
  rw [← sub_mul,abs_mul] at ht
  nlinarith
 theorem scalar_partial_sums_separated {ε a ρ : ℝ} (hε : 0 ≤ ε)
    (d : ℕ → ℝ) (J : ℕ) (hd : ∀ k < J, |d k-a| ≤ ε)
    (hmargin : ρ+2*(J:ℝ)*ε ≤ |a|) :
    ∀ i ≤ J, ∀ j ≤ J, i ≠ j → ρ ≤ |scalarPartialSum d i-scalarPartialSum d j| := by
  intro i hi j hj hij
  have he : (1:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := by
    have hne : (i:ℤ)-(j:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
    have hh : (1:ℤ) ≤ |(i:ℤ)-(j:ℤ)| := Int.one_le_abs hne
    exact_mod_cast hh
  have ht := scalar_partial_sum_pair d J i j hi hj hd
  have hia : (i:ℝ) ≤ (J:ℝ) := by exact_mod_cast hi
  have hja : (j:ℝ) ≤ (J:ℝ) := by exact_mod_cast hj
  have hbound := mul_le_mul_of_nonneg_right (show (i:ℝ)+(j:ℝ) ≤ 2*(J:ℝ) by linarith) hε
  have ha := mul_le_mul_of_nonneg_right he (abs_nonneg a)
  nlinarith
 theorem scalar_partial_sums_card {ε a ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ)
    (d : ℕ → ℝ) (J : ℕ) (hd : ∀ k < J, |d k-a| ≤ ε)
    (hmargin : ρ+2*(J:ℝ)*ε ≤ |a|) :
    ((Finset.range (J+1)).image (scalarPartialSum d)).card = J+1 := by
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj hij
  by_contra hne
  have h := scalar_partial_sums_separated hε d J hd hmargin i
    (by have := Finset.mem_range.mp hi; omega) j (by have := Finset.mem_range.mp hj; omega) hne
  rw [hij,sub_self,abs_zero] at h
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSwitchSums
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
public noncomputable def scalarSwitchSum {ι : Type*} (I F : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ I, if i ∈ F then q i else p i
 theorem scalar_switch_sum_eq {ι : Type*} (I F : Finset ι) (hFI : F ⊆ I) (p q : ι → ℝ) :
    scalarSwitchSum I F p q = (∑ i ∈ I, p i)+(∑ i ∈ F, (q i-p i)) := by
  have hf : I.filter (fun i => i ∈ F) = F := by
    ext i; simp only [Finset.mem_filter]; exact ⟨And.right,fun hi => ⟨hFI hi,hi⟩⟩
  calc
    _ = ∑ i ∈ I, (p i+(if i ∈ F then q i-p i else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hif : i ∈ F <;> simp [hif]
    _ = (∑ i ∈ I, p i)+(∑ i ∈ I, if i ∈ F then q i-p i else 0) := Finset.sum_add_distrib
    _ = _ := by rw [← Finset.sum_filter,hf]
 theorem scalar_sum_mem_nsmul {ι : Type*} (I : Finset ι) (f : ι → ℝ) (A : Finset ℝ)
    (hf : ∀ i ∈ I, f i ∈ A) : (∑ i ∈ I, f i) ∈ I.card • A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,succ_nsmul,add_comm (f i)]
    exact Finset.add_mem_add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      (hf i (Finset.mem_insert_self i I))
 theorem scalar_switch_sum_mem {ι : Type*} (I F : Finset ι) (p q : ι → ℝ) (A : Finset ℝ)
    (hp : ∀ i ∈ I, p i ∈ A) (hq : ∀ i ∈ I, q i ∈ A) : scalarSwitchSum I F p q ∈ I.card • A := by
  apply scalar_sum_mem_nsmul
  intro i hi
  split_ifs
  · exact hq i hi
  · exact hp i hi
 theorem scalar_switch_prefix_eq {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q : ι → ℝ)
    (e : ℕ → ι) (J j : ℕ) (hj : j ≤ J)
    (he : ∀ i < J, e i ∈ I) (hinj : Set.InjOn e (Finset.range J : Set ℕ)) :
    scalarSwitchSum I ((Finset.range j).image e) p q =
      (∑ i ∈ I, p i)+scalarPartialSum (fun i => q (e i)-p (e i)) j := by
  have hs : (Finset.range j).image e ⊆ I := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact he i ((Finset.mem_range.mp hi).trans_le hj)
  rw [scalar_switch_sum_eq I _ hs p q]
  congr 1
  unfold scalarPartialSum
  exact Finset.sum_image (hinj.mono (by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hj)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSwitchProgression
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 theorem scalar_increment_ordering {ι : Type*} [DecidableEq ι] {ε R ell : ℝ} (hε : 0 < ε)
    (I : Finset ι) (d : ι → ℝ)
    (hlo : ∀ i ∈ I, ell ≤ |d i|) (hhi : ∀ i ∈ I, |d i| ≤ R)
    (L J : ℕ) (hJ : 0 < J) (hR : R ≤ (L:ℝ)*ε)
    (hsize : (2*L+1)*J ≤ I.card) :
    ∃ e : ℕ → ι, (∀ i < J, e i ∈ I) ∧
      Set.InjOn e (Finset.range J : Set ℕ) ∧
      ∃ a : ℝ, ell ≤ |a| ∧ ∀ i < J, |d (e i)-a| < ε := by
  obtain ⟨F,hFI,hFJ,a,ha,hd⟩ := scalar_increment_selection hε I d hhi L J hJ hR hsize
  let E := (Finset.equivFinOfCardEq hFJ).symm
  let e : ℕ → ι := fun i => if hi : i < J then (E ⟨i,hi⟩).val else a
  have he : ∀ i < J, e i ∈ F := by
    intro i hi
    simpa only [e,dif_pos hi] using (E ⟨i,hi⟩).property
  refine ⟨e,fun i hi => hFI (he i hi),?_,d a,hlo a (hFI ha),?_⟩
  · intro i hi j hj heq
    have hiJ := Finset.mem_range.mp hi
    have hjJ := Finset.mem_range.mp hj
    have hE : E ⟨i,hiJ⟩ = E ⟨j,hjJ⟩ := by
      apply Subtype.ext
      simpa only [e,dif_pos hiJ,dif_pos hjJ] using heq
    exact congrArg Fin.val (E.injective hE)
  · intro i hi
    exact hd (e i) (he i hi)
 theorem scalar_switch_progression_error {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q : ι → ℝ)
    (e : ℕ → ι) {ε a : ℝ} (J : ℕ)
    (he : ∀ i < J, e i ∈ I) (hinj : Set.InjOn e (Finset.range J : Set ℕ))
    (hd : ∀ i < J, |q (e i)-p (e i)-a| ≤ ε) :
    ∀ j ≤ J, |scalarSwitchSum I ((Finset.range j).image e) p q-
      ((∑ i ∈ I, p i)+(j:ℝ)*a)| ≤ (j:ℝ)*ε := by
  intro j hj
  rw [scalar_switch_prefix_eq I p q e J j hj he hinj]
  simpa only [add_sub_add_left_eq_sub] using
    scalar_partial_sum_error (fun i => q (e i)-p (e i)) J j hj hd
 theorem scalar_switch_progression_separated {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q : ι → ℝ)
    (e : ℕ → ι) {ε a ρ : ℝ} (hε : 0 ≤ ε) (J : ℕ)
    (he : ∀ i < J, e i ∈ I) (hinj : Set.InjOn e (Finset.range J : Set ℕ))
    (hd : ∀ i < J, |q (e i)-p (e i)-a| ≤ ε)
    (hmargin : ρ+2*(J:ℝ)*ε ≤ |a|) :
    ∀ i ≤ J, ∀ j ≤ J, i ≠ j →
      ρ ≤ |scalarSwitchSum I ((Finset.range i).image e) p q-
        scalarSwitchSum I ((Finset.range j).image e) p q| := by
  intro i hi j hj hij
  rw [scalar_switch_prefix_eq I p q e J i hi he hinj,
    scalar_switch_prefix_eq I p q e J j hj he hinj,add_sub_add_left_eq_sub]
  exact scalar_partial_sums_separated hε _ J hd hmargin i hi j hj hij
 theorem scalar_switch_prefix_displacement {ι : Type*} [DecidableEq ι] (I : Finset ι) (p q : ι → ℝ)
    (e : ℕ → ι) {R : ℝ} (J j : ℕ) (hj : j ≤ J)
    (he : ∀ i < J, e i ∈ I) (hinj : Set.InjOn e (Finset.range J : Set ℕ))
    (hd : ∀ i ∈ I, |q i-p i| ≤ R) :
    |scalarSwitchSum I ((Finset.range j).image e) p q-(∑ i ∈ I, p i)| ≤ (j:ℝ)*R := by
  rw [scalar_switch_prefix_eq I p q e J j hj he hinj,add_sub_cancel_left]
  unfold scalarPartialSum
  calc
    _ ≤ ∑ i ∈ Finset.range j, |q (e i)-p (e i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, R := Finset.sum_le_sum (fun i hi =>
      hd (e i) (he i ((Finset.mem_range.mp hi).trans_le hj)))
    _ = _ := by simp
 theorem scalar_sumset_progression {ι : Type*} [DecidableEq ι] {ε R ell ρ : ℝ}
    (hε : 0 < ε) (I : Finset ι) (p q : ι → ℝ) (A : Finset ℝ)
    (hp : ∀ i ∈ I, p i ∈ A) (hq : ∀ i ∈ I, q i ∈ A)
    (hlo : ∀ i ∈ I, ell ≤ |q i-p i|) (hhi : ∀ i ∈ I, |q i-p i| ≤ R)
    (L J : ℕ) (hJ : 0 < J) (hR : R ≤ (L:ℝ)*ε)
    (hsize : (2*L+1)*J ≤ I.card) (hmargin : ρ+2*(J:ℝ)*ε ≤ ell) :
    ∃ e : ℕ → ι, (∀ i < J, e i ∈ I) ∧
      Set.InjOn e (Finset.range J : Set ℕ) ∧
      ∃ a : ℝ, ell ≤ |a| ∧
        (∀ j ≤ J, scalarSwitchSum I ((Finset.range j).image e) p q ∈ I.card • A) ∧
        (∀ j ≤ J, |scalarSwitchSum I ((Finset.range j).image e) p q-
          ((∑ i ∈ I, p i)+(j:ℝ)*a)| ≤ (j:ℝ)*ε) ∧
        (∀ i ≤ J, ∀ j ≤ J, i ≠ j →
          ρ ≤ |scalarSwitchSum I ((Finset.range i).image e) p q-
            scalarSwitchSum I ((Finset.range j).image e) p q|) := by
  obtain ⟨e,he,hinj,a,ha,hd⟩ := scalar_increment_ordering hε I
    (fun i => q i-p i) hlo hhi L J hJ hR hsize
  have hd' : ∀ i < J, |q (e i)-p (e i)-a| ≤ ε := fun i hi => (hd i hi).le
  exact ⟨e,he,hinj,a,ha,fun _ _ => scalar_switch_sum_mem I _ p q A hp hq,
    scalar_switch_progression_error I p q e J he hinj hd',
    scalar_switch_progression_separated I p q e hε.le J he hinj hd' (hmargin.trans ha)⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarBinaryBranch
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
 public def ScalarBinaryTail {N : ℕ} (n : ℕ) (w : Fin N → Bool) : Prop :=
  ∀ j : Fin N, n ≤ (j:ℕ) → w j = false
public noncomputable def scalarBinaryStep {N k : ℕ} (c : Fin k → Fin N → Bool)
    (n : Fin N) (F : Finset (Fin k)) : Fin k → Fin N → Bool :=
  fun i => if i ∈ F then Function.update (c i) n true else c i
public noncomputable def scalarBinarySum {N k : ℕ} (f : (Fin N → Bool) → ℝ)
    (c : Fin k → Fin N → Bool) : ℝ := ∑ i, f (c i)
 theorem scalar_binary_step_tail {N k : ℕ} (c : Fin k → Fin N → Bool)
    (n : Fin N) (F : Finset (Fin k)) (hc : ∀ i, ScalarBinaryTail n (c i)) :
    ∀ i, ScalarBinaryTail ((n:ℕ)+1) (scalarBinaryStep c n F i) := by
  intro i j hj
  have hjn : j ≠ n := by intro h; subst j; omega
  unfold scalarBinaryStep
  split_ifs
  · rw [Function.update_of_ne hjn]
    exact hc i j (by omega)
  · exact hc i j (by omega)
 theorem scalar_binary_step_sum {N k : ℕ} (f : (Fin N → Bool) → ℝ)
    (c : Fin k → Fin N → Bool) (n : Fin N) (F : Finset (Fin k)) :
    scalarBinarySum f (scalarBinaryStep c n F) =
      scalarSwitchSum Finset.univ F (fun i => f (c i))
        (fun i => f (Function.update (c i) n true)) := by
  apply Finset.sum_congr rfl
  intro i hi
  unfold scalarBinaryStep
  split_ifs <;> rfl
 theorem scalar_binary_sum_mem {N k : ℕ} (f : (Fin N → Bool) → ℝ)
    (A : Finset ℝ) (hf : ∀ w, f w ∈ A) (c : Fin k → Fin N → Bool) :
    scalarBinarySum f c ∈ k • A := by
  simpa [scalarBinarySum] using scalar_sum_mem_nsmul Finset.univ (fun i => f (c i)) A
    (fun i _ => hf (c i))
 theorem scalar_binary_branch {N k : ℕ} (f : (Fin N → Bool) → ℝ)
    (c : Fin k → Fin N → Bool) (n : Fin N) (hc : ∀ i, ScalarBinaryTail n (c i))
    {ε R ell ρ : ℝ} (hε : 0 < ε)
    (hlo : ∀ w, ScalarBinaryTail n w → ell ≤ |f (Function.update w n true)-f w|)
    (hhi : ∀ w, ScalarBinaryTail n w → |f (Function.update w n true)-f w| ≤ R)
    (L J : ℕ) (hJ : 0 < J) (hR : R ≤ (L:ℝ)*ε)
    (hsize : (2*L+1)*J ≤ k) (hmargin : ρ+2*(J:ℝ)*ε ≤ ell) :
    ∃ e : ℕ → Fin k, Set.InjOn e (Finset.range J : Set ℕ) ∧
      (∀ j ≤ J, ∀ i, ScalarBinaryTail ((n:ℕ)+1)
        (scalarBinaryStep c n ((Finset.range j).image e) i)) ∧
      (∀ j ≤ J, |scalarBinarySum f (scalarBinaryStep c n ((Finset.range j).image e))-
        scalarBinarySum f c| ≤ (j:ℝ)*R) ∧
      (∀ i ≤ J, ∀ j ≤ J, i ≠ j →
        ρ ≤ |scalarBinarySum f (scalarBinaryStep c n ((Finset.range i).image e))-
          scalarBinarySum f (scalarBinaryStep c n ((Finset.range j).image e))|) := by
  let p : Fin k → ℝ := fun i => f (c i)
  let q : Fin k → ℝ := fun i => f (Function.update (c i) n true)
  have hl : ∀ i ∈ (Finset.univ : Finset (Fin k)), ell ≤ |q i-p i| :=
    fun i _ => hlo (c i) (hc i)
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin k)), |q i-p i| ≤ R :=
    fun i _ => hhi (c i) (hc i)
  obtain ⟨e,he,hinj,a,ha,hd⟩ := scalar_increment_ordering hε (Finset.univ : Finset (Fin k))
    (fun i => q i-p i) hl hu L J hJ hR (by simpa using hsize)
  refine ⟨e,hinj,fun j _ => scalar_binary_step_tail c n _ hc,?_,?_⟩
  · intro j hj
    rw [scalar_binary_step_sum]
    have hh := scalar_switch_prefix_displacement Finset.univ p q e J j hj he hinj hu
    simpa only [p,q,scalarBinarySum] using hh
  · intro i hi j hj hij
    rw [scalar_binary_step_sum,scalar_binary_step_sum]
    have hh := scalar_switch_progression_separated Finset.univ p q e hε.le J he hinj
      (fun m hm => (hd m hm).le) (hmargin.trans ha) i hi j hj hij
    simpa only [p,q] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBinaryEmbedding
section
namespace OAI
namespace Falconer
 theorem scalar_binary_embedding (N : ℕ) (P : ℕ → Finset ℝ → Prop)
    (lo hi : ℕ → ℝ) (S : Finset ℝ) (hS : P 0 S)
    (hne : ∀ n ≤ N, ∀ E, P n E → E.Nonempty)
    (hstep : ∀ n < N, ∀ E, P n E → ∃ E0 E1 : Finset ℝ,
      E0 ⊆ E ∧ E1 ⊆ E ∧ P (n+1) E0 ∧ P (n+1) E1 ∧
      ∀ x ∈ E0, ∀ y ∈ E1, lo n ≤ |x-y| ∧ |x-y| ≤ hi n) :
    ∃ f : (Fin N → Bool) → ℝ, (∀ w, f w ∈ S) ∧
      ∀ n : Fin N, ∀ w, ScalarBinaryTail n w →
        lo n ≤ |f (Function.update w n true)-f w| ∧
        |f (Function.update w n true)-f w| ≤ hi n := by
  classical
  induction N generalizing P lo hi S with
  | zero =>
    obtain ⟨x,hx⟩ := hne 0 le_rfl S hS
    exact ⟨fun _ => x,fun _ => hx,fun n => Fin.elim0 n⟩
  | succ N ih =>
    obtain ⟨S0,S1,h0S,h1S,hP0,hP1,hcross⟩ := hstep 0 (by omega) S hS
    let P' := fun n E => P (n+1) E
    have hn' : ∀ n ≤ N, ∀ E, P' n E → E.Nonempty := by
      intro n hn E hE
      exact hne (n+1) (by omega) E hE
    have hs' : ∀ n < N, ∀ E, P' n E → ∃ E0 E1 : Finset ℝ,
        E0 ⊆ E ∧ E1 ⊆ E ∧ P' (n+1) E0 ∧ P' (n+1) E1 ∧
        ∀ x ∈ E0, ∀ y ∈ E1, lo (n+1) ≤ |x-y| ∧ |x-y| ≤ hi (n+1) := by
      intro n hn E hE
      exact hstep (n+1) (by omega) E hE
    obtain ⟨f0,hf0,hb0⟩ := ih P' (fun n => lo (n+1)) (fun n => hi (n+1)) S0 hP0 hn' hs'
    obtain ⟨f1,hf1,hb1⟩ := ih P' (fun n => lo (n+1)) (fun n => hi (n+1)) S1 hP1 hn' hs'
    let f : (Fin (N+1) → Bool) → ℝ := fun w => if w 0 = true then f1 (Fin.tail w) else f0 (Fin.tail w)
    refine ⟨f,?_,?_⟩
    · intro w
      dsimp only [f]
      split_ifs
      · exact h1S (hf1 _)
      · exact h0S (hf0 _)
    · intro n
      refine Fin.cases ?_ (fun j => ?_) n
      · intro w hw
        have hw0 : w 0 = false := hw 0 (by simp)
        dsimp only [f]
        simp only [Function.update_self,ite_true,hw0,Bool.false_eq_true,ite_false,Fin.tail_update_zero]
        have hh := hcross (f0 (Fin.tail w)) (hf0 _) (f1 (Fin.tail w)) (hf1 _)
        simpa only [Fin.val_zero,abs_sub_comm] using hh
      · intro w hw
        have hwt : ScalarBinaryTail j (Fin.tail w) := by
          intro q hq
          exact hw q.succ (by simpa only [Fin.val_succ] using Nat.succ_le_succ hq)
        have hzero : (0 : Fin (N+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        dsimp only [f]
        rw [Function.update_of_ne hzero,Fin.tail_update_succ]
        by_cases hw0 : w 0 = true
        · simp only [hw0,ite_true]
          exact hb1 j (Fin.tail w) hwt
        · simp only [if_neg hw0]
          exact hb0 j (Fin.tail w) hwt
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarGridThinning
section
namespace OAI
namespace Falconer
 theorem scalar_floor_distance_lt {δ x y : ℝ} :
    |(⌊x/δ⌋:ℝ)-(⌊y/δ⌋:ℝ)| < |x/δ-y/δ|+1 := by
  have hx0 := Int.floor_le (x/δ)
  have hx1 := Int.lt_floor_add_one (x/δ)
  have hy0 := Int.floor_le (y/δ)
  have hy1 := Int.lt_floor_add_one (y/δ)
  have h1 := le_abs_self (x/δ-y/δ)
  have h2 := neg_le_abs (x/δ-y/δ)
  rw [abs_lt]
  constructor <;> linarith
 theorem scalar_residue_separation {δ x y : ℝ} (hδ : 0 < δ) (M : ℕ)
    (hcell : ⌊x/δ⌋ ≠ ⌊y/δ⌋)
    (hres : ⌊x/δ⌋ % (M:ℤ) = ⌊y/δ⌋ % (M:ℤ)) :
    ((M:ℝ)-1)*δ < |x-y| := by
  have hdvd : (M:ℤ) ∣ ⌊x/δ⌋-⌊y/δ⌋ :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hres)
  have hm : (M:ℤ) ≤ |⌊x/δ⌋-⌊y/δ⌋| := Int.le_abs_of_dvd (sub_ne_zero.mpr hcell) hdvd
  have hmR : (M:ℝ) ≤ |(⌊x/δ⌋:ℝ)-(⌊y/δ⌋:ℝ)| := by exact_mod_cast hm
  have hh := scalar_floor_distance_lt (δ := δ) (x := x) (y := y)
  rw [← sub_div,abs_div,abs_of_pos hδ] at hh
  have hlt : (M:ℝ)-1 < |x-y|/δ := by linarith
  exact (lt_div_iff₀ hδ).mp hlt
 theorem scalar_grid_thinning {δ : ℝ} (hδ : 0 < δ) (E : Finset ℝ)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ |x-y|)
    (M : ℕ) (hM : 0 < M) :
    ∃ F ⊆ E, E.card ≤ M*F.card ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ((M:ℝ)-1)*δ < |x-y| := by
  classical
  by_cases hE : E.Nonempty
  · let code := fun x : ℝ => ⌊x/δ⌋ % (M:ℤ)
    let C := E.image code
    have hC : C.Nonempty := hE.image code
    obtain ⟨c,hc,hmax⟩ := C.exists_max_image (fun k => (E.filter fun x => code x = k).card) hC
    let F := E.filter fun x => code x = c
    have hCsub : C ⊆ Finset.Ico 0 (M:ℤ) := by
      intro k hk
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast hM.ne'),
        Int.emod_lt_of_pos _ (by exact_mod_cast hM)⟩
    have hCc : C.card ≤ M := by
      have hh := Finset.card_le_card hCsub
      simpa only [Int.card_Ico,sub_zero,Int.toNat_natCast] using hh
    refine ⟨F,Finset.filter_subset _ _,?_,?_⟩
    · calc
        E.card = ∑ k ∈ C, (E.filter fun x => code x = k).card := Finset.card_eq_sum_card_image code E
        _ ≤ ∑ _k ∈ C, F.card := Finset.sum_le_sum hmax
        _ = C.card*F.card := by simp
        _ ≤ M*F.card := Nat.mul_le_mul_right _ hCc
    · intro x hx y hy hxy
      have hxE := (Finset.mem_filter.mp hx).1
      have hyE := (Finset.mem_filter.mp hy).1
      have hcell : ⌊x/δ⌋ ≠ ⌊y/δ⌋ := fun hh => hxy (scalarCells_injective hδ hsep hxE hyE hh)
      exact scalar_residue_separation hδ M hcell
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · have hEe : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    subst E
    exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarClosestScale
section
namespace OAI
namespace Falconer
 theorem scalar_closest_pair (E : Finset ℝ) (hE : 2 ≤ E.card) :
    ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧
      ∀ u ∈ E, ∀ v ∈ E, u ≠ v → |x-y| ≤ |u-v| := by
  classical
  let P := (E.product E).filter (fun p => p.1 ≠ p.2)
  have hP : P.Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image (fun p => |p.1-p.2|) hP
  have hp' := Finset.mem_filter.mp hp
  have hpp := Finset.mem_product.mp hp'.1
  refine ⟨p.1,hpp.1,p.2,hpp.2,hp'.2,?_⟩
  intro u hu v hv huv
  exact hmin (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,huv⟩)
 theorem scalar_closest_dyadic_scale (E : Finset ℝ) (hE : 2 ≤ E.card)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ 16) :
    ∃ n : ℕ, (∀ x ∈ E, ∀ y ∈ E, x ≠ y → 8*(1/2:ℝ)^n < |x-y|) ∧
      ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ |x-y| ≤ 16*(1/2:ℝ)^n := by
  obtain ⟨x,hx,y,hy,hxy,hmin⟩ := scalar_closest_pair E hE
  have hg : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨n,hn0,hn1⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < |x-y|/16 by positivity)
    (show |x-y|/16 ≤ 1 by linarith [hdiam x hx y hy])
    (show 0 < (1/2:ℝ) by norm_num) (show (1/2:ℝ) < 1 by norm_num)
  rw [pow_succ] at hn0
  refine ⟨n,?_,x,hx,y,hy,hxy,by linarith⟩
  intro u hu v hv huv
  have hh := hmin u hu v hv huv
  linarith
 theorem scalar_dyadic_scale_indices (n lo hi : ℕ) (g : ℝ)
    (hn0 : 8*(1/2:ℝ)^n < g) (hn1 : g ≤ 16*(1/2:ℝ)^n)
    (hlo : g ≤ (1/2:ℝ)^lo) (hhi : 1024*(1/2:ℝ)^hi ≤ g) :
    lo+3 < n ∧ n+6 ≤ hi := by
  constructor
  · by_contra hn
    have hh : (1/2:ℝ)^(lo+3) ≤ (1/2:ℝ)^n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have he : (1/2:ℝ)^(lo+3) = (1/2:ℝ)^lo/8 := by rw [pow_add]; norm_num; ring
    rw [he] at hh
    linarith
  · by_contra hn
    have hh : (1/2:ℝ)^(n+5) ≤ (1/2:ℝ)^hi :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have he : (1/2:ℝ)^(n+5) = (1/2:ℝ)^n/32 := by rw [pow_add]; norm_num; ring
    rw [he] at hh
    have hp : 0 < (1/2:ℝ)^n := pow_pos (by norm_num) _
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInitialChildren
section
namespace OAI
namespace Falconer
 theorem scalar_initial_children (E : Finset ℝ) (lo hi : ℕ)
    (hsize : 2050 ≤ E.card)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (1/2:ℝ)^hi ≤ |x-y|)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ (1/2:ℝ)^lo) :
    ∃ F ⊆ E, E.card ≤ 1025*F.card ∧ 2 ≤ F.card ∧
      ∃ n : ℕ, lo+3 < n ∧ n+6 ≤ hi ∧
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 8*(1/2:ℝ)^n < |x-y|) ∧
        ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ |x-y| ≤ 16*(1/2:ℝ)^n := by
  obtain ⟨F,hFE,hcard,hFsep⟩ := scalar_grid_thinning (pow_pos (by norm_num) hi) E hsep
    1025 (by norm_num)
  have hFc : 2 ≤ F.card := by omega
  have hFd : ∀ x ∈ F, ∀ y ∈ F, |x-y| ≤ 16 := by
    intro x hx y hy
    have hp : (1/2:ℝ)^lo ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (hdiam x (hFE hx) y (hFE hy)).trans (by linarith)
  obtain ⟨n,hn,x,hx,y,hy,hxy,hbound⟩ := scalar_closest_dyadic_scale F hFc hFd
  have hindex := scalar_dyadic_scale_indices n lo hi |x-y| (hn x hx y hy hxy) hbound
    (hdiam x (hFE hx) y (hFE hy)) (by have hh := hFsep x hx y hy hxy; norm_num at hh; exact hh.le)
  exact ⟨F,hFE,hcard,hFc,n,hindex.1,hindex.2,hn,x,hx,y,hy,hxy,hbound⟩
 theorem scalar_small_children (E : Finset ℝ) (hE : E.Nonempty) (hsize : E.card < 2050) :
    ∃ F ⊆ E, F.card = 1 ∧ E.card ≤ 2050*F.card := by
  obtain ⟨x,hx⟩ := hE
  exact ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simpa using hsize.le⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInitialDyadic
section
namespace OAI
namespace Falconer
 theorem scalar_initial_dyadic_children (E : Finset ℝ) (lo hi : ℕ)
    (hsize : 2050 ≤ E.card)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (1/2:ℝ)^hi ≤ |x-y|)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ (1/2:ℝ)^lo) :
    ∃ F ⊆ E, ∃ k n : ℕ, 1 ≤ k ∧ F.card = 2^k ∧ E.card ≤ 2050*F.card ∧
      lo+3 < n ∧ n+6 ≤ hi ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 8*(1/2:ℝ)^n < |x-y|) ∧
      ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ |x-y| ≤ 16*(1/2:ℝ)^n := by
  classical
  obtain ⟨G,hGE,hGcard,hG2,n,hn0,hn1,hGs,x,hx,y,hy,hxy,hpair⟩ :=
    scalar_initial_children E lo hi hsize hsep hdiam
  let k := Nat.log 2 G.card
  have hk : 1 ≤ k := Nat.log_pos (by decide) hG2
  have hR2 : 2 ≤ 2^k := by
    calc
      2 = 2^1 := rfl
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have hR : 2^k ≤ G.card := Nat.pow_log_le_self 2 (by omega)
  have hpG : ({x,y} : Finset ℝ) ⊆ G := by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hx,hy⟩
  have hpc : ({x,y} : Finset ℝ).card = 2 := by simp [hxy]
  obtain ⟨F,hpF,hFG,hFc⟩ := Finset.exists_subsuperset_card_eq hpG (by rwa [hpc]) hR
  have hGc : G.card ≤ 2*(2^k) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) G.card
    simpa only [k,pow_succ,Nat.mul_comm] using hh.le
  refine ⟨F,hFG.trans hGE,k,n,hk,hFc,?_,hn0,hn1,?_,x,?_,y,?_,hxy,hpair⟩
  · calc
      E.card ≤ 1025*G.card := hGcard
      _ ≤ 1025*(2*(2^k)) := Nat.mul_le_mul_left _ hGc
      _ = 2050*F.card := by rw [hFc]; ring
  · exact fun x hx y hy hxy => hGs x (hFG hx) y (hFG hy) hxy
  · exact hpF (by simp)
  · exact hpF (by simp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPathCenters
section
namespace OAI
namespace Falconer
public noncomputable def scalarPathCenter (p : List (Fin 1 → Bool)) : ℝ :=
  ((⟨0,1⟩ : DyadicCube 1).descendant p).center 0
 theorem scalar_space_dist (x y : Space 1) : dist x y = |x 0-y 0| := by
  rw [PiLp.dist_eq_of_L2]
  simp [Real.dist_eq,Real.sqrt_sq_eq_abs]
 theorem scalarPathCenter_separated {b : ℕ} {p q : List (Fin 1 → Bool)}
    (hp : p.length = b) (hq : q.length = b) (hne : p ≠ q) :
    (1/2:ℝ)^b ≤ |scalarPathCenter p-scalarPathCenter q| := by
  have hh := (⟨0,1⟩ : DyadicCube 1).centers_separated (by norm_num) hp hq hne
  simpa only [scalar_space_dist,scalarPathCenter,div_pow,one_pow] using hh
 theorem scalarPathCenter_injOn {b : ℕ} (C : Finset (List (Fin 1 → Bool)))
    (hlen : ∀ p ∈ C, p.length = b) : Set.InjOn scalarPathCenter (C : Set (List (Fin 1 → Bool))) := by
  intro p hp q hq heq
  by_contra hne
  have hh := scalarPathCenter_separated (hlen p hp) (hlen q hq) hne
  rw [heq,sub_self,abs_zero] at hh
  exact (not_le_of_gt (pow_pos (by norm_num : (0:ℝ) < 1/2) b)) hh
 theorem scalarPathCenter_same_parent {a b : ℕ} {p q : List (Fin 1 → Bool)}
    (hp : p.length = b) (hab : a ≤ b) (heq : p.take a = q.take a) :
    |scalarPathCenter p-scalarPathCenter q| ≤ (1/2:ℝ)^a := by
  have hh := (⟨0,1⟩ : DyadicCube 1).same_ancestor_center_dist (by norm_num) p q hp hab heq
  simpa only [scalar_space_dist,scalarPathCenter,Nat.cast_one,Real.sqrt_one,one_mul,
    div_pow,one_pow] using hh
namespace Regularization
 theorem scalar_prefix_children_length {N a b : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hb : b ≤ N) (p : CellPath 1) :
    ∀ q ∈ prefixChildren L a b p, q.length = b := by
  classical
  intro q hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  have hrN := (mem_cubePaths 1 N r).mp (hL (Finset.mem_filter.mp hr).1)
  simp only [List.length_take,hrN,min_eq_left hb]
 theorem scalar_prefix_children_parent {a b : ℕ} (hab : a ≤ b)
    (L : Finset (CellPath 1)) (p : CellPath 1) :
    ∀ q ∈ prefixChildren L a b p, q.take a = p := by
  classical
  intro q hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  rw [List.take_take,min_eq_left hab]
  exact (Finset.mem_filter.mp hr).2
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInitialPathChildren
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_initial_path_children {N a b : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hab : a ≤ b) (hb : b ≤ N) (p : CellPath 1)
    (hsize : 2050 ≤ (prefixChildren L a b p).card) :
    ∃ K ⊆ prefixChildren L a b p, ∃ k n : ℕ, 1 ≤ k ∧ K.card = 2^k ∧
      (prefixChildren L a b p).card ≤ 2050*K.card ∧ a+3 < n ∧ n+6 ≤ b ∧
      (∀ q ∈ K, ∀ r ∈ K, q ≠ r → 8*(1/2:ℝ)^n < |scalarPathCenter q-scalarPathCenter r|) ∧
      ∃ q ∈ K, ∃ r ∈ K, q ≠ r ∧ |scalarPathCenter q-scalarPathCenter r| ≤ 16*(1/2:ℝ)^n := by
  classical
  let C := prefixChildren L a b p
  let E := C.image scalarPathCenter
  have hlen := scalar_prefix_children_length (a := a) hL hb p
  have hinj := scalarPathCenter_injOn C hlen
  have hEc : E.card = C.card := Finset.card_image_of_injOn hinj
  have hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → (1/2:ℝ)^b ≤ |x-y| := by
    intro x hx y hy hxy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    exact scalarPathCenter_separated (hlen q hq) (hlen r hr)
      (fun heq => hxy (congrArg scalarPathCenter heq))
  have hdiam : ∀ x ∈ E, ∀ y ∈ E, |x-y| ≤ (1/2:ℝ)^a := by
    intro x hx y hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    exact scalarPathCenter_same_parent (hlen q hq) hab
      ((scalar_prefix_children_parent hab L p q hq).trans
        (scalar_prefix_children_parent hab L p r hr).symm)
  obtain ⟨F,hFE,k,n,hk,hFc,hcard,hn0,hn1,hsepF,q,hq,r,hr,hqr,hpair⟩ :=
    scalar_initial_dyadic_children E a b (by simpa only [hEc] using hsize) hsep hdiam
  obtain ⟨K,hKC,hKF⟩ := Finset.subset_image_iff.mp hFE
  have hKc : K.card = F.card := by
    rw [← hKF]
    exact (Finset.card_image_of_injOn (hinj.mono hKC)).symm
  have hKmem : ∀ q ∈ K, scalarPathCenter q ∈ F := by
    intro q hq
    rw [← hKF]
    exact Finset.mem_image_of_mem scalarPathCenter hq
  refine ⟨K,hKC,k,n,hk,hKc.trans hFc,?_,hn0,hn1,?_,?_⟩
  · simpa only [hEc,← hKc] using hcard
  · intro q hq r hr hqr
    exact hsepF _ (hKmem q hq) _ (hKmem r hr)
      (fun heq => hqr (hinj (hKC hq) (hKC hr) heq))
  · rw [← hKF] at hq hr
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r',hr',rfl⟩ := Finset.mem_image.mp hr
    exact ⟨q',hq',r',hr',fun heq => hqr (congrArg scalarPathCenter heq),hpair⟩
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarPrefixPruning
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPruneLeaves (L : Finset (CellPath 1)) (a b : ℕ)
    (K : CellPath 1 → Finset (CellPath 1)) : Finset (CellPath 1) := by
  classical
  exact L.filter fun q => q.take b ∈ K (q.take a)
 theorem scalarPruneLeaves_subset (L : Finset (CellPath 1)) (a b : ℕ)
    (K : CellPath 1 → Finset (CellPath 1)) : scalarPruneLeaves L a b K ⊆ L := by
  classical
  exact Finset.filter_subset _ _
 theorem scalarPruneLeaves_children (L : Finset (CellPath 1)) (a b : ℕ)
    (K : CellPath 1 → Finset (CellPath 1)) (p : CellPath 1)
    (hK : K p ⊆ prefixChildren L a b p) :
    prefixChildren (scalarPruneLeaves L a b K) a b p = K p := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    have hqa := (Finset.mem_filter.mp hq).2
    have hqK := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    rwa [hqa] at hqK
  · intro hc
    obtain ⟨q,hq,hqc⟩ := Finset.mem_image.mp (hK hc)
    have hqa := (Finset.mem_filter.mp hq).2
    apply Finset.mem_image.mpr
    refine ⟨q,?_,hqc⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_,hqa⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,by rw [hqa,hqc]; exact hc⟩
 theorem scalarPruneLeaves_fiber (L : Finset (CellPath 1)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (K : CellPath 1 → Finset (CellPath 1))
    {q : CellPath 1} (hq : q ∈ scalarPruneLeaves L a b K) :
    prefixFiber (scalarPruneLeaves L a b K) c (q.take c) = prefixFiber L c (q.take c) := by
  classical
  ext r
  simp only [prefixFiber,Finset.mem_filter]
  constructor
  · rintro ⟨hr,he⟩
    exact ⟨scalarPruneLeaves_subset L a b K hr,he⟩
  · rintro ⟨hr,he⟩
    have ha : r.take a = q.take a := take_eq_of_take_eq (hab.trans hbc) he
    have hb : r.take b = q.take b := take_eq_of_take_eq hbc he
    have hqK := (Finset.mem_filter.mp hq).2
    exact ⟨Finset.mem_filter.mpr ⟨hr,by rw [ha,hb]; exact hqK⟩,he⟩
 theorem scalarPruneLeaves_lower_children (L : Finset (CellPath 1)) {a b c d : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (K : CellPath 1 → Finset (CellPath 1))
    {q : CellPath 1} (hq : q ∈ scalarPruneLeaves L a b K) :
    prefixChildren (scalarPruneLeaves L a b K) c d (q.take c) = prefixChildren L c d (q.take c) := by
  unfold prefixChildren
  rw [scalarPruneLeaves_fiber L hab hbc K hq]
 theorem scalarPruneLeaves_fiber_card (L : Finset (CellPath 1)) {a b : ℕ}
    (hab : a ≤ b) (K : CellPath 1 → Finset (CellPath 1)) (p : CellPath 1)
    (hK : K p ⊆ prefixChildren L a b p) :
    (prefixFiber (scalarPruneLeaves L a b K) a p).card =
      ∑ c ∈ K p, (prefixFiber L b c).card := by
  classical
  rw [prefixFiber_card_sum hab,scalarPruneLeaves_children L a b K p hK]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨q,hq,hqc⟩ := Finset.mem_image.mp (hK hc)
  have hqa := (Finset.mem_filter.mp hq).2
  have hq' : q ∈ scalarPruneLeaves L a b K :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,by rw [hqa,hqc]; exact hc⟩
  rw [← hqc,scalarPruneLeaves_fiber L hab le_rfl K hq']
 theorem scalar_prefix_children_card_le {N a b : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hab : a ≤ b) (hb : b ≤ N) (p : CellPath 1) :
    (prefixChildren L a b p).card ≤ 2^(b-a) := by
  classical
  have hsub : prefixChildren L a b p ⊆
      (cubePaths 1 (b-a)).image (fun q => p ++ q) := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    have hqa := (Finset.mem_filter.mp hq).2
    have hlen := (mem_cubePaths 1 N q).mp (hL (Finset.mem_filter.mp hq).1)
    refine Finset.mem_image.mpr ⟨(q.take b).drop a,?_,?_⟩
    · simp only [mem_cubePaths,List.length_drop,List.length_take,hlen,min_eq_left hb]
    · have hh := List.take_append_drop a (q.take b)
      simpa only [List.take_take,min_eq_left hab,hqa] using hh
  calc
    _ ≤ ((cubePaths 1 (b-a)).image (fun q => p ++ q)).card := Finset.card_le_card hsub
    _ ≤ (cubePaths 1 (b-a)).card := Finset.card_image_le
    _ = _ := by simp only [card_cubePaths,one_mul]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarChildChoice
section
namespace OAI
namespace Falconer.Regularization
public def ScalarChildChoice (L : Finset (CellPath 1)) (a b : ℕ) (p : CellPath 1)
    (K : Finset (CellPath 1)) (k n : ℕ) : Prop :=
  K ⊆ prefixChildren L a b p ∧ K.card = 2^k ∧ k ≤ b-a ∧ a ≤ n ∧ n ≤ b ∧
    (prefixChildren L a b p).card ≤ 2050*K.card ∧
    (k = 0 ∨ (a+3 < n ∧ n+6 ≤ b ∧
      (∀ q ∈ K, ∀ r ∈ K, q ≠ r → 8*(1/2:ℝ)^n < |scalarPathCenter q-scalarPathCenter r|) ∧
      ∃ q ∈ K, ∃ r ∈ K, q ≠ r ∧ |scalarPathCenter q-scalarPathCenter r| ≤ 16*(1/2:ℝ)^n))
 theorem exists_scalar_child_choice {N a b : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hab : a ≤ b) (hb : b ≤ N)
    (p : CellPath 1) (hp : p ∈ L.image (List.take a)) :
    ∃ K k n, ScalarChildChoice L a b p K k n := by
  classical
  let C := prefixChildren L a b p
  by_cases hlarge : 2050 ≤ C.card
  · obtain ⟨K,hK,k,n,hk,hcard,hkeep,hn0,hn1,hsep,hpair⟩ :=
      scalar_initial_path_children L hL hab hb p hlarge
    have hkB : k ≤ b-a := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← hcard]
      exact (Finset.card_le_card hK).trans (scalar_prefix_children_card_le hL hab hb p)
    exact ⟨K,k,n,hK,hcard,hkB,by omega,by omega,hkeep,Or.inr ⟨hn0,hn1,hsep,hpair⟩⟩
  · have hCn : C.Nonempty := (prefixFiber_nonempty hp).image (List.take b)
    obtain ⟨q,hq⟩ := hCn
    refine ⟨{q},0,a,Finset.singleton_subset_iff.mpr hq,by simp,by omega,le_rfl,hab,?_,Or.inl rfl⟩
    simp only [Finset.card_singleton,mul_one]
    change C.card ≤ 2050
    omega
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarTaggedPruning
section
namespace OAI
namespace Falconer
 theorem scalar_tagged_child_pruning {ι α τ : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq τ]
    (P : Finset ι) (hP : P.Nonempty) (C F : ι → Finset α) (tag : ι → τ)
    (D H : ℕ) (hF : ∀ p ∈ P, F p ⊆ C p)
    (hd : (P : Set ι).PairwiseDisjoint C)
    (hkeep : ∀ p ∈ P, (C p).card ≤ D*(F p).card)
    (htags : (P.image tag).card ≤ H) :
    ∃ t ∈ P.image tag, (P.biUnion C).card ≤
      D*H*((P.filter fun p => tag p = t).biUnion F).card := by
  classical
  let T := P.image tag
  let w := fun t => ∑ p ∈ P.filter (fun p => tag p = t), (F p).card
  obtain ⟨t,ht,hmax⟩ := T.exists_max_image w (hP.image tag)
  have hFd : (P : Set ι).PairwiseDisjoint F := by
    intro p hp q hq hpq
    exact (hd hp hq hpq).mono (hF p hp) (hF q hq)
  have hsubset : (P.filter fun p => tag p = t : Finset ι) ⊆ P := Finset.filter_subset _ _
  have hv : ((P.filter fun p => tag p = t).biUnion F).card = w t := by
    apply Finset.card_biUnion
    intro p hp q hq hpq
    exact hFd (hsubset hp) (hsubset hq) hpq
  have hsum : (∑ p ∈ P, (F p).card) = ∑ t ∈ T, w t := by
    exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem tag hp) _).symm
  refine ⟨t,ht,?_⟩
  rw [hv]
  calc
    (P.biUnion C).card = ∑ p ∈ P, (C p).card := Finset.card_biUnion hd
    _ ≤ ∑ p ∈ P, D*(F p).card := Finset.sum_le_sum hkeep
    _ = D*(∑ p ∈ P, (F p).card) := (Finset.mul_sum _ _ _).symm
    _ = D*(∑ t ∈ T, w t) := by rw [hsum]
    _ ≤ D*(∑ _t ∈ T, w t) := Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
    _ = D*(T.card*w t) := by simp
    _ ≤ D*(H*w t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htags)
    _ = D*H*w t := by ring
 theorem scalar_equal_fiber_card {ι α : Type*} [DecidableEq ι] [DecidableEq α] (P : Finset ι) (C : ι → Finset α)
    (hd : (P : Set ι).PairwiseDisjoint C) (m : ℕ)
    (hc : ∀ p ∈ P, (C p).card = m) : (P.biUnion C).card = P.card*m := by
  classical
  rw [Finset.card_biUnion hd]
  calc
    _ = ∑ _p ∈ P, m := Finset.sum_congr rfl hc
    _ = _ := by simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarTaggedPrefix
section
namespace OAI
namespace Falconer.Regularization
 theorem prefixFiber_pairwise_disjoint (L : Finset (CellPath 1)) (a : ℕ)
    (P : Finset (CellPath 1)) : (P : Set (CellPath 1)).PairwiseDisjoint (prefixFiber L a) := by
  classical
  intro p _ q _ hpq
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
 theorem prefixFiber_biUnion (L : Finset (CellPath 1)) (a : ℕ) :
    (L.image (List.take a)).biUnion (prefixFiber L a) = L := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨p,_,hq⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hq).1
  · intro hq
    exact Finset.mem_biUnion.mpr ⟨q.take a,Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
 theorem scalarPruneLeaves_fiber_uniform (L : Finset (CellPath 1)) {a b : ℕ}
    (hab : a ≤ b) (K : CellPath 1 → Finset (CellPath 1)) (p : CellPath 1)
    (hK : K p ⊆ prefixChildren L a b p) (m : ℕ)
    (hm : ∀ c ∈ prefixChildren L a b p, (prefixFiber L b c).card = m) :
    (prefixFiber (scalarPruneLeaves L a b K) a p).card = (K p).card*m := by
  rw [scalarPruneLeaves_fiber_card L hab K p hK]
  calc
    _ = ∑ _c ∈ K p, m := Finset.sum_congr rfl (fun c hc => hm c (hK hc))
    _ = _ := by simp
 theorem scalar_tagged_prefix_prune (L : Finset (CellPath 1)) (hL : L.Nonempty)
    {a b : ℕ} (hab : a ≤ b) (K : CellPath 1 → Finset (CellPath 1))
    {τ : Type*} [DecidableEq τ] (tag : CellPath 1 → τ) (D H m : ℕ)
    (hK : ∀ p ∈ L.image (List.take a), K p ⊆ prefixChildren L a b p)
    (hkeep : ∀ p ∈ L.image (List.take a), (prefixChildren L a b p).card ≤ D*(K p).card)
    (hm : ∀ c ∈ L.image (List.take b), (prefixFiber L b c).card = m)
    (htags : ((L.image (List.take a)).image tag).card ≤ H) :
    ∃ t ∈ (L.image (List.take a)).image tag,
      let Kt := fun p => if tag p = t then K p else ∅
      L.card ≤ D*H*(scalarPruneLeaves L a b Kt).card ∧
      ∀ q ∈ scalarPruneLeaves L a b Kt, tag (q.take a) = t := by
  classical
  let P := L.image (List.take a)
  let R := scalarPruneLeaves L a b K
  let C := prefixFiber L a
  let F := prefixFiber R a
  have hFC : ∀ p ∈ P, F p ⊆ C p := by
    intro p _ q hq
    exact Finset.mem_filter.mpr ⟨scalarPruneLeaves_subset L a b K (Finset.mem_filter.mp hq).1,
      (Finset.mem_filter.mp hq).2⟩
  have hcards : ∀ p ∈ P, (C p).card ≤ D*(F p).card := by
    intro p hp
    have hm' : ∀ c ∈ prefixChildren L a b p, (prefixFiber L b c).card = m :=
      fun c hc => hm c (prefixChildren_mem_image hc)
    have hc : (C p).card = (prefixChildren L a b p).card*m := by
      rw [prefixFiber_card_sum hab]
      calc
        _ = ∑ _c ∈ prefixChildren L a b p, m := Finset.sum_congr rfl hm'
        _ = _ := by simp
    have hf : (F p).card = (K p).card*m := scalarPruneLeaves_fiber_uniform L hab K p (hK p hp) m hm'
    rw [hc,hf]
    calc
      _ ≤ (D*(K p).card)*m := Nat.mul_le_mul_right m (hkeep p hp)
      _ = _ := by ring
  obtain ⟨t,ht,hbound⟩ := scalar_tagged_child_pruning P (hL.image (List.take a)) C F tag D H hFC
    (prefixFiber_pairwise_disjoint L a P) hcards htags
  let Kt := fun p => if tag p = t then K p else ∅
  have heq : (P.filter fun p => tag p = t).biUnion F = scalarPruneLeaves L a b Kt := by
    ext q
    constructor
    · intro hq
      obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
      have hpt := (Finset.mem_filter.mp hp).2
      have hqa := (Finset.mem_filter.mp hq).2
      have hqR := (Finset.mem_filter.mp hq).1
      have hqL := scalarPruneLeaves_subset L a b K hqR
      have hqK := (Finset.mem_filter.mp hqR).2
      apply Finset.mem_filter.mpr
      refine ⟨hqL,?_⟩
      change q.take b ∈ if tag (q.take a) = t then K (q.take a) else ∅
      rw [hqa,if_pos hpt]
      rwa [hqa] at hqK
    · intro hq
      have hqL := (Finset.mem_filter.mp hq).1
      have hqKt := (Finset.mem_filter.mp hq).2
      have hqt : tag (q.take a) = t := by
        by_contra hh
        simp only [Kt,if_neg hh,Finset.notMem_empty] at hqKt
      have hqK : q.take b ∈ K (q.take a) := by
        simpa only [Kt,if_pos hqt] using hqKt
      exact Finset.mem_biUnion.mpr ⟨q.take a,
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqL,hqt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqL,hqK⟩,rfl⟩⟩
  refine ⟨t,ht,?_,?_⟩
  · rw [← heq,← prefixFiber_biUnion L a]
    exact hbound
  · intro q hq
    have hh := (Finset.mem_filter.mp hq).2
    by_contra hqt
    simp only [if_neg hqt,Finset.notMem_empty] at hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.ScalarBlockPruning
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_block_pruning {N a b : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (hab : a ≤ b) (hb : b ≤ N)
    (m : ℕ) (hm : ∀ c ∈ L.image (List.take b), (prefixFiber L b c).card = m) :
    ∃ K : CellPath 1 → Finset (CellPath 1), ∃ k n : ℕ,
      let Q := scalarPruneLeaves L a b K
      Q.Nonempty ∧ Q ⊆ L ∧ L.card ≤ 2050*(b-a+1)^2*Q.card ∧
      ∀ p ∈ Q.image (List.take a),
        ScalarChildChoice L a b p (K p) k n ∧
        prefixChildren Q a b p = K p ∧ (prefixFiber Q a p).card = 2^k*m := by
  classical
  let P := L.image (List.take a)
  have hex : ∀ p : CellPath 1, ∃ F k n, p ∈ P → ScalarChildChoice L a b p F k n := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨F,k,n,hdata⟩ := exists_scalar_child_choice L hL hab hb p hp
      exact ⟨F,k,n,fun _ => hdata⟩
    · exact ⟨∅,0,a,fun h => False.elim (hp h)⟩
  choose K k n hdata using hex
  let tag := fun p => (k p,n p)
  have htags : (P.image tag).card ≤ (b-a+1)^2 := by
    have hsub : P.image tag ⊆ (Finset.range (b-a+1)).product (Finset.Icc a b) := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      have hd := hdata p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd.2.2.1),
        Finset.mem_Icc.mpr ⟨hd.2.2.2.1,hd.2.2.2.2.1⟩⟩
    have hc : (Finset.Icc a b).card = b-a+1 := by rw [Nat.card_Icc]; omega
    calc
      _ ≤ ((Finset.range (b-a+1)).product (Finset.Icc a b)).card := Finset.card_le_card hsub
      _ = (Finset.range (b-a+1)).card*(Finset.Icc a b).card := Finset.card_product _ _
      _ = _ := by rw [Finset.card_range,hc,pow_two]
  obtain ⟨t,ht,hbound,_⟩ := scalar_tagged_prefix_prune L hne hab K tag 2050 ((b-a+1)^2) m
    (fun p hp => (hdata p hp).1) (fun p hp => (hdata p hp).2.2.2.2.2.1) hm htags
  let Kt := fun p => if tag p = t then K p else ∅
  let Q := scalarPruneLeaves L a b Kt
  have hQne : Q.Nonempty := by
    apply Finset.card_pos.mp
    have hc := hne.card_pos
    by_contra hh
    have hz : Q.card = 0 := by omega
    change L.card ≤ 2050*(b-a+1)^2*Q.card at hbound
    rw [hz,mul_zero] at hbound
    omega
  have hQsub : Q ⊆ L := scalarPruneLeaves_subset L a b Kt
  have hcommon : ∀ p ∈ Q.image (List.take a), p ∈ P ∧ tag p = t := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨Finset.mem_image_of_mem _ (hQsub hq),?_⟩
    have hh := (Finset.mem_filter.mp hq).2
    by_contra hqt
    simp only [Kt,if_neg hqt,Finset.notMem_empty] at hh
  refine ⟨Kt,t.1,t.2,hQne,hQsub,hbound,?_⟩
  intro p hp
  have hcp := hcommon p hp
  have htag : (k p,n p) = t := hcp.2
  have hk : k p = t.1 := congrArg Prod.fst htag
  have hn : n p = t.2 := congrArg Prod.snd htag
  have hKt : Kt p = K p := by dsimp only [Kt]; rw [if_pos hcp.2]
  have hd : ScalarChildChoice L a b p (Kt p) t.1 t.2 := by
    rw [hKt,← hk,← hn]
    exact hdata p hcp.1
  refine ⟨hd,scalarPruneLeaves_children L a b Kt p hd.1,?_⟩
  have hmass := scalarPruneLeaves_fiber_uniform L hab Kt p hd.1 m
    (fun c hc => hm c (prefixChildren_mem_image hc))
  rw [hd.2.1] at hmass
  exact hmass
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarBranchingLevel
section
namespace OAI
namespace Falconer.Regularization
public structure ScalarBranchingLevel (L : Finset (CellPath 1)) (a b k n : ℕ) : Prop where
  exponent_le : k ≤ b-a
  level_lo : a ≤ n
  level_hi : n ≤ b
  children_card : ∀ p ∈ L.image (List.take a), (prefixChildren L a b p).card = 2^k
  fork_geometry : ∀ p ∈ L.image (List.take a), k = 0 ∨
    (a+3 < n ∧ n+6 ≤ b ∧
      (∀ q ∈ prefixChildren L a b p, ∀ r ∈ prefixChildren L a b p,
        q ≠ r → 8*(1/2:ℝ)^n < |scalarPathCenter q-scalarPathCenter r|) ∧
      ∃ q ∈ prefixChildren L a b p, ∃ r ∈ prefixChildren L a b p,
        q ≠ r ∧ |scalarPathCenter q-scalarPathCenter r| ≤ 16*(1/2:ℝ)^n)
 theorem ScalarBranchingLevel.prune {L : Finset (CellPath 1)} {a b k n c d : ℕ}
    (h : ScalarBranchingLevel L a b k n) (hcd : c ≤ d) (hda : d ≤ a)
    (K : CellPath 1 → Finset (CellPath 1)) :
    ScalarBranchingLevel (scalarPruneLeaves L c d K) a b k n := by
  classical
  refine ⟨h.exponent_le,h.level_lo,h.level_hi,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [scalarPruneLeaves_lower_children L hcd hda K hq]
    exact h.children_card _ (Finset.mem_image_of_mem _ (scalarPruneLeaves_subset L c d K hq))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [scalarPruneLeaves_lower_children L hcd hda K hq]
    exact h.fork_geometry _ (Finset.mem_image_of_mem _ (scalarPruneLeaves_subset L c d K hq))
 theorem scalar_block_pruning_level {N a b : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (hab : a ≤ b) (hb : b ≤ N)
    (m : ℕ) (hm : ∀ c ∈ L.image (List.take b), (prefixFiber L b c).card = m) :
    ∃ K : CellPath 1 → Finset (CellPath 1), ∃ k n : ℕ,
      let Q := scalarPruneLeaves L a b K
      Q.Nonempty ∧ Q ⊆ L ∧ L.card ≤ 2050*(b-a+1)^2*Q.card ∧
      ScalarBranchingLevel Q a b k n ∧
      ∀ p ∈ Q.image (List.take a), (prefixFiber Q a p).card = 2^k*m := by
  classical
  obtain ⟨K,k,n,hne',hsub,hcard,hdata⟩ := scalar_block_pruning L hL hne hab hb m hm
  let Q := scalarPruneLeaves L a b K
  obtain ⟨q,hq⟩ := hne'
  have hp := Finset.mem_image_of_mem (List.take a) hq
  have hd := (hdata _ hp).1
  refine ⟨K,k,n,⟨q,hq⟩,hsub,hcard,?_,fun p hp => (hdata p hp).2.2⟩
  refine ⟨hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,?_,?_⟩
  · intro p hp
    rw [(hdata p hp).2.1]
    exact (hdata p hp).1.2.1
  · intro p hp
    rw [(hdata p hp).2.1]
    exact (hdata p hp).1.2.2.2.2.2.2
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarForkGeometry
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_prefix_leaf_center_dist {N b : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hb : b ≤ N) {c u : CellPath 1}
    (hu : u ∈ prefixFiber L b c) :
    |scalarPathCenter u-scalarPathCenter c| ≤ (1/2:ℝ)^b := by
  classical
  have huL := (Finset.mem_filter.mp hu).1
  have huc := (Finset.mem_filter.mp hu).2
  have huN := (mem_cubePaths 1 N u).mp (hL huL)
  have hcc : c.take b = c := by rw [← huc,List.take_take,min_self]
  exact scalarPathCenter_same_parent huN hb (huc.trans hcc.symm)
 theorem scalar_fork_leaf_bounds {N a b k n : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (hb : b ≤ N) (hlevel : ScalarBranchingLevel L a b k n)
    (hk : k ≠ 0) {p : CellPath 1} (hp : p ∈ L.image (List.take a)) :
    ∃ c ∈ prefixChildren L a b p, ∃ d ∈ prefixChildren L a b p, c ≠ d ∧
      ∀ u ∈ prefixFiber L b c, ∀ v ∈ prefixFiber L b d,
        6*(1/2:ℝ)^n ≤ |scalarPathCenter u-scalarPathCenter v| ∧
        |scalarPathCenter u-scalarPathCenter v| ≤ 18*(1/2:ℝ)^n := by
  rcases hlevel.fork_geometry p hp with hz | ⟨_,_,hsep,c,hc,d,hd,hcd,hpair⟩
  · exact False.elim (hk hz)
  refine ⟨c,hc,d,hd,hcd,?_⟩
  intro u hu v hv
  have hu0 := scalar_prefix_leaf_center_dist hL hb hu
  have hv0 := scalar_prefix_leaf_center_dist hL hb hv
  have hsc := hsep c hc d hd hcd
  have hscale : (1/2:ℝ)^b ≤ (1/2:ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlevel.level_hi
  have hlow : |scalarPathCenter c-scalarPathCenter d| ≤
      |scalarPathCenter u-scalarPathCenter c|+|scalarPathCenter u-scalarPathCenter v|+
        |scalarPathCenter v-scalarPathCenter d| := by
    calc
      _ ≤ |scalarPathCenter c-scalarPathCenter u|+|scalarPathCenter u-scalarPathCenter d| := abs_sub_le _ _ _
      _ ≤ |scalarPathCenter c-scalarPathCenter u|+
          (|scalarPathCenter u-scalarPathCenter v|+|scalarPathCenter v-scalarPathCenter d|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm (scalarPathCenter c) (scalarPathCenter u)]; ring
  have hupp : |scalarPathCenter u-scalarPathCenter v| ≤
      |scalarPathCenter u-scalarPathCenter c|+|scalarPathCenter c-scalarPathCenter d|+
        |scalarPathCenter v-scalarPathCenter d| := by
    calc
      _ ≤ |scalarPathCenter u-scalarPathCenter c|+|scalarPathCenter c-scalarPathCenter v| := abs_sub_le _ _ _
      _ ≤ |scalarPathCenter u-scalarPathCenter c|+
          (|scalarPathCenter c-scalarPathCenter d|+|scalarPathCenter d-scalarPathCenter v|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm (scalarPathCenter d) (scalarPathCenter v)]; ring
  constructor <;> linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSelectedForks
section
namespace OAI
namespace Falconer.Regularization
 theorem prefixFiber_child_subset {L : Finset (CellPath 1)} {a b : ℕ}
    (hab : a ≤ b) {p c : CellPath 1} (hc : c ∈ prefixChildren L a b p) :
    prefixFiber L b c ⊆ prefixFiber L a p := by
  classical
  rw [← prefixFiber_parent_filter hab hc]
  exact Finset.filter_subset _ _
 theorem prefixFiber_nested {L : Finset (CellPath 1)} {a b : ℕ}
    (hab : a ≤ b) {p q : CellPath 1} (hq : q ∈ prefixFiber L a p) :
    prefixFiber L b (q.take b) ⊆ prefixFiber L a p := by
  classical
  intro u hu
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
    (take_eq_of_take_eq hab (Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hq).2⟩
 theorem scalar_selected_binary_forks {N : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (hne : Q.Nonempty) (t : ℕ)
    (a b k n : ℕ → ℕ)
    (hab : ∀ i < t, a i ≤ b i) (hnext : ∀ i < t, b i ≤ a (i+1))
    (hb : ∀ i < t, b i ≤ N)
    (hlevel : ∀ i < t, ScalarBranchingLevel Q (a i) (b i) (k i) (n i))
    (hk : ∀ i < t, k i ≠ 0) :
    ∃ f : (Fin t → Bool) → ℝ, (∀ w, f w ∈ Q.image scalarPathCenter) ∧
      ∀ i : Fin t, ∀ w, ScalarBinaryTail i w →
        6*(1/2:ℝ)^(n i) ≤ |f (Function.update w i true)-f w| ∧
        |f (Function.update w i true)-f w| ≤ 18*(1/2:ℝ)^(n i) := by
  classical
  let P : ℕ → Finset ℝ → Prop := fun i E =>
    ∃ p ∈ Q.image (List.take (a i)), E = (prefixFiber Q (a i) p).image scalarPathCenter
  have hPn : ∀ i ≤ t, ∀ E, P i E → E.Nonempty := by
    intro i _ E hE
    obtain ⟨p,hp,rfl⟩ := hE
    exact (prefixFiber_nonempty hp).image scalarPathCenter
  have hstep : ∀ i < t, ∀ E, P i E → ∃ E0 E1 : Finset ℝ,
      E0 ⊆ E ∧ E1 ⊆ E ∧ P (i+1) E0 ∧ P (i+1) E1 ∧
      ∀ x ∈ E0, ∀ y ∈ E1,
        6*(1/2:ℝ)^(n i) ≤ |x-y| ∧ |x-y| ≤ 18*(1/2:ℝ)^(n i) := by
    intro i hi E hE
    obtain ⟨p,hp,rfl⟩ := hE
    obtain ⟨c,hc,d,hd,_,hfork⟩ := scalar_fork_leaf_bounds hQ (hb i hi) (hlevel i hi) (hk i hi) hp
    obtain ⟨u,hu⟩ := prefixFiber_nonempty (prefixChildren_mem_image hc)
    obtain ⟨v,hv⟩ := prefixFiber_nonempty (prefixChildren_mem_image hd)
    let E0 := (prefixFiber Q (a (i+1)) (u.take (a (i+1)))).image scalarPathCenter
    let E1 := (prefixFiber Q (a (i+1)) (v.take (a (i+1)))).image scalarPathCenter
    have h0 := prefixFiber_nested (hnext i hi) hu
    have h1 := prefixFiber_nested (hnext i hi) hv
    have h0P := prefixFiber_child_subset (hab i hi) hc
    have h1P := prefixFiber_child_subset (hab i hi) hd
    refine ⟨E0,E1,Finset.image_subset_image (h0.trans h0P),
      Finset.image_subset_image (h1.trans h1P),?_,?_,?_⟩
    · exact ⟨u.take (a (i+1)),Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1,rfl⟩
    · exact ⟨v.take (a (i+1)),Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1,rfl⟩
    · intro x hx y hy
      obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hy
      exact hfork u' (h0 hu') v' (h1 hv')
  obtain ⟨q,hq⟩ := hne
  let S := (prefixFiber Q (a 0) (q.take (a 0))).image scalarPathCenter
  have hS : P 0 S := ⟨q.take (a 0),Finset.mem_image_of_mem _ hq,rfl⟩
  obtain ⟨f,hf,hbits⟩ := scalar_binary_embedding t P (fun i => 6*(1/2:ℝ)^(n i))
    (fun i => 18*(1/2:ℝ)^(n i)) S hS hPn hstep
  refine ⟨f,?_,hbits⟩
  intro w
  exact Finset.image_subset_image (Finset.filter_subset _ _) (hf w)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPathNodes
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarPrefixPath (Q : Finset (CellPath 1)) (d : ℕ) (x : ℝ) : CellPath 1 :=
  Function.invFunOn scalarPathCenter (Q.image (List.take d) : Set (CellPath 1)) x
public noncomputable def scalarPrefixPoints (Q : Finset (CellPath 1)) (d : ℕ) (x : ℝ) : Finset ℝ :=
  (prefixFiber Q d (scalarPrefixPath Q d x)).image scalarPathCenter
public noncomputable def scalarPrefixChildren (Q : Finset (CellPath 1)) (a b : ℕ) (x : ℝ) : Finset ℝ :=
  (prefixChildren Q a b (scalarPrefixPath Q a x)).image scalarPathCenter
 theorem scalar_prefix_path_mem {Q : Finset (CellPath 1)} {d : ℕ} {x : ℝ}
    (hx : x ∈ (Q.image (List.take d)).image scalarPathCenter) :
    scalarPrefixPath Q d x ∈ Q.image (List.take d) := by
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hx
  exact Function.invFunOn_mem ⟨p,hp,heq⟩
 theorem scalar_prefix_path_center {Q : Finset (CellPath 1)} {d : ℕ} {x : ℝ}
    (hx : x ∈ (Q.image (List.take d)).image scalarPathCenter) :
    scalarPathCenter (scalarPrefixPath Q d x) = x := by
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hx
  exact Function.invFunOn_eq ⟨p,hp,heq⟩
 theorem scalar_prefix_path_eq {N d : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hd : d ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take d)) : scalarPrefixPath Q d (scalarPathCenter p) = p := by
  have hlen : ∀ q ∈ Q.image (List.take d), q.length = d := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hrN := (mem_cubePaths 1 N r).mp (hQ hr)
    simp only [List.length_take,hrN,min_eq_left hd]
  exact (scalarPathCenter_injOn _ hlen).leftInvOn_invFunOn hp
 theorem scalar_prefix_points_eq {N d : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hd : d ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take d)) :
    scalarPrefixPoints Q d (scalarPathCenter p) = (prefixFiber Q d p).image scalarPathCenter := by
  unfold scalarPrefixPoints
  rw [scalar_prefix_path_eq hQ hd hp]
 theorem scalar_prefix_children_eq {N a b : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (ha : a ≤ N) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take a)) :
    scalarPrefixChildren Q a b (scalarPathCenter p) = (prefixChildren Q a b p).image scalarPathCenter := by
  unfold scalarPrefixChildren
  rw [scalar_prefix_path_eq hQ ha hp]
 theorem prefixFiber_children_union (Q : Finset (CellPath 1)) {a b : ℕ}
    (hab : a ≤ b) (p : CellPath 1) :
    prefixFiber Q a p = (prefixChildren Q a b p).biUnion (prefixFiber Q b) := by
  classical
  ext q
  constructor
  · intro hq
    exact Finset.mem_biUnion.mpr ⟨q.take b,Finset.mem_image_of_mem _ hq,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,rfl⟩⟩
  · intro hq
    obtain ⟨c,hc,hq⟩ := Finset.mem_biUnion.mp hq
    exact prefixFiber_child_subset hab hc hq
 theorem scalar_prefix_points_children {N a b : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (hab : a ≤ b) (hb : b ≤ N)
    (x : ℝ) :
    scalarPrefixPoints Q a x =
      (scalarPrefixChildren Q a b x).biUnion (scalarPrefixPoints Q b) := by
  classical
  let p := scalarPrefixPath Q a x
  ext y
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    have hc : u.take b ∈ prefixChildren Q a b p := Finset.mem_image_of_mem _ hu
    have hcm := prefixChildren_mem_image hc
    apply Finset.mem_biUnion.mpr
    refine ⟨scalarPathCenter (u.take b),Finset.mem_image_of_mem _ hc,?_⟩
    rw [scalar_prefix_points_eq hQ hb hcm]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,rfl⟩)
  · intro hy
    obtain ⟨z,hz,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    rw [scalar_prefix_points_eq hQ hb (prefixChildren_mem_image hc)] at hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixFiber_child_subset hab hc hu)
 theorem scalar_prefix_points_leaf {N : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) {x : ℝ}
    (hx : x ∈ (Q.image (List.take N)).image scalarPathCenter) :
    scalarPrefixPoints Q N x = {x} := by
  classical
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [scalar_prefix_points_eq hQ le_rfl hp]
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N u).mp (hQ hu)
  have he : u.take N = u := by rw [← hlen,List.take_length]
  rw [he,prefixFiber_leaf hQ hu]
  simp
 theorem ScalarBranchingLevel.separated {Q : Finset (CellPath 1)} {a b k n : ℕ}
    (h : ScalarBranchingLevel Q a b k n) {p : CellPath 1}
    (hp : p ∈ Q.image (List.take a)) :
    ∀ q ∈ prefixChildren Q a b p, ∀ r ∈ prefixChildren Q a b p, q ≠ r →
      8*(1/2:ℝ)^n ≤ |scalarPathCenter q-scalarPathCenter r| := by
  intro q hq r hr hqr
  rcases h.fork_geometry p hp with hk | ⟨_,_,hs,_⟩
  · have hc : (prefixChildren Q a b p).card ≤ 1 := by rw [h.children_card p hp,hk]; simp
    exact False.elim (hqr (Finset.card_le_one.mp hc q hq r hr))
  · exact (hs q hq r hr hqr).le
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSeparatedPathTree
section
namespace OAI
namespace Falconer.Regularization
public noncomputable def scalarSeparatedPathTree {N K : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d branch level : ℕ → ℕ)
    (hd0 : d 0 = N) (hd : ∀ i ≤ K, d i ≤ N)
    (hstep : ∀ i < K, d (i+1) ≤ d i)
    (hlevel : ∀ i < K, ScalarBranchingLevel Q (d (i+1)) (d i) (branch i) (level i)) :
    ScalarSeparatedTree ((1/2:ℝ)^N) K := by
  classical
  refine {
    nodes := fun i => (Q.image (List.take (d i))).image scalarPathCenter
    children := fun i x => scalarPrefixChildren Q (d (i+1)) (d i) x
    points := fun i x => scalarPrefixPoints Q (d i) x
    branching := fun i => 2^(branch i)
    radius := fun i => (1/2:ℝ)^(d i)
    gap := fun i => 8*(1/2:ℝ)^(level i)
    branch_pos := fun _ _ => by positivity
    radius_ge := fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd i hi.le)
    gap_pos := fun _ _ => by positivity
    gap_gt := ?_
    child_subset := ?_
    child_card := ?_
    child_sep := ?_
    child_bound := ?_
    parent_eq := ?_
    leaf_card := ?_
  }
  · intro i hi
    have hh : (1/2:ℝ)^(d i) ≤ (1/2:ℝ)^(level i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlevel i hi).level_hi
    have hp : 0 < (1/2:ℝ)^(level i) := by positivity
    linarith
  · intro i hi x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixChildren_mem_image hc)
  · intro i hi x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn _
      (scalar_prefix_children_length (a := d (i+1)) hQ (hd i hi.le) p))]
    exact (hlevel i hi).children_card p hp
  · intro i hi x hx y hy z hz hyz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact (hlevel i hi).separated hp c hc e he (fun hce => hyz (congrArg scalarPathCenter hce))
  · intro i hi x hx y hy z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    rw [scalar_prefix_points_eq hQ (hd i hi.le) (prefixChildren_mem_image hc)] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact scalar_prefix_leaf_center_dist hQ (hd i hi.le) hu
  · intro i hi x _
    exact scalar_prefix_points_children hQ (hstep i hi) (hd i hi.le) x
  · intro x hx
    rw [hd0] at hx ⊢
    rw [scalar_prefix_points_leaf hQ hx]
    simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPrefixTruncation
section
namespace OAI
namespace Falconer.Regularization
 theorem prefixFiber_image_take (L : Finset (CellPath 1)) {a t : ℕ}
    (hat : a ≤ t) (p : CellPath 1) :
    prefixFiber (L.image (List.take t)) a p = (prefixFiber L a p).image (List.take t) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    have hparent := (Finset.mem_filter.mp hc).2
    simp only [List.take_take,min_eq_left hat] at hparent
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hparent⟩,rfl⟩
  · intro hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1,
      by simpa only [List.take_take,min_eq_left hat] using (Finset.mem_filter.mp hu).2⟩
 theorem prefixChildren_image_take (L : Finset (CellPath 1)) {a b t : ℕ}
    (hat : a ≤ t) (hbt : b ≤ t) (p : CellPath 1) :
    prefixChildren (L.image (List.take t)) a b p = prefixChildren L a b p := by
  classical
  simp only [prefixChildren,prefixFiber_image_take L hat,Finset.image_image,
    Function.comp_def,List.take_take,min_eq_left hbt]
 theorem prefix_image_take_take (L : Finset (CellPath 1)) {a t : ℕ} (hat : a ≤ t) :
    (L.image (List.take t)).image (List.take a) = L.image (List.take a) := by
  classical
  simp only [Finset.image_image,Function.comp_def,List.take_take,min_eq_left hat]
 theorem prefix_image_take_cubePaths {N t : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) (ht : t ≤ N) :
    L.image (List.take t) ⊆ cubePaths 1 t := by
  classical
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N q).mp (hL hq)
  simp only [mem_cubePaths,List.length_take,hlen,min_eq_left ht]
 theorem prefixChildren_same (L : Finset (CellPath 1)) {a : ℕ} {p : CellPath 1}
    (hp : p ∈ L.image (List.take a)) : prefixChildren L a a p = {p} := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp hq).2
  · intro hc
    have heq := Finset.mem_singleton.mp hc
    subst c
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq,rfl⟩)
 theorem prefixChildren_card_compose (L : Finset (CellPath 1)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (p : CellPath 1) :
    (prefixChildren L a c p).card =
      ∑ q ∈ prefixChildren L a b p, (prefixChildren L b c q).card := by
  classical
  have hh := prefixFiber_card_sum (C := L.image (List.take c)) hab p
  rw [prefixFiber_image_take L (hab.trans hbc),
    prefixChildren_image_take L (hab.trans hbc) hbc] at hh
  change (prefixChildren L a c p).card = _ at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro q _
  rw [prefixFiber_image_take L hbc]
  rfl
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarGroupedPaths
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_grouped_children_card (Q : Finset (CellPath 1))
    (d k : ℕ → ℕ) (hd : Monotone d) (M : ℕ)
    (hcard : ∀ i < M, ∀ p ∈ Q.image (List.take (d i)),
      (prefixChildren Q (d i) (d (i+1)) p).card = 2^(k i))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) (p : CellPath 1)
    (hp : p ∈ Q.image (List.take (d a))) :
    (prefixChildren Q (d a) (d b) p).card = 2^(∑ i ∈ Finset.Ico a b, k i) := by
  induction b,hab using Nat.le_induction with
  | base => simp [prefixChildren_same Q hp]
  | succ b hab ih =>
    rw [prefixChildren_card_compose Q (hd hab) (hd (Nat.le_succ b))]
    have hc : ∀ c ∈ prefixChildren Q (d a) (d b) p,
        (prefixChildren Q (d b) (d (b+1)) c).card = 2^(k b) := by
      intro c hc
      exact hcard b (by omega) c (prefixChildren_mem_image hc)
    rw [Finset.sum_congr rfl hc]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul]
    rw [ih (by omega),Finset.sum_Ico_succ_top hab,pow_add]
 theorem scalar_first_prefix_split (u v : CellPath 1) (d : ℕ → ℕ)
    {a b : ℕ} (hab : a ≤ b) (hstart : u.take (d a) = v.take (d a))
    (hend : u.take (d b) ≠ v.take (d b)) :
    ∃ i, a ≤ i ∧ i < b ∧ u.take (d i) = v.take (d i) ∧
      u.take (d (i+1)) ≠ v.take (d (i+1)) := by
  induction b,hab using Nat.le_induction with
  | base => exact False.elim (hend hstart)
  | succ b hab ih =>
    by_cases heq : u.take (d b) = v.take (d b)
    · exact ⟨b,hab,Nat.lt_succ_self b,heq,hend⟩
    · obtain ⟨i,hai,hib,hi,hi'⟩ := ih heq
      exact ⟨i,hai,by omega,hi,hi'⟩
 theorem scalar_grouped_children_separated {N M : ℕ} {Q : Finset (CellPath 1)}
    (hQ : Q ⊆ cubePaths 1 N) (d k n : ℕ → ℕ) (hd : Monotone d)
    (hdN : ∀ i ≤ M, d i ≤ N)
    (hlevel : ∀ i < M, ScalarBranchingLevel Q (d i) (d (i+1)) (k i) (n i))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) {g : ℝ}
    (hg : ∀ i, a ≤ i → i < b → k i ≠ 0 → g ≤ 6*(1/2:ℝ)^(n i))
    (p : CellPath 1) :
    ∀ u ∈ prefixChildren Q (d a) (d b) p, ∀ v ∈ prefixChildren Q (d a) (d b) p,
      u ≠ v → g ≤ |scalarPathCenter u-scalarPathCenter v| := by
  classical
  intro u hu v hv huv
  have huLen := scalar_prefix_children_length (a := d a) hQ (hdN b hb) p u hu
  have hvLen := scalar_prefix_children_length (a := d a) hQ (hdN b hb) p v hv
  have huParent := scalar_prefix_children_parent (hd hab) Q p u hu
  have hvParent := scalar_prefix_children_parent (hd hab) Q p v hv
  have hsplit := scalar_first_prefix_split u v d hab (huParent.trans hvParent.symm)
    (by
      have huTake : u.take (d b) = u := by rw [← huLen,List.take_length]
      have hvTake : v.take (d b) = v := by rw [← hvLen,List.take_length]
      simpa only [huTake,hvTake] using huv)
  obtain ⟨i,hai,hib,heq,hne⟩ := hsplit
  have hiM : i < M := lt_of_lt_of_le hib hb
  have hui : u.take (d i) ∈ Q.image (List.take (d i)) := by
    obtain ⟨q,hq,hqu⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,?_⟩
    rw [← hqu,List.take_take,min_eq_left (hd (by omega : i ≤ b))]
  have huc : u.take (d (i+1)) ∈ prefixChildren Q (d i) (d (i+1)) (u.take (d i)) := by
    obtain ⟨q,hq,hqu⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,?_⟩,?_⟩
    · rw [← hqu,List.take_take,min_eq_left (hd (by omega : i ≤ b))]
    · rw [← hqu,List.take_take,min_eq_left (hd (by omega : i+1 ≤ b))]
  have hvc : v.take (d (i+1)) ∈ prefixChildren Q (d i) (d (i+1)) (u.take (d i)) := by
    obtain ⟨q,hq,hqv⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,?_⟩,?_⟩
    · rw [heq,← hqv,List.take_take,min_eq_left (hd (by omega : i ≤ b))]
    · rw [← hqv,List.take_take,min_eq_left (hd (by omega : i+1 ≤ b))]
  have hki : k i ≠ 0 := by
    intro hz
    have hc : (prefixChildren Q (d i) (d (i+1)) (u.take (d i))).card ≤ 1 := by
      rw [(hlevel i hiM).children_card _ hui,hz]
      simp
    exact hne (Finset.card_le_one.mp hc _ huc _ hvc)
  have hsep := (hlevel i hiM).separated hui _ huc _ hvc hne
  have hiDepth : d (i+1) ≤ d b := hd (by omega)
  have hdu : |scalarPathCenter u-scalarPathCenter (u.take (d (i+1)))| ≤
      (1/2:ℝ)^(d (i+1)) :=
    scalarPathCenter_same_parent huLen hiDepth (by simp only [List.take_take,min_self])
  have hdv : |scalarPathCenter v-scalarPathCenter (v.take (d (i+1)))| ≤
      (1/2:ℝ)^(d (i+1)) :=
    scalarPathCenter_same_parent hvLen hiDepth (by simp only [List.take_take,min_self])
  have hscale : (1/2:ℝ)^(d (i+1)) ≤ (1/2:ℝ)^(n i) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlevel i hiM).level_hi
  have htri : |scalarPathCenter (u.take (d (i+1)))-scalarPathCenter (v.take (d (i+1)))| ≤
      |scalarPathCenter u-scalarPathCenter (u.take (d (i+1)))| +
        |scalarPathCenter u-scalarPathCenter v| +
        |scalarPathCenter v-scalarPathCenter (v.take (d (i+1)))| := by
    calc
      _ ≤ |scalarPathCenter (u.take (d (i+1)))-scalarPathCenter u| +
        |scalarPathCenter u-scalarPathCenter (v.take (d (i+1)))| := abs_sub_le _ _ _
      _ ≤ |scalarPathCenter (u.take (d (i+1)))-scalarPathCenter u| +
        (|scalarPathCenter u-scalarPathCenter v| +
          |scalarPathCenter v-scalarPathCenter (v.take (d (i+1)))|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm (scalarPathCenter (u.take (d (i+1))))]; ring
  have hgg := hg i hai hib hki
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarPruningPreservation
section
namespace OAI
namespace Falconer.Regularization
 theorem prefixChildren_eq_filter (L : Finset (CellPath 1)) {a b : ℕ}
    (hab : a ≤ b) (p : CellPath 1) :
    prefixChildren L a b p = (L.image (List.take b)).filter (fun q => q.take a = p) := by
  classical
  ext c
  constructor
  · intro hc
    exact Finset.mem_filter.mpr ⟨prefixChildren_mem_image hc,
      scalar_prefix_children_parent hab L p c hc⟩
  · intro hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    have hp := (Finset.mem_filter.mp hc).2
    simp only [List.take_take,min_eq_left hab] at hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq,hp⟩)
 theorem scalarPruneLeaves_lift (L : Finset (CellPath 1)) {a b : ℕ}
    (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take a), (K p).Nonempty ∧ K p ⊆ prefixChildren L a b p)
    {q : CellPath 1} (hq : q ∈ L) :
    ∃ u ∈ scalarPruneLeaves L a b K, u.take a = q.take a := by
  classical
  obtain ⟨c,hc⟩ := (hK (q.take a) (Finset.mem_image_of_mem _ hq)).1
  obtain ⟨u,hu,huc⟩ := Finset.mem_image.mp
    ((hK (q.take a) (Finset.mem_image_of_mem _ hq)).2 hc)
  have hua := (Finset.mem_filter.mp hu).2
  refine ⟨u,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,?_⟩,hua⟩
  rw [hua,huc]
  exact hc
 theorem scalarPruneLeaves_upper_prefixes (L : Finset (CellPath 1)) {a b c : ℕ}
    (hca : c ≤ a) (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take a), (K p).Nonempty ∧ K p ⊆ prefixChildren L a b p) :
    (scalarPruneLeaves L a b K).image (List.take c) = L.image (List.take c) := by
  classical
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image (scalarPruneLeaves_subset L a b K)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u,hu,hua⟩ := scalarPruneLeaves_lift L K hK hq
    exact Finset.mem_image.mpr ⟨u,hu,take_eq_of_take_eq hca hua⟩
 theorem scalarPruneLeaves_upper_children (L : Finset (CellPath 1)) {a b c d : ℕ}
    (hcd : c ≤ d) (hda : d ≤ a) (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take a), (K p).Nonempty ∧ K p ⊆ prefixChildren L a b p)
    (p : CellPath 1) :
    prefixChildren (scalarPruneLeaves L a b K) c d p = prefixChildren L c d p := by
  rw [prefixChildren_eq_filter _ hcd,prefixChildren_eq_filter _ hcd,
    scalarPruneLeaves_upper_prefixes L hda K hK]
 theorem scalarPruneLeaves_nonempty (L : Finset (CellPath 1)) (hne : L.Nonempty) {a b : ℕ}
    (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take a), (K p).Nonempty ∧ K p ⊆ prefixChildren L a b p) :
    (scalarPruneLeaves L a b K).Nonempty := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨u,hu,_⟩ := scalarPruneLeaves_lift L K hK hq
  exact ⟨u,hu⟩
 theorem scalar_single_child_choice (L : Finset (CellPath 1)) (a b : ℕ) :
    ∃ K : CellPath 1 → Finset (CellPath 1),
      ∀ p ∈ L.image (List.take a), K p ⊆ prefixChildren L a b p ∧ (K p).card = 1 := by
  classical
  have hne : ∀ p ∈ L.image (List.take a), (prefixChildren L a b p).Nonempty := by
    intro p hp
    exact (prefixFiber_nonempty hp).image _
  let K : CellPath 1 → Finset (CellPath 1) := fun p => if hp : p ∈ L.image (List.take a) then {(hne p hp).choose} else ∅
  refine ⟨K,?_⟩
  intro p hp
  simp only [K,dif_pos hp,Finset.singleton_subset_iff,Finset.card_singleton]
  exact ⟨(hne p hp).choose_spec,trivial⟩
 theorem prefixFiber_total_card (L : Finset (CellPath 1)) (a : ℕ) :
    L.card = ∑ p ∈ L.image (List.take a), (prefixFiber L a p).card := by
  have hh := prefixFiber_card_sum (C := L) (Nat.zero_le a) ([] : CellPath 1)
  simpa only [prefixFiber_zero,prefixChildren] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarSingleChildPruning
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_single_child_pruning_cost (L : Finset (CellPath 1)) {a b D m : ℕ}
    (hab : a ≤ b) (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take a), K p ⊆ prefixChildren L a b p ∧ (K p).card = 1)
    (hD : ∀ p ∈ L.image (List.take a), (prefixChildren L a b p).card = D)
    (hm : ∀ c ∈ L.image (List.take b), (prefixFiber L b c).card = m) :
    L.card = D*(scalarPruneLeaves L a b K).card := by
  classical
  have hKn : ∀ p ∈ L.image (List.take a), (K p).Nonempty ∧ K p ⊆ prefixChildren L a b p := by
    intro p hp
    exact ⟨Finset.card_pos.mp (by rw [(hK p hp).2]; omega),(hK p hp).1⟩
  have hLcard : ∀ p ∈ L.image (List.take a), (prefixFiber L a p).card = D*m := by
    intro p hp
    rw [prefixFiber_card_sum hab]
    have he : ∀ c ∈ prefixChildren L a b p, (prefixFiber L b c).card = m :=
      fun c hc => hm c (prefixChildren_mem_image hc)
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,hD p hp]
  have hQcard : ∀ p ∈ L.image (List.take a),
      (prefixFiber (scalarPruneLeaves L a b K) a p).card = m := by
    intro p hp
    rw [scalarPruneLeaves_fiber_card L hab K p (hK p hp).1]
    have he : ∀ c ∈ K p, (prefixFiber L b c).card = m :=
      fun c hc => hm c (prefixChildren_mem_image ((hK p hp).1 hc))
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,(hK p hp).2,one_mul]
  rw [prefixFiber_total_card L a,prefixFiber_total_card (scalarPruneLeaves L a b K) a,
    scalarPruneLeaves_upper_prefixes L le_rfl K hKn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hLcard p hp,hQcard p hp]
 theorem scalar_single_child_group_card (L : Finset (CellPath 1)) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take c), K p ⊆ prefixChildren L c b p ∧ (K p).card = 1)
    (p : CellPath 1) :
    (prefixChildren (scalarPruneLeaves L c b K) a b p).card = (prefixChildren L a c p).card := by
  classical
  have hKn : ∀ p ∈ L.image (List.take c), (K p).Nonempty ∧ K p ⊆ prefixChildren L c b p := by
    intro p hp
    exact ⟨Finset.card_pos.mp (by rw [(hK p hp).2]; omega),(hK p hp).1⟩
  rw [prefixChildren_card_compose _ hac hcb,
    scalarPruneLeaves_upper_children L hac le_rfl K hKn]
  have he : ∀ q ∈ prefixChildren L a c p,
      (prefixChildren (scalarPruneLeaves L c b K) c b q).card = 1 := by
    intro q hq
    have hq' := prefixChildren_mem_image hq
    rw [scalarPruneLeaves_children L c b K q (hK q hq').1,(hK q hq').2]
  rw [Finset.sum_congr rfl he]
  simp
 theorem scalar_single_child_group_separated {N : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) {a c b : ℕ} (_hac : a ≤ c) (hcb : c ≤ b)
    (hb : b ≤ N) (K : CellPath 1 → Finset (CellPath 1))
    (hK : ∀ p ∈ L.image (List.take c), K p ⊆ prefixChildren L c b p ∧ (K p).card = 1)
    (g : ℝ) (p : CellPath 1)
    (hsep : ∀ u ∈ prefixChildren L a c p, ∀ v ∈ prefixChildren L a c p,
      u ≠ v → g ≤ |scalarPathCenter u-scalarPathCenter v|) :
    ∀ u ∈ prefixChildren (scalarPruneLeaves L c b K) a b p,
      ∀ v ∈ prefixChildren (scalarPruneLeaves L c b K) a b p,
      u ≠ v → g-2*(1/2:ℝ)^c ≤ |scalarPathCenter u-scalarPathCenter v| := by
  classical
  intro u hu v hv huv
  have hQu := (Finset.mem_image.mp hu)
  obtain ⟨x,hx,hxu⟩ := hQu
  obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp hv
  have hxL := scalarPruneLeaves_subset L c b K (Finset.mem_filter.mp hx).1
  have hyL := scalarPruneLeaves_subset L c b K (Finset.mem_filter.mp hy).1
  have hux : u.take c = x.take c := by rw [← hxu,List.take_take,min_eq_left hcb]
  have hvy : v.take c = y.take c := by rw [← hyv,List.take_take,min_eq_left hcb]
  have hxK : u ∈ K (x.take c) := by
    rw [← hxu]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hyK : v ∈ K (y.take c) := by
    rw [← hyv]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have huvC : u.take c ≠ v.take c := by
    intro heq
    have hxy : x.take c = y.take c := hux.symm.trans (heq.trans hvy)
    rw [← hxy] at hyK
    have hc : (K (x.take c)).card ≤ 1 := by
      rw [(hK _ (Finset.mem_image_of_mem _ hxL)).2]
    exact huv (Finset.card_le_one.mp hc u hxK v hyK)
  have huc : u.take c ∈ prefixChildren L a c p := by
    rw [hux]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxL,(Finset.mem_filter.mp hx).2⟩)
  have hvc : v.take c ∈ prefixChildren L a c p := by
    rw [hvy]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyL,(Finset.mem_filter.mp hy).2⟩)
  have hse := hsep _ huc _ hvc huvC
  have huLen := scalar_prefix_children_length (a := a)
    ((scalarPruneLeaves_subset L c b K).trans hL) hb p u hu
  have hvLen := scalar_prefix_children_length (a := a)
    ((scalarPruneLeaves_subset L c b K).trans hL) hb p v hv
  have hdu : |scalarPathCenter u-scalarPathCenter (u.take c)| ≤ (1/2:ℝ)^c :=
    scalarPathCenter_same_parent huLen hcb (by simp only [List.take_take,min_self])
  have hdv : |scalarPathCenter v-scalarPathCenter (v.take c)| ≤ (1/2:ℝ)^c :=
    scalarPathCenter_same_parent hvLen hcb (by simp only [List.take_take,min_self])
  have ht : |scalarPathCenter (u.take c)-scalarPathCenter (v.take c)| ≤
      |scalarPathCenter u-scalarPathCenter (u.take c)|+|scalarPathCenter u-scalarPathCenter v|+
        |scalarPathCenter v-scalarPathCenter (v.take c)| := by
    calc
      _ ≤ |scalarPathCenter (u.take c)-scalarPathCenter u|+
        |scalarPathCenter u-scalarPathCenter (v.take c)| := abs_sub_le _ _ _
      _ ≤ |scalarPathCenter (u.take c)-scalarPathCenter u|+
        (|scalarPathCenter u-scalarPathCenter v|+|scalarPathCenter v-scalarPathCenter (v.take c)|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ = _ := by rw [abs_sub_comm (scalarPathCenter (u.take c))]; ring
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarPathLevel
section
namespace OAI
namespace Falconer.Regularization
public structure ScalarPathLevel (Q : Finset (CellPath 1)) (a b K : ℕ) (g : ℝ) : Prop where
  order : a ≤ b
  card : ∀ p ∈ Q.image (List.take a), (prefixChildren Q a b p).card = K
  separated : ∀ p ∈ Q.image (List.take a), ∀ u ∈ prefixChildren Q a b p,
    ∀ v ∈ prefixChildren Q a b p, u ≠ v → g ≤ |scalarPathCenter u-scalarPathCenter v|
 theorem ScalarPathLevel.prune_lower {L : Finset (CellPath 1)} {a b K c d : ℕ} {g : ℝ}
    (h : ScalarPathLevel L a b K g) (hcd : c ≤ d) (hda : d ≤ a)
    (F : CellPath 1 → Finset (CellPath 1)) :
    ScalarPathLevel (scalarPruneLeaves L c d F) a b K g := by
  classical
  refine ⟨h.order,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [scalarPruneLeaves_lower_children L hcd hda F hq]
    exact h.card _ (Finset.mem_image_of_mem _ (scalarPruneLeaves_subset L c d F hq))
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [scalarPruneLeaves_lower_children L hcd hda F hq]
    exact h.separated _ (Finset.mem_image_of_mem _ (scalarPruneLeaves_subset L c d F hq))
 theorem ScalarPathLevel.prune_upper {L : Finset (CellPath 1)} {a b K c d : ℕ} {g : ℝ}
    (h : ScalarPathLevel L a b K g) (hbc : b ≤ c)
    (F : CellPath 1 → Finset (CellPath 1))
    (hF : ∀ p ∈ L.image (List.take c), (F p).Nonempty ∧ F p ⊆ prefixChildren L c d p) :
    ScalarPathLevel (scalarPruneLeaves L c d F) a b K g := by
  classical
  refine ⟨h.order,?_,?_⟩
  · intro p hp
    rw [scalarPruneLeaves_upper_children L h.order hbc F hF]
    exact h.card p (Finset.image_subset_image (scalarPruneLeaves_subset L c d F) hp)
  · intro p hp
    rw [scalarPruneLeaves_upper_children L h.order hbc F hF]
    exact h.separated p (Finset.image_subset_image (scalarPruneLeaves_subset L c d F) hp)
 theorem ScalarPathLevel.of_branching {Q : Finset (CellPath 1)} {a b k n : ℕ}
    (hab : a ≤ b) (h : ScalarBranchingLevel Q a b k n) :
    ScalarPathLevel Q a b (2^k) (8*(1/2:ℝ)^n) :=
  ⟨hab,h.children_card,fun _ hp => h.separated hp⟩
 theorem ScalarPathLevel.trim {N : ℕ} {L : Finset (CellPath 1)}
    (hL : L ⊆ cubePaths 1 N) {a c b K : ℕ} {g : ℝ}
    (h : ScalarPathLevel L a c K g) (hcb : c ≤ b) (hb : b ≤ N)
    (F : CellPath 1 → Finset (CellPath 1))
    (hF : ∀ p ∈ L.image (List.take c), F p ⊆ prefixChildren L c b p ∧ (F p).card = 1) :
    ScalarPathLevel (scalarPruneLeaves L c b F) a b K (g-2*(1/2:ℝ)^c) := by
  classical
  refine ⟨h.order.trans hcb,?_,?_⟩
  · intro p hp
    rw [scalar_single_child_group_card L h.order hcb F hF]
    exact h.card p (Finset.image_subset_image (scalarPruneLeaves_subset L c b F) hp)
  · intro p hp
    exact scalar_single_child_group_separated hL h.order hcb hb F hF g p
      (h.separated p (Finset.image_subset_image (scalarPruneLeaves_subset L c b F) hp))
public noncomputable def scalarSeparatedPathTreeOfLeafFibers {N K : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d branch : ℕ → ℕ) (gap : ℕ → ℝ)
    (hd : ∀ i ≤ K, d i ≤ N)
    (hbranch : ∀ i < K, 0 < branch i)
    (hlevel : ∀ i < K, ScalarPathLevel Q (d (i+1)) (d i) (branch i) (gap i))
    (hgap : ∀ i < K, 5*(1/2:ℝ)^(d i) < gap i)
    (hleaf : ∀ p ∈ Q.image (List.take (d 0)), (prefixFiber Q (d 0) p).card = 1) :
    ScalarSeparatedTree ((1/2:ℝ)^N) K := by
  classical
  refine {
    nodes := fun i => (Q.image (List.take (d i))).image scalarPathCenter
    children := fun i x => scalarPrefixChildren Q (d (i+1)) (d i) x
    points := fun i x => scalarPrefixPoints Q (d i) x
    branching := branch
    radius := fun i => (1/2:ℝ)^(d i)
    gap := gap
    branch_pos := hbranch
    radius_ge := fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd i hi.le)
    gap_pos := fun i hi => lt_trans (by positivity) (hgap i hi)
    gap_gt := hgap
    child_subset := ?_
    child_card := ?_
    child_sep := ?_
    child_bound := ?_
    parent_eq := ?_
    leaf_card := ?_
  }
  · intro i hi x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (prefixChildren_mem_image hc)
  · intro i hi x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp]
    rw [Finset.card_image_of_injOn (scalarPathCenter_injOn _
      (scalar_prefix_children_length (a := d (i+1)) hQ (hd i hi.le) p))]
    exact (hlevel i hi).card p hp
  · intro i hi x hx y hy z hz hyz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact (hlevel i hi).separated p hp c hc e he (fun hce => hyz (congrArg scalarPathCenter hce))
  · intro i hi x hx y hy z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_children_eq hQ (hd (i+1) (by omega)) hp] at hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    rw [scalar_prefix_points_eq hQ (hd i hi.le) (prefixChildren_mem_image hc)] at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact scalar_prefix_leaf_center_dist hQ (hd i hi.le) hu
  · intro i hi x _
    exact scalar_prefix_points_children hQ (hlevel i hi).order (hd i hi.le) x
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [scalar_prefix_points_eq hQ (hd 0 (Nat.zero_le K)) hp]
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (hleaf p hp)
    rw [hq]
    simp
public noncomputable def scalarSeparatedPathTreeOfLevels {N K : ℕ} (Q : Finset (CellPath 1))
    (hQ : Q ⊆ cubePaths 1 N) (d branch : ℕ → ℕ) (gap : ℕ → ℝ)
    (hd0 : d 0 = N) (hd : ∀ i ≤ K, d i ≤ N)
    (hbranch : ∀ i < K, 0 < branch i)
    (hlevel : ∀ i < K, ScalarPathLevel Q (d (i+1)) (d i) (branch i) (gap i))
    (hgap : ∀ i < K, 5*(1/2:ℝ)^(d i) < gap i) :
    ScalarSeparatedTree ((1/2:ℝ)^N) K := by
  apply scalarSeparatedPathTreeOfLeafFibers Q hQ d branch gap hd hbranch hlevel hgap
  rw [hd0]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 1 N q).mp (hQ hq)
  have htake : q.take N = q := by rw [← hlen,List.take_length]
  rw [htake,prefixFiber_leaf hQ hq]
  simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarUniformTrim
section
namespace OAI
namespace Falconer.Regularization
 theorem scalar_trimmed_uniform_block {N : ℕ} (L : Finset (CellPath 1))
    (hL : L ⊆ cubePaths 1 N) (hne : L.Nonempty) (d k : ℕ → ℕ) (hd : Monotone d)
    {a c b m : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hb : d b ≤ N)
    (hcard : ∀ i < b, ∀ p ∈ L.image (List.take (d i)),
      (prefixChildren L (d i) (d (i+1)) p).card = 2^(k i))
    (hm : ∀ p ∈ L.image (List.take (d b)), (prefixFiber L (d b) p).card = m)
    (g : ℝ) (hsep : ∀ p ∈ L.image (List.take (d a)),
      ∀ u ∈ prefixChildren L (d a) (d c) p, ∀ v ∈ prefixChildren L (d a) (d c) p,
      u ≠ v → g ≤ |scalarPathCenter u-scalarPathCenter v|) :
    ∃ F : CellPath 1 → Finset (CellPath 1),
      (∀ p ∈ L.image (List.take (d c)), F p ⊆ prefixChildren L (d c) (d b) p ∧ (F p).card = 1) ∧
      let Q := scalarPruneLeaves L (d c) (d b) F
      Q.Nonempty ∧ L.card = 2^(∑ i ∈ Finset.Ico c b, k i)*Q.card ∧
      ScalarPathLevel Q (d a) (d b) (2^(∑ i ∈ Finset.Ico a c, k i))
        (g-2*(1/2:ℝ)^(d c)) ∧
      (∀ p ∈ Q.image (List.take (d a)),
        (prefixFiber Q (d a) p).card = 2^(∑ i ∈ Finset.Ico a c, k i)*m) := by
  classical
  obtain ⟨F,hF⟩ := scalar_single_child_choice L (d c) (d b)
  have hFn : ∀ p ∈ L.image (List.take (d c)),
      (F p).Nonempty ∧ F p ⊆ prefixChildren L (d c) (d b) p := by
    intro p hp
    exact ⟨Finset.card_pos.mp (by rw [(hF p hp).2]; omega),(hF p hp).1⟩
  let Q := scalarPruneLeaves L (d c) (d b) F
  have hcCount : ∀ p ∈ L.image (List.take (d c)),
      (prefixChildren L (d c) (d b) p).card = 2^(∑ i ∈ Finset.Ico c b, k i) :=
    fun p hp => scalar_grouped_children_card L d k hd b hcard hcb le_rfl p hp
  have haCount : ∀ p ∈ L.image (List.take (d a)),
      (prefixChildren L (d a) (d c) p).card = 2^(∑ i ∈ Finset.Ico a c, k i) :=
    fun p hp => scalar_grouped_children_card L d k hd b hcard hac hcb p hp
  have hl : ScalarPathLevel L (d a) (d c) (2^(∑ i ∈ Finset.Ico a c, k i)) g :=
    ⟨hd hac,haCount,hsep⟩
  have hl' := hl.trim hL (hd hcb) hb F hF
  refine ⟨F,hF,scalarPruneLeaves_nonempty L hne F hFn,
    scalar_single_child_pruning_cost L (hd hcb) F hF hcCount hm,hl',?_⟩
  have hm' : ∀ p ∈ Q.image (List.take (d b)), (prefixFiber Q (d b) p).card = m := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [scalarPruneLeaves_fiber L (hd hcb) le_rfl F hq]
    exact hm _ (Finset.mem_image_of_mem _ (scalarPruneLeaves_subset L (d c) (d b) F hq))
  intro p hp
  rw [prefixFiber_card_sum (hd (hac.trans hcb))]
  have he : ∀ q ∈ prefixChildren Q (d a) (d b) p, (prefixFiber Q (d b) q).card = m :=
    fun q hq => hm' q (prefixChildren_mem_image hq)
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const,Nat.nsmul_eq_mul]
  exact congrArg (fun t : ℕ => t*m) (hl'.card p hp)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarBunchTransfer
section
namespace OAI
namespace Falconer
 theorem ScalarBunchChain.mem_bounds {N lo : ℕ} {bs : List ScalarBunch}
    (h : ScalarBunchChain N lo bs) :
    ∀ b ∈ bs, lo ≤ b.start ∧ b.stop ≤ N := by
  induction h with
  | nil n => simp
  | @cons b lo bs h ih =>
    intro c hc
    rcases List.mem_cons.mp hc with heq | hc
    · subst c
      exact ⟨h.start_le,le_rfl⟩
    · have hh := ih c hc
      exact ⟨hh.1,hh.2.trans (b.start_lt_cut.le.trans b.cut_le_stop)⟩
namespace Regularization
 theorem prefixChildren_mono {L Q : Finset (CellPath 1)} (hsub : Q ⊆ L)
    (a b : ℕ) (p : CellPath 1) : prefixChildren Q a b p ⊆ prefixChildren L a b p := by
  classical
  apply Finset.image_subset_image
  intro q hq
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
 theorem ScalarPathLevel.of_same_fibers {L Q : Finset (CellPath 1)} {a b K : ℕ} {g : ℝ}
    (h : ScalarPathLevel L a b K g) (hsub : Q ⊆ L)
    (hf : ∀ q ∈ Q, prefixFiber Q a (q.take a) = prefixFiber L a (q.take a)) :
    ScalarPathLevel Q a b K g := by
  classical
  have hc : ∀ p ∈ Q.image (List.take a), prefixChildren Q a b p = prefixChildren L a b p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    unfold prefixChildren
    rw [hf q hq]
  refine ⟨h.order,?_,?_⟩
  · intro p hp
    rw [hc p hp]
    exact h.card p (Finset.image_subset_image hsub hp)
  · intro p hp
    rw [hc p hp]
    exact h.separated p (Finset.image_subset_image hsub hp)
end Regularization
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_15 : Prop := ∀ (k : ℕ), 15 ≤ k + 15
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_15

def H2 : Prop := OAI.Falconer._falcMilestone_15 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
