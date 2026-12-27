import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @qtyan0721
-- Source: https://lefttosolve.com/p/mo-265431 (Cameron-Lyons, note 2952672)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/360078 (bigdegenenergy)
-- AI assistance: OpenAI Codex (GPT-6). The hypotheses are open subgoals.

/-!
An alternative to deterministic stability for all angle sequences.
H1 is a scalar problem on periodic functions, with no random iteration.
H2 is a deterministic one-intersection estimate. The intended chart is
(1 - rho^3)/3 with rho measured from the current centroid.

The proof works with finite-horizon failure probabilities. It only needs
measurability of the true volume events, proved directly on the membership
graph, even for nonconvex Borel sets. No measurability is assumed of the
choice of chart or of the comparison functional. A lower integral suffices.
-/

namespace OMA.R_mo_265431_R1_H4_R2

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal

/-- A Lipschitz budget for the first-harmonic corrected maximum.
The coefficient 4 can be reached by rescaling any strictly positive drift. -/
def H1 : Prop :=
  ∃ (V : (ℝ → ℝ) → ℝ) (C : ℝ), 0 < C ∧ V (fun _ => 0) = 0 ∧
    (∀ f, 0 ≤ V f) ∧
    (∀ f g : ℝ → ℝ, ∀ r : ℝ, (∀ x, |f x - g x| ≤ r) → V f ≤ V g + C * r) ∧
    ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∫ x, f x • Complex.exp ((x : ℂ) * Complex.I) ∂angleLaw) = 0 →
      let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
      let g := fun θ x : ℝ => max (f x) (f (x - θ))
      let d := fun θ => ∫ x, g θ x - f x ∂angleLaw
      let a := fun θ => (2 : ℝ) • (∫ x, g θ x • u x ∂angleLaw)
      let H := fun θ x => g θ x - (a θ * star (u x)).re
      (∫⁻ θ, ENNReal.ofReal (V (H θ) + 4 * d θ) ∂angleLaw) ≤ ENNReal.ofReal (V f)

/-- Local first-order approximation, with error relative to the one-step loss.
The chart F is defined also on outputs that have left the prescribed annulus. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ (η : ℝ) (F : Set ℂ → ℝ → ℝ), 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ (S : Set ℂ) (r : ℝ), IsCompact S → Convex ℝ S → 0 ≤ r → r ≤ η →
      Metric.closedBall (centroid S) (1 - r) ⊆ S →
      S ⊆ Metric.closedBall (centroid S) (1 + r) →
      let f := F S
      Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
      (∫ x, f x • Complex.exp ((x : ℂ) * Complex.I) ∂angleLaw) = 0 ∧
      (∀ x, |f x| ≤ 2 * r) ∧
      ∀ θ : ℝ,
        let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
        let g := fun x : ℝ => max (f x) (f (x - θ))
        let d := ∫ x, g x - f x ∂angleLaw
        let a := (2 : ℝ) • (∫ x, g x • u x ∂angleLaw)
        let J := S ∩ rotateAbout (centroid S) θ '' S
        dist (centroid J) (centroid S) ≤ 3 * d ∧
        ∀ x : ℝ, |F J x - (g x - (a * star (u x)).re)| ≤ τ * d

lemma inv_rot (c : ℂ) (t : ℝ) (z : ℂ) :
    rotateAbout c (-t) (rotateAbout c t z) = z := by
  simp [rotateAbout, Complex.exp_neg]

private lemma rot_inv (c : ℂ) (t : ℝ) (z : ℂ) :
    rotateAbout c t (rotateAbout c (-t) z) = z := by
  simpa using inv_rot c (-t) z

private lemma graph_meas {S : Set ℂ} (hS : MeasurableSet S) (n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 n} := by
  induction n with
  | zero => exact measurable_snd hS
  | succ n ih =>
    let B := {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 n}
    have hv : Measurable (fun ω => volume (region S ω n)) :=
      measurable_measure_prodMk_left ih
    have hi : Measurable (fun ω => ∫ z in region S ω n, z ∂volume) := by
      have hm : Measurable (B.indicator (fun p => p.2)) := measurable_snd.indicator ih
      have hh := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      have heq : (fun ω => ∫ z, B.indicator (fun p => p.2) (ω,z) ∂volume) =
          (fun ω => ∫ z in region S ω n, z ∂volume) := by
        funext ω
        have hsec : MeasurableSet (region S ω n) :=
          ih.preimage (measurable_const.prodMk measurable_id)
        exact integral_indicator (f := fun z : ℂ => z) hsec
      rwa [heq] at hh
    have hc : Measurable (fun ω => centroid (region S ω n)) :=
      hv.ennreal_toReal.inv.smul hi
    let b := fun p : (ℕ → ℝ) × ℂ =>
      (p.1, rotateAbout (centroid (region S p.1 n)) (-(p.1 n)) p.2)
    have hb : Measurable b := by
      have hm : Measurable (Prod.fst : (ℕ → ℝ) × ℂ → (ℕ → ℝ)) := measurable_fst
      have hc' := hc.comp hm
      have ha := ((measurable_pi_apply n (X := fun _ : ℕ => ℝ)).comp
        hm).neg
      exact measurable_fst.prodMk (hc'.add ((Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp ha).mul_const Complex.I)).mul
          (measurable_snd.sub hc')))
    let G := {ω | 0 < volume (region S ω n) ∧ volume (region S ω n) < ∞}
    have hG : MeasurableSet G :=
      (measurableSet_lt measurable_const hv).inter (measurableSet_lt hv measurable_const)
    have hid : {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 (n+1)} =
        Prod.fst ⁻¹' G ∩ (B ∩ b ⁻¹' B) := by
      ext ⟨ω,z⟩
      simp only [Set.mem_ofPred_eq, region, Set.mem_inter_iff, Set.mem_preimage, G, B, b]
      split_ifs with h
      · rw [Set.mem_inter_iff, Set.image_eq_preimage_of_inverse
          (inv_rot _ _) (rot_inv _ _), Set.mem_preimage, and_iff_right h]
      · simp [h]
    rw [hid]
    exact (measurable_fst hG).inter (ih.inter (hb ih))

private lemma stream_split
    (c : ℝ × (ℕ → ℝ) → (ℕ → ℝ))
    (hc : Measurable c) (hz : ∀ p, c p 0 = p.1) (hs : ∀ p n, c p (n+1) = p.2 n) :
    (angleLaw.prod angleStream).map c = angleStream := by
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => angleLaw) ?_
  intro s t ht
  let v := (s.erase 0).image Nat.pred
  let X := if 0 ∈ s then t 0 else Set.univ
  let Y := (v : Set ℕ).pi (fun n => t (n+1))
  have hv (n : ℕ) : n ∈ v ↔ n+1 ∈ s := by
    simp only [v, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨k, ⟨hk, hk'⟩, rfl⟩
      rwa [show k.pred+1 = k from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)]
    · exact fun h => ⟨n+1, ⟨by omega, h⟩, rfl⟩
  have he : c ⁻¹' (s : Set ℕ).pi t = X ×ˢ Y := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Y, hv]
    constructor
    · intro h
      constructor
      · by_cases h0 : 0 ∈ s
        · simpa [X, h0, hz] using h 0 h0
        · simp [X, h0]
      · intro n hn
        simpa only [hs] using h (n+1) hn
    · rintro ⟨hx, hy⟩ (_ | n) hn
      · simpa [X, hn, hz] using hx
      · rw [hs]; exact hy n hn
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  rw [Measure.map_apply hc (MeasurableSet.pi s.countable_toSet fun i _ => ht i), he,
    Measure.prod_prod]
  have hY : angleStream Y = ∏ j ∈ s.erase 0, angleLaw (t j) := by
    have e : angleStream Y = ∏ j ∈ v, angleLaw (t (j+1)) :=
      Measure.infinitePi_pi _ (fun n _ => ht (n+1))
    rw [e]
    refine Finset.prod_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨by omega, (hv j).mp hj⟩
    · intro i _ j _ h; omega
    · intro j hj
      obtain ⟨hn, hj'⟩ := Finset.mem_erase.mp hj
      exact ⟨j.pred, (hv _).mpr (by rwa [show j.pred+1 = j from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)]),
        Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)⟩
    · intro _ _; rfl
  rw [hY]
  by_cases h0 : 0 ∈ s
  · rw [show X = t 0 from if_pos h0, Finset.mul_prod_erase s (fun j => angleLaw (t j)) h0]
  · simp [X, h0]

private lemma risk_step {S : Set ℂ} (hS : MeasurableSet S)
    (hpos : 0 < volume S) (hfin : volume S < ∞) (n : ℕ) (b : ℝ≥0∞) :
    angleStream {ω | volume (region S ω (n+1)) < b} =
      ∫⁻ t, angleStream {ω | volume (region
        (S ∩ rotateAbout (centroid S) t '' S) ω n) < b} ∂angleLaw := by
  let c : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p i => Nat.casesOn i p.1 p.2
  have hc : Measurable c := by
    refine measurable_pi_lambda _ ?_
    rintro (_ | i)
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  have hvol : Measurable (fun ω => volume (region S ω (n+1))) :=
    measurable_measure_prodMk_left (ν := volume) (graph_meas hS (n+1))
  have he : MeasurableSet {ω | volume (region S ω (n+1)) < b} :=
    measurableSet_lt hvol measurable_const
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  conv_lhs => rw [← stream_split c hc (fun _ => rfl) (fun _ _ => rfl),
    Measure.map_apply hc he, Measure.prod_apply (he.preimage hc)]
  refine lintegral_congr fun t => congrArg angleStream ?_
  ext ω
  have heq : region S (c (t,ω)) (n+1) =
      region (S ∩ rotateAbout (centroid S) t '' S) ω n := by
    clear hvol he
    induction n with
    | zero => simp [region, c, hpos, hfin]
    | succ n ih =>
      rw [region, ih]
      rfl
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, heq]

private lemma ball_step {S : Set ℂ} {r : ℝ} (t : ℝ)
    (hl : Metric.closedBall (centroid S) (1-r) ⊆ S)
    (hu : S ⊆ Metric.closedBall (centroid S) (1+r)) :
    let J := S ∩ rotateAbout (centroid S) t '' S
    let r' := r + dist (centroid J) (centroid S)
    Metric.closedBall (centroid J) (1-r') ⊆ J ∧
      J ⊆ Metric.closedBall (centroid J) (1+r') := by
  intro J r'
  constructor
  · intro z hz
    have hz' : dist z (centroid S) ≤ 1-r := by
      rw [Metric.mem_closedBall] at hz
      dsimp [r'] at hz
      linarith [dist_triangle z (centroid J) (centroid S)]
    refine ⟨hl hz', rotateAbout (centroid S) (-t) z, hl ?_, rot_inv _ _ _⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [rotateAbout, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
    exact hz'
  · intro z hz
    have hz' := Metric.mem_closedBall.mp (hu hz.1)
    rw [Metric.mem_closedBall]
    dsimp [r']
    linarith [dist_triangle z (centroid S) (centroid J), dist_comm (centroid J) (centroid S)]

private lemma convex_step {S : Set ℂ} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (S ∩ rotateAbout (centroid S) t '' S) := by
  apply hS.inter
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
  simp only [rotateAbout, Complex.real_smul]
  have h : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  let w := Complex.exp ((t : ℂ) * Complex.I)
  calc
    _ = a * (centroid S + w * (x - centroid S)) +
        b * (centroid S + w * (y - centroid S)) +
        (1 - ((a : ℂ) + (b : ℂ))) * (centroid S - w * centroid S) := by dsimp [w]; ring
    _ = _ := by rw [h, sub_self, zero_mul, add_zero]

private lemma horizon
    (η : ℝ) (_hη : 0 < η) (hsmall : η ≤ 1/2)
    (W : Set ℂ → ℝ) (hw : ∀ S, 0 ≤ W S)
    (hstep : ∀ (S : Set ℂ) (r : ℝ), IsCompact S → Convex ℝ S → 0 ≤ r → r ≤ η →
      Metric.closedBall (centroid S) (1-r) ⊆ S →
      S ⊆ Metric.closedBall (centroid S) (1+r) →
      (∫⁻ t, ENNReal.ofReal (W (S ∩ rotateAbout (centroid S) t '' S) +
        dist (centroid (S ∩ rotateAbout (centroid S) t '' S)) (centroid S))
        ∂angleLaw) ≤ ENNReal.ofReal (W S))
    (n : ℕ) (S : Set ℂ) (r : ℝ) (hK : IsCompact S) (hC : Convex ℝ S)
    (hr : 0 ≤ r) (hl : Metric.closedBall (centroid S) (1-r) ⊆ S)
    (hu : S ⊆ Metric.closedBall (centroid S) (1+r)) :
    ENNReal.ofReal η * angleStream {ω | volume (region S ω n) <
      volume (Metric.closedBall (0 : ℂ) (1/2))} ≤ ENNReal.ofReal (r + W S) := by
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  induction n generalizing S r
  all_goals
    by_cases he : r ≤ η
    case neg =>
      refine le_trans (mul_le_of_le_one_right' prob_le_one) ?_
      exact ENNReal.ofReal_le_ofReal (by linarith [hw S])
    have hv : volume (Metric.closedBall (0 : ℂ) (1/2)) ≤ volume S := by
      rw [Complex.volume_closedBall, ← Complex.volume_closedBall (centroid S)]
      exact measure_mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hl)
  ·
    simp only [region, not_lt.mpr hv, Set.ofPred_false, measure_empty, mul_zero, zero_le]
  · rename_i n ih
    have hp := lt_of_lt_of_le (Metric.measure_closedBall_pos volume (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1/2)) hv
    rw [risk_step hK.measurableSet hp hK.measure_lt_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    let J := fun t => S ∩ rotateAbout (centroid S) t '' S
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal r +
          ENNReal.ofReal (W (J t) + dist (centroid (J t)) (centroid S)) ∂angleLaw := by
        refine lintegral_mono fun t => ?_
        have hk : IsCompact (J t) := hK.inter
          (hK.image (by unfold rotateAbout; fun_prop))
        obtain ⟨hlo, hup⟩ := ball_step t hl hu
        refine (ih (J t) (r + dist (centroid (J t)) (centroid S)) hk (convex_step hC t)
          (add_nonneg hr dist_nonneg) hlo hup).trans ?_
        rw [← ENNReal.ofReal_add hr (add_nonneg (hw _) dist_nonneg)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_add hr (hw S)]
        exact add_le_add le_rfl (hstep S r hK hC hr he hl hu)

private lemma survive {S : Set ℂ} (hK : IsCompact S) (b : ℝ≥0∞) (hb : 0 < b)
    (h : ∀ n, angleStream {ω | volume (region S ω n) < b} ≤ ENNReal.ofReal (1/2)) :
    1 - ENNReal.ofReal (1/2) ≤ angleStream {ω | 0 < volume (⋂ n, region S ω n)} := by
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  have ha : ∀ ω, Antitone (region S ω) := by
    intro ω
    apply antitone_nat_of_succ_le
    intro n
    rw [region]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hm : ∀ n, MeasurableSet {ω | volume (region S ω n) < b} := by
    intro n
    have hv : Measurable (fun ω => volume (region S ω n)) :=
      measurable_measure_prodMk_left (ν := volume) (graph_meas hK.measurableSet n)
    exact measurableSet_lt hv measurable_const
  let E := fun n => {ω | volume (region S ω n) < b}ᶜ
  have hd : Antitone E := by
    intro m n hmn ω hw
    exact fun hlt => hw ((measure_mono (ha ω hmn)).trans_lt hlt)
  have ht := tendsto_measure_iInter_atTop (μ := angleStream) (s := E)
    (fun n => (hm n).compl.nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
  refine le_trans (b := angleStream (⋂ n, E n)) (ge_of_tendsto' ht ?_) (measure_mono ?_)
  · intro n
    change _ ≤ angleStream {ω | volume (region S ω n) < b}ᶜ
    rw [prob_compl_eq_one_sub (hm n)]
    exact tsub_le_tsub_left (h n) _
  · intro ω hω
    have hs : ∀ n, MeasurableSet (region S ω n) := fun n =>
      (graph_meas hK.measurableSet n).preimage (measurable_const.prodMk measurable_id)
    refine hb.trans_le (ge_of_tendsto' (tendsto_measure_iInter_atTop (μ := volume)
      (fun n => (hs n).nullMeasurableSet) (ha ω) ⟨0, hK.measure_lt_top.ne⟩) ?_)
    intro n
    exact le_of_not_gt (Set.mem_iInter.mp hω n)

theorem main : H1 → H2 → OMA.R_mo_265431_R1.H4 := by
  rintro ⟨V,C,hC,hzero,hV,hlip,hdrift⟩ hchart
  obtain ⟨η,F,hη,hsmall,hF⟩ := hchart (1/C) (by positivity)
  let ε := η / (2 * (1 + 2*C))
  have he : 0 < ε := by dsimp [ε]; positivity
  have heq : ε * (2 * (1 + 2*C)) = η := div_mul_cancel₀ _ (by positivity)
  have hle : ε ≤ η := by nlinarith [mul_pos he hC]
  refine ⟨ε, 1 - ENNReal.ofReal (1/2), he,
    tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num)), ?_⟩
  intro R hK hconv hin hout hc
  have hlo : Metric.closedBall (centroid R) (1-ε) ⊆ R := by
    rw [hc]
    exact (Metric.closedBall_subset_closedBall (by linarith)).trans hin
  have hup : R ⊆ Metric.closedBall (centroid R) (1+ε) := by rwa [hc]
  have hb := (hF R ε hK hconv he.le hle hlo hup).2.2.2.1
  have hw : V (F R) ≤ C * (2*ε) := by
    have hv := hlip (F R) (fun _ => 0) (2*ε) (by simpa using hb)
    rwa [hzero, zero_add] at hv
  apply survive hK _ (Metric.measure_closedBall_pos volume (0 : ℂ)
    (by norm_num : (0 : ℝ) < 1/2))
  intro n
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hη).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hη.le]
  refine le_trans (horizon η hη hsmall (fun S => V (F S)) (fun S => hV _) ?_
    n R ε hK hconv he.le hlo hup) (ENNReal.ofReal_le_ofReal ?_)
  · intro S r hk hcv hr hr' hlow hupp
    obtain ⟨hcont, hper, hcen, _, hnext⟩ := hF S r hk hcv hr hr' hlow hupp
    refine le_trans (lintegral_mono ?_) (hdrift (F S) hcont hper hcen)
    intro t
    apply ENNReal.ofReal_le_ofReal
    let J := S ∩ rotateAbout (centroid S) t '' S
    let g := fun x : ℝ => max (F S x) (F S (x-t))
    let d := ∫ x, g x - F S x ∂angleLaw
    let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
    let a := (2 : ℝ) • (∫ x, g x • u x ∂angleLaw)
    let H := fun x => g x - (a * star (u x)).re
    change V (F J) + dist (centroid J) (centroid S) ≤ V H + 4*d
    obtain ⟨hshift, happ⟩ := hnext t
    have h1 : dist (centroid J) (centroid S) ≤ 3*d := hshift
    have h2 := hlip (F J) H (1/C*d) happ
    rw [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] at h2
    linarith
  · linarith
end OMA.R_mo_265431_R1_H4_R2
