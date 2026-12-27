import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal

noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

private theorem measurable_limit_real {X : Type} [MeasurableSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) :
    ∃ g : X → ℝ, Measurable g ∧
      ∀ x c, Tendsto (fun n => f n x) atTop (𝓝 c) → g x = c := by
  classical
  let s := {x | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)}
  have hs : MeasurableSet s := measurableSet_exists_tendsto hf
  let g (x : X) := if h : x ∈ s then h.choose else 0
  have hlim (x : X) : Tendsto (fun n => s.indicator (f n) x) atTop (𝓝 (g x)) := by
    by_cases hx : x ∈ s
    · simpa only [g, dif_pos hx, indicator_of_mem hx] using hx.choose_spec
    · simp only [g, dif_neg hx, indicator_of_notMem hx, tendsto_const_nhds]
  exact ⟨g, measurable_of_tendsto_metrizable (fun n => (hf n).indicator hs)
    (tendsto_pi_nhds.mpr hlim), fun x c hc => by
      have hx : x ∈ s := ⟨c, hc⟩
      exact tendsto_nhds_unique (by simpa only [indicator_of_mem hx] using hlim x) hc⟩

private theorem tends_ae_subseq {X : Type} [MeasurableSpace X] {η : Measure X}
    {f : ℕ → Lp ℝ 1 η} {g : Lp ℝ 1 η} (h : Tendsto f atTop (𝓝 g)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂η, Tendsto (fun n => f (k n) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

private theorem closed_unit_bound {X : Type} [MeasurableSpace X] (η : Measure X) :
    IsClosed {f : Lp ℝ 1 η | ∀ᵐ x ∂η, |f x| ≤ 1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨k, -, hk⟩ := tends_ae_subseq hg
  have hbound : ∀ᵐ x ∂η, ∀ n, |f (k n) x| ≤ 1 :=
    ae_all_iff.mpr fun n => hf (k n)
  filter_upwards [hk, hbound] with x hx hb
  exact le_of_tendsto hx.abs (Eventually.of_forall hb)

private theorem integrable_bound {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private noncomputable def nearIndex {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (r : ℝ) (hr : 0 < r) (x : X) : ℕ := by
  classical
  exact Nat.find (Metric.denseRange_iff.mp (denseRange_denseSeq X) x r hr)

private theorem nearIndex_dist {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (r : ℝ) (hr : 0 < r) (x : X) :
    dist x (denseSeq X (nearIndex r hr x)) < r := by
  classical
  exact Nat.find_spec (Metric.denseRange_iff.mp (denseRange_denseSeq X) x r hr)

private theorem nearIndex_measurable {X Y : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] [MeasurableSpace Y] {f : Y → X}
    (h : ∀ n, Measurable fun y => dist (f y) (denseSeq X n)) (r : ℝ) (hr : 0 < r) :
    Measurable (fun y => nearIndex r hr (f y)) := by
  classical
  exact measurable_find (fun y => Metric.denseRange_iff.mp (denseRange_denseSeq X) (f y) r hr)
    (fun n => measurableSet_lt (h n) measurable_const)

private def rate (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

private theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem near_tendsto {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (x : X) :
    Tendsto (fun n => denseSeq X (nearIndex (rate n) (rate_pos n) x)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) rate_zero
  rw [dist_comm]
  exact (nearIndex_dist _ _ _).le

local instance LpMeasurable {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    MeasurableSpace (Lp ℝ 1 η) := borel _

local instance {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    BorelSpace (Lp ℝ 1 η) := ⟨rfl⟩

private theorem measurable_lp_section {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [IsFiniteMeasure η] [MeasurableSpace.CountablyGenerated Y]
    (f : X × Y → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ xy, |f xy| ≤ K) :
    Measurable (fun x => ((memLp_one_iff_integrable.mpr
      (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y)))).toLp
      (fun y => f (x, y)) : Lp ℝ 1 η)) := by
  let F (x : X) : Lp ℝ 1 η := (memLp_one_iff_integrable.mpr
    (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y)))).toLp
      (fun y => f (x, y))
  change Measurable F
  have hDist (n : ℕ) : Measurable fun x => dist (F x) (denseSeq (Lp ℝ 1 η) n) := by
    let v := denseSeq (Lp ℝ 1 η) n
    have hEq (x : X) : dist (F x) v = (∫⁻ y, ‖f (x, y) - v y‖ₑ ∂η).toReal := by
      rw [Lp.dist_def, eLpNorm_one_eq_lintegral_enorm]
      unfold F
      congr 1
      apply lintegral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y))))] with y hy
      exact congrArg (fun z : ℝ => ‖z - v y‖ₑ) hy
    change Measurable (fun x => dist (F x) v)
    rw [funext hEq]
    exact ENNReal.measurable_toReal.comp ((hf.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).enorm.lintegral_prod_right')
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr fun x => near_tendsto (F x))
  exact (measurable_of_countable (denseSeq (Lp ℝ 1 η))).comp
    (nearIndex_measurable hDist (rate n) (rate_pos n))

-- Fast measurable approximations provide one joint representative for all classes.
private theorem measurable_lp_representative {Y : Type} [MeasurableSpace Y]
    (η : Measure Y) [MeasurableSpace.CountablyGenerated Y] [IsFiniteMeasure η] :
    ∃ e : Lp ℝ 1 η × Y → ℝ, Measurable e ∧
      ∀ v : Lp ℝ 1 η, (fun y => e (v, y)) =ᵐ[η] v := by
  let a (n : ℕ) (v : Lp ℝ 1 η) :=
    denseSeq (Lp ℝ 1 η) (nearIndex (rate n) (rate_pos n) v)
  let f (n : ℕ) (p : Lp ℝ 1 η × Y) : ℝ := a n p.1 p.2
  have hf (n : ℕ) : Measurable (f n) := by
    have hm := (nearIndex_measurable (X := Lp ℝ 1 η) (Y := Lp ℝ 1 η) (f := id)
      (fun j => measurable_id.dist measurable_const) (rate n) (rate_pos n))
    exact measurable_from_prod_countable_right
      (f := fun p : ℕ × Y => (denseSeq (Lp ℝ 1 η) p.1) p.2)
      (fun j => (Lp.stronglyMeasurable (denseSeq (Lp ℝ 1 η) j)).measurable) |>.comp
        ((hm.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨e, he, hlim⟩ := measurable_limit_real f hf
  refine ⟨e, he, fun v => ?_⟩
  let B (n : ℕ) := (2 : ℝ≥0∞) * (1 / 2) ^ n
  have hB : ∑' n, B n ≠ ∞ := by
    simpa [B, div_eq_mul_inv, ENNReal.tsum_mul_left] using
      ENNReal.mul_ne_top (a := (2 : ℝ≥0∞)) (b := 2) (by simp) (by simp)
  have hC (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm ((a n v : Y → ℝ) - (a m v : Y → ℝ)) 1 η < B N := by
    rw [← Lp.edist_def, edist_dist]
    have hnn : dist (a n v) v < rate n := by
      rw [dist_comm]
      exact nearIndex_dist _ _ _
    have hmm : dist v (a m v) < rate m := nearIndex_dist _ _ _
    have hrate : Antitone rate := by
      intro i j hij
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hh := (dist_triangle (a n v) v (a m v)).trans_lt
      (add_lt_add (hnn.trans_le (hrate hn)) (hmm.trans_le (hrate hm)))
    have hb : B N = ENNReal.ofReal (rate N + rate N) := by
      rw [← two_mul (rate N), ENNReal.ofReal_mul (by norm_num)]
      simp [B, rate, ENNReal.ofReal_pow, ENNReal.inv_pow]
    rw [hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos (rate_pos N) (rate_pos N))).mpr hh
  have hc := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := η) (p := 1)
    (f := fun n => (a n v : Y → ℝ)) (by
    intro n
    exact Lp.aestronglyMeasurable (a n v)) (by simp) hB hC
  obtain ⟨k, hk, hkv⟩ := tends_ae_subseq (near_tendsto v)
  filter_upwards [hc, hkv] with y hy hky
  obtain ⟨l, hl⟩ := hy
  have hv : l = v y := tendsto_nhds_unique (hl.comp hk.tendsto_atTop) hky
  exact (hlim (v, y) l hl).trans hv

private abbrev UnitBall {Y : Type} [MeasurableSpace Y] (η : Measure Y) :=
  {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1}

private instance {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    MeasurableSpace (UnitBall η) := inferInstanceAs (MeasurableSpace {v : Lp ℝ 1 η // _})

private theorem unitBall_standard {Y : Type} [MeasurableSpace Y]
    (η : Measure Y) [MeasurableSpace.CountablyGenerated Y] [IsFiniteMeasure η] :
    StandardBorelSpace (UnitBall η) := by
  change StandardBorelSpace {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1}
  haveI : IsCompletelyMetrizableSpace (Lp ℝ 1 η) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℝ 1 η) := inferInstance
  letI : PolishSpace {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1} :=
    (closed_unit_bound η).polishSpace
  infer_instance

private def clip (K x : ℝ) : ℝ := max (-K) (min K x)

private theorem clip_bound {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {K x : ℝ} (h : |x| ≤ K) : clip K x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp [clip, min_eq_right hu, max_eq_right hl]

private theorem measurable_clip (K : ℝ) : Measurable (clip K) :=
  measurable_const.max (measurable_const.min measurable_id)

private def encode {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsFiniteMeasure η]
    (f : Y → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) : UnitBall η :=
  let h := memLp_one_iff_integrable.mpr (integrable_bound hf 1 hb)
  ⟨h.toLp f, (MemLp.coeFn_toLp h).mono fun y hy => by simpa only [hy] using hb y⟩

private theorem encode_ae {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsFiniteMeasure η]
    (f : Y → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    ((encode (η := η) f hf hb).1 : Y → ℝ) =ᵐ[η] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_bound hf 1 hb))

private theorem measurable_encode {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [IsFiniteMeasure η] [MeasurableSpace.CountablyGenerated Y]
    (f : X × Y → ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ 1) :
    Measurable (fun x => encode (η := η) (fun y => f (x, y))
      (hf.comp (measurable_const.prodMk measurable_id)) (fun y => hb (x, y))) :=
  (measurable_lp_section η f hf 1 hb).subtype_mk

private theorem exists_ball_action {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] [MeasurableSpace.CountablyGenerated C]
    (η : Measure C) [IsFiniteMeasure η]
    (hq : ∀ g : C, Measure.QuasiMeasurePreserving (· * g) η η) :
    ∃ A : MulAction C (UnitBall η), @MeasurableSMul₂ C (UnitBall η) A.toSMul _ _ ∧
      letI := A
      ∀ (g : C) (v : UnitBall η), ((g • v).1 : C → ℝ) =ᵐ[η] fun p => v.1 (p * g) := by
  obtain ⟨e, he, hev⟩ := measurable_lp_representative η
  let f (xy : (C × UnitBall η) × C) := clip 1 (e (xy.1.2.1, xy.2 * xy.1.1))
  have hf : Measurable f := by
    exact (measurable_clip 1).comp (he.comp
      ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.mul (measurable_fst.comp measurable_fst))))
  have hb (xy) : |f xy| ≤ 1 := clip_bound zero_le_one _
  let act (g : C) (v : UnitBall η) := encode (η := η) (fun p => f ((g, v), p))
    (hf.comp (measurable_const.prodMk measurable_id)) (fun p => hb ((g, v), p))
  have hact (g : C) (v : UnitBall η) :
      ((act g v).1 : C → ℝ) =ᵐ[η] fun p => v.1 (p * g) := by
    refine (encode_ae _ _ _).trans ?_
    have hv : (fun y => clip 1 (e (v.1, y))) =ᵐ[η] (v.1 : C → ℝ) := by
      filter_upwards [hev v.1, v.2] with y hy hyb
      rw [hy, clip_eq hyb]
    exact (hq g).ae_eq_comp hv
  let A : MulAction C (UnitBall η) :=
    { smul := act
      one_smul := fun v => by
        change act 1 v = v
        exact Subtype.ext (Lp.ext (by simpa only [mul_one] using hact 1 v))
      mul_smul := fun g h v => by
        change act (g * h) v = act g (act h v)
        apply Subtype.ext
        apply Lp.ext
        refine (hact (g * h) v).trans ?_
        have hcomp := (hq g).ae_eq_comp (hact h v)
        have hh : (fun p => v.1 (p * (g * h))) =ᵐ[η]
            fun p => v.1 ((p * g) * h) :=
          Eventually.of_forall fun p => congrArg (v.1 : C → ℝ) (mul_assoc p g h).symm
        exact hh.trans (((hact g (act h v)).trans hcomp).symm) }
  exact ⟨A, ⟨measurable_encode η f hf hb⟩, hact⟩

-- The coordinates record the group translates of a dense family of fixed observables.
private theorem realize_factor {C X : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] [MeasurableSpace.CountablyGenerated C] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MulAction C X] [MeasurableSMul₂ C X]
    (μ : Measure C) [IsProbabilityMeasure μ] (η : Measure X) [IsProbabilityMeasure η]
    (hq : ∀ g : C, Measure.QuasiMeasurePreserving (· * g) μ μ)
    (ht : ∀ g : C, Measure.QuasiMeasurePreserving (g • · : X → X) η η)
    (shift : X → X) (hshift : Measurable shift)
    (hcomm : ∀ (p : C) (x : X), p • shift x = shift (p • x)) :
    ∃ B : Type, ∃ mB : MeasurableSpace B, ∃ _ : @StandardBorelSpace B mB,
      ∃ A : MulAction C B, ∃ _ : @MeasurableSMul₂ C B A.toSMul _ mB,
      letI := mB
      letI := A
      ∃ π : X → B, Measurable π ∧
        (fun x => π (shift x)) =ᵐ[η] π ∧
        (∀ p : C, (fun x => π (p • x)) =ᵐ[η] fun x => p • π x) ∧
        ∀ f : X → ℝ, Measurable f → (∃ K : ℝ, ∀ x, |f x| ≤ K) →
          (fun x => f (shift x)) =ᵐ[η] f →
          ∃ g : B → ℝ, Measurable g ∧ (∃ K : ℝ, ∀ b, |g b| ≤ K) ∧ f =ᵐ[η] g ∘ π := by
  classical
  let Obs := {f : X → ℝ // Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
    (fun x => f (shift x)) =ᵐ[η] f}
  let enc (f : Obs) : Lp ℝ 1 η := (encode f.1 f.2.1 f.2.2.1).1
  let D := Set.range enc
  have hD : Nonempty D := ⟨⟨enc ⟨fun _ => 0, measurable_const, by simp, EventuallyEq.rfl⟩,
    mem_range_self _⟩⟩
  let d := denseSeq D
  
  let obs (n : ℕ) : Obs := (d n).2.choose
  have hobs (n : ℕ) : enc (obs n) = (d n).1 := (d n).2.choose_spec
  obtain ⟨A, hA, hact⟩ := exists_ball_action μ hq
  letI : MulAction C (UnitBall μ) := A
  letI : MeasurableSMul₂ C (UnitBall μ) := hA
  let B := ℕ → UnitBall μ
  letI : StandardBorelSpace (UnitBall μ) := unitBall_standard μ
  have hB : StandardBorelSpace B := inferInstanceAs (StandardBorelSpace (ℕ → UnitBall μ))
  letI : MulAction C B := inferInstanceAs (MulAction C (ℕ → UnitBall μ))
  letI : MeasurableSMul₂ C B := ⟨measurable_pi_lambda _ (fun n =>
    (measurable_fst.smul ((measurable_pi_apply n).comp measurable_snd)))⟩
  let orbit (n : ℕ) (p : X × C) := (obs n).1 (p.2 • p.1)
  have hmo (n : ℕ) : Measurable (orbit n) :=
    (obs n).2.1.comp (measurable_snd.smul measurable_fst)
  have hbo (n : ℕ) (p) : |orbit n p| ≤ 1 := (obs n).2.2.1 _
  let π (x : X) : B := fun n => encode (η := μ) (fun p => orbit n (x, p))
    ((hmo n).comp (measurable_const.prodMk measurable_id)) (fun p => hbo n (x, p))
  have hmπ : Measurable π := measurable_pi_lambda _ (fun n => measurable_encode μ _ (hmo n) (hbo n))
  have hπae (x : X) (n : ℕ) :
      ((π x n).1 : C → ℝ) =ᵐ[μ] fun p => (obs n).1 (p • x) := encode_ae _ _ _
  have heq (p : C) (x : X) : π (p • x) = p • π x := by
    funext n
    apply Subtype.ext
    apply Lp.ext
    refine (hπae _ _).trans ?_
    have h := ((hact p (π x n)).trans ((hq p).ae_eq_comp (hπae x n))).symm
    filter_upwards [h] with q hq'
    change (obs n).1 (q • p • x) = ((p • π x n).1 : C → ℝ) q
    exact (congrArg (obs n).1 (mul_smul q p x).symm).trans hq'
  have hsπ : (fun x => π (shift x)) =ᵐ[η] π := by
    have each (n : ℕ) : ∀ᵐ x ∂η, ∀ᵐ p ∂μ, orbit n (shift x, p) = orbit n (x, p) := by
      have hm : MeasurableSet {xp : X × C | orbit n (shift xp.1, xp.2) = orbit n xp} :=
        measurableSet_eq_fun ((hmo n).comp ((hshift.comp measurable_fst).prodMk measurable_snd)) (hmo n)
      apply (Measure.ae_ae_comm hm).mpr
      refine Eventually.of_forall fun p => ?_
      filter_upwards [(ht p).ae_eq_comp (obs n).2.2.2] with x hx
      simpa only [orbit, hcomm, Function.comp_apply] using hx
    filter_upwards [ae_all_iff.mpr each] with x hx
    funext n
    have hn : (fun p => (obs n).1 (p • shift x)) =ᵐ[μ]
        fun p => (obs n).1 (p • x) := hx n
    exact Subtype.ext (Lp.ext ((hπae _ _).trans (hn.trans (hπae _ _).symm)))
  obtain ⟨e, he, hev⟩ := measurable_lp_representative μ
  have hlift (n : ℕ) : ∃ g : B → ℝ, Measurable g ∧ (obs n).1 =ᵐ[η] g ∘ π := by
    have hh : ∀ᵐ p ∂μ, ∀ᵐ x ∂η, e ((π x n).1, p) = orbit n (x, p) := by
      have hm : MeasurableSet {xp : X × C | e ((π xp.1 n).1, xp.2) = orbit n xp} :=
        measurableSet_eq_fun (he.comp
          ((measurable_subtype_coe.comp ((measurable_pi_apply n).comp (hmπ.comp measurable_fst))).prodMk
            measurable_snd)) (hmo n)
      apply (Measure.ae_ae_comm hm).mp
      exact Eventually.of_forall fun x => (hev (π x n).1).trans (hπae x n)
    obtain ⟨p, hp⟩ := hh.exists
    let g (b : B) := e (((p⁻¹ • b) n).1, p)
    refine ⟨g, he.comp ?_, ?_⟩
    · exact (measurable_subtype_coe.comp
        ((measurable_pi_apply n).comp (measurable_const_smul p⁻¹))).prodMk measurable_const
    · filter_upwards [(ht p⁻¹).ae_eq_comp hp] with x hx
      simpa only [g, orbit, Function.comp_apply, heq, smul_inv_smul] using hx.symm
  choose lift hlm hle using hlift
  refine ⟨B, inferInstance, hB, inferInstance, inferInstance, π, hmπ, hsπ,
    fun p => Eventually.of_forall (heq p), ?_⟩
  intro f hf hb hsf
  obtain ⟨K, hK⟩ := hb
  let L := max 1 K
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u (x : X) := f x / L
  have hmu : Measurable u := hf.div_const L
  have hbu (x : X) : |u x| ≤ 1 := by
    rw [show |u x| = |f x| / L by simp [u, abs_div, abs_of_pos hL]]
    exact (div_le_one hL).mpr ((hK x).trans (le_max_right _ _))
  have hsu : (fun x => u (shift x)) =ᵐ[η] u := hsf.mono fun x hx => by simp [u, hx]
  let v : Obs := ⟨u, hmu, hbu, hsu⟩
  let z : D := ⟨enc v, mem_range_self v⟩
  let a (n : ℕ) := nearIndex (rate n) (rate_pos n) z
  have ha : Tendsto (fun n => enc (obs (a n))) atTop (𝓝 (enc v)) := by
    simp only [hobs]
    exact continuous_subtype_val.continuousAt.tendsto.comp (near_tendsto z)
  obtain ⟨k, -, hk⟩ := tends_ae_subseq ha
  obtain ⟨lim, hml, hl⟩ := measurable_limit_real (fun n => lift (a (k n))) (fun n => hlm _)
  have hRep : u =ᵐ[η] lim ∘ π := by
    have h1 : ∀ᵐ x ∂η, ∀ n, enc (obs (a (k n))) x = (obs (a (k n))).1 x :=
      ae_all_iff.mpr fun _ => encode_ae _ _ _
    have h2 : ∀ᵐ x ∂η, ∀ n, (obs (a (k n))).1 x = lift (a (k n)) (π x) :=
      ae_all_iff.mpr fun _ => hle _
    filter_upwards [hk, h1, h2, encode_ae (η := η) u hmu hbu] with x hx hx1 hx2 hx3
    have hh (n : ℕ) : enc (obs (a (k n))) x = lift (a (k n)) (π x) := (hx1 n).trans (hx2 n)
    change enc v x = u x at hx3
    rw [hx3] at hx
    simp only [hh] at hx
    exact (hl (π x) (u x) hx).symm
  let g (b : B) := clip L (lim b * L)
  refine ⟨g, (measurable_clip L).comp (hml.mul_const L), ⟨L, fun _ => clip_bound hL.le _⟩, ?_⟩
  filter_upwards [hRep] with x hx
  change u x = lim (π x) at hx
  change f x = clip L (lim (π x) * L)
  rw [← hx, show u x * L = f x from div_mul_cancel₀ (f x) hL.ne',
    clip_eq ((hK x).trans (le_max_right _ _))]

private abbrev PathSpace (C : Type) := C × (ℕ → C)

private def pathTranslate {C : Type} [Mul C] (p : C) (w : PathSpace C) : PathSpace C :=
  (p * w.1, w.2)

private def pathShift {C : Type} [Mul C] (w : PathSpace C) : PathSpace C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private theorem pathFactor {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure]
    (hμ : (μ : Measure C) ≪ m) (hm : m ≪ (μ : Measure C))
    (η : Measure (PathSpace C)) [IsProbabilityMeasure η]
    (ht : ∀ p : C, Measure.QuasiMeasurePreserving (pathTranslate p) η η) :
    ∃ B : Type, ∃ mB : MeasurableSpace B, ∃ _ : @StandardBorelSpace B mB,
      ∃ A : MulAction C B, ∃ _ : @MeasurableSMul₂ C B A.toSMul _ mB,
      letI := mB
      letI := A
      ∃ π : PathSpace C → B, Measurable π ∧
        (fun x => π (pathShift x)) =ᵐ[η] π ∧
        (∀ p : C, (fun x => π (pathTranslate p x)) =ᵐ[η] fun x => p • π x) ∧
        ∀ f : PathSpace C → ℝ, Measurable f → (∃ K : ℝ, ∀ x, |f x| ≤ K) →
          (fun x => f (pathShift x)) =ᵐ[η] f →
          ∃ g : B → ℝ, Measurable g ∧ (∃ K : ℝ, ∀ b, |g b| ≤ K) ∧ f =ᵐ[η] g ∘ π := by
  let action : MulAction C (PathSpace C) :=
    { smul := pathTranslate
      one_smul := fun w => Prod.ext (one_mul _) rfl
      mul_smul := fun p q w => Prod.ext (mul_assoc _ _ _) rfl }
  have hAction : @MeasurableSMul₂ C (PathSpace C) action.toSMul _ _ := by
    refine @MeasurableSMul₂.mk C (PathSpace C) action.toSMul _ _ ?_
    change Measurable (fun p : C × PathSpace C => pathTranslate p.1 p.2)
    exact (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hs : Measurable (pathShift : PathSpace C → PathSpace C) := by
    exact (measurable_fst.mul ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ (fun n => (measurable_pi_apply (n + 1)).comp measurable_snd))
  exact @realize_factor C (PathSpace C) _ _ _ _ _ _ action hAction (μ : Measure C) _ η _
    (fun p => (quasiMeasurePreserving_mul_right m p).mono hμ hm) ht pathShift hs
    (fun p x => Prod.ext (mul_assoc _ _ _).symm rfl)


end
end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3 MeasureTheory

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair hLaws
  obtain ⟨hμ, hmμ⟩ := hPair
  obtain ⟨ht, _, _⟩ := hLaws
  let η : Measure (PathSpace C) := (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))
  letI : IsProbabilityMeasure η := by unfold η; infer_instance
  have htranslate : ∀ p : C, Measure.QuasiMeasurePreserving (pathTranslate p) η η := ht
  obtain ⟨B, mB, hB, A, hA, π, hπ, hs, he, hl⟩ := pathFactor μ m hμ hmμ η htranslate
  refine ⟨?_⟩
  constructor
  case Space => exact B
  case measurableSpace => exact mB
  case standardBorel => exact hB
  case action => exact A
  case measurableAction => exact hA
  case project => exact π
  case measurableProject => exact hπ
  case shiftFixed => exact hs
  case equivariant => exact he
  case lift => exact hl
