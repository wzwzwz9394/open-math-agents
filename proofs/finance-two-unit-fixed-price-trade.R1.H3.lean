-- Credit: @longvvy
import OMAReductions.R_finance_two_unit_fixed_price_trade_R1

open MeasureTheory Set Filter OMA.S_finance_two_unit_fixed_price_trade
open scoped Topology ENNReal Interval

noncomputable section
namespace TradeCurve

/- The change of variables and the two distribution functions in Appendix D.1.
   We prescribe their values only at differentiability points. -/
structure Curve where
  q : Params
  P : ℝ → ℝ
  ok : q.InClass P

namespace Curve
variable (C : Curve)

def W (x : ℝ) := (C.P x ^ 2)⁻¹
def Z (x : ℝ) := C.q.a + ∫ r in C.q.c..x, C.W r
def b := C.Z C.q.x0
def H (x : ℝ) := deriv C.P x
def F (x : ℝ) := C.q.N * (C.P x - x * C.H x)
def D := {x | x ∈ Ioo C.q.c C.q.x0 ∧ DifferentiableAt ℝ C.P x}
abbrev J := Icc C.q.c C.q.x0

lemma adm : C.q.Admissible := C.ok.1
lemma ht : 0 < C.q.t := C.adm.1
lemma hp : 0 < C.q.p := C.ht.trans_le C.adm.2.2.1
lemma hc : 0 ≤ C.q.c := by unfold Params.c; linarith [C.adm.2.2.1]
lemma ha : 0 ≤ C.q.a := div_nonneg C.hc (mul_pos C.ht C.hp).le
lemma ends : C.q.c ≤ C.q.x0 := C.adm.2.2.2.2.2
lemma left : C.q.c ∈ C.J := left_mem_Icc.mpr C.ends
lemma right : C.q.x0 ∈ C.J := right_mem_Icc.mpr C.ends
lemma hN : 0 < C.q.N := by have := C.ht; unfold Params.N; positivity
lemma hm : C.q.m ∈ Icc (0 : ℝ) 1 := by
  have h := C.ht
  unfold Params.m
  exact ⟨by positivity, (div_le_iff₀ (by linarith : 0 < 1 + C.q.t)).2
    (by linarith [C.adm.2.1])⟩
lemma Nm : C.q.N + C.q.m = 2 := by
  have := C.ht
  unfold Params.N Params.m
  field_simp
lemma Nmt : C.q.N * C.q.t = C.q.m := by unfold Params.N Params.m; ring
lemma ma : C.q.m * C.q.a = C.q.N * (C.q.c / C.q.p) := by
  have := C.ht
  have := C.hp
  rw [← C.Nmt]
  unfold Params.a
  field_simp
lemma lowEq : C.q.m * (2*C.q.a + 1/C.q.p + 1) = 2 := by
  have := C.ht
  have := C.hp
  unfold Params.m Params.a Params.c
  field_simp
  ring
lemma pc : C.P C.q.c = C.q.p := C.ok.2.2.2.2.1
lemma px : C.P C.q.x0 = 1 := C.ok.2.2.2.2.2.1
lemma pos : ∀ x ∈ C.J, 0 < C.P x := C.ok.2.1
lemma con : ConcaveOn ℝ C.J C.P := C.ok.2.2.1
lemma cp : ContinuousOn C.P C.J := C.ok.2.2.2.1.choose_spec.continuousOn
lemma cw : ContinuousOn C.W C.J :=
  (C.cp.pow 2).inv₀ (fun x hx => pow_ne_zero _ (C.pos x hx).ne')
lemma wp (x : ℝ) (hx : x ∈ C.J) : 0 < C.W x :=
  inv_pos.mpr (pow_pos (C.pos x hx) _)
lemma subJ {l r : ℝ} (hl : l ∈ C.J) (hr : r ∈ C.J) : [[l,r]] ⊆ C.J :=
  (convex_Icc _ _).ordConnected.uIcc_subset hl hr
lemma iw {l r : ℝ} (hl : l ∈ C.J) (hr : r ∈ C.J) :
    IntervalIntegrable C.W volume l r := (C.cw.mono (C.subJ hl hr)).intervalIntegrable
lemma zc : C.Z C.q.c = C.q.a := by simp [Z]
lemma zb : C.b = C.q.a + C.q.T C.P := rfl
lemma zd {x y : ℝ} (hx : x ∈ C.J) (hy : y ∈ C.J) :
    C.Z y - C.Z x = ∫ t in x..y, C.W t := by
  unfold Z
  rw [← intervalIntegral.integral_add_adjacent_intervals (C.iw C.left hx) (C.iw hx hy)]
  ring
lemma zm : StrictMonoOn C.Z C.J := by
  intro x hx y hy h
  rw [← sub_pos, C.zd hx hy]
  have hsub : Icc x y ⊆ C.J := Icc_subset_Icc hx.1 hy.2
  exact intervalIntegral.integral_pos h (C.cw.mono hsub)
    (fun z hz => (C.wp z (hsub (Ioc_subset_Icc_self hz))).le) ⟨x, ⟨le_rfl,h.le⟩, C.wp x hx⟩
lemma contZ : ContinuousOn C.Z C.J := by
  have h := ((C.iw C.left C.right).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc).continuousOn
  rw [uIcc_of_le C.ends] at h
  exact continuousOn_const.add h
lemma zmem {x : ℝ} (hx : x ∈ C.J) : C.Z x ∈ Icc C.q.a C.b :=
  ⟨C.zc ▸ C.zm.monotoneOn C.left hx hx.1, C.zm.monotoneOn hx C.right hx.2⟩
lemma ab : C.q.a ≤ C.b := (C.zmem C.right).1
lemma hb : 0 ≤ C.b := C.ha.trans C.ab
lemma onto {z : ℝ} (hz : z ∈ Icc C.q.a C.b) : ∃ x ∈ C.J, C.Z x = z :=
  intermediate_value_Icc C.ends C.contZ (show z ∈ Icc (C.Z C.q.c) (C.Z C.q.x0) by
    rw [C.zc]; exact hz)

lemma aeD : ∀ᵐ x : ℝ, x ∈ C.J → x ∈ C.D := by
  obtain ⟨K,hK⟩ := C.ok.2.2.2.1
  rw [← uIcc_of_le C.ends] at hK
  filter_upwards [hK.absolutelyContinuousOnInterval.ae_differentiableAt,
    Measure.ae_ne volume C.q.c, Measure.ae_ne volume C.q.x0] with x hd hl hr hx
  exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hl), lt_of_le_of_ne hx.2 hr⟩,
    hd (by rw [uIcc_of_le C.ends]; exact hx)⟩

lemma bounds {x : ℝ} (hx : x ∈ C.D) :
    C.H x ∈ Icc (0 : ℝ) 1 ∧ C.F x ∈ Icc C.q.m 1 := by
  have hj := Ioo_subset_Icc_self hx.1
  have hx0 := C.adm.2.2.2.2.1
  have h0 := C.hc.trans hj.1
  have hl := C.con.deriv_le_slope C.left hj hx.1.1 hx.2
  have hr := C.con.slope_le_deriv hj C.right hx.1.2 hx.2
  rw [slope_def_field, C.pc, le_div_iff₀ (sub_pos.mpr hx.1.1)] at hl
  rw [slope_def_field, C.px, div_le_iff₀ (sub_pos.mpr hx.1.2)] at hr
  change C.H x * _ ≤ _ at hl
  change _ ≤ C.H x * _ at hr
  have hu := le_min_iff.mp (C.ok.2.2.2.2.2.2 x hj)
  have hp1 : C.P x ≤ x - C.q.c + C.q.p := by
    unfold Params.c; have h := hu.1; unfold Params.δ at h; linarith
  have slope1 : C.H x ≤ 1 := le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hx.1.1)
  have he : C.q.h * C.q.x0 = 1 - C.q.e := div_mul_cancel₀ _ hx0.ne'
  have slope2 : C.q.h ≤ C.H x := le_of_mul_le_mul_right
    (by linarith [hu.2]) (sub_pos.mpr hx.1.2)
  have hh : 0 ≤ C.q.h := div_nonneg (by unfold Params.e; linarith [C.adm.2.1]) hx0.le
  refine ⟨⟨hh.trans slope2,slope1⟩, ?_, ?_⟩
  · rw [← C.Nmt]
    apply mul_le_mul_of_nonneg_left _ C.hN.le
    have hh' := mul_le_mul_of_nonneg_left slope1 C.hc
    have hc' : 2 * C.q.c = C.q.p - C.q.t := by unfold Params.c; ring
    linarith [C.hc]
  · have hn : C.q.N * C.q.e = 1 := by
      have := C.ht
      unfold Params.N Params.e
      field_simp
    exact (mul_le_mul_of_nonneg_left
      (show C.P x - x * C.H x ≤ C.q.e by linarith [hu.2, mul_le_mul_of_nonneg_left slope2 h0])
      C.hN.le).trans hn.le

lemma mono : MonotoneOn (fun x => 1 - C.H x) C.D ∧ MonotoneOn C.F C.D := by
  have aux : ∀ x ∈ C.D, ∀ y ∈ C.D, x < y →
      C.H y ≤ C.H x ∧ C.F x ≤ C.F y := by
    intro x hx y hy h
    have j := Ioo_subset_Icc_self hx.1
    have k := Ioo_subset_Icc_self hy.1
    have hl := C.con.deriv_le_slope j k h hy.2
    have hr := C.con.slope_le_deriv j k h hx.2
    have hH : C.H y ≤ C.H x := hl.trans hr
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hl
    change C.H y * _ ≤ _ at hl
    exact ⟨hH, mul_le_mul_of_nonneg_left (by
      linarith [mul_le_mul_of_nonneg_left hH (C.hc.trans j.1)]) C.hN.le⟩
  constructor
  · intro x hx y hy h
    rcases h.eq_or_lt with rfl | he
    · exact le_rfl
    exact sub_le_sub_left (aux x hx y hy he).1 _
  · intro x hx y hy h
    rcases h.eq_or_lt with rfl | he
    · exact le_rfl
    exact (aux x hx y hy he).2


abbrev U : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev V := U.prod U
instance probU : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioc]⟩

def ind (v w : ℝ) : ℝ := if v ≤ w then 1 else 0
lemma mi {α : Type} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => ind (f x) (g x)) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const
lemma ii {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => ind (f x) (g x)) μ :=
  Integrable.of_bound (mi hf hg).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by unfold ind; split <;> simp)
lemma ui {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (∫ u, ind u t ∂U) = t := by
  change (∫ u, (Iic t).indicator (fun _ => (1:ℝ)) u ∂U) = _
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, U, Measure.restrict_apply measurableSet_Iic]
  have e : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    grind [ht.2]
  rw [e,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht.1]

def cuts (f : ℝ → ℝ) (u : ℝ) :=
  insert C.q.a (C.Z '' {x | x ∈ C.D ∧ f x < u})
def cut (f : ℝ → ℝ) (u : ℝ) := sSup (C.cuts f u)
lemma cutLe (f : ℝ → ℝ) (u : ℝ) : C.b ∈ upperBounds (C.cuts f u) := by
  rintro _ (rfl | ⟨x,⟨hx,_⟩,rfl⟩)
  · exact C.ab
  · exact (C.zmem (Ioo_subset_Icc_self hx.1)).2
lemma cutMem (f : ℝ → ℝ) (u : ℝ) : C.cut f u ∈ Icc C.q.a C.b :=
  ⟨le_csSup ⟨_,C.cutLe f u⟩ (mem_insert _ _),
   csSup_le (insert_nonempty _ _) (fun _ hx => C.cutLe f u hx)⟩
lemma cutM (f : ℝ → ℝ) : Measurable (C.cut f) := by
  apply Monotone.measurable
  intro u v huv
  apply csSup_le_csSup ⟨_,C.cutLe f v⟩ (insert_nonempty _ _)
  exact insert_subset_insert (image_mono fun x hx => ⟨hx.1,hx.2.trans_le huv⟩)
lemma cutLo {f : ℝ → ℝ} {u x : ℝ} (hx : x ∈ C.D) (hu : f x < u) :
    C.Z x ≤ C.cut f u :=
  le_csSup ⟨_,C.cutLe f u⟩ (mem_insert_of_mem _ ⟨x,⟨hx,hu⟩,rfl⟩)
lemma cutHi {f : ℝ → ℝ} {u x : ℝ} (hf : MonotoneOn f C.D) (hx : x ∈ C.D)
    (hu : u ≤ f x) : C.cut f u ≤ C.Z x := by
  have hj := Ioo_subset_Icc_self hx.1
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨y,⟨hy,hyu⟩,rfl⟩)
  · exact (C.zmem hj).1
  · exact C.zm.monotoneOn (Ioo_subset_Icc_self hy.1) hj
      (le_of_not_gt fun h => (hu.trans (hf hx hy h.le)).not_gt hyu)

def B := C.cut (fun x => 1 - C.H x)
def S (u : ℝ) := if u ≤ C.q.m then 0 else C.cut C.F u
def Y (u : ℝ) := if u ≤ C.q.m then 0 else C.b
lemma mb : Measurable C.B := C.cutM _
lemma ms : Measurable C.S :=
  Measurable.ite measurableSet_Iic measurable_const (C.cutM _)
lemma my : Measurable C.Y :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma br (u : ℝ) : C.B u ∈ Icc C.q.a C.b := C.cutMem _ _
lemma sr (u : ℝ) : 0 ≤ C.S u ∧ C.S u ≤ C.Y u ∧ C.Y u ≤ C.b := by
  unfold S Y
  split
  · exact ⟨le_rfl,le_rfl,C.hb⟩
  · exact ⟨C.ha.trans (C.cutMem _ _).1, (C.cutMem _ _).2, le_rfl⟩

lemma ae_free {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ x : ℝ, x ∈ C.J → ∀ᵐ u ∂U, g u ≠ C.Z x := by
  have h := Measure.countable_meas_level_set_pos (μ := U) hg
  have hc : {x | x ∈ C.J ∧ 0 < U {u | g u = C.Z x}}.Countable :=
    MapsTo.countable_of_injOn (f := C.Z) (fun _ hx => hx.2)
      (C.zm.injOn.mono fun _ hx => hx.1) h
  filter_upwards [hc.ae_notMem volume] with x hx hj
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact nonpos_iff_eq_zero.mp (not_lt.mp fun hpos => hx ⟨hj,hpos⟩)

def Reg (x : ℝ) : Prop := x ∈ C.D ∧
  (∫ u, ind (C.Z x) (C.B u) ∂U) = C.H x ∧ (∫ u, ind (C.S u) (C.Z x) ∂U) = C.F x
lemma regular : ∀ᵐ x : ℝ, x ∈ C.J → C.Reg x := by
  filter_upwards [C.aeD, C.ae_free C.mb, C.ae_free C.ms] with x hd hB hS hj
  have hx := hd hj
  obtain ⟨hH,hF⟩ := C.bounds hx
  refine ⟨hx,?_,?_⟩
  · calc
      _ = ∫ u, 1 - ind u (1 - C.H x) ∂U := by
        apply integral_congr_ae
        filter_upwards [hB hj] with u hu
        by_cases hu' : u ≤ 1 - C.H x
        · have h : C.B u < C.Z x := lt_of_le_of_ne (C.cutHi C.mono.1 hx hu') hu
          simp [ind,hu',not_le.mpr h]
        · have h : C.Z x ≤ C.B u := C.cutLo (f := fun r => 1 - C.H r) hx (lt_of_not_ge hu')
          simp [ind,h,hu']
      _ = _ := by
        rw [integral_sub (integrable_const _) (ii (f := fun u : ℝ => u) measurable_id measurable_const),
          ui (show 1 - C.H x ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hH.2,sub_le_self _ hH.1⟩)]
        simp
  · refine (integral_congr_ae ?_).trans (ui (show C.F x ∈ Icc (0:ℝ) 1 from
      ⟨C.hm.1.trans hF.1,hF.2⟩))
    filter_upwards [hS hj] with u hu
    by_cases hu' : u ≤ C.F x
    · have h : C.S u ≤ C.Z x := by
        unfold S
        split
        · exact C.ha.trans (C.zmem hj).1
        · exact C.cutHi C.mono.2 hx hu'
      simp [ind,h,hu']
    · have h : C.Z x < C.S u := by
        apply lt_of_le_of_ne _ (Ne.symm hu)
        rw [S, if_neg (fun h => hu' (h.trans hF.1))]
        exact C.cutLo hx (lt_of_not_ge hu')
      simp [ind,hu',not_le.mpr h]


/- Integrating the length of the portion of [l,r] inside a clock interval.
   The closed interval convention is immaterial for the clock integral. -/
lemma length {i j : ℝ} (hi : i ∈ C.J) (hj : j ∈ C.J) (hij : i ≤ j) (l r : ℝ) :
    (∫ x in Icc i j, ind l (C.Z x) * ind (C.Z x) r * C.W x) =
    max 0 (min r (C.Z j) - max l (C.Z i)) := by
  have sub : Icc i j ⊆ C.J := Icc_subset_Icc hi.1 hj.2
  have hcl : ∀ x ∈ Icc i j, C.Z i ≤ C.Z x ∧ C.Z x ≤ C.Z j :=
    fun x hx => ⟨C.zm.monotoneOn hi (sub hx) hx.1, C.zm.monotoneOn (sub hx) hj hx.2⟩
  by_cases h : max l (C.Z i) ≤ min r (C.Z j)
  · have hv := intermediate_value_Icc hij (C.contZ.mono sub)
    obtain ⟨a,ha,ea⟩ := hv (show max l (C.Z i) ∈ Icc (C.Z i) (C.Z j) from
      ⟨le_max_right _ _,h.trans (min_le_right _ _)⟩)
    obtain ⟨b,hb,eb⟩ := hv (show min r (C.Z j) ∈ Icc (C.Z i) (C.Z j) from
      ⟨(le_max_right _ _).trans h,min_le_right _ _⟩)
    have hab := (C.zm.le_iff_le (sub ha) (sub hb)).mp (ea.trans_le (h.trans eb.ge))
    rw [max_eq_right (sub_nonneg.mpr h),← ea,← eb,C.zd (sub ha) (sub hb),
      intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    have ss : Icc a b ⊆ Icc i j := Icc_subset_Icc ha.1 hb.2
    conv_rhs => rw [← inter_eq_self_of_subset_right ss, ← setIntegral_indicator measurableSet_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have he : x ∈ Icc a b ↔ l ≤ C.Z x ∧ C.Z x ≤ r := by
      rw [mem_Icc,← C.zm.le_iff_le (sub ha) (sub hx),← C.zm.le_iff_le (sub hx) (sub hb),
        ea, eb,max_le_iff,le_min_iff]
      simp [hcl x hx]
    simp only [Set.indicator, he, ind]
    by_cases h₁ : l ≤ C.Z x <;> by_cases h₂ : C.Z x ≤ r <;> simp [h₁,h₂]
  · rw [max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have h' := hcl x hx
    unfold ind
    split_ifs with hl hr
    · exact (h ((max_le hl h'.1).trans (le_min hr h'.2))).elim
    all_goals simp

lemma layer {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {i j : ℝ} (hi : i ∈ C.J) (hj : j ∈ C.J) (hij : i ≤ j)
    {l r : α → ℝ} (hl : Measurable l) (hr : Measurable r)
    (g : ℝ → ℝ) (hg : ∀ x, C.Reg x →
      (∫ u, ind (l u) (C.Z x) * ind (C.Z x) (r u) ∂μ) = g x) :
    (∫ u, max 0 (min (r u) (C.Z j) - max (l u) (C.Z i)) ∂μ) =
      ∫ x in i..j, g x * C.W x := by
  classical
  let ν := volume.restrict (Icc i j)
  have sub : Icc i j ⊆ C.J := Icc_subset_Icc hi.1 hj.2
  let Z' := C.J.piecewise C.Z (fun _ => 0)
  let W' := C.J.piecewise C.W (fun _ => 0)
  have mz : Measurable Z' := C.contZ.measurable_piecewise continuousOn_const measurableSet_Icc
  have mw : Measurable W' := C.cw.measurable_piecewise continuousOn_const measurableSet_Icc
  let f := fun (u : α) (x : ℝ) => ind (l u) (Z' x) * ind (Z' x) (r u) * W' x
  have fe : ∀ x ∈ Icc i j, ∀ u, f u x =
      ind (l u) (C.Z x) * ind (C.Z x) (r u) * C.W x := by
    intro x hx u
    simp [f,Z',W',sub hx]
  have fi : Integrable (Function.uncurry f) (μ.prod ν) := by
    have mf : Measurable (Function.uncurry f) :=
      ((mi (hl.comp measurable_fst) (mz.comp measurable_snd)).mul
        (mi (mz.comp measurable_snd) (hr.comp measurable_fst))).mul (mw.comp measurable_snd)
    have iw : Integrable W' ν :=
      ((C.cw.mono sub).integrableOn_Icc).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        simp [W',sub hx])
    refine (iw.comp_snd μ).mono' mf.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ x ∂ν, x ∈ Icc i j from ae_restrict_mem measurableSet_Icc)] with p hp
    change ‖f p.1 p.2‖ ≤ W' p.2
    rw [fe p.2 hp,Real.norm_eq_abs,show W' p.2 = C.W p.2 from piecewise_eq_of_mem _ _ _ (sub hp)]
    have h := (C.wp p.2 (sub hp)).le
    unfold ind
    split_ifs <;> simp [h,abs_of_nonneg h]
  rw [intervalIntegral.integral_of_le hij,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap (f := f) fi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with u
    rw [← C.length hi hj hij]
    exact setIntegral_congr_fun measurableSet_Icc (fun x hx => (fe x hx u).symm)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae C.regular, ae_restrict_mem measurableSet_Icc] with x hx h
    simp_rw [fe x h]
    rw [integral_mul_const, hg x (hx (sub h))]

lemma ac (f : ℝ → ℝ) (hf : ∀ y : ℝ, 0 < y → ContDiffAt ℝ 1 f y) :
    AbsolutelyContinuousOnInterval (fun x => f (C.P x)) C.q.c C.q.x0 := by
  have hc := isCompact_Icc.image_of_continuousOn C.cp
  have hl : LocallyLipschitzOn (C.P '' C.J) f := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨K,t,ht,h⟩ := (hf _ (C.pos x hx)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨_,hk⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨_,hp⟩ := C.ok.2.2.2.1
  have h := hk.comp hp (mapsTo_image _ _)
  rw [← uIcc_of_le C.ends] at h
  exact h.absolutelyContinuousOnInterval

lemma aci : AbsolutelyContinuousOnInterval (fun x => (C.P x)⁻¹) C.q.c C.q.x0 :=
  C.ac (fun y => y⁻¹) fun _ h => contDiffAt_id.inv h.ne'

lemma ftc {i j : ℝ} (hi : i ∈ C.J) (hj : j ∈ C.J)
    {f g : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval f C.q.c C.q.x0)
    (hd : ∀ x ∈ C.D, HasDerivAt f (g x) x) :
    (∫ x in i..j, g x) = f j - f i := by
  have hs := C.subJ hi hj
  rw [← (ha.mono (by rw [uIcc_of_le C.ends]; exact hs)).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [C.aeD] with x hx hj'
  exact (hd x (hx (hs (uIoc_subset_uIcc hj')))).deriv.symm

lemma tail {i : ℝ} (hi : i ∈ C.J) :
    (∫ u, max 0 (C.B u - C.Z i) ∂U) = 1 / C.P i - 1 := by
  have h := C.layer (μ := U) hi C.right hi.2 (l := fun _ => C.q.a)
    measurable_const C.mb C.H (by
      intro x hx
      have hz := (C.zmem (Ioo_subset_Icc_self hx.1.1)).1
      simpa only [ind,if_pos hz,one_mul] using hx.2.1)
  simp_rw [max_eq_right (C.zmem hi).1, show ∀ u, min (C.B u) (C.Z C.q.x0) = C.B u from
    fun u => min_eq_left (C.br u).2] at h
  rw [h]
  have he := C.ftc hi C.right (g := fun x => -(C.H x * C.W x)) C.aci (by
    intro x hx
    convert hx.2.hasDerivAt.inv (C.pos x (Ioo_subset_Icc_self hx.1)).ne' using 1 <;> first | rfl | simp [W,H,div_eq_mul_inv])
  rw [intervalIntegral.integral_neg,C.px,inv_one] at he
  rw [one_div]
  linarith

lemma put {j : ℝ} (hj : j ∈ C.J) :
    (∫ u, max 0 (C.Z j - C.S u) ∂U) = C.q.N * (j / C.P j) := by
  have h := C.layer (μ := U) C.left hj hj.1 C.ms (r := fun _ => C.b)
    measurable_const C.F (by
      intro x hx
      have hz := (C.zmem (Ioo_subset_Icc_self hx.1.1)).2
      simpa only [ind,if_pos hz,mul_one] using hx.2.2)
  rw [C.zc,min_eq_right (C.zmem hj).2] at h
  have hac := ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul
    C.aci).const_mul C.q.N
  have he := C.ftc C.left hj (g := fun x => C.F x * C.W x) hac (by
    intro x hx
    have hpx := C.pos x (Ioo_subset_Icc_self hx.1)
    convert (((hasDerivAt_id' x).mul (hx.2.hasDerivAt.inv hpx.ne')).const_mul C.q.N) using 1 <;> try rfl
    simp only [W,F,H,Pi.inv_apply]
    field_simp
    ring)
  change _ = C.q.N * (j * (C.P j)⁻¹) - C.q.N * (C.q.c * (C.P C.q.c)⁻¹) at he
  rw [C.pc,← div_eq_mul_inv,← div_eq_mul_inv,← C.ma] at he
  have heq : ∀ u, max 0 (C.Z j - C.S u) =
      max 0 (C.Z j - max (C.S u) C.q.a) + ind u C.q.m * C.q.a := by
    intro u
    have hz := (C.zmem hj).1
    by_cases hu : u ≤ C.q.m
    · simp [S,hu,ind,max_eq_right C.ha,max_eq_right (C.ha.trans hz),
        max_eq_right (sub_nonneg.mpr hz)]
    · simp [S,hu,ind,max_eq_left (C.cutMem C.F u).1]
  simp_rw [heq]
  have ii' : Integrable (fun u => max 0 (C.Z j - max (C.S u) C.q.a)) U := by
    apply Integrable.of_bound (by have := C.ms; fun_prop) C.b
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le C.hb ((sub_le_self _ (C.ha.trans (le_max_right _ _))).trans (C.zmem hj).2)
  rw [integral_add ii' ((ii (f := fun u : ℝ => u) measurable_id measurable_const).mul_const _),
    integral_mul_const,ui C.hm,h,he,sub_add_cancel]

lemma cross :
    (∫ x in C.q.c..C.q.x0, C.H x * C.F x * C.W x) =
      C.q.N * (-Real.log C.q.p - C.q.Q C.P) := by
  have hl := C.ac Real.log (fun _ h => Real.contDiffAt_log.mpr h.ne')
  have hi : IntervalIntegrable (fun x => x * (deriv C.P x / C.P x)^2) volume C.q.c C.q.x0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le C.ends]
    have hs : Ioc C.q.c C.q.x0 ⊆ C.J := Ioc_subset_Icc_self
    have hm := (C.cp.mono hs).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    refine (((continuousOn_id.mul C.cw).integrableOn_Icc).mono_set hs).mono'
      (measurable_id.aestronglyMeasurable.mul
        (((measurable_deriv C.P).aemeasurable.div hm.aemeasurable).pow_const (2:ℕ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae C.aeD] with x hx hd
    have h₁ := C.hc.trans (hs hx).1
    have h₂ := (C.bounds (hd (hs hx))).1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_pow]
    exact mul_le_mul_of_nonneg_left (by
      rw [W, ← one_div]
      exact div_le_div_of_nonneg_right (by simpa [H] using pow_le_pow_left₀ h₂.1 h₂.2 2)
        (sq_nonneg _)) h₁
  have he := hl.integral_deriv_eq_sub
  rw [C.px,C.pc,Real.log_one,zero_sub] at he
  unfold Params.Q
  rw [← he,← intervalIntegral.integral_sub hl.intervalIntegrable_deriv hi,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [C.aeD] with x hd hx
  rw [uIoc_of_le C.ends] at hx
  have hj := Ioc_subset_Icc_self hx
  have hp := C.pos x hj
  rw [((hd hj).2.hasDerivAt.log hp.ne').deriv]
  simp only [H,F,W]
  field_simp

lemma iB : Integrable C.B U := Integrable.of_bound C.mb.aestronglyMeasurable C.b
  (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (C.ha.trans (C.br u).1)]
    exact (C.br u).2)
lemma iS : Integrable C.S U := Integrable.of_bound C.ms.aestronglyMeasurable C.b
  (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (C.sr u).1]
    exact (C.sr u).2.1.trans (C.sr u).2.2)
lemma iY : Integrable C.Y U := Integrable.of_bound C.my.aestronglyMeasurable C.b
  (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((C.sr u).1.trans (C.sr u).2.1)]
    exact (C.sr u).2.2)

lemma im : Integrable (fun u => ind u C.q.m) U := ii measurable_id measurable_const

lemma meanB : (∫ u, C.B u ∂U) = C.q.a + 1 / C.q.p - 1 := by
  have h := C.tail C.left
  rw [C.zc,C.pc] at h
  simp_rw [show ∀ u, max 0 (C.B u - C.q.a) = C.B u - C.q.a from
    fun u => max_eq_right (sub_nonneg.mpr (C.br u).1)] at h
  rw [integral_sub C.iB (integrable_const _)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

lemma meanS : (∫ u, C.S u + C.Y u ∂U) = C.q.L C.P := by
  have h := C.put C.right
  rw [C.px,div_one] at h
  change (∫ u, max 0 (C.b - C.S u) ∂U) = _ at h
  simp_rw [show ∀ u, max 0 (C.b - C.S u) = C.b - C.S u from
    fun u => max_eq_right (sub_nonneg.mpr ((C.sr u).2.1.trans (C.sr u).2.2))] at h
  rw [integral_sub (integrable_const _) C.iS] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have he : ∀ u, C.Y u = C.b - ind u C.q.m * C.b := by
    intro u
    unfold Y ind
    split <;> simp
  rw [integral_add C.iS C.iY]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (C.im.mul_const _),integral_mul_const,
    ui C.hm,integral_const,probReal_univ,one_smul,Params.L,← C.zb]
  linarith [congrArg (fun x => x*C.b) C.Nm]

def opt (p : ℝ × ℝ) := max (C.B p.1) (C.S p.2) + max C.q.a (C.Y p.2)
lemma iOpt : Integrable C.opt V :=
  ((C.iB.comp_fst U).sup (C.iS.comp_snd U)).add
    ((integrable_const C.q.a).sup (C.iY.comp_snd U))

lemma meanOpt : (∫ p, C.opt p ∂V) = C.q.L C.P + C.q.G C.P - 2 := by
  let g (p : ℝ × ℝ) := max 0 (C.B p.1 - max (C.S p.2) C.q.a)
  have ig : Integrable g V := (integrable_const _).sup
    ((C.iB.comp_fst U).sub ((C.iS.comp_snd U).sup (integrable_const _)))
  have h := C.layer (μ := V) C.left C.right C.ends
    (l := fun p => C.S p.2) (r := fun p => C.B p.1)
    (C.ms.comp measurable_snd) (C.mb.comp measurable_fst)
    (fun x => C.H x * C.F x) (by
      intro x hx
      simp_rw [mul_comm (ind (C.S _) _)]
      rw [integral_prod_mul (fun u => ind (C.Z x) (C.B u)) (fun u => ind (C.S u) (C.Z x)),
        hx.2.1,hx.2.2])
  rw [C.cross,C.zc] at h
  simp_rw [show ∀ u, min (C.B u) (C.Z C.q.x0) = C.B u from
    fun u => min_eq_left (C.br u).2] at h
  change (∫ p, g p ∂V) = _ at h
  have he : ∀ p : ℝ × ℝ, C.opt p =
      (C.S p.2 + C.Y p.2) + ind p.2 C.q.m * (2*C.q.a) + g p := by
    intro p
    have hb := (C.br p.1).1
    unfold opt g S Y ind
    by_cases hu : p.2 ≤ C.q.m
    · simp only [if_pos hu,max_eq_right C.ha,max_eq_left C.ha,
        max_eq_left (C.ha.trans hb),max_eq_right (sub_nonneg.mpr hb)]
      ring
    · simp only [if_neg hu,max_eq_left (C.cutMem C.F p.2).1,max_eq_right C.ab]
      rcases le_total (C.B p.1) (C.cut C.F p.2) with hh|hh
      · rw [max_eq_right hh,max_eq_left (sub_nonpos.mpr hh)]
        ring
      · rw [max_eq_left hh,max_eq_right (sub_nonneg.mpr hh)]
        ring
  simp_rw [he]
  have is : Integrable (fun p : ℝ × ℝ => C.S p.2 + C.Y p.2) V := (C.iS.add C.iY).comp_snd U
  have it : Integrable (fun p : ℝ × ℝ => ind p.2 C.q.m * (2*C.q.a)) V :=
    (C.im.mul_const _).comp_snd U
  rw [integral_add (is.fun_add it) ig,integral_add is it,h,
    integral_fun_snd (fun u => C.S u + C.Y u),
    integral_fun_snd (fun u => ind u C.q.m * (2*C.q.a)),
    probReal_univ,one_smul,one_smul,C.meanS,integral_mul_const,ui C.hm,Params.G]
  ring


/- A buyer at infinity contributes one unit of expected value whenever the
   seller accepts. This upper envelope will also bound the finite mixtures. -/
def fee (v s r : ℝ) := unitGain v s r + ind s r
def total (r : ℝ) (p : ℝ × ℝ) :=
  fee (C.B p.1) (C.S p.2) r + fee C.q.a (C.Y p.2) r

lemma iu {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (if' : Integrable f μ) (ig : Integrable g μ) (z : ℝ) :
    Integrable (fun p => unitGain (f p) (g p) z) μ := by
  have hm : MeasurableSet {p | g p ≤ z ∧ z ≤ f p} :=
    (measurableSet_le hg measurable_const).inter (measurableSet_le measurable_const hf)
  refine ((if'.sub ig).indicator hm).congr (Eventually.of_forall fun p => ?_)
  by_cases h : g p ≤ z ∧ z ≤ f p <;> simp [unitGain,Set.indicator,h]

lemma iTotal (r : ℝ) : Integrable (C.total r) V :=
  ((iu (C.mb.comp measurable_fst) (C.ms.comp measurable_snd)
    (C.iB.comp_fst U) (C.iS.comp_snd U) r).add
      (ii (C.ms.comp measurable_snd) measurable_const)).add
    ((iu measurable_const (C.my.comp measurable_snd)
      (integrable_const _) (C.iY.comp_snd U) r).add
        (ii (C.my.comp measurable_snd) measurable_const))

lemma splitFee (v s r : ℝ) :
    fee v s r = (max 0 (v - r) + 1) * ind s r + ind r v * max 0 (r - s) := by
  unfold fee unitGain ind
  by_cases hs : s ≤ r
  · rw [max_eq_right (sub_nonneg.mpr hs)]
    by_cases hv : r ≤ v
    · rw [max_eq_right (sub_nonneg.mpr hv)]
      simp [hs,hv]
      ring
    · simp [hs,hv,max_eq_left (sub_nonpos.mpr (not_le.mp hv).le)]
  · simp [hs,max_eq_left (sub_nonpos.mpr (not_le.mp hs).le)]

lemma middle {x : ℝ} (hx : C.Reg x) : (∫ p, C.total (C.Z x) p ∂V) = 2 := by
  have hj := Ioo_subset_Icc_self hx.1.1
  have ha := C.zc ▸ C.zm C.left hj hx.1.1.1
  have hb : C.Z x < C.b := C.zm hj C.right hx.1.1.2
  have h0 := C.ha.trans (C.zmem hj).1
  have he : ∀ u, fee C.q.a (C.Y u) (C.Z x) = ind u C.q.m := by
    intro u
    unfold fee unitGain Y ind
    by_cases hu : u ≤ C.q.m <;> simp [hu,not_le.mpr ha,not_le.mpr hb,h0]
  let f (u : ℝ) := max 0 (C.B u - C.Z x)
  let g (u : ℝ) := ind (C.S u) (C.Z x)
  let k (u : ℝ) := ind (C.Z x) (C.B u)
  let w (u : ℝ) := max 0 (C.Z x - C.S u)
  have hf : Integrable f U := (integrable_const _).sup (C.iB.sub (integrable_const _))
  have hg : Integrable g U := ii C.ms measurable_const
  have hk : Integrable k U := ii measurable_const C.mb
  have hw : Integrable w U := (integrable_const _).sup ((integrable_const _).sub C.iS)
  have h1 := hf.fun_add (integrable_const (1:ℝ))
  have hm' : Integrable (fun p : ℝ × ℝ => ind p.2 C.q.m) V := C.im.comp_snd U
  unfold total
  simp_rw [he,splitFee]
  rw [integral_add ((h1.mul_prod hg).fun_add (hk.mul_prod hw)) hm',
    integral_add (h1.mul_prod hg) (hk.mul_prod hw),integral_prod_mul (fun u => f u + 1) g,integral_prod_mul k w,
    integral_fun_snd (fun u => ind u C.q.m),probReal_univ,one_smul,ui C.hm,
    integral_add hf (integrable_const _),integral_const,probReal_univ,one_smul]
  unfold f g k w
  rw [C.tail hj,C.put hj,hx.2.1,hx.2.2,← C.Nm]
  have hp := C.pos x hj
  unfold F
  field_simp
  ring

lemma low {r : ℝ} (hr : r < C.q.a) : (∫ p, C.total r p ∂V) ≤ 2 := by
  have hi : Integrable (fun u => C.B u + C.q.a + 2) U :=
    (C.iB.add (integrable_const _)).add (integrable_const _)
  refine (integral_mono (C.iTotal r) (hi.mul_prod C.im) ?_).trans ?_
  · intro p
    have h := C.ha.trans (C.br p.1).1
    have h' := C.ha
    change C.total r p ≤ (C.B p.1 + C.q.a + 2) * ind p.2 C.q.m
    unfold total fee unitGain S Y ind
    by_cases hu : p.2 ≤ C.q.m
    · have hr' := hr.le.trans (C.br p.1).1
      by_cases hh : 0 ≤ r <;> simp [hu,hr.le,hr',hh] <;> linarith
    · have hn := hr.trans_le (C.cutMem C.F p.2).1
      simp [hu,not_le.mpr hn,not_le.mpr (hr.trans_le C.ab)]
  · rw [integral_prod_mul (fun u => C.B u + C.q.a + 2) (fun u => ind u C.q.m),ui C.hm,
      integral_add (C.iB.fun_add (integrable_const _)) (integrable_const _),
      integral_add C.iB (integrable_const _), C.meanB]
    simp only [integral_const,probReal_univ,one_smul]
    linarith [C.lowEq]

lemma high {r : ℝ} (hr : C.b < r) : (∫ p, C.total r p ∂V) ≤ 2 := by
  have he : ∀ p, C.total r p = 2 := by
    intro p
    have hs := C.sr p.2
    simp [total,fee,unitGain,ind,not_le.mpr ((C.br p.1).2.trans_lt hr),
      not_le.mpr (C.ab.trans_lt hr),hs.2.2.trans hr.le,hs.2.1.trans (hs.2.2.trans hr.le)]
    norm_num
  simp_rw [he]
  simp

lemma price {l r : ℝ} (hlr : l < r) :
    ∃ z ∈ Icc l r, (∫ p, C.total z p ∂V) ≤ 2 := by
  by_cases h : l < C.q.a
  · exact ⟨l,left_mem_Icc.mpr hlr.le,C.low h⟩
  by_cases k : C.b < r
  · exact ⟨r,right_mem_Icc.mpr hlr.le,C.high k⟩
  obtain ⟨i,hi,rfl⟩ := C.onto ⟨not_lt.mp h,hlr.le.trans (not_lt.mp k)⟩
  obtain ⟨j,hj,rfl⟩ := C.onto ⟨(not_lt.mp h).trans hlr.le,not_lt.mp k⟩
  have hij := (C.zm.lt_iff_lt hi hj).mp hlr
  have hv : volume (Ioo i j) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hij)).ne'
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv
    (ae_restrict_of_ae C.regular)
  have hJ : x ∈ C.J := ⟨hi.1.trans hx.1.le,hx.2.le.trans hj.2⟩
  exact ⟨_,⟨(C.zm hi hJ hx.1).le,(C.zm hJ hj hx.2).le⟩,(C.middle (hd hJ)).le⟩


/- Translate both buyer coordinates by d and both seller coordinates by 2d.
   The extra atom has probability d and first moment one per coordinate. -/
abbrev Pair := ℝ × ℝ
def buy (d u : ℝ) : Pair := (C.B u + d, C.q.a + d)
def sell (d u : ℝ) : Pair := (C.S u + 2*d, C.Y u + 2*d)
def far (d _ : ℝ) : Pair := (d⁻¹,d⁻¹)
def market (d : ℝ) : Instance where
  buyer := ENNReal.ofReal (1-d) • U.map (C.buy d) + ENNReal.ofReal d • U.map (far d)
  seller := U.map (C.sell d)

variable {d : ℝ}
lemma mbuy (d : ℝ) : Measurable (C.buy d) := (C.mb.add measurable_const).prodMk measurable_const
lemma msell (d : ℝ) : Measurable (C.sell d) :=
  (C.ms.add measurable_const).prodMk (C.my.add measurable_const)
lemma mfar (d : ℝ) : Measurable (far d) := measurable_const

lemma valid (hd : 0 < d) (hd1 : d < 1) : (C.market d).Valid := by
  have hb := Measure.isProbabilityMeasure_map (μ := U) (C.mbuy d).aemeasurable
  have hs := Measure.isProbabilityMeasure_map (μ := U) (C.msell d).aemeasurable
  have hf := Measure.isProbabilityMeasure_map (μ := U) (mfar d).aemeasurable
  have hbuy : IsProbabilityMeasure (C.market d).buyer := by
    constructor
    simp only [market,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hd1.le) hd.le,sub_add_cancel,ENNReal.ofReal_one]
  have hb' : ∀ᵐ b ∂(C.market d).buyer, 0 < b.2 ∧ b.2 ≤ b.1 := by
    apply ae_add_measure_iff.mpr
    have hset : MeasurableSet {p : Pair | 0 < p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    constructor
    · apply Measure.ae_smul_measure
      rw [ae_map_iff (C.mbuy d).aemeasurable hset]
      exact Eventually.of_forall fun u => ⟨add_pos_of_nonneg_of_pos C.ha hd,
        add_le_add_left (C.br u).1 d⟩
    · apply Measure.ae_smul_measure
      rw [ae_map_iff (mfar d).aemeasurable hset]
      exact Eventually.of_forall fun _ => ⟨inv_pos.mpr hd,le_rfl⟩
  have hs' : ∀ᵐ s ∂(C.market d).seller, 0 < s.1 ∧ s.1 ≤ s.2 := by
    have hset : MeasurableSet {p : Pair | 0 < p.1 ∧ p.1 ≤ p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    exact (ae_map_iff (C.msell d).aemeasurable hset).mpr (Eventually.of_forall fun u =>
      ⟨add_pos_of_nonneg_of_pos (C.sr u).1 (by positivity), add_le_add_left (C.sr u).2.1 _⟩)
  refine ⟨hbuy,hs,hb',hs',?_,?_,?_,?_⟩
  · refine Integrable.add_measure (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
      (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    · exact (integrable_map_measure measurable_fst.aestronglyMeasurable
        (C.mbuy d).aemeasurable).mpr (C.iB.add (integrable_const d))
    · exact (integrable_map_measure measurable_fst.aestronglyMeasurable
        (mfar d).aemeasurable).mpr (integrable_const d⁻¹)
  · refine Integrable.add_measure (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
      (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    · exact (integrable_map_measure measurable_snd.aestronglyMeasurable
        (C.mbuy d).aemeasurable).mpr (integrable_const (C.q.a + d))
    · exact (integrable_map_measure measurable_snd.aestronglyMeasurable
        (mfar d).aemeasurable).mpr (integrable_const d⁻¹)
  · exact (integrable_map_measure measurable_fst.aestronglyMeasurable
      (C.msell d).aemeasurable).mpr (C.iS.add (integrable_const (2*d)))
  · exact (integrable_map_measure measurable_snd.aestronglyMeasurable
      (C.msell d).aemeasurable).mpr (C.iY.add (integrable_const (2*d)))

lemma seller (d : ℝ) : (C.market d).sellerWelfare = C.q.L C.P + 4*d := by
  unfold Instance.sellerWelfare
  rw [show (C.market d).seller = U.map (C.sell d) from rfl]
  rw [integral_map (f := fun p : Pair => p.1 + p.2) (C.msell d).aemeasurable (measurable_fst.add measurable_snd).aestronglyMeasurable]
  simp only [sell]
  simp_rw [show ∀ u, C.S u + 2*d + (C.Y u + 2*d) = (C.S u + C.Y u) + 4*d by intro u; ring]
  rw [integral_add (C.iS.fun_add C.iY) (integrable_const _),C.meanS,integral_const,probReal_univ,one_smul]

def draw (d : ℝ) (f : ℝ → Pair) := Prod.map f (C.sell d)
lemma mix (hd : 0 < d) (hd1 : d < 1)
    {f : Pair × Pair → ℝ} (hf : Measurable f)
    (ib : Integrable (f ∘ C.draw d (C.buy d)) V)
    (it : Integrable (f ∘ C.draw d (far d)) V) :
    (∫ p, f p ∂(C.market d).joint) =
      (1-d) * (∫ p, f (C.draw d (C.buy d) p) ∂V) +
        d * (∫ p, f (C.draw d (far d) p) ∂V) := by
  have h1 := Measure.isProbabilityMeasure_map (μ := U) (C.mbuy d).aemeasurable
  have h2 := Measure.isProbabilityMeasure_map (μ := U) (C.msell d).aemeasurable
  have h3 := Measure.isProbabilityMeasure_map (μ := U) (mfar d).aemeasurable
  have mb := ((C.mbuy d).prodMap (C.msell d)).aemeasurable (μ := V)
  have mt := ((mfar d).prodMap (C.msell d)).aemeasurable (μ := V)
  simp only [Instance.joint,market]
  rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
    Measure.map_prod_map U U (C.mbuy d) (C.msell d),Measure.map_prod_map U U (mfar d) (C.msell d),
    integral_add_measure
      (((integrable_map_measure hf.aestronglyMeasurable mb).mpr ib).smul_measure ENNReal.ofReal_ne_top)
      (((integrable_map_measure hf.aestronglyMeasurable mt).mpr it).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,
    integral_map mb hf.aestronglyMeasurable,integral_map mt hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hd1.le), ENNReal.toReal_ofReal hd.le]
  rfl


def gains (z : ℝ) (p : Pair × Pair) :=
  unitGain p.1.1 p.2.1 z + unitGain p.1.2 p.2.2 z
def welfare (p : Pair × Pair) := max p.1.1 p.2.1 + max p.1.2 p.2.2

lemma mg (z : ℝ) : Measurable (gains z) := by
  unfold gains unitGain
  exact (Measurable.ite
    ((measurableSet_le measurable_snd.fst measurable_const).inter
      (measurableSet_le measurable_const measurable_fst.fst))
    (measurable_fst.fst.sub measurable_snd.fst) measurable_const).add
    (Measurable.ite
      ((measurableSet_le measurable_snd.snd measurable_const).inter
        (measurableSet_le measurable_const measurable_fst.snd))
      (measurable_fst.snd.sub measurable_snd.snd) measurable_const)

lemma drawInt {f : ℝ → Pair} (mf : Measurable f)
    (i1 : Integrable (fun u => (f u).1) U) (i2 : Integrable (fun u => (f u).2) U)
    (d z : ℝ) : Integrable (gains z ∘ C.draw d f) V ∧
      Integrable (welfare ∘ C.draw d f) V := by
  have j1 : Integrable (fun u => (C.sell d u).1) U := C.iS.add (integrable_const _)
  have j2 : Integrable (fun u => (C.sell d u).2) U := C.iY.add (integrable_const _)
  exact ⟨(iu (mf.fst.comp measurable_fst) ((C.msell d).fst.comp measurable_snd)
    (i1.comp_fst U) (j1.comp_snd U) z).add
      (iu (mf.snd.comp measurable_fst) ((C.msell d).snd.comp measurable_snd)
        (i2.comp_fst U) (j2.comp_snd U) z),
    ((i1.comp_fst U).sup (j1.comp_snd U)).add ((i2.comp_fst U).sup (j2.comp_snd U))⟩

lemma bodyInt (d z : ℝ) : Integrable (gains z ∘ C.draw d (C.buy d)) V ∧
    Integrable (welfare ∘ C.draw d (C.buy d)) V :=
  C.drawInt (C.mbuy d) (C.iB.add (integrable_const _)) (integrable_const _) d z

lemma farInt (d z : ℝ) : Integrable (gains z ∘ C.draw d (far d)) V ∧
    Integrable (welfare ∘ C.draw d (far d)) V :=
  C.drawInt (mfar d) (integrable_const _) (integrable_const _) d z

lemma feeBound (hd : 0 < d) {z r : ℝ} (h : r ∈ Icc (z - 2*d) (z - d))
    (v s : ℝ) (hs : 0 ≤ s) :
    (1-d) * unitGain (v+d) (s+2*d) z + d * unitGain d⁻¹ (s+2*d) z ≤ fee v s r := by
  have hl := h.1
  have hr := h.2
  have h1 : (1-d) * unitGain (v+d) (s+2*d) z ≤ unitGain v s r := by
    by_cases ht : s+2*d ≤ z ∧ z ≤ v+d
    · have hsr : s ≤ r := by linarith [ht.1]
      have hrv : r ≤ v := by linarith [ht.2]
      simp only [unitGain,if_pos ht,if_pos (And.intro hsr hrv)]
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (ht.1.trans ht.2))]
    · simp only [unitGain,if_neg ht,mul_zero]
      split
      · next h => exact sub_nonneg.mpr (h.1.trans h.2)
      · exact le_rfl
  apply add_le_add h1
  by_cases ht : s+2*d ≤ z ∧ z ≤ d⁻¹
  · have hsr : s ≤ r := by linarith [ht.1]
    simp only [unitGain,if_pos ht,ind,if_pos hsr]
    rw [mul_sub,mul_inv_cancel₀ hd.ne']
    exact sub_le_self _ (by positivity)
  · simp only [unitGain,if_neg ht,mul_zero,ind]
    split <;> norm_num

lemma gainBound (hd : 0 < d) (hd1 : d < 1) (z : ℝ) : (C.market d).priceGain z ≤ 2 := by
  obtain ⟨r,hr,h⟩ := C.price (show z-2*d < z-d by linarith)
  change (∫ p, gains z p ∂(C.market d).joint) ≤ 2
  have ib := (C.bodyInt d z).1
  have it := (C.farInt d z).1
  rw [C.mix hd hd1 (mg z) ib it]
  refine le_trans ?_ h
  rw [← integral_const_mul,← integral_const_mul]
  have h1 : Integrable (fun p => (1-d) * gains z (C.draw d (C.buy d) p)) V :=
    ib.const_mul _
  have h2 : Integrable (fun p => d * gains z (C.draw d (far d) p)) V := it.const_mul _
  rw [← integral_add h1 h2]
  apply integral_mono (h1.add h2) (C.iTotal r)
  intro p
  simp only [Pi.add_apply,gains,draw,Prod.map_fst,Prod.map_snd,buy,sell,far,total]
  rw [mul_add,mul_add,add_add_add_comm]
  exact add_le_add (feeBound hd hr _ _ (C.sr p.2).1)
    (feeBound hd hr _ _ ((C.sr p.2).1.trans (C.sr p.2).2.1))

lemma best (hd : 0 < d) (hd1 : d < 1) : (C.market d).bestGain ≤ 2 :=
  csSup_le ((nonempty_Ici (a := (0:ℝ))).image _) (by
    rintro _ ⟨z,_,rfl⟩
    exact C.gainBound hd hd1 z)

lemma optimal (hd : 0 < d) (hd1 : d < 1) :
    (1-d) * (C.q.L C.P + C.q.G C.P - 2) + 2 ≤ (C.market d).optimalWelfare := by
  change _ ≤ ∫ p, welfare p ∂(C.market d).joint
  have mw : Measurable welfare := by unfold welfare; fun_prop
  have ib := (C.bodyInt d 0).2
  have it := (C.farInt d 0).2
  rw [C.mix hd hd1 mw ib it,← C.meanOpt]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd1.le)
    apply integral_mono C.iOpt ib
    intro p
    simp only [Function.comp_apply,opt,welfare,draw,Prod.map_fst,Prod.map_snd,buy,sell]
    exact add_le_add (max_le_max (by linarith) (by linarith))
      (max_le_max (by linarith) (by linarith))
  · have h : (∫ _p : Pair, d⁻¹ + d⁻¹ ∂V) ≤ ∫ p, welfare (C.draw d (far d) p) ∂V :=
      integral_mono (integrable_const _) it fun _ => add_le_add (le_max_left _ _) (le_max_left _ _)
    rw [integral_const,probReal_univ,one_smul] at h
    exact le_trans (by rw [mul_add,mul_inv_cancel₀ hd.ne']; norm_num)
      (mul_le_mul_of_nonneg_left h hd.le)

lemma approx {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Instance, I.Valid ∧ I.bestRatio ≤ C.q.R C.P + ε := by
  have hl : 0 ≤ C.q.L C.P := by
    rw [← C.meanS]
    exact integral_nonneg fun u => add_nonneg (C.sr u).1 ((C.sr u).1.trans (C.sr u).2.1)
  have he : 0 ≤ C.q.L C.P + C.q.G C.P - 2 := by
    rw [← C.meanOpt]
    exact integral_nonneg fun p =>
      add_nonneg ((C.ha.trans (C.br p.1).1).trans (le_max_left _ _))
        (C.ha.trans (le_max_left _ _))
  have hp : 0 < C.q.L C.P + C.q.G C.P := by linarith
  have hr : 0 ≤ C.q.R C.P + ε := by unfold Params.R; positivity
  let gap (d : ℝ) := (C.q.R C.P + ε) * ((1-d) * (C.q.L C.P + C.q.G C.P - 2) + 2) -
    (C.q.L C.P + 4*d + 2)
  have h0 : 0 < gap 0 := by
    simp only [gap,sub_zero,one_mul,sub_add_cancel,mul_zero,add_zero,Params.R]
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith [mul_pos hε hp]
  have cont : Continuous gap := by unfold gap; fun_prop
  have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < gap d :=
    (cont.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (Ioi_mem_nhds h0)
  have hp' : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have hl' : ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨d,hd,h1,hg⟩ := (hp'.and (hl'.and ht)).exists
  have hw := C.optimal hd h1
  have hpos : 0 < (C.market d).optimalWelfare :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr h1.le) he) (by norm_num)) hw
  refine ⟨C.market d,C.valid hd h1,(div_le_iff₀ hpos).mpr ?_⟩
  rw [C.seller]
  exact (add_le_add le_rfl (C.best hd h1)).trans
    ((sub_pos.mp hg).le.trans (mul_le_mul_of_nonneg_left hw hr))

end Curve
end TradeCurve

theorem OMA.solution : OMA.R_finance_two_unit_fixed_price_trade_R1.H3 := by
  intro θ P h ε hε
  exact (TradeCurve.Curve.mk θ P h).approx hε

end
