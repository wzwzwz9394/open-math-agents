import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Function Topology

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3

open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
  (side_inj is_vertex_iff_endpoint pair_iff pair_vertices pair_unique pair_symm polygon_t2)

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

private def PairRel {n : ℕ} (p : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((p i).val + 1 - t.val) / n)

private abbrev Polygon {n : ℕ} (p : Fin n → Fin n) := Quot (PairRel p)

private def direction {n : ℕ} (i : Fin n) (t : ℝ) : Circle :=
  ((i.val + t) / n : ℝ).fourierChar

private def side {n : ℕ} (i : Fin n) (t : ℝ) : Disk :=
  ⟨direction i t, (direction i t).2.le⟩

private def corner {n : ℕ} (i : Fin n) : Disk := point ((i.val : ℝ) / n)

private abbrev q {n : ℕ} (p : Fin n → Fin n) : Disk → Polygon p :=
  Quot.mk (PairRel p)

private theorem paired {n : ℕ} (p : Fin n → Fin n) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PairRel p (side i t) (side (p i) (1 - t)) :=
  (pair_iff p _ _).2 ⟨i, t, ht, rfl, rfl⟩

private theorem side_not_corner {n : ℕ} (hn : 0 < n) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    side i t ∉ range (@corner n) := by
  intro h
  obtain h0 | h1 := (is_vertex_iff_endpoint hn ⟨ht.1.le, ht.2.le⟩).1 h
  · exact ht.1.ne' h0
  · exact ht.2.ne h1

private theorem q_eq_of_noncorner {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) {u v : Disk} (hu : u ∉ range (@corner n)) (he : q p u = q p v) :
    u = v ∨ PairRel p u v := by
  have : Std.Symm (PairRel p) := ⟨pair_symm p hp⟩
  have h := Quot.eqvGen_exact he
  clear he
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hnext ih =>
    rcases ih with rfl | hprev
    · exact Or.inr hnext
    · have ha := fun ha => hu ((pair_vertices hn p hprev).2 ha)
      exact Or.inl (pair_unique hn p ha (pair_symm p hp hprev) hnext)

private theorem norm_pair {n : ℕ} (p : Fin n → Fin n) {u v : Disk}
    (h : PairRel p u v) : ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 := by
  obtain ⟨i, t, ht, rfl, rfl⟩ := (pair_iff p _ _).1 h
  exact ⟨Circle.norm_coe _, Circle.norm_coe _⟩

private theorem norm_of_q_eq {n : ℕ} (p : Fin n → Fin n) {u v : Disk}
    (h : q p u = q p v) : ‖u.val‖ = ‖v.val‖ := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact (norm_pair p h).1.trans (norm_pair p h).2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private def patch {n : ℕ} (j : Fin n) (a b : ℝ) : Set Disk :=
  {z | 1 / 2 < ‖z.val‖ ∧
    ∃ x ∈ Ioo a b, z.val = ‖z.val‖ • (direction j x : ℂ)}

private theorem open_patch {n : ℕ} (hn : 0 < n) (j : Fin n) (a b : ℝ) :
    IsOpen (patch j a b) := by
  let U : Set Disk := {z | 1 / 2 < ‖z.val‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_subtype_val.norm
  have hpos (z : U) : 0 < ‖z.val.val‖ := by
    have hz : 1 / 2 < ‖z.val.val‖ := z.2
    linarith
  let unit (z : U) : Circle := ⟨‖z.val.val‖⁻¹ • z.val.val, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [(hpos z).ne']⟩
  have hu : Continuous unit := by
    apply Continuous.subtype_mk
    have hz : Continuous (fun z : U => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hz.norm.inv₀ fun z => (hpos z).ne').smul hz
  have hs : IsOpenMap (direction j) := by
    let c : ℝ := 2 * Real.pi / n
    have hc : c ≠ 0 := ne_of_gt (div_pos (by positivity) (by exact_mod_cast hn))
    have he : direction j = Circle.exp ∘ Homeomorph.mulLeft₀ c hc ∘
        Homeomorph.addLeft (j.val : ℝ) := by
      funext x
      simp only [direction, Real.fourierChar_apply', comp_apply, Homeomorph.coe_mulLeft₀,
        Homeomorph.coe_addLeft, c]
      congr 1
      ring
    rw [he]
    exact isLocalHomeomorph_circleExp.isOpenMap.comp
      ((Homeomorph.mulLeft₀ c hc).isOpenMap.comp (Homeomorph.addLeft _).isOpenMap)
  have ho := hU.isOpenEmbedding_subtypeVal.isOpenMap
    (unit ⁻¹' (direction j '' Ioo a b)) ((hs (Ioo a b) isOpen_Ioo).preimage hu)
  convert ho using 1
  ext z
  constructor
  · rintro ⟨hz, x, hx, h⟩
    refine ⟨⟨z, hz⟩, ⟨x, hx, ?_⟩, rfl⟩
    apply Subtype.ext
    change (direction j x : ℂ) = ‖z.val‖⁻¹ • z.val
    calc
      _ = ‖z.val‖⁻¹ • (‖z.val‖ • (direction j x : ℂ)) := by
        rw [smul_smul, inv_mul_cancel₀ (hpos ⟨z, hz⟩).ne', one_smul]
      _ = _ := congrArg (fun w : ℂ => ‖z.val‖⁻¹ • w) h.symm
  · rintro ⟨⟨z, hz⟩, ⟨x, hx, h⟩, rfl⟩
    refine ⟨hz, x, hx, ?_⟩
    have e := congrArg (fun x : Circle => (x : ℂ)) h
    change (direction j x : ℂ) = ‖z.val‖⁻¹ • z.val at e
    rw [e, smul_smul, mul_inv_cancel₀ (hpos ⟨z, hz⟩).ne', one_smul]

private theorem patch_partner {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (j : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {u v : Disk}
    (hu : u ∈ patch j a b) (h : PairRel p u v) :
    v ∈ patch (p j) (1 - b) (1 - a) := by
  obtain ⟨_, x, hx, he⟩ := hu
  have hnorm := norm_pair p h
  have hu' : u = side j x := by
    apply Subtype.ext
    simpa [hnorm.1, side] using he
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  subst u
  have hv := pair_unique hn p (side_not_corner hn j hx') h
    (paired p j ⟨hx'.1.le, hx'.2.le⟩)
  refine ⟨by rw [hnorm.2]; norm_num, 1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
  rw [hnorm.2, one_smul, hv]; rfl

private theorem patch_saturated {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {u v : Disk} (he : q p u = q p v)
    (hu : u ∈ patch i a b ∪ patch (p i) (1 - b) (1 - a)) :
    v ∈ patch i a b ∪ patch (p i) (1 - b) (1 - a) := by
  have hstep {x y : Disk} (hxy : PairRel p x y)
      (hx : x ∈ patch i a b ∪ patch (p i) (1 - b) (1 - a)) :
      y ∈ patch i a b ∪ patch (p i) (1 - b) (1 - a) := by
    rcases hx with hx | hx
    · exact Or.inr (patch_partner hn p i ha hb hx hxy)
    · left
      simpa only [hp i, sub_sub_cancel] using
        patch_partner hn p (p i) (by linarith) (by linarith) hx hxy
  have : Std.Symm (PairRel p) := ⟨pair_symm p hp⟩
  have h := Quot.eqvGen_exact he
  clear he
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hnext ih => exact hstep hnext ih

private abbrev ClosedStrip (a b : ℝ) :=
  (Icc a b ×ˢ Icc (-1 / 2 : ℝ) (1 / 2) : Set (ℝ × ℝ))

private abbrev OpenStrip (a b : ℝ) :=
  (Ioo a b ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) : Set (ℝ × ℝ))

private def radius (y : ℝ) : ℝ := 1 - |y|

private theorem radius_pos {y : ℝ} (hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < radius y := by
  have h : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  unfold radius
  linarith

private def rescale {n : ℕ} {a b : ℝ} (j : Fin n) (s : ℝ → ℝ)
    (z : ClosedStrip a b) : Disk :=
  ⟨radius z.val.2 • (direction j (s z.val.1) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (radius_pos z.2.2), Circle.norm_coe, mul_one]
    exact sub_le_self _ (abs_nonneg _)⟩

private theorem norm_rescale {n : ℕ} {a b : ℝ} (j : Fin n) (s : ℝ → ℝ)
    (z : ClosedStrip a b) : ‖(rescale j s z).val‖ = radius z.val.2 := by
  simp [rescale, Circle.norm_coe, abs_of_pos (radius_pos z.2.2)]

private theorem continuous_rescale {n : ℕ} {a b : ℝ} (j : Fin n)
    (s : ℝ → ℝ) (hs : Continuous s) :
    Continuous (rescale j s : ClosedStrip a b → Disk) := by
  apply Continuous.subtype_mk
  have hand : Continuous fun x => (direction j x : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by
      fun_prop : Continuous fun x : ℝ => (j.val + x) / n))
  exact ((continuous_const.sub (continuous_snd.comp continuous_subtype_val).abs).smul
    (hand.comp (hs.comp (continuous_fst.comp continuous_subtype_val))))

private def lift {n : ℕ} {a b : ℝ} (p : Fin n → Fin n) (i : Fin n)
    (z : ClosedStrip a b) : Disk :=
  if 0 ≤ z.val.2 then rescale i id z else rescale (p i) (fun x => 1 - x) z

private theorem lift_norm {n : ℕ} {a b : ℝ} (p : Fin n → Fin n) (i : Fin n)
    (z : ClosedStrip a b) : ‖(lift p i z).val‖ = radius z.val.2 := by
  unfold lift
  split <;> apply norm_rescale

private theorem zero_lift {n : ℕ} {a b : ℝ} (p : Fin n → Fin n) (i : Fin n)
    (z : ClosedStrip a b) (hy : z.val.2 = 0) :
    lift p i z = side i z.val.1 := by
  apply Subtype.ext
  simp [lift, rescale, radius, side, hy]

private theorem q_lift_cont {n : ℕ} {a b : ℝ} (p : Fin n → Fin n) (i : Fin n)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    Continuous (fun z : ClosedStrip a b => q p (lift p i z)) := by
  simp only [lift, apply_ite]
  apply Continuous.if
  · intro z hz
    have hf : Continuous fun z : ClosedStrip a b => z.val.2 :=
      continuous_snd.comp continuous_subtype_val
    have hge : z.val.2 ≥ 0 := (isClosed_le continuous_const hf).frontier_subset hz
    have hle : z.val.2 ≤ 0 := by
      by_contra! hh
      have hsmall : IsOpen {z : ClosedStrip a b | 0 < z.val.2} :=
        isOpen_lt continuous_const hf
      have hi : z ∈ interior {z : ClosedStrip a b | 0 < z.val.2} := by
        rw [hsmall.interior_eq]
        exact hh
      have hm : {z : ClosedStrip a b | 0 < z.val.2} ⊆ {z | 0 ≤ z.val.2} :=
        fun z h => (show 0 ≤ z.val.2 from le_of_lt h)
      exact hz.2 (interior_mono hm hi)
    have hy := le_antisymm hle hge
    have he₁ : rescale i id z = side i z.val.1 := by
      apply Subtype.ext
      simp [rescale, radius, side, hy]
    have he₂ : rescale (p i) (fun x => 1 - x) z = side (p i) (1 - z.val.1) := by
      apply Subtype.ext
      simp [rescale, radius, side, hy]
    rw [he₁, he₂]
    exact Quot.sound (paired p i ⟨ha.trans z.2.1.1, z.2.1.2.trans hb⟩)
  · exact continuous_quot_mk.comp (continuous_rescale _ _ continuous_id)
  · exact continuous_quot_mk.comp (continuous_rescale _ _ (continuous_const.sub continuous_id))

private theorem q_lift_inj {n : ℕ} {a b : ℝ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (i : Fin n) (hpi : p i ≠ i) (ha : 0 < a) (hb : b < 1) :
    Injective (fun z : ClosedStrip a b => q p (lift p i z)) := by
  intro z w he
  change q p (lift p i z) = q p (lift p i w) at he
  have hz : z.val.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le z.2.1.1, z.2.1.2.trans_lt hb⟩
  have hw : w.val.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le w.2.1.1, w.2.1.2.trans_lt hb⟩
  have hr := norm_of_q_eq p he
  rw [lift_norm, lift_norm] at hr
  have habs : |z.val.2| = |w.val.2| := by unfold radius at hr; linarith
  by_cases hzero : z.val.2 = 0
  · have hzero' : w.val.2 = 0 := by simpa [hzero, eq_comm] using habs
    rw [zero_lift p i z hzero, zero_lift p i w hzero'] at he
    apply Subtype.ext
    apply Prod.ext _ (hzero.trans hzero'.symm)
    rcases q_eq_of_noncorner hn p hp (side_not_corner hn i hz) he with h | h
    · exact (side_inj hn ⟨hz.1.le, hz.2⟩ ⟨hw.1.le, hw.2⟩ h).2
    · have hpair := pair_unique hn p (side_not_corner hn i hz)
        (paired p i ⟨hz.1.le, hz.2.le⟩) h
      have hfail := (side_inj hn ⟨by linarith [hz.2], by linarith [hz.1]⟩
        ⟨hw.1.le, hw.2⟩ hpair).1
      exact (hpi hfail).elim
  · have hnorm : ‖(lift p i z).val‖ < 1 := by
      rw [lift_norm, radius]
      linarith [abs_pos.mpr hzero]
    have hnc : lift p i z ∉ range (@corner n) := by
      rintro ⟨j, hj⟩
      rw [← hj] at hnorm
      exact hnorm.ne (Circle.norm_coe _)
    have hl : lift p i z = lift p i w := by
      rcases q_eq_of_noncorner hn p hp hnc he with hh | hh
      · exact hh
      · exact (hnorm.ne (norm_pair p hh).1).elim
    have compare {j k : Fin n} {s t : ℝ → ℝ}
        (hs : s z.val.1 ∈ Ioo 0 1) (ht : t w.val.1 ∈ Ioo 0 1)
        (h : rescale j s z = rescale k t w) :
        j = k ∧ s z.val.1 = t w.val.1 := by
      have hv := congrArg Subtype.val h
      change radius z.val.2 • (direction j (s z.val.1) : ℂ) =
        radius w.val.2 • (direction k (t w.val.1) : ℂ) at hv
      rw [← hr] at hv
      have hd := (smul_right_injective ℂ (radius_pos z.2.2).ne') hv
      exact side_inj hn ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ (Subtype.ext hd)
    unfold lift at hl
    split_ifs at hl with hzs hws hws
    · apply Subtype.ext
      exact Prod.ext (compare hz hw hl).2 (by simpa [abs_of_nonneg hzs, abs_of_nonneg hws] using habs)
    · have hw' : 1 - w.val.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hw.2], by linarith [hw.1]⟩
      exact (hpi (compare hz hw' hl).1.symm).elim
    · have hz' : 1 - z.val.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hz.2], by linarith [hz.1]⟩
      exact (hpi (compare hz' hw hl).1).elim
    · have hz' : 1 - z.val.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hw' : 1 - w.val.1 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hw.2], by linarith [hw.1]⟩
      apply Subtype.ext
      refine Prod.ext (by linarith [(compare hz' hw' hl).2]) ?_
      simpa [abs_of_nonpos (le_of_not_ge hzs), abs_of_nonpos (le_of_not_ge hws)] using habs

private theorem strip_subset (a b : ℝ) : OpenStrip a b ⊆ ClosedStrip a b :=
  fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩

private def parametrization {n : ℕ} {a b : ℝ} (p : Fin n → Fin n) (i : Fin n) :
    OpenStrip a b → Polygon p :=
  fun z => q p (lift p i (Set.inclusion (strip_subset a b) z))

private theorem range_param {n : ℕ} {a b : ℝ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (i : Fin n) (ha : 0 ≤ a) (hb : b ≤ 1) :
    q p ⁻¹' range (@parametrization n a b p i) =
      patch i a b ∪ patch (p i) (1 - b) (1 - a) := by
  ext u
  constructor
  · rintro ⟨z, he⟩
    let w := Set.inclusion (strip_subset a b) z
    have hh : 1 / 2 < radius w.val.2 := by
      have hsmall : |z.val.2| < 1 / 2 := abs_lt.mpr ⟨by linarith [z.2.2.1], z.2.2.2⟩
      change |w.val.2| < 1 / 2 at hsmall
      unfold radius
      linarith
    apply patch_saturated hn p hp i ha hb he
    change lift p i w ∈ _
    unfold lift
    split
    · left
      exact ⟨(norm_rescale i id w).symm ▸ hh, w.val.1, z.2.1, by
        rw [norm_rescale]; rfl⟩
    · right
      refine ⟨(norm_rescale (p i) (fun x => 1 - x) w).symm ▸ hh,
        1 - w.val.1, ?_, by rw [norm_rescale]; rfl⟩
      obtain ⟨hl, hr⟩ := z.2.1
      change a < w.val.1 at hl
      change w.val.1 < b at hr
      exact ⟨by linarith, by linarith⟩
  · intro hu
    have hnorm : ‖u.val‖ ≤ 1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp u.2
    rcases hu with ⟨hr, x, hx, he⟩ | ⟨hr, x, hx, he⟩
    · let z : OpenStrip a b :=
        ⟨(x, 1 - ‖u.val‖), hx, by constructor <;> linarith⟩
      refine ⟨z, congrArg (q p) ?_⟩
      have hs : 0 ≤ 1 - ‖u.val‖ := sub_nonneg.mpr hnorm
      rw [lift, if_pos (show 0 ≤ (Set.inclusion (strip_subset a b) z).val.2 from hs)]
      apply Subtype.ext
      change (1 - |1 - ‖u.val‖|) • (direction i x : ℂ) = u.val
      rw [abs_of_nonneg hs, sub_sub_cancel, ← he]
    · have hx' : 1 - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      let z : OpenStrip a b :=
        ⟨(1 - x, ‖u.val‖ - 1), hx', by constructor <;> linarith⟩
      let w := Set.inclusion (strip_subset a b) z
      have hsu : rescale (p i) (fun t => 1 - t) w = u := by
        apply Subtype.ext
        change (1 - |‖u.val‖ - 1|) • (direction (p i) (1 - (1 - x)) : ℂ) = u.val
        rw [abs_of_nonpos (sub_nonpos.mpr hnorm), neg_sub, sub_sub_cancel, sub_sub_cancel, ← he]
      refine ⟨z, ?_⟩
      change q p (lift p i w) = q p u
      rcases lt_or_eq_of_le hnorm with hlt | heq
      · rw [lift, if_neg (show ¬ 0 ≤ w.val.2 from not_le.mpr (sub_neg.mpr hlt)), hsu]
      · have hz : w.val.2 = 0 := sub_eq_zero.mpr heq
        rw [zero_lift p i w hz, ← hsu]
        have hside : rescale (p i) (fun t => 1 - t) w = side (p i) (1 - w.val.1) := by
          apply Subtype.ext
          simp [rescale, radius, hz, side]
        rw [hside]
        exact Quot.sound (paired p i ⟨ha.trans hx'.1.le, hx'.2.le.trans hb⟩)

theorem interior_edge : H3 := by
  intro n hn p hp hf i t ht
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have : CompactSpace (ClosedStrip a b) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have : T2Space (Polygon p) := polygon_t2 hn p hp
  have hclosed := (q_lift_cont p i ha.le hb.le).isClosedEmbedding
    (q_lift_inj hn p hp i (hf i) ha hb)
  have he : IsEmbedding (@parametrization n a b p i) :=
    hclosed.isEmbedding.comp (IsEmbedding.inclusion (strip_subset a b))
  have ho : IsOpen (range (@parametrization n a b p i)) := by
    rw [← (isQuotientMap_quot_mk (r := PairRel p)).isOpen_preimage,
      range_param hn p hp i ha.le hb.le]
    exact (open_patch hn i a b).union (open_patch hn (p i) (1 - b) (1 - a))
  refine ⟨OpenStrip a b, isOpen_Ioo.prod isOpen_Ioo, parametrization p i, ⟨he, ho⟩, ?_⟩
  let z : OpenStrip a b := ⟨(t.val, 0), ⟨hat, htb⟩, by norm_num⟩
  refine ⟨z, ?_⟩
  change q p (lift p i (Set.inclusion (strip_subset a b) z)) = _
  rw [zero_lift _ _ _ rfl]
  rfl

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3.interior_edge
