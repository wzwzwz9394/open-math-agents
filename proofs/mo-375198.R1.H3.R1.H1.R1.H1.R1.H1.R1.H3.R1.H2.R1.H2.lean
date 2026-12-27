import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Function Topology

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
  (side_inj side_one side_zero pair_iff pair_unique pair_symm pair_vertices
    is_vertex_iff_endpoint next_inj polygon_t2 scaled_point_inj)

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

private def PairRel {n : ℕ} (p : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((p i).val + 1 - t.val) / n)

private abbrev Polygon {n : ℕ} (p : Fin n → Fin n) := Quot (PairRel p)

private def next {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def vertex {n : ℕ} (p : Fin n → Fin n) (i : Fin n) : Polygon p :=
  Quot.mk _ (point ((i.val : ℝ) / n))

private def VertexCycle {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) (i : Fin n)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Fin n) : Prop :=
  Function.Injective v ∧
    (∀ j, v (next hk j) = next hn (p (v j))) ∧
    (∀ j, vertex p j = vertex p i ↔ j ∈ range v)

private def eps : ℝ := 1 / 4
private abbrev Radial := Icc (0 : ℝ) eps
private abbrev Angular := Icc (0 : ℝ) 1
private abbrev Fan (k : ℕ) := Fin k × Angular × Radial
private abbrev SmallDisk := Metric.closedBall (0 : ℂ) eps

private def aDir {n : ℕ} (i : Fin n) (s : ℝ) : Circle :=
  ((i.val + s) / n : ℝ).fourierChar

private def side {n : ℕ} (i : Fin n) (s : ℝ) : Disk :=
  ⟨aDir i s, (aDir i s).2.le⟩

private theorem aDir_cont {n : ℕ} (i : Fin n) : Continuous (aDir i) :=
  Real.continuous_fourierChar.comp (by fun_prop)

private theorem signed_dir_inj {n : ℕ} (hn : 0 < n) {i j : Fin n} {s t : ℝ}
    (hs : |s| ≤ eps) (ht : |t| ≤ eps) (h : aDir i s = aDir j t) :
    i = j ∧ s = t := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have he : (i.val : ℝ) + s + eps = (j.val : ℝ) + t + eps := by
    apply scaled_point_inj hn
    · constructor <;> dsimp [eps] at * <;> linarith
    · constructor <;> dsimp [eps] at * <;> linarith
    change point (((i.val : ℝ) + s + eps) / n) =
      point (((j.val : ℝ) + t + eps) / n)
    apply Subtype.ext
    have he' : (((i.val : ℝ) + s) / n).fourierChar =
        (((j.val : ℝ) + t) / n).fourierChar := h
    rw [add_div, add_div (j.val + t : ℝ)]
    change (Real.fourierChar (((i.val : ℝ) + s) / n + eps / n) : ℂ) = _
    simp only [point, AddChar.map_add_eq_mul, he']
  have hij : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with hh | hh | hh
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hh
      dsimp [eps] at *
      linarith
    · exact hh
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hh
      dsimp [eps] at *
      linarith
  exact ⟨Fin.ext hij, by rw [hij] at he; linarith⟩

private def cone {k : ℕ} (z : Fan k) : SmallDisk :=
  ⟨z.2.2.val • (aDir z.1 z.2.1.val : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg z.2.2.2.1, Circle.norm_coe, mul_one]
    exact z.2.2.2.2⟩

private theorem cone_cont {k : ℕ} : Continuous (cone : Fan k → SmallDisk) := by
  apply Continuous.subtype_mk
  have hd : Continuous (fun z : Fan k => (aDir z.1 z.2.1.val : ℂ)) := by
    unfold aDir
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul hd

private theorem cone_norm {k : ℕ} (z : Fan k) :
    ‖(cone z).val‖ = z.2.2.val := by
  simp [cone, Circle.norm_coe, abs_of_nonneg z.2.2.2.1]

private def azimuth {k : ℕ} (z : Fan k) : ℝ :=
  z.2.2.val * (2 * z.2.1.val - 1)

private theorem azimuth_le {k : ℕ} (z : Fan k) : |azimuth z| ≤ z.2.2.val := by
  rw [azimuth, abs_mul, abs_of_nonneg z.2.2.2.1]
  have h : |2 * z.2.1.val - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [z.2.1.2.1], by linarith [z.2.1.2.2]⟩
  simpa using mul_le_mul_of_nonneg_left h z.2.2.2.1

private def depth {k : ℕ} (z : Fan k) : ℝ := z.2.2.val - |azimuth z|

private theorem depth_nonneg {k : ℕ} (z : Fan k) : 0 ≤ depth z :=
  sub_nonneg.mpr (azimuth_le z)

private theorem depth_lt_one {k : ℕ} (z : Fan k) : depth z < 1 := by
  have hr := z.2.2.2.2
  unfold depth
  dsimp [eps] at hr
  linarith [abs_nonneg (azimuth z)]

private def raw {n k : ℕ} (v : Fin k → Fin n) (z : Fan k) : Disk :=
  ⟨(1 - depth z : ℝ) • (aDir (v z.1) (azimuth z) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (depth_lt_one z)), Circle.norm_coe, mul_one]
    exact sub_le_self _ (depth_nonneg z)⟩

private theorem raw_cont {n k : ℕ} (v : Fin k → Fin n) : Continuous (raw v) := by
  apply Continuous.subtype_mk
  have hd : Continuous fun z : Fan k => (aDir (v z.1) (azimuth z) : ℂ) := by
    unfold azimuth aDir
    apply continuous_subtype_val.comp
    apply Real.continuous_fourierChar.comp
    apply Continuous.div_const
    apply Continuous.add
    · exact (continuous_of_discreteTopology : Continuous fun j : Fin k => (↑(v j).val : ℝ)).comp
        continuous_fst
    · fun_prop
  unfold depth azimuth
  exact (by fun_prop : Continuous fun z : Fan k =>
    1 - (z.2.2.val - |z.2.2.val * (2 * z.2.1.val - 1)|)).smul hd

private theorem raw_norm {n k : ℕ} (v : Fin k → Fin n) (z : Fan k) :
    ‖(raw v z).val‖ = 1 - depth z := by
  change ‖(1 - depth z : ℝ) • (aDir (v z.1) (azimuth z) : ℂ)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (depth_lt_one z)),
    Circle.norm_coe, mul_one]

private theorem raw_tip {n k : ℕ} (v : Fin k → Fin n) (z : Fan k)
    (hr : z.2.2.val = 0) : raw v z = side (v z.1) 0 := by
  apply Subtype.ext
  simp [raw, side, depth, azimuth, hr]

private theorem angular_endpoint {k : ℕ} (z : Fan k) (hr : 0 < z.2.2.val)
    (hd : depth z = 0) : z.2.1.val = 0 ∨ z.2.1.val = 1 := by
  have he : |2 * z.2.1.val - 1| = 1 := by
    have he : z.2.2.val * |2 * z.2.1.val - 1| = z.2.2.val := by
      unfold depth azimuth at hd
      rw [abs_mul, abs_of_pos hr] at hd
      exact (sub_eq_zero.mp hd).symm
    exact (mul_left_cancel₀ hr.ne' (he.trans (mul_one _).symm))
  rcases le_total 0 (2 * z.2.1.val - 1) with hs | hs
  · right
    rw [abs_of_nonneg hs] at he
    linarith
  · left
    rw [abs_of_nonpos hs] at he
    linarith

private theorem raw_eq_iff {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n)
    (hv : Injective v) {z w : Fan k} (h : raw v z = raw v w) :
    z.1 = w.1 ∧ z.2.2.val = w.2.2.val ∧ (0 < z.2.2.val → z.2.1 = w.2.1) := by
  have hnr := congrArg (fun u : Disk => ‖u.val‖) h
  rw [raw_norm, raw_norm] at hnr
  have hd : depth z = depth w := by linarith
  have he := congrArg Subtype.val h
  change (1 - depth z : ℝ) • (aDir (v z.1) (azimuth z) : ℂ) =
    (1 - depth w : ℝ) • (aDir (v w.1) (azimuth w) : ℂ) at he
  rw [← hd] at he
  have ha := signed_dir_inj hn ((azimuth_le z).trans z.2.2.2.2)
    ((azimuth_le w).trans w.2.2.2.2)
    (Circle.ext (smul_right_injective ℂ (sub_pos.mpr (depth_lt_one z)).ne' he))
  have hr : z.2.2.val = w.2.2.val := by
    unfold depth at hd
    rw [ha.2] at hd
    linarith
  refine ⟨hv ha.1, hr, fun hrp => Subtype.ext ?_⟩
  have hh := ha.2
  unfold azimuth at hh
  rw [← hr] at hh
  have hh' := mul_left_cancel₀ hrp.ne' hh
  linarith

private def leftRay {k : ℕ} (j : Fin k) (r : Radial) : Fan k :=
  (j, ⟨0, by norm_num⟩, r)

private def rightRay {k : ℕ} (j : Fin k) (r : Radial) : Fan k :=
  (j, ⟨1, by norm_num⟩, r)

private theorem fan_eq {k : ℕ} {z w : Fan k}
    (h₁ : z.1 = w.1) (h₂ : z.2.2.val = w.2.2.val) (h₃ : z.2.1.val = w.2.1.val) :
    z = w :=
  Prod.ext h₁ (Prod.ext (Subtype.ext h₃) (Subtype.ext h₂))

private theorem point_add_one (x : ℝ) : point (x + 1) = point x := by
  apply Subtype.ext
  change (Real.fourierChar (x + 1) : ℂ) = (Real.fourierChar x : ℂ)
  simp [AddChar.map_add_eq_mul, Real.fourierChar_apply']

private theorem side_before_next {n : ℕ} (hn : 0 < n) (j : Fin n) (r : ℝ) :
    side (next hn j) (-r) = side j (1 - r) := by
  have hj : j.val + 1 ≤ n := j.isLt
  rcases lt_or_eq_of_le hj with h | h
  · change point ((((j.val + 1) % n : ℕ) - r) / n) =
      point (((j.val : ℝ) + (1 - r)) / n)
    rw [Nat.mod_eq_of_lt h, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have hc : ((j.val : ℝ) + 1) = n := by exact_mod_cast h
    change point ((((j.val + 1) % n : ℕ) - r) / n) =
      point (((j.val : ℝ) + (1 - r)) / n)
    simp only [h, Nat.mod_self, Nat.cast_zero, zero_sub]
    have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← point_add_one ((-r) / n)]
    congr 1
    apply (eq_div_iff hpos).2
    rw [add_mul, div_mul_cancel₀ _ hpos, one_mul, ← hc]
    ring

private theorem raw_left {n k : ℕ} (v : Fin k → Fin n) (j : Fin k) (r : Radial) :
    raw v (leftRay j r) = side (v j) (-r.val) := by
  apply Subtype.ext
  simp [raw, leftRay, side, depth, azimuth, abs_of_nonneg r.2.1]

private theorem raw_right {n k : ℕ} (v : Fin k → Fin n) (j : Fin k) (r : Radial) :
    raw v (rightRay j r) = side (v j) r.val := by
  apply Subtype.ext
  norm_num [raw, rightRay, side, depth, azimuth, abs_of_nonneg r.2.1]

private theorem raw_pair {n k : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hk : 0 < k) (v : Fin k → Fin n) (hv : ∀ j, v (next hk j) = next hn (p (v j)))
    (j : Fin k) (r : Radial) :
    PairRel p (raw v (rightRay j r)) (raw v (leftRay (next hk j) r)) := by
  rw [raw_right, raw_left, hv, side_before_next hn]
  apply (pair_iff p _ _).mpr
  refine ⟨v j, r.val, ⟨r.2.1, ?_⟩, rfl, rfl⟩
  have hr := r.2.2
  dsimp [eps] at hr
  linarith

private theorem cone_pair {k : ℕ} (hk : 0 < k) (j : Fin k) (r : Radial) :
    cone (rightRay j r) = cone (leftRay (next hk j) r) := by
  apply Subtype.ext
  have h := congrArg Subtype.val ((side_one hk j).trans (side_zero (next hk j)).symm)
  exact congrArg (fun u : ℂ => r.val • u) h

private abbrev q {n : ℕ} (p : Fin n → Fin n) : Disk → Polygon p :=
  Quot.mk (PairRel p)

private def corner {n : ℕ} (i : Fin n) : Disk := point ((i.val : ℝ) / n)

private theorem corner_side {n : ℕ} (i : Fin n) : corner i = side i 0 := by
  simp [side, aDir, corner, point]

private theorem raw_noncorner {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n)
    (z : Fan k) (hr : 0 < z.2.2.val) :
    raw v z ∉ range (@corner n) := by
  rintro ⟨j, h⟩
  have hnorm : ‖(corner j).val‖ = 1 := Circle.norm_coe _
  rw [h, raw_norm] at hnorm
  have hd : depth z = 0 := by linarith
  rw [corner_side] at h
  have ha := congrArg Subtype.val h
  change (aDir j 0 : ℂ) = (1 - depth z : ℝ) • (aDir (v z.1) (azimuth z) : ℂ) at ha
  rw [hd, sub_zero, one_smul] at ha
  have hs : |azimuth z| ≤ eps := (azimuth_le z).trans z.2.2.2.2
  have hδ := (signed_dir_inj hn (by norm_num [eps]) hs (Circle.ext ha)).2
  unfold depth at hd
  rw [← hδ, abs_zero, sub_zero] at hd
  exact hr.ne' hd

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

private theorem pair_to_raw {n k : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (hk : 0 < k) (v : Fin k → Fin n)
    (hv : ∀ j, v (next hk j) = next hn (p (v j))) {z : Fan k}
    (hr : 0 < z.2.2.val) {u : Disk} (he : PairRel p (raw v z) u) :
    ∃ w : Fan k, w.2.2 = z.2.2 ∧ cone w = cone z ∧ raw v w = u := by
  have hnorm : ‖(raw v z).val‖ = 1 := by
    obtain ⟨j, t, ht, h, _⟩ := (pair_iff p _ _).mp he
    rw [h]
    exact Circle.norm_coe _
  rw [raw_norm] at hnorm
  have hd : depth z = 0 := by linarith
  have hnc := raw_noncorner hn v z hr
  rcases angular_endpoint z hr hd with h0 | h1
  · have hz : z = leftRay z.1 z.2.2 := fan_eq rfl rfl h0
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp
      (show Injective (next hk) from next_inj hk)) z.1
    have h := pair_symm p hp (raw_pair hn p hk v hv j z.2.2)
    rw [hj, ← hz] at h
    have hu := pair_unique hn p hnc he h
    exact ⟨rightRay j z.2.2, rfl, by rw [cone_pair hk, hj, ← hz], hu.symm⟩
  · have hz : z = rightRay z.1 z.2.2 := fan_eq rfl rfl h1
    have h := raw_pair hn p hk v hv z.1 z.2.2
    rw [← hz] at h
    have hu := pair_unique hn p hnc he h
    exact ⟨leftRay (next hk z.1) z.2.2, rfl, by rw [← cone_pair hk, ← hz], hu.symm⟩

private theorem cone_surj {k : ℕ} (hk : 0 < k) : Surjective (cone : Fan k → SmallDisk) := by
  intro u
  have hu : ‖u.val‖ ≤ eps := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp u.2
  let r : Radial := ⟨‖u.val‖, norm_nonneg _, hu⟩
  by_cases hzero : u.val = 0
  · refine ⟨leftRay ⟨0, hk⟩ r, Subtype.ext ?_⟩
    simp [cone, leftRay, r, hzero]
  have hnorm : 0 < ‖u.val‖ := norm_pos_iff.mpr hzero
  let c : Circle := ⟨‖u.val‖⁻¹ • u.val, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [hnorm.ne']⟩
  obtain ⟨θ, hθ, hexp⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ c)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ Ico (0 : ℝ) (2 * Real.pi), Circle.exp a = c := by
    by_cases hh : 0 ≤ θ
    · exact ⟨θ, ⟨hh, by linarith [hθ.2]⟩, hexp⟩
    · refine ⟨θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith [lt_of_not_ge hh]⟩, ?_⟩
      rwa [Circle.exp_add_two_pi]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let b := (a / (2 * Real.pi)) * k
  have hb0 : 0 ≤ b := mul_nonneg (div_nonneg ha.1 (by positivity)) hk'.le
  have hbk : b < k := by
    exact (mul_lt_iff_lt_one_left hk').mpr ((div_lt_one (by positivity)).mpr ha.2)
  let j : Fin k := ⟨⌊b⌋₊, (Nat.floor_lt hb0).mpr hbk⟩
  let t : Angular := ⟨b - (j.val : ℝ), sub_nonneg.mpr (Nat.floor_le hb0), by
    have h := Nat.lt_floor_add_one b
    change b < (j.val : ℝ) + 1 at h
    linarith⟩
  have hdir : aDir j t.val = c := by
    rw [← hca, aDir, Real.fourierChar_apply']
    congr 1
    change 2 * Real.pi * (((j.val : ℝ) + (b - j.val)) / k) = a
    rw [add_sub_cancel]
    dsimp [b]
    field_simp
  refine ⟨(j, t, r), Subtype.ext ?_⟩
  change ‖u.val‖ • (aDir j t.val : ℂ) = u.val
  rw [hdir]
  change ‖u.val‖ • (‖u.val‖⁻¹ • u.val) = _
  rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]

private theorem raw_quot_of_cone_eq {n k : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (i : Fin n) (hk : 0 < k) (v : Fin k → Fin n) (hv : VertexCycle hn p i hk v)
    {z w : Fan k} (he : cone z = cone w) : q p (raw v z) = q p (raw v w) := by
  have hr := congrArg (fun x : SmallDisk => ‖x.val‖) he
  rw [cone_norm, cone_norm] at hr
  by_cases hzero : z.2.2.val = 0
  · rw [raw_tip v z hzero, raw_tip v w (hr.symm.trans hzero)]
    rw [← corner_side, ← corner_side]
    change vertex p (v z.1) = vertex p (v w.1)
    exact ((hv.2.2 _).2 ⟨_, rfl⟩).trans (((hv.2.2 _).2 ⟨_, rfl⟩).symm)
  · have he' := congrArg Subtype.val he
    change z.2.2.val • (aDir z.1 z.2.1.val : ℂ) =
      w.2.2.val • (aDir w.1 w.2.1.val : ℂ) at he'
    rw [← hr] at he'
    have hside : side z.1 z.2.1.val = side w.1 w.2.1.val :=
      Subtype.ext (smul_right_injective ℂ hzero he')
    by_cases h₁ : z.2.1.val = 1 <;> by_cases h₂ : w.2.1.val = 1
    · rw [h₁, h₂] at hside
      have hh₁ : side z.1 1 = side (next hk z.1) 0 := (side_one hk _).trans (side_zero _).symm
      have hh₂ : side w.1 1 = side (next hk w.1) 0 := (side_one hk _).trans (side_zero _).symm
      rw [hh₁, hh₂] at hside
      have h := (side_inj hk (by norm_num) (by norm_num) hside).1
      have hh := fan_eq (next_inj hk h) hr (h₁.trans h₂.symm)
      rw [hh]
    · rw [h₁] at hside
      have hh₁ : side z.1 1 = side (next hk z.1) 0 := (side_one hk _).trans (side_zero _).symm
      rw [hh₁] at hside
      have h := side_inj hk (by norm_num) ⟨w.2.1.2.1, lt_of_le_of_ne w.2.1.2.2 h₂⟩ hside
      have hz : z = rightRay z.1 z.2.2 := fan_eq rfl rfl h₁
      have hw : w = leftRay (next hk z.1) z.2.2 := fan_eq h.1.symm hr.symm h.2.symm
      conv_lhs => rw [hz]
      rw [hw]
      exact Quot.sound (raw_pair hn p hk v hv.2.1 z.1 z.2.2)
    · rw [h₂] at hside
      have hh₂ : side w.1 1 = side (next hk w.1) 0 := (side_one hk _).trans (side_zero _).symm
      rw [hh₂] at hside
      have h := side_inj hk ⟨z.2.1.2.1, lt_of_le_of_ne z.2.1.2.2 h₁⟩ (by norm_num) hside
      have hz : z = leftRay (next hk w.1) w.2.2 := fan_eq h.1 hr h.2
      have hw : w = rightRay w.1 w.2.2 := fan_eq rfl rfl h₂
      conv_rhs => rw [hw]
      rw [hz]
      exact (Quot.sound (raw_pair hn p hk v hv.2.1 w.1 w.2.2)).symm
    · have h := side_inj hk ⟨z.2.1.2.1, lt_of_le_of_ne z.2.1.2.2 h₁⟩
        ⟨w.2.1.2.1, lt_of_le_of_ne w.2.1.2.2 h₂⟩ hside
      rw [fan_eq h.1 hr h.2]

private theorem corner_of_q_eq {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) {u v : Disk} (hu : u ∈ range (@corner n)) (he : q p u = q p v) :
    v ∈ range (@corner n) := by
  have : Std.Symm (PairRel p) := ⟨pair_symm p hp⟩
  have h := Quot.eqvGen_exact he
  clear he
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hnext ih => exact (pair_vertices hn p hnext).1 ih

private theorem cone_eq_of_raw_quot {n k : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (hk : 0 < k) (v : Fin k → Fin n) (hvi : Injective v)
    (hv : ∀ j, v (next hk j) = next hn (p (v j)))
    {z w : Fan k} (he : q p (raw v z) = q p (raw v w)) : cone z = cone w := by
  by_cases hzero : z.2.2.val = 0
  · have hcorner : raw v z ∈ range (@corner n) := ⟨v z.1, (corner_side _).trans ((raw_tip v z hzero).symm)⟩
    have hzero' : w.2.2.val = 0 := by
      by_contra! hno
      exact raw_noncorner hn v w (lt_of_le_of_ne w.2.2.2.1 (Ne.symm hno))
        (corner_of_q_eq hn p hp hcorner he)
    exact Subtype.ext (by simp [cone, hzero, hzero'])
  · have hr := lt_of_le_of_ne z.2.2.2.1 (Ne.symm hzero)
    have hz := raw_noncorner hn v z hr
    rcases q_eq_of_noncorner hn p hp hz he with h | h
    · obtain ⟨hj, hr', ht⟩ := raw_eq_iff hn v hvi h
      rw [fan_eq hj hr' (congrArg Subtype.val (ht hr))]
    · obtain ⟨w', hr', hc, hh⟩ := pair_to_raw hn p hp hk v hv hr h
      obtain ⟨hj, hd, ht⟩ := raw_eq_iff hn v hvi hh
      have hr'' : 0 < w'.2.2.val := hr' ▸ hr
      rw [fan_eq hj hd (congrArg Subtype.val (ht hr''))] at hc
      exact hc.symm

private theorem aDir_open {n : ℕ} (hn : 0 < n) (j : Fin n) : IsOpenMap (aDir j) := by
  let c : ℝ := 2 * Real.pi / n
  have hc : c ≠ 0 := ne_of_gt (div_pos (by positivity) (by exact_mod_cast hn))
  have he : aDir j = Circle.exp ∘ Homeomorph.mulLeft₀ c hc ∘
      Homeomorph.addLeft (j.val : ℝ) := by
    funext x
    simp only [aDir, Real.fourierChar_apply', comp_apply, Homeomorph.coe_mulLeft₀,
      Homeomorph.coe_addLeft, c]
    congr 1
    ring
  rw [he]
  exact isLocalHomeomorph_circleExp.isOpenMap.comp
    ((Homeomorph.mulLeft₀ c hc).isOpenMap.comp (Homeomorph.addLeft _).isOpenMap)

private def cornerPatch {n : ℕ} (j : Fin n) : Set Disk :=
  {u | ∃ x : ℝ, |x| + (1 - ‖u.val‖) < eps ∧
    u.val = ‖u.val‖ • (aDir j x : ℂ)}

private theorem open_cornerPatch {n : ℕ} (hn : 0 < n) (j : Fin n) :
    IsOpen (cornerPatch j) := by
  let U : Set Disk := {z | 0 < ‖z.val‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_subtype_val.norm
  let unit (z : U) : Circle := ⟨‖z.val.val‖⁻¹ • z.val.val, by
    have hz : 0 < ‖z.val.val‖ := z.2
    exact mem_sphere_zero_iff_norm.mpr (by simp [hz.ne'])⟩
  have hu : Continuous unit := by
    apply Continuous.subtype_mk
    have hz : Continuous (fun z : U => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (hz.norm.inv₀ fun z => (show 0 < ‖z.val.val‖ from z.2).ne').smul hz
  let A : Set (ℝ × ℝ) := {z | |z.1| + (1 - z.2) < eps}
  have hA : IsOpen A := isOpen_lt (by fun_prop) continuous_const
  let g : U → Circle × ℝ := fun z => (unit z, ‖z.val.val‖)
  have hg : Continuous g := hu.prodMk (continuous_subtype_val.comp continuous_subtype_val).norm
  let B := Prod.map (aDir j) (id : ℝ → ℝ) '' A
  have hB : IsOpen B := ((aDir_open hn j).prodMap IsOpenMap.id) _ hA
  have ho := hU.isOpenEmbedding_subtypeVal.isOpenMap (g ⁻¹' B) (hB.preimage hg)
  convert ho using 1
  ext u
  constructor
  · rintro ⟨x, hx, he⟩
    have hnorm : 0 < ‖u.val‖ := by
      dsimp [eps] at hx
      linarith [abs_nonneg x]
    refine ⟨⟨u, hnorm⟩, ⟨(x, ‖u.val‖), hx, Prod.ext ?_ rfl⟩, rfl⟩
    apply Subtype.ext
    change (aDir j x : ℂ) = ‖u.val‖⁻¹ • u.val
    calc
      _ = ‖u.val‖⁻¹ • (‖u.val‖ • (aDir j x : ℂ)) := by
        rw [smul_smul, inv_mul_cancel₀ hnorm.ne', one_smul]
      _ = _ := congrArg (fun z : ℂ => ‖u.val‖⁻¹ • z) he.symm
  · rintro ⟨⟨u, hu⟩, ⟨⟨x, r⟩, hx, h⟩, rfl⟩
    have hr : r = ‖u.val‖ := congrArg Prod.snd h
    have he : (aDir j x : ℂ) = ‖u.val‖⁻¹ • u.val :=
      congrArg (fun z : Circle × ℝ => (z.1 : ℂ)) h
    have hh : |x| + (1 - r) < eps := hx
    rw [hr] at hh
    refine ⟨x, hh, ?_⟩
    have hp : 0 < ‖u.val‖ := hu
    rw [he, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem raw_mem_patch {n k : ℕ} (v : Fin k → Fin n) (z : Fan k)
    (hr : z.2.2.val < eps) : raw v z ∈ cornerPatch (v z.1) := by
  refine ⟨azimuth z, ?_, ?_⟩
  · rw [raw_norm, sub_sub_cancel]
    unfold depth
    linarith
  · rw [raw_norm]
    rfl

private theorem raw_saturate {n k : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Involutive p) (i : Fin n) (hk : 0 < k) (v : Fin k → Fin n)
    (hv : VertexCycle hn p i hk v) {u : Disk} {z : Fan k} (hr : z.2.2.val < eps)
    (he : q p (raw v z) = q p u) : ∃ j : Fin k, u ∈ cornerPatch (v j) := by
  by_cases hzero : z.2.2.val = 0
  · have hz : raw v z = corner (v z.1) := (raw_tip v z hzero).trans (corner_side _).symm
    obtain ⟨j, rfl⟩ := corner_of_q_eq hn p hp ⟨v z.1, hz.symm⟩ he
    have hh : vertex p j = vertex p i := by
      rw [hz] at he
      exact he.symm.trans ((hv.2.2 _).2 ⟨z.1, rfl⟩)
    obtain ⟨l, hl⟩ := (hv.2.2 j).1 hh
    refine ⟨l, ?_⟩
    let r : Radial := ⟨0, le_rfl, by norm_num [eps]⟩
    have he' : raw v (leftRay l r) = corner j :=
      (raw_tip _ _ rfl).trans ((corner_side _).symm.trans (congrArg corner hl))
    rw [← he']
    exact raw_mem_patch v (leftRay l r) (by norm_num [leftRay, r, eps])
  · have hrp := lt_of_le_of_ne z.2.2.2.1 (Ne.symm hzero)
    rcases q_eq_of_noncorner hn p hp (raw_noncorner hn v z hrp) he with rfl | h
    · exact ⟨z.1, raw_mem_patch v z hr⟩
    · obtain ⟨w, hw, _, rfl⟩ := pair_to_raw hn p hp hk v hv.2.1 hrp h
      refine ⟨w.1, raw_mem_patch v w ?_⟩
      rw [hw]
      exact hr

private theorem patch_to_raw {n k : ℕ} (v : Fin k → Fin n) (j : Fin k)
    {u : Disk} (hu : u ∈ cornerPatch (v j)) :
    ∃ z : Fan k, z.2.2.val < eps ∧ raw v z = u := by
  obtain ⟨x, hx, he⟩ := hu
  have hnorm : ‖u.val‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp u.2
  let r := |x| + (1 - ‖u.val‖)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [abs_nonneg x]
  have hrε : r < eps := hx
  have habs : |x| ≤ r := by dsimp [r]; linarith
  have hlt : |x / r| ≤ 1 := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [abs_div, abs_of_pos (lt_of_le_of_ne hr0 (Ne.symm hr))]
      exact (div_le_one (lt_of_le_of_ne hr0 (Ne.symm hr))).mpr habs
  let t : Angular := ⟨(1 + x / r) / 2,
    by have := (abs_le.mp hlt).1; linarith,
    by have := (abs_le.mp hlt).2; linarith⟩
  let z : Fan k := (j, t, ⟨r, hr0, hrε.le⟩)
  have hδ : azimuth z = x := by
    change r * (2 * ((1 + x / r) / 2) - 1) = x
    rw [show 2 * ((1 + x / r) / 2) - 1 = x / r by ring]
    by_cases hz : r = 0
    · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (habs.trans_eq hz) (abs_nonneg x))
      simp [hz, hx0]
    · field_simp
  refine ⟨z, hrε, Subtype.ext ?_⟩
  change (1 - depth z : ℝ) • (aDir (v j) (azimuth z) : ℂ) = u.val
  have hd : 1 - depth z = ‖u.val‖ := by
    unfold depth
    rw [hδ]
    change 1 - (r - |x|) = _
    dsimp [r]
    ring
  rw [hδ, hd, ← he]

private theorem vertex_neighborhood : H2 := by
  intro n hn p hp hf i k hk v hv
  have : T2Space (Polygon p) := polygon_t2 hn p hp
  have : CompactSpace Radial := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcone : Surjective (cone : Fan k → SmallDisk) := cone_surj hk
  let f (u : SmallDisk) : Polygon p := q p (raw v (Classical.choose (hcone u)))
  have hfac (z : Fan k) : f (cone z) = q p (raw v z) :=
    raw_quot_of_cone_eq hn p i hk v hv (Classical.choose_spec (hcone (cone z)))
  have hq := IsQuotientMap.of_surjective_continuous hcone cone_cont
  have hcont : Continuous f := hq.continuous_iff.2
    ((continuous_quot_mk.comp (raw_cont v)).congr fun z => (hfac z).symm)
  have hinj : Injective f := by
    intro x y he
    obtain ⟨z, rfl⟩ := hcone x
    obtain ⟨w, rfl⟩ := hcone y
    rw [hfac, hfac] at he
    exact cone_eq_of_raw_quot hn p hp hk v hv.1 hv.2.1 he
  let B := Metric.ball (0 : ℂ) eps
  let F : B → Polygon p := f ∘ Set.inclusion Metric.ball_subset_closedBall
  have hpre : q p ⁻¹' range F = ⋃ j : Fin k, cornerPatch (v j) := by
    ext u
    constructor
    · rintro ⟨t, ht⟩
      let d := Set.inclusion (t := Metric.closedBall (0 : ℂ) eps) Metric.ball_subset_closedBall t
      obtain ⟨z, hz⟩ := hcone d
      have hnorm : ‖d.val‖ < eps := by
        simpa only [dist_zero_right] using Metric.mem_ball.mp t.2
      rw [← hz, cone_norm] at hnorm
      change f d = q p u at ht
      rw [← hz, hfac] at ht
      obtain ⟨j, hj⟩ := raw_saturate hn p hp i hk v hv hnorm ht
      exact mem_iUnion.mpr ⟨j, hj⟩
    · intro hu
      obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      obtain ⟨z, hz, he⟩ := patch_to_raw v j hj
      have ht : (cone z).val ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, cone_norm]
        exact hz
      exact ⟨⟨(cone z).val, ht⟩, (hfac z).trans (congrArg (q p) he)⟩
  have hopen : IsOpen (range F) := by
    rw [← (isQuotientMap_quot_mk (r := PairRel p)).isOpen_preimage, hpre]
    exact isOpen_iUnion (fun j => open_cornerPatch hn (v j))
  have hemb : IsOpenEmbedding F := ⟨(hcont.isClosedEmbedding hinj).isEmbedding.comp
    (IsEmbedding.inclusion Metric.ball_subset_closedBall), hopen⟩
  let L := Complex.equivRealProdCLM.toHomeomorph.symm
  let U := L ⁻¹' B
  let E : U ≃ₜ B := L.subtype (fun _ => Iff.rfl)
  refine ⟨U, Metric.isOpen_ball.preimage L.continuous, F ∘ E, hemb.comp E.isOpenEmbedding, ?_⟩
  let z : Fan k := leftRay ⟨0, hk⟩ ⟨0, le_rfl, by norm_num [eps]⟩
  have hz : (cone z).val ∈ B := by
    rw [Metric.mem_ball, dist_zero_right, cone_norm]
    norm_num [z, leftRay, eps]
  let t : B := ⟨(cone z).val, hz⟩
  refine ⟨E.symm t, ?_⟩
  change F (E (E.symm t)) = vertex p i
  rw [E.apply_symm_apply]
  change f (cone z) = vertex p i
  rw [hfac, raw_tip v z rfl, ← corner_side]
  exact (hv.2.2 _).2 ⟨z.1, rfl⟩

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2.vertex_neighborhood
