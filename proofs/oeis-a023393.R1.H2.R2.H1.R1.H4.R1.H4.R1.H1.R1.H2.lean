import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# Angular obstruction when the first radius is at most 1.2

Credit: @yi908478-oss with OpenAI ChatGPT and Codex.
A single angle is bounded by checking four corners of a rectangle.
For two angles sharing a radial variable, the cosine addition formula
gives a determinant criterion. Its dependence on the squared common
radius is concave, so two endpoint tests suffice. We use these bounds
on the two sides of the cut at direction 6. All tests are proved in Lean.
-/

namespace Ring14

noncomputable def sqdist (a b z : ℝ) : ℝ := a^2 + b^2 - 2*a*b*z
def sep (a b x : ℝ) : Prop := 4 ≤ sqdist a b |Real.cos x|
def gap (d x : ℝ) : Prop := d ≤ |x| ∧ d ≤ Real.pi - |x|

theorem sqdist_edge {a b l h z : ℝ} (u : l ≤ a) (v : a ≤ h)
    (left : sqdist l b z < 4) (right : sqdist h b z < 4) : sqdist a b z < 4 := by
  unfold sqdist at *
  rcases le_total (a+l) (2*b*z) with y | y
  · linarith only [left, mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr y)]
  · have hh : 2*b*z ≤ a+h := by linarith only [y,u,v]
    linarith only [right, mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr hh)]

theorem sqdist_box {a b l h p q z : ℝ} (u : l ≤ a) (v : a ≤ h) (s : p ≤ b) (t : b ≤ q)
    (lp : sqdist l p z < 4) (lq : sqdist l q z < 4)
    (hp : sqdist h p z < 4) (hq : sqdist h q z < 4) : sqdist a b z < 4 := by
  have flip (x y : ℝ) : sqdist y x z = sqdist x y z := by unfold sqdist; ring
  apply sqdist_edge u v
  · rw [flip]
    apply sqdist_edge s t
    · rw [flip]; exact lp
    · rw [flip]; exact lq
  · rw [flip]
    apply sqdist_edge s t
    · rw [flip]; exact hp
    · rw [flip]; exact hq

noncomputable def lower (d : ℝ) := 1 - 2 * (d/2 - (d/2)^3/6 + (d/2)^5/100)^2

theorem cos_bound {d : ℝ} (u : 0 ≤ d) (v : d ≤ 2) : lower d ≤ Real.cos d := by
  have h : 0 ≤ d/2 := by linarith
  have s := Real.sin_bound (x := d/2) (by rw [abs_of_nonneg h]; linarith)
  rw [abs_of_nonneg h] at s
  have pos := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three])
  have k : Real.sin (d/2) ≤ d/2 - (d/2)^3/6 + (d/2)^5/100 :=
    by linarith only [(abs_le.mp s).2]
  have e : Real.cos d = 1 - 2 * Real.sin (d/2)^2 := by
    have e' := Real.cos_two_mul_eq_one_sub (d/2)
    rw [show 2 * (d/2) = d by ring] at e'
    exact e'
  rw [e]
  unfold lower
  linarith only [pow_le_pow_left₀ pos k 2]

theorem sep_gap {a b l h p q d x : ℝ} (hab : sep a b x)
    (hx : |x| ≤ Real.pi) (u : l ≤ a) (v : a ≤ h) (s : p ≤ b) (t : b ≤ q)
    (hl : 0 ≤ l) (hp : 0 ≤ p) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (ll : sqdist l p (lower d) < 4) (lr : sqdist l q (lower d) < 4)
    (rl : sqdist h p (lower d) < 4) (rr : sqdist h q (lower d) < 4) : gap d x := by
  have lt : |Real.cos x| < Real.cos d := by
    by_contra! h'
    have e := sqdist_box u v s t ll lr rl rr
    have z := mul_le_mul_of_nonneg_left (le_trans (cos_bound hd hd') h')
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hl.trans u)) (hp.trans s))
    unfold sep sqdist at hab
    unfold sqdist at e
    linarith only [e,z,hab]
  have k : d ≤ Real.pi := by linarith only [hd', Real.pi_gt_three]
  constructor
  · by_contra! h'
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) k h'.le
    rw [Real.cos_abs] at hh
    exact lt.not_ge (hh.trans (le_abs_self _))
  · by_contra! h'
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hx) k h'.le
    rw [Real.cos_pi_sub, Real.cos_abs] at hh
    exact lt.not_ge (hh.trans (neg_le_abs _))

end Ring14

namespace Ring14

set_option maxHeartbeats 1600000 in
theorem row_all01 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1053/1000 ≤ a) (v : a ≤ 1200/1000) (s : 1600/1000 ≤ b) (t : b ≤ 1700/1000) :
    gap (14880/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_low02 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1053/1000 ≤ a) (v : a ≤ 1200/1000) (s : 1600/1000 ≤ b) (t : b ≤ 2600/1000) :
    gap (7860/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_low12 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1600/1000 ≤ a) (v : a ≤ 1700/1000) (s : 1600/1000 ≤ b) (t : b ≤ 2600/1000) :
    gap (8760/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_out {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 5013/1000 ≤ a) (v : a ≤ 5013/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (4016/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_sixout {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3740/1000 ≤ a) (v : a ≤ 3785/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (3581/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_midsix {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3785/1000) (s : 3740/1000 ≤ b) (t : b ≤ 3785/1000) :
    gap (5190/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_bigout {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3196/1000 ≤ a) (v : a ≤ 3785/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (2090/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_midmid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3196/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (6364/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_onemid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1600/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (5395/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm304 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3040/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (6511/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm311 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3110/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (6448/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm309311 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3110/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3090/1000) :
    gap (6568/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm309304 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3040/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3090/1000) :
    gap (6644/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm307 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3070/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (6485/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm306 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3060/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3060/1000) :
    gap (6658/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_mm302 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3020/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (6527/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_hi311 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1647/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3110/1000) :
    gap (6120/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_hi3196 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1647/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (5586/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_hi307 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1647/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3070/1000) :
    gap (6356/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_hi309 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1647/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3090/1000) :
    gap (6239/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_a311 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1600/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3110/1000) :
    gap (5967/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_a1630 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1630/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (5520/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_a1643 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1643/1000 ≤ a) (v : a ≤ 1700/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3196/1000) :
    gap (5571/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o307 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3070/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1209/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o309 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3090/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1397/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o304 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3040/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (839/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3036 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3036/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (775/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o306 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3060/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1101/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3020 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3020/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (429/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3021 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3021/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (459/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3022 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3022/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (486/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3023 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3023/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (513/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3025 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3025/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (561/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3028 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3028/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (627/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_o3032 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3032/1000 ≤ a) (v : a ≤ 3196/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (705/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

end Ring14

namespace Ring14

/-- Choose direction 6 as origin on the circle of unoriented lines. -/
theorem rotate (θ : Fin 14 → ℝ) (hb : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) :
    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ Real.pi) ∧ t 6 = 0 ∧
      ∀ i j, |Real.cos (t j - t i)| = |Real.cos (θ j - θ i)| := by
  let t : Fin 14 → ℝ := fun i =>
    if θ i < θ 6 then θ i - θ 6 + Real.pi else θ i - θ 6
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    dsimp only [t]
    split <;> constructor <;> linarith [(hb i).1, (hb i).2, (hb 6).1, (hb 6).2]
  · simp [t]
  · intro i j
    have cases_t (k : Fin 14) : t k = θ k - θ 6 ∨ t k = θ k - θ 6 + Real.pi := by
      dsimp only [t]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases cases_t j with hj | hj <;> rcases cases_t i with hi | hi
    · rw [hj, hi, show θ j - θ 6 - (θ i - θ 6) = θ j - θ i by ring]
    · rw [hj, hi, show θ j - θ 6 - (θ i - θ 6 + Real.pi) = θ j - θ i - Real.pi by ring,
        Real.cos_sub_pi, abs_neg]
    · rw [hj, hi, show θ j - θ 6 + Real.pi - (θ i - θ 6) = θ j - θ i + Real.pi by ring,
        Real.cos_add_pi, abs_neg]
    · rw [hj, hi, show θ j - θ 6 + Real.pi - (θ i - θ 6 + Real.pi) = θ j - θ i by ring]

/-- Order a consecutive block of labels by angle, retaining distinct labels even at ties. -/
theorem sorted (t : Fin 14 → ℝ) (n lo : ℕ) (hb : lo + n ≤ 14) :
    ∃ f : Fin n → Fin 14, Function.Injective f ∧
      (∀ i, lo ≤ (f i).val ∧ (f i).val < lo + n) ∧ Monotone (fun i => t (f i)) := by
  let g : Fin n → Fin 14 := fun i => ⟨lo + i.val, by omega⟩
  have hg : Function.Injective g := by
    intro i j e
    apply Fin.ext
    have h : lo + i.val = lo + j.val := congrArg Fin.val e
    exact Nat.add_left_cancel h
  let σ := Tuple.sort (fun i => t (g i))
  refine ⟨fun i => g (σ i), hg.comp σ.injective, ?_, ?_⟩
  · intro i
    change lo ≤ lo + (σ i).val ∧ lo + (σ i).val < lo + n
    have h := (σ i).isLt
    omega
  · exact Tuple.monotone_sort (fun i => t (g i))

end Ring14

namespace Ring14

set_option maxHeartbeats 800000 in
theorem outer (f : Fin 7 → ℝ)
    (hs : 3581/10000 ≤ f 0) (he : 3581/10000 ≤ Real.pi - f 6)
    (hg : ∀ i j, i < j → 4016/10000 ≤ f j - f i) :
    (11613/10000 ≤ f 2 ∧ f 2 ≤ 11771/10000) ∧
    (11613/10000 ≤ Real.pi - f 4 ∧ Real.pi - f 4 ≤ 11771/10000) ∧
    ∀ x : ℝ, 5190/10000 ≤ x → 5190/10000 ≤ Real.pi - x →
      (∀ i, 2090/10000 ≤ |f i - x|) → False := by
  have hp := Real.pi_lt_d4
  have h01 := hg 0 1 (by decide)
  have h12 := hg 1 2 (by decide)
  have h23 := hg 2 3 (by decide)
  have h34 := hg 3 4 (by decide)
  have h45 := hg 4 5 (by decide)
  have h56 := hg 5 6 (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith only [hs, h01, h12]
  · linarith only [hp, he, h23, h34, h45, h56]
  · linarith only [he, h45, h56]
  · linarith only [hp, hs, h01, h12, h23, h34]
  intro x hx hy hsep
  -- An interior gap has width at most 0.4174. A point separated from
  -- both ends by 0.211 cannot be in it, so propagate from left to right.
  have step (i j : Fin 7) (hi : f i ≤ x) (gap : f j - f i ≤ 4174/10000) :
      f j ≤ x := by
    by_contra hj
    have ai := hsep i
    have aj := hsep j
    rw [abs_of_nonpos (sub_nonpos.mpr hi)] at ai
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hj))] at aj
    linarith only [gap, ai, aj]
  have k0 : f 0 ≤ x := by
    linarith only [hp, hx, he, h01, h12, h23, h34, h45, h56]
  have k1 := step 0 1 k0 (by linarith only [hp, hs, he, h12, h23, h34, h45, h56])
  have k2 := step 1 2 k1 (by linarith only [hp, hs, he, h01, h23, h34, h45, h56])
  have k3 := step 2 3 k2 (by linarith only [hp, hs, he, h01, h12, h34, h45, h56])
  have k4 := step 3 4 k3 (by linarith only [hp, hs, he, h01, h12, h23, h45, h56])
  have k5 := step 4 5 k4 (by linarith only [hp, hs, he, h01, h12, h23, h34, h56])
  have k6 := step 5 6 k5 (by linarith only [hp, hs, he, h01, h12, h23, h34, h45])
  linarith only [hp, hy, hs, h01, h12, h23, h34, h45, h56, k6]

end Ring14

namespace Ring14

theorem triangle {u v w a b c : ℝ} (e : gap a (v-u))
    (f : gap b (w-u)) (g : gap c (w-v)) : a+b+c ≤ Real.pi := by
  have side {r x : ℝ} (h : gap r x) : (r ≤ x ∨ r ≤ -x) ∧
      x ≤ Real.pi - r ∧ -x ≤ Real.pi - r := by
    have up : |x| ≤ Real.pi - r := by linarith only [h.2]
    obtain ⟨p,q⟩ := abs_le.mp up
    refine ⟨?_,q,by linarith only [p]⟩
    rcases le_total 0 x with he | he
    · exact Or.inl (by simpa only [abs_of_nonneg he] using h.1)
    · exact Or.inr (by simpa only [abs_of_nonpos he] using h.1)
  obtain ⟨e1,e2,e3⟩ := side e
  obtain ⟨f1,f2,f3⟩ := side f
  obtain ⟨g1,g2,g3⟩ := side g
  rcases e1 with E|E <;> rcases f1 with F|F <;> rcases g1 with G|G <;>
    linarith only [E,F,G,e2,e3,f2,f3,g2,g3,Real.pi_gt_three]

end Ring14

namespace Ring14

/-- Angles on one side of the cut, measured outwards from direction 1.
S = A-v, T = B-A, X = E₂-A, Y = B-E₃. -/
structure Side (p uRad : ℝ) where
  a : ℝ
  b : ℝ
  S : ℝ
  T : ℝ
  X : ℝ
  Y : ℝ
  al : 2600/1000 ≤ a
  ah : a ≤ 3196/1000
  bl : 2600/1000 ≤ b
  bh : b ≤ 3196/1000
  sl : 5395/10000 ≤ S
  tl : 6364/10000 ≤ T
  xl : 0 ≤ X
  yl : -(225/10000) ≤ Y
  su : |S| ≤ Real.pi
  tu : |T| ≤ Real.pi
  xu : |X| ≤ Real.pi
  yu : |Y| ≤ Real.pi
  road : X + 4016/10000 + Y ≤ T
  sa : sep p a S
  ab : sep a b T
  ax : sep a (5013/1000) X
  byOuter : sep b (5013/1000) Y
  interior : ∃ i j : ℝ, sep p uRad i ∧ sep b uRad j ∧ S+T+|i|+|j| ≤ Real.pi

end Ring14

namespace Ring14

/- The determinant bounds the cosine of the sum of the two limiting angles.
No endpoint hypotheses on A, B, R are needed. -/
set_option maxHeartbeats 800000 in
theorem arc_add {a b A B R t : ℝ} (ha : |Real.cos a| ≤ A) (hb : |Real.cos b| ≤ B)
    (rt : R ≤ Real.cos t) (tp : 0 ≤ t) (th : t ≤ Real.pi)
    (det : 0 < 1 - R^2 - A^2 - B^2 + 2*R*A*B) : t ≤ |a| + |b| := by
  have a0 : 0 ≤ A := (abs_nonneg _).trans ha
  have b0 : 0 ≤ B := (abs_nonneg _).trans hb
  have rr : 0 ≤ 1 - R^2 := by
    rcases le_total R 0 with hr | hr
    · have h := mul_nonpos_of_nonpos_of_nonneg hr (mul_nonneg a0 b0)
      linarith only [det, h, sq_nonneg A, sq_nonneg B]
    · have h := pow_le_pow_left₀ hr (rt.trans (Real.cos_le_one t)) 2
      linarith only [h]
  have a1 : A ≤ 1 := by
    by_contra! h
    have h' : 0 ≤ A^2 - 1 := by linarith only [sq_nonneg (A-1), h]
    linarith only [det, mul_nonneg rr h', sq_nonneg (B-R*A)]
  have b1 : B ≤ 1 := by
    by_contra! h
    have h' : 0 ≤ B^2 - 1 := by linarith only [sq_nonneg (B-1), h]
    linarith only [det, mul_nonneg rr h', sq_nonneg (A-R*B)]
  have ca := Real.cos_arccos (by linarith only [a0] : -1 ≤ A) a1
  have cb := Real.cos_arccos (by linarith only [b0] : -1 ≤ B) b1
  have sn (x : ℝ) : 0 ≤ Real.sin (Real.arccos x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi x)
  have sum : Real.cos (Real.arccos A + Real.arccos B) < R := by
    rw [Real.cos_add, ca, cb]
    by_contra! h
    have h' : Real.sin (Real.arccos A) * Real.sin (Real.arccos B) ≤ A*B - R :=
      by linarith only [h]
    have hs := pow_le_pow_left₀ (mul_nonneg (sn A) (sn B)) h' 2
    rw [mul_pow, Real.sin_sq, Real.sin_sq, ca, cb] at hs
    linarith only [det, hs]
  have upper : Real.arccos A + Real.arccos B ≤ Real.pi := by
    linarith only [Real.arccos_le_pi_div_two.mpr a0, Real.arccos_le_pi_div_two.mpr b0]
  have ht := Real.arccos_le_arccos (sum.le.trans rt)
  rw [Real.arccos_cos tp th,
      Real.arccos_cos (add_nonneg (Real.arccos_nonneg A) (Real.arccos_nonneg B)) upper] at ht
  have angle {x X : ℝ} (h : |Real.cos x| ≤ X) : Real.arccos X ≤ |x| := by
    rcases le_total |x| Real.pi with hx | hx
    · have h' : Real.cos |x| ≤ X := by
        rw [Real.cos_abs]
        exact (le_abs_self _).trans h
      have k := Real.arccos_le_arccos h'
      rwa [Real.arccos_cos (abs_nonneg x) hx] at k
    · exact (Real.arccos_le_pi X).trans hx
  exact ht.trans (add_le_add (angle ha) (angle hb))

end Ring14

namespace Ring14

noncomputable def delta (y p q R : ℝ) : ℝ :=
  4*y*p^2*q^2*(1-R^2) - q^2*(y+p^2-4)^2 - p^2*(y+q^2-4)^2 +
    2*R*p*q*(y+p^2-4)*(y+q^2-4)

set_option maxHeartbeats 1500000 in
theorem delta_between {l h y p q R : ℝ} (ly : l ≤ y) (yh : y ≤ h)
    (coef : 0 ≤ p^2 + q^2 - 2*R*p*q)
    (left : 0 < delta l p q R) (right : 0 < delta h p q R) :
    0 < delta y p q R := by
  rcases ly.eq_or_lt with e|e
  · rwa [← e]
  have z := mul_nonneg (sub_nonneg.mpr yh) left.le
  have w := mul_pos (sub_pos.mpr e) right
  have v := mul_nonneg (mul_nonneg (mul_nonneg coef (sub_nonneg.mpr (ly.trans yh)))
    (sub_nonneg.mpr yh)) (sub_nonneg.mpr ly)
  have t : 0 < (h-l) * delta y p q R := by
    unfold delta at z w ⊢
    linarith only [z,w,v]
  exact pos_of_mul_pos_right t (sub_nonneg.mpr (ly.trans yh))

noncomputable def cap (x p : ℝ) : ℝ := (x^2+p^2-4)/(2*x*p)

set_option maxHeartbeats 1800000 in
theorem shared {x p q l h a b R t : ℝ}
    (xa : |Real.cos a| ≤ cap x p) (xb : |Real.cos b| ≤ cap x q)
    (xl : l ≤ x) (xh : x ≤ h)
    (lp : 0 < l) (pp : 0 < p) (qp : 0 < q)
    (tp : 0 ≤ t) (th : t ≤ 2)
    (half : 0 ≤ lower (t/2)) (rt : R ≤ 2 * lower (t/2)^2 - 1)
    (coef : 0 ≤ p^2 + q^2 - 2*R*p*q)
    (left : 0 < delta (l^2) p q R) (right : 0 < delta (h^2) p q R) :
    t ≤ |a| + |b| := by
  have xp := lp.trans_le xl
  have k := cos_bound (d := t/2) (by linarith only [tp]) (by linarith only [th])
  have e := Real.cos_two_mul (t/2)
  rw [show 2 * (t/2) = t by ring] at e
  have c : R ≤ Real.cos t := by linarith only [rt,e,pow_le_pow_left₀ half k 2]
  have g := delta_between (pow_le_pow_left₀ lp.le xl 2) (pow_le_pow_left₀ xp.le xh 2)
    coef left right
  have hdet : 0 < 1 - R^2 - (cap x p)^2 - (cap x q)^2 + 2*R*(cap x p)*(cap x q) := by
    have e' : 1 - R^2 - (cap x p)^2 - (cap x q)^2 + 2*R*(cap x p)*(cap x q) =
        delta (x^2) p q R / (4*x^2*p^2*q^2) := by
      unfold cap delta
      field_simp
      <;> ring
    rw [e']
    exact div_pos g (by positivity)
  exact arc_add xa xb c tp (by linarith only [th,Real.pi_gt_three]) hdet

theorem bounded_cap {x p u a : ℝ} (xp : 0 < x) (up : 0 < u)
    (pp : 0 < p) (h : sep u x a) (hc : (u-p) * (x^2-4-u*p) ≥ 0) :
    |Real.cos a| ≤ cap x p := by
  unfold cap
  apply (le_div_iff₀ (by positivity : 0 < 2*x*p)).mpr
  apply le_of_mul_le_mul_left _ up
  unfold sep sqdist at h
  linarith only [mul_le_mul_of_nonneg_left h pp.le,hc]

end Ring14

namespace Ring14

theorem sep_swap {a b x : ℝ} (h : sep a b x) : sep b a x := by
  unfold sep sqdist at h ⊢
  linarith only [h]

variable {p x : ℝ}

theorem side_S (l : Side p x) : |l.S| = l.S :=
  abs_of_nonneg (by linarith only [l.sl])
theorem side_T (l : Side p x) : |l.T| = l.T :=
  abs_of_nonneg (by linarith only [l.tl])
theorem side_Y (l : Side p x) {d : ℝ} (hd : 225/10000 < d) (hy : d ≤ |l.Y|) :
    d ≤ l.Y := by
  rcases le_total 0 l.Y with h|h
  · rwa [abs_of_nonneg h] at hy
  · rw [abs_of_nonpos h] at hy
    linarith only [l.yl,hd,hy]

theorem cap_big (l : Side p x) {u : ℝ}
    (pl : u ≤ p) (ph : p ≤ 1700/1000) (ul : 1600/1000 ≤ u)
    (al : 3110/1000 ≤ l.a) :
    |Real.cos l.S| ≤ cap l.a u ∧ |Real.cos l.X| ≤ cap l.a (5013/1000) := by
  have ap : 0 < l.a := by linarith only [al]
  have up : 0 < u := by linarith only [ul]
  have pp := up.trans_le pl
  constructor
  · refine bounded_cap ap pp up l.sa (mul_nonneg (sub_nonneg.mpr pl) ?_)
    have m := mul_le_mul ph (pl.trans ph) up.le (by norm_num)
    linarith only [m,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3110/1000) al 2]
  · exact bounded_cap ap (by norm_num) (by norm_num) (sep_swap l.ax) (by simp)

theorem cap_small {u z v i : ℝ}
    (xp : 0 < z) (xh : z ≤ 1200/1000)
    (sp : 0 < u) (sv : u ≤ v) (e : sep u z i) : |Real.cos i| ≤ cap z v := by
  have vp := sp.trans_le sv
  refine bounded_cap xp sp vp e (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr sv) ?_)
  linarith only [mul_pos sp vp,pow_le_pow_left₀ xp.le xh 2]

end Ring14

namespace Ring14

set_option maxHeartbeats 2000000 in
theorem shoulder1600 {p x : ℝ} (u : Side p x)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1700/1000) (ha : 3110/1000 ≤ u.a) :
    7485/10000 ≤ u.S + u.X := by
  rw [← side_S u, ← abs_of_nonneg u.xl]
  obtain ⟨a,b⟩ := cap_big u pl ph (by norm_num) ha
  refine shared (R := 7327/10000) a b ha u.ah ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [delta,lower]

set_option maxHeartbeats 2000000 in
theorem shoulder1630 {p x : ℝ} (u : Side p x)
    (pl : 1630/1000 ≤ p) (ph : p ≤ 1700/1000) (ha : 3110/1000 ≤ u.a) :
    7610/10000 ≤ u.S + u.X := by
  rw [← side_S u, ← abs_of_nonneg u.xl]
  obtain ⟨a,b⟩ := cap_big u pl ph (by norm_num) ha
  refine shared (R := 7241/10000) a b ha u.ah ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [delta,lower]

set_option maxHeartbeats 2000000 in
theorem shoulder1643 {p x : ℝ} (u : Side p x)
    (pl : 1643/1000 ≤ p) (ph : p ≤ 1700/1000) (ha : 3110/1000 ≤ u.a) :
    7662/10000 ≤ u.S + u.X := by
  rw [← side_S u, ← abs_of_nonneg u.xl]
  obtain ⟨a,b⟩ := cap_big u pl ph (by norm_num) ha
  refine shared (R := 7205/10000) a b ha u.ah ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [delta,lower]

set_option maxHeartbeats 2000000 in
theorem shoulder1647 {p x : ℝ} (u : Side p x)
    (pl : 1647/1000 ≤ p) (ph : p ≤ 1700/1000) (ha : 3110/1000 ≤ u.a) :
    7676/10000 ≤ u.S + u.X := by
  rw [← side_S u, ← abs_of_nonneg u.xl]
  obtain ⟨a,b⟩ := cap_big u pl ph (by norm_num) ha
  refine shared (R := 7195/10000) a b ha u.ah ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [delta,lower]

set_option maxHeartbeats 2000000 in
theorem inner0_3020 {p x : ℝ} (u : Side p x)
    (xl : 11589/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1630/1000) (bh : u.b ≤ 3020/1000) :
    u.S + u.T + 19494/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19494/10000 ≤ |i| + |j| := by
    refine shared (R := -3699/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner0_3028 {p x : ℝ} (u : Side p x)
    (xl : 11589/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1630/1000) (bh : u.b ≤ 3028/1000) :
    u.S + u.T + 19486/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19486/10000 ≤ |i| + |j| := by
    refine shared (R := -3691/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner0_3036 {p x : ℝ} (u : Side p x)
    (xl : 11589/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1630/1000) (bh : u.b ≤ 3036/1000) :
    u.S + u.T + 19288/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19288/10000 ≤ |i| + |j| := by
    refine shared (R := -3506/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner1_3020 {p x : ℝ} (u : Side p x)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1643/1000) (bh : u.b ≤ 3020/1000) :
    u.S + u.T + 19369/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19369/10000 ≤ |i| + |j| := by
    refine shared (R := -3582/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner1_3023 {p x : ℝ} (u : Side p x)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1643/1000) (bh : u.b ≤ 3023/1000) :
    u.S + u.T + 19361/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19361/10000 ≤ |i| + |j| := by
    refine shared (R := -3575/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner1_3028 {p x : ℝ} (u : Side p x)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1643/1000) (bh : u.b ≤ 3028/1000) :
    u.S + u.T + 19277/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19277/10000 ≤ |i| + |j| := by
    refine shared (R := -3496/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner1_3032 {p x : ℝ} (u : Side p x)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1643/1000) (bh : u.b ≤ 3032/1000) :
    u.S + u.T + 19163/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19163/10000 ≤ |i| + |j| := by
    refine shared (R := -3389/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner1_3036 {p x : ℝ} (u : Side p x)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1643/1000) (bh : u.b ≤ 3036/1000) :
    u.S + u.T + 19085/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19085/10000 ≤ |i| + |j| := by
    refine shared (R := -3316/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3020 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3020/1000) :
    u.S + u.T + 19318/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19318/10000 ≤ |i| + |j| := by
    refine shared (R := -3535/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3021 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3021/1000) :
    u.S + u.T + 19309/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19309/10000 ≤ |i| + |j| := by
    refine shared (R := -3526/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3023 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3023/1000) :
    u.S + u.T + 19279/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19279/10000 ≤ |i| + |j| := by
    refine shared (R := -3498/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3025 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3025/1000) :
    u.S + u.T + 19225/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19225/10000 ≤ |i| + |j| := by
    refine shared (R := -3447/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3028 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3028/1000) :
    u.S + u.T + 19177/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19177/10000 ≤ |i| + |j| := by
    refine shared (R := -3402/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3032 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3032/1000) :
    u.S + u.T + 19111/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19111/10000 ≤ |i| + |j| := by
    refine shared (R := -3340/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem inner2_3036 {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3036/1000) :
    u.S + u.T + 19033/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 19033/10000 ≤ |i| + |j| := by
    refine shared (R := -3266/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

set_option maxHeartbeats 2000000 in
theorem innerSmall {p x : ℝ} (u : Side p x)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000) (bh : u.b ≤ 3036/1000) :
    u.S + u.T + 18938/10000 ≤ Real.pi := by
  obtain ⟨i,j,si,sj,space⟩ := u.interior
  have xp : 0 < x := by linarith only [xl]
  have a := cap_small xp xh (by linarith only [pl]) ph si
  have b := cap_small xp xh (by linarith only [u.bl]) bh sj
  have lowerSum : 18938/10000 ≤ |i| + |j| := by
    refine shared (R := -3176/10000) a b xl xh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [delta,lower]
  linarith only [lowerSum,space]

end Ring14

namespace Ring14

/- Put the endpoint with radius at most 3.110 on the left. -/
set_option maxHeartbeats 1200000 in
theorem large_oriented {p x W : ℝ} (l r : Side p x)
    (pl : 1647/1000 ≤ p) (ph : p ≤ 1700/1000)
    (wl : 6364/10000 ≤ W) (wu : |W| ≤ Real.pi) (wb : sep l.b r.b W)
    (sum : l.S + l.T + (r.S + r.T) + W = Real.pi)
    (ha : l.a ≤ 3110/1000) : False := by
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have strip {y h : ℝ} (hy : 0 ≤ y) (q : h ≤ |y|) : h ≤ y := by
    rwa [abs_of_nonneg hy] at q
  have outward {y h : ℝ} (hy : -(225/10000) ≤ y) (hh : 225/10000 < h)
      (q : h ≤ |y|) : h ≤ y := by
    rcases le_total 0 y with hz | hz
    · exact strip hz q
    · rw [abs_of_nonpos hz] at q
      linarith only [hy, hh, q]
  have ls : 0 ≤ l.S := by linarith only [l.sl]
  have lt : 0 ≤ l.T := by linarith only [l.tl]
  have rs : 0 ≤ r.S := by linarith only [r.sl]
  have rt : 0 ≤ r.T := by linarith only [r.tl]
  have wp : 0 ≤ W := by linarith only [wl]
  have s := strip ls (row_hi311 l.sa l.su pl ph l.al ha).1
  -- A large radius on the far side of the central gap forces too much angle.
  have hc : r.b ≤ 3040/1000 := by
    by_contra! hc
    have t := strip lt (row_mm311 l.ab l.tu l.al ha l.bl l.bh).1
    rcases le_total r.a (3110/1000) with hd | hd
    · have s' := strip rs (row_hi311 r.sa r.su pl ph r.al hd).1
      have t' := strip rt (row_mm311 r.ab r.tu r.al hd r.bl r.bh).1
      linarith only [hp, sum, s, t, s', t', wl]
    · have k := shoulder1647 r pl ph hd
      have y : 839/10000 ≤ r.Y := outward r.yl (by norm_num)
        (row_o304 r.byOuter r.yu hc.le r.bh le_rfl le_rfl).1
      linarith only [hp, sum, s, t, k, y, r.road, wl]
  have s' := strip rs (row_hi3196 r.sa r.su pl ph r.al r.ah).1
  have t' := strip rt (row_mm304 (sep_swap r.ab) r.tu r.bl hc r.al r.ah).1
  -- If both central radii are small, the central gap itself is large.
  rcases le_total l.b (3090/1000) with hb | hb
  · have t := strip lt (row_mm309311 l.ab l.tu l.al ha l.bl hb).1
    have w := strip wp (row_mm309304 (sep_swap wb) wu r.bl hc l.bl hb).1
    linarith only [hp, sum, s, t, s', t', w]
  have w := strip wp (row_mm304 (sep_swap wb) wu r.bl hc l.bl l.bh).1
  have y : 1397/10000 ≤ l.Y := outward l.yl (by norm_num)
    (row_o309 l.byOuter l.yu hb l.bh le_rfl le_rfl).1
  -- Trade the first angular gap against the gap to the second outer point.
  rcases le_total l.a (3070/1000) with h | h
  · have s₀ := strip ls (row_hi307 l.sa l.su pl ph l.al h).1
    have t₀ := strip lt (row_mm307 l.ab l.tu l.al h l.bl l.bh).1
    linarith only [hp, sum, s₀, t₀, s', t', w]
  rcases le_total l.a (3090/1000) with h' | h'
  · have s₀ := strip ls (row_hi309 l.sa l.su pl ph l.al h').1
    have x₀ := strip l.xl (row_o307 l.ax l.xu h l.ah le_rfl le_rfl).1
    linarith only [hp, sum, s₀, x₀, y, l.road, s', t', w]
  · have x₀ := strip l.xl (row_o309 l.ax l.xu h' l.ah le_rfl le_rfl).1
    linarith only [hp, sum, s, x₀, y, l.road, s', t', w]

theorem large {p x W : ℝ} (l r : Side p x)
    (pl : 1647/1000 ≤ p) (ph : p ≤ 1700/1000)
    (wl : 6364/10000 ≤ W) (wu : |W| ≤ Real.pi) (wb : sep l.b r.b W)
    (sum : l.S + l.T + (r.S + r.T) + W = Real.pi)
    (cross : l.S + l.X + (r.S + r.X) + 4 * (4016/10000) ≤ Real.pi) : False := by
  rcases le_total l.a (3110/1000) with h | h
  · exact large_oriented l r pl ph wl wu wb sum h
  rcases le_total r.a (3110/1000) with k | k
  · exact large_oriented r l pl ph wl wu (sep_swap wb) (by linarith only [sum]) k
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  linarith only [hp, cross, shoulder1647 l pl ph h, shoulder1647 r pl ph k]

end Ring14

namespace Ring14

/- The arc from the third to the fifth outer direction has too little room
for both central radii to reach 3.036. -/
set_option maxHeartbeats 600000 in
theorem small_choice {p x W : ℝ} (l r : Side p x)
    (wl : 6364/10000 ≤ W) (wu : |W| ≤ Real.pi) (wb : sep l.b r.b W)
    (space : 2 * (11613/10000) + l.Y + r.Y + W ≤ Real.pi) :
    l.b ≤ 3036/1000 ∨ r.b ≤ 3036/1000 := by
  by_contra! h
  have near (s : Side p x) (hs : 3036/1000 ≤ s.b) : 775/10000 ≤ s.Y :=
    side_Y s (d := 775/10000) (by norm_num)
      (row_o3036 s.byOuter s.yu hs s.bh le_rfl le_rfl).1
  have far (s : Side p x) (hs : 3060/1000 ≤ s.b) : 1101/10000 ≤ s.Y :=
    side_Y s (d := 1101/10000) (by norm_num)
      (row_o306 s.byOuter s.yu hs s.bh le_rfl le_rfl).1
  have kl := near l h.1.le
  have kr := near r h.2.le
  rcases le_total (3060/1000) l.b with hl | hl
  · linarith only [space, far l hl, kr, wl, Real.pi_lt_d4]
  rcases le_total (3060/1000) r.b with hr | hr
  · linarith only [space, kl, far r hr, wl, Real.pi_lt_d4]
  have gapW := (row_mm306 wb wu l.bl hl r.bl hr).1
  rw [abs_of_nonneg (by linarith only [wl] : 0 ≤ W)] at gapW
  linarith only [space, kl, kr, gapW, Real.pi_lt_d4]

/-- For a larger central radius, pass through the second and third outer
directions. For a smaller one, use the direct separation of A and B. -/
theorem small_direct {p x : ℝ} (l : Side p x) (bh : l.b ≤ 3020/1000) :
    6527/10000 ≤ l.T := by
  have g := (row_mm302 (sep_swap l.ab) l.tu l.bl bh l.al l.ah).1
  rw [side_T l] at g
  exact g

set_option maxHeartbeats 1200000 in
theorem small_interval0 {p x : ℝ} (l : Side p x)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1630/1000)
    (xl : 11589/10000 ≤ x) (xh : x ≤ 1200/1000)
    (ha : 3110/1000 ≤ l.a) (hb : l.b ≤ 3036/1000) : False := by
  have ph' : p ≤ 1700/1000 := by linarith only [ph]
  have pl' : 1600/1000 ≤ p := by linarith only [pl]
  have k := shoulder1600 l pl ph' ha
  rcases le_total l.b (3020/1000) with bh | b3020
  · have t := inner0_3020 l xl xh pl' ph bh
    linarith only [l.sl, small_direct l bh, t, Real.pi_lt_d4]
  rcases le_total l.b (3028/1000) with bh | b3028
  · have t := inner0_3028 l xl xh pl' ph bh
    have y := side_Y l (d := 429/10000) (by norm_num)
      (row_o3020 l.byOuter l.yu b3020 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  have t := inner0_3036 l xl xh pl' ph hb
  have y := side_Y l (d := 627/10000) (by norm_num)
    (row_o3028 l.byOuter l.yu b3028 l.bh le_rfl le_rfl).1
  linarith only [k, l.road, y, t, Real.pi_lt_d4]

set_option maxHeartbeats 1200000 in
theorem small_interval1 {p x : ℝ} (l : Side p x)
    (pl : 1630/1000 ≤ p) (ph : p ≤ 1643/1000)
    (xl : 11404/10000 ≤ x) (xh : x ≤ 1200/1000)
    (ha : 3110/1000 ≤ l.a) (hb : l.b ≤ 3036/1000) : False := by
  have ph' : p ≤ 1700/1000 := by linarith only [ph]
  have pl' : 1600/1000 ≤ p := by linarith only [pl]
  have k := shoulder1630 l pl ph' ha
  have sl := (row_a1630 l.sa l.su pl ph' l.al l.ah).1
  rw [side_S l] at sl
  rcases le_total l.b (3020/1000) with bh | b3020
  · have t := inner1_3020 l xl xh pl' ph bh
    linarith only [sl, small_direct l bh, t, Real.pi_lt_d4]
  rcases le_total l.b (3023/1000) with bh | b3023
  · have t := inner1_3023 l xl xh pl' ph bh
    have y := side_Y l (d := 429/10000) (by norm_num)
      (row_o3020 l.byOuter l.yu b3020 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3028/1000) with bh | b3028
  · have t := inner1_3028 l xl xh pl' ph bh
    have y := side_Y l (d := 513/10000) (by norm_num)
      (row_o3023 l.byOuter l.yu b3023 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3032/1000) with bh | b3032
  · have t := inner1_3032 l xl xh pl' ph bh
    have y := side_Y l (d := 627/10000) (by norm_num)
      (row_o3028 l.byOuter l.yu b3028 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  have t := inner1_3036 l xl xh pl' ph hb
  have y := side_Y l (d := 705/10000) (by norm_num)
    (row_o3032 l.byOuter l.yu b3032 l.bh le_rfl le_rfl).1
  linarith only [k, l.road, y, t, Real.pi_lt_d4]

set_option maxHeartbeats 1200000 in
theorem small_interval2 {p x : ℝ} (l : Side p x)
    (pl : 1643/1000 ≤ p) (ph : p ≤ 1647/1000)
    (xl : 11346/10000 ≤ x) (xh : x ≤ 1200/1000)
    (ha : 3110/1000 ≤ l.a) (hb : l.b ≤ 3036/1000) : False := by
  have ph' : p ≤ 1700/1000 := by linarith only [ph]
  have pl' : 1600/1000 ≤ p := by linarith only [pl]
  have k := shoulder1643 l pl ph' ha
  have sl := (row_a1643 l.sa l.su pl ph' l.al l.ah).1
  rw [side_S l] at sl
  rcases le_total l.b (3020/1000) with bh | b3020
  · have t := inner2_3020 l xl xh pl' ph bh
    linarith only [sl, small_direct l bh, t, Real.pi_lt_d4]
  rcases le_total l.b (3021/1000) with bh | b3021
  · have t := inner2_3021 l xl xh pl' ph bh
    have y := side_Y l (d := 429/10000) (by norm_num)
      (row_o3020 l.byOuter l.yu b3020 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3023/1000) with bh | b3023
  · have t := inner2_3023 l xl xh pl' ph bh
    have y := side_Y l (d := 459/10000) (by norm_num)
      (row_o3021 l.byOuter l.yu b3021 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3025/1000) with bh | b3025
  · have t := inner2_3025 l xl xh pl' ph bh
    have y := side_Y l (d := 513/10000) (by norm_num)
      (row_o3023 l.byOuter l.yu b3023 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3028/1000) with bh | b3028
  · have t := inner2_3028 l xl xh pl' ph bh
    have y := side_Y l (d := 561/10000) (by norm_num)
      (row_o3025 l.byOuter l.yu b3025 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  rcases le_total l.b (3032/1000) with bh | b3032
  · have t := inner2_3032 l xl xh pl' ph bh
    have y := side_Y l (d := 627/10000) (by norm_num)
      (row_o3028 l.byOuter l.yu b3028 l.bh le_rfl le_rfl).1
    linarith only [k, l.road, y, t, Real.pi_lt_d4]
  have t := inner2_3036 l xl xh pl' ph hb
  have y := side_Y l (d := 705/10000) (by norm_num)
    (row_o3032 l.byOuter l.yu b3032 l.bh le_rfl le_rfl).1
  linarith only [k, l.road, y, t, Real.pi_lt_d4]

set_option maxHeartbeats 900000 in
theorem small_side {p x : ℝ} (l : Side p x) (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000)
    (xl : 1053/1000 ≤ x) (xh : x ≤ 1200/1000) (squares : 4 ≤ x^2+p^2)
    (hb : l.b ≤ 3036/1000) : False := by
  have x0 : 0 ≤ x := by linarith only [xl]
  have p0 : 0 ≤ p := by linarith only [pl]
  have lowx : 11346/10000 ≤ x := by
    by_contra! g
    linarith only [squares, pow_le_pow_left₀ x0 g.le 2, pow_le_pow_left₀ p0 ph 2]
  rcases le_total l.a (3110/1000) with ha | ha
  · have s := (row_a311 l.sa l.su pl (by linarith only [ph]) l.al ha).1
    have t := (row_mm304 (sep_swap l.ab) l.tu l.bl (by linarith only [hb]) l.al l.ah).1
    rw [side_S l] at s
    rw [side_T l] at t
    have i := innerSmall l lowx xh pl ph hb
    linarith only [s, t, i, Real.pi_lt_d4]
  rcases le_total p (1630/1000) with ph0 | pl1
  · have hx0 : 11589/10000 ≤ x := by
      by_contra! g
      linarith only [squares, pow_le_pow_left₀ x0 g.le 2, pow_le_pow_left₀ p0 ph0 2]
    exact small_interval0 l pl ph0 hx0 xh ha hb
  rcases le_total p (1643/1000) with ph1 | pl2
  · have hx1 : 11404/10000 ≤ x := by
      by_contra! g
      linarith only [squares, pow_le_pow_left₀ x0 g.le 2, pow_le_pow_left₀ p0 ph1 2]
    exact small_interval1 l pl1 ph1 hx1 xh ha hb
  exact small_interval2 l pl2 ph lowx xh ha hb

theorem small {p x W : ℝ} (l r : Side p x)
    (pl : 1600/1000 ≤ p) (ph : p ≤ 1647/1000)
    (xl : 1053/1000 ≤ x) (xh : x ≤ 1200/1000) (squares : 4 ≤ x^2+p^2)
    (wl : 6364/10000 ≤ W) (wu : |W| ≤ Real.pi) (wb : sep l.b r.b W)
    (space : 2 * (11613/10000) + l.Y + r.Y + W ≤ Real.pi) : False := by
  rcases small_choice l r wl wu wb space with hl | hr
  · exact small_side l pl ph xl xh squares hl
  · exact small_side r pl ph xl xh squares hr

end Ring14

namespace Ring14

theorem reverseSep {a b x y : ℝ} (h : sep a b (y-x)) : sep a b (x-y) := by
  unfold sep
  rw [show x-y = -(y-x) by ring, Real.cos_neg]
  exact h

/- Fold a difference onto the shorter projective arc while keeping
the absolute cosine, so that the same separation inequality applies. -/
theorem foldedSep {a b z : ℝ} (h : sep a b z) (wide : |z| ≤ Real.pi) :
    ∃ i : ℝ, sep a b i ∧ gap |i| z := by
  rcases le_total |z| (Real.pi - |z|) with l | r
  · refine ⟨z,h,?_⟩
    unfold gap
    exact ⟨le_rfl,l⟩
  · refine ⟨Real.pi - |z|,?_,?_⟩
    · unfold sep
      rw [Real.cos_pi_sub, Real.cos_abs, abs_neg]
      exact h
    · unfold gap
      rw [abs_of_nonneg (sub_nonneg.mpr wide)]
      exact ⟨r,le_rfl⟩

theorem interiorBudget {p x b t u B J : ℝ}
    (base : gap J (B-t))
    (i0 : sep p x (u-t)) (j0 : sep b x (u-B))
    (iw : |u-t| ≤ Real.pi) (jw : |u-B| ≤ Real.pi) :
    ∃ i j : ℝ, sep p x i ∧ sep b x j ∧ J + |i| + |j| ≤ Real.pi := by
  obtain ⟨i,si,gi⟩ := foldedSep i0 iw
  obtain ⟨j,sj,gj⟩ := foldedSep j0 jw
  exact ⟨i,j,si,sj,triangle base gi gj⟩

/- Point 1 must be on the outside of the ordered block A,B,C,D.
Pick its representative v on the same side of the cut as the origin.
Then B-v and π-C+v each realize the shorter projective distance. -/
set_option maxHeartbeats 1800000 in
theorem normalizeCut {A B C D t : ℝ}
    (ha : 5190/10000 ≤ A) (hd : 5190/10000 ≤ Real.pi-D)
    (ab : 6364/10000 ≤ B-A) (bc : 6364/10000 ≤ C-B) (cd : 6364/10000 ≤ D-C)
    (ta : gap (5395/10000) (A-t)) (tb : gap (5395/10000) (B-t))
    (tc : gap (5395/10000) (C-t)) (td : gap (5395/10000) (D-t)) :
    ∃ v : ℝ, 5395/10000 ≤ A-v ∧ 5395/10000 ≤ Real.pi-D+v ∧
      gap (B-v) (B-t) ∧ gap (Real.pi-C+v) (C-t) ∧
      ∀ y : ℝ, |Real.cos (y-v)| = |Real.cos (y-t)| := by
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have side {z : ℝ} (h : gap (5395/10000) z) :
      5395/10000 ≤ z ∨ 5395/10000 ≤ -z := by
    rcases le_total 0 z with hz | hz
    · exact Or.inl (by simpa only [abs_of_nonneg hz] using h.1)
    · exact Or.inr (by simpa only [abs_of_nonpos hz] using h.1)
  have pick : ∃ v : ℝ, (v=t ∨ v=t-Real.pi) ∧
      5395/10000 ≤ A-v ∧ 5395/10000 ≤ Real.pi-D+v := by
    rcases side ta with s | s
    · exact ⟨t, Or.inl rfl, s, by linarith only [td.2,le_abs_self (D-t)]⟩
    rcases side tb with w | w
    · exfalso
      linarith only [ha,hd,s,w,bc,cd,hp]
    rcases side tc with z | z
    · exfalso
      linarith only [ha,hd,ab,w,z,cd,hp]
    rcases side td with y | y
    · exfalso
      linarith only [ha,hd,ab,bc,z,y,hp]
    · exact ⟨t-Real.pi, Or.inr rfl,
        by linarith only [ta.2, neg_le_abs (A-t)], by linarith only [y]⟩
  obtain ⟨v,q,sl,sr⟩ := pick
  have jl : B-v ≤ Real.pi-(B-v) := by linarith only [hp,sr,bc,cd]
  have jr : Real.pi-C+v ≤ Real.pi-(Real.pi-C+v) := by linarith only [hp,sl,ab,bc]
  refine ⟨v, sl, sr, ?_, ?_, ?_⟩
  · unfold gap
    rcases q with q | q
    · rw [abs_of_nonneg (by linarith only [q,sl,ab] : 0 ≤ B-t)]
      constructor <;> linarith only [q,jl]
    · rw [abs_of_nonpos (by linarith only [q,sr,bc,cd] : B-t ≤ 0)]
      constructor <;> linarith only [q,jl]
  · unfold gap
    rcases q with q | q
    · rw [abs_of_nonneg (by linarith only [q,sl,ab,bc] : 0 ≤ C-t)]
      constructor <;> linarith only [q,jr]
    · rw [abs_of_nonpos (by linarith only [q,sr,cd] : C-t ≤ 0)]
      constructor <;> linarith only [q,jr]
  · intro y
    rcases q with q | q
    · rw [q]
    · rw [q, show y-(t-Real.pi) = y-t+Real.pi by ring, Real.cos_add_pi, abs_neg]

end Ring14

open Ring14

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H2]
  intro r θ hr base ring7 hθ hdist band mid
  obtain ⟨t,ht,h6,cosEq⟩ := Ring14.rotate θ hθ
  have width (i j : Fin 14) : |t j - t i| ≤ Real.pi :=
    abs_le.mpr (by constructor <;> linarith only [(ht i).1,(ht i).2,(ht j).1,(ht j).2])
  have dist (i j : Fin 14) (h : i ≠ j) : sep (r i) (r j) (t j - t i) := by
    unfold sep
    rw [cosEq]
    rcases le_total 0 (Real.cos (θ j - θ i)) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      exact (hdist i j h).1
    · rw [abs_of_nonpos h₁]
      exact (hdist i j h).2
  have ph : r 1 ≤ 1700/1000 := mid.2.1.le
  have xh : r 0 ≤ 1200/1000 := mid.2.2
  have hsq : 4 ≤ (r 0)^2 + (r 1)^2 := by
    have h := hdist 0 1 (by decide)
    change 4 ≤ (r 0)^2 + (r 1)^2 - 2*r 0*r 1*Real.cos (θ 1 - θ 0) ∧
      4 ≤ (r 0)^2 + (r 1)^2 - 2*r 0*r 1*(-Real.cos (θ 1 - θ 0)) at h
    linarith only [h.1,h.2]
  have xp : 0 ≤ r 0 := by linarith only [base 0]
  have pp : 0 ≤ r 1 := by linarith only [base 1]
  have xl : 1053/1000 ≤ r 0 := by
    by_contra! q
    linarith only [hsq, pow_le_pow_left₀ xp q.le 2, pow_le_pow_left₀ pp ph 2]
  have pl : 1600/1000 ≤ r 1 := by
    by_contra! q
    have k := pow_lt_pow_left₀ q pp (show (2:ℕ) ≠ 0 by decide)
    linarith only [hsq, pow_le_pow_left₀ xp xh 2,k]
  have h2 : 2600/1000 ≤ r 2 := by
    by_contra! q
    have lo : 1600/1000 ≤ r 2 := pl.trans (hr (show (1:Fin 14) ≤ 2 by decide))
    have a := row_all01 (dist 0 1 (by decide)) (width 0 1) xl xh pl ph
    have b := row_low02 (dist 0 2 (by decide)) (width 0 2) xl xh lo q.le
    have c := row_low12 (dist 1 2 (by decide)) (width 1 2) pl ph lo q.le
    linarith only [triangle a b c, Real.pi_lt_d4]
  obtain ⟨f,fi,fr,fm⟩ := Ring14.sorted t 7 7 (by decide)
  obtain ⟨g,gi,gr,gm⟩ := Ring14.sorted t 4 2 (by decide)
  have fo (i) : r (f i) = 5013/1000 := ring7 (f i) (show (7:Fin 14).val ≤ (f i).val from (fr i).1)
  have edge (i) : 3581/10000 ≤ t (f i) ∧ 3581/10000 ≤ Real.pi - t (f i) := by
    have d := row_sixout (dist 6 (f i) (by have := fr i; omega)) (width 6 (f i))
      band.1 band.2.le (fo i).ge (fo i).le
    unfold gap at d
    rw [h6, sub_zero, abs_of_nonneg (ht (f i)).1] at d
    exact d
  have spaced (i j : Fin 7) (h : i < j) : 4016/10000 ≤ t (f j) - t (f i) := by
    have d := (row_out (dist (f i) (f j) (fi.ne h.ne)) (width _ _)
      (fo i).ge (fo i).le (fo j).ge (fo j).le).1
    rw [abs_of_nonneg (sub_nonneg.mpr (fm h.le))] at d
    exact d
  obtain ⟨leftE,rightE,deny⟩ := outer (fun i => t (f i)) (edge 0).1 (edge 6).2 spaced
  have gmlo (i) : 2600/1000 ≤ r (g i) :=
    h2.trans (hr (show (2:Fin 14).val ≤ (g i).val from (gr i).1))
  have gmhi (i) : r (g i) ≤ 3785/1000 :=
    (hr (show g i ≤ 6 by have := gr i; omega)).trans band.2.le
  have ends (i) : 5190/10000 ≤ t (g i) ∧ 5190/10000 ≤ Real.pi - t (g i) := by
    have d := row_midsix (dist (g i) 6 (by have := gr i; omega)) (width _ _)
      (gmlo i) (gmhi i) band.1 band.2.le
    unfold gap at d
    rw [h6, zero_sub, abs_neg, abs_of_nonneg (ht (g i)).1] at d
    exact d
  have gf (i j) : sep (r (g i)) (5013/1000) (t (f j) - t (g i)) := by
    rw [← fo j]
    exact dist _ _ (by have := gr i; have := fr j; omega)
  have bound (i) : r (g i) ≤ 3196/1000 := by
    by_contra! h
    apply deny _ (ends i).1 (ends i).2
    intro j
    exact (row_bigout (gf i j) (width _ _) h.le (gmhi i) le_rfl le_rfl).1
  have steps (i j : Fin 4) (h : i < j) : 6364/10000 ≤ t (g j) - t (g i) := by
    have d := (row_midmid (dist (g i) (g j) (gi.ne h.ne)) (width _ _)
      (gmlo i) (bound i) (gmlo j) (bound j)).1
    rw [abs_of_nonneg (sub_nonneg.mpr (gm h.le))] at d
    exact d
  have a := (ends 0).1
  have b := steps 0 1 (by decide)
  have c := steps 1 2 (by decide)
  have d := steps 2 3 (by decide)
  have e := (ends 3).2
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have one (i) := dist 1 (g i) (by have := gr i; omega)
  have arc (i) := row_onemid (one i) (width _ _) pl ph (gmlo i) (bound i)
  obtain ⟨v,sl,sr,jl,jr,shift⟩ := normalizeCut a e b c d (arc 0) (arc 1) (arc 2) (arc 3)
  have leftAx : 0 ≤ t (f 1)-t (g 0) := by
    linarith only [(edge 0).1,spaced 0 1 (by decide),hp,b,c,d,e]
  have rightAx : 0 ≤ t (g 3)-t (f 5) := by
    linarith only [(edge 6).2,spaced 5 6 (by decide),hp,a,b,c,d]
  have leftSa : sep (r 1) (r (g 0)) (t (g 0)-v) := by
    unfold sep
    rw [shift]
    exact one 0
  have rightSa : sep (r 1) (r (g 3)) (Real.pi-t (g 3)+v) := by
    unfold sep
    rw [show Real.pi-t (g 3)+v = Real.pi-(t (g 3)-v) by ring,
      Real.cos_pi_sub, abs_neg, shift]
    exact one 3
  have inner (i) := dist (g i) 0 (by have := gr i; omega)
  have s10 := dist 1 0 (by decide)
  obtain ⟨i,j,si,sj,ij⟩ := interiorBudget jl s10 (inner 1)
    (width 1 0) (width (g 1) 0)
  obtain ⟨i',j',si',sj',ij'⟩ := interiorBudget jr s10 (inner 2)
    (width 1 0) (width (g 2) 0)
  let L : Side (r 1) (r 0) := {
    a := r (g 0)
    b := r (g 1)
    S := t (g 0)-v
    T := t (g 1)-t (g 0)
    X := t (f 1)-t (g 0)
    Y := t (g 1)-t (f 2)
    al := gmlo 0
    ah := bound 0
    bl := gmlo 1
    bh := bound 1
    sl := sl
    tl := b
    xl := leftAx
    yl := by linarith only [leftE.2,a,b]
    su := by
      rw [abs_of_nonneg (by linarith only [sl] : 0 ≤ t (g 0)-v)]
      linarith only [sr,b,c,d]
    tu := width _ _
    xu := width _ _
    yu := width _ _
    road := by linarith only [spaced 1 2 (by decide)]
    sa := leftSa
    ab := dist _ _ (gi.ne (show (0:Fin 4) ≠ 1 by decide))
    ax := gf 0 1
    byOuter := reverseSep (gf 1 2)
    interior := ⟨i,j,si,sj,by linarith only [ij]⟩
  }
  let R : Side (r 1) (r 0) := {
    a := r (g 3)
    b := r (g 2)
    S := Real.pi-t (g 3)+v
    T := t (g 3)-t (g 2)
    X := t (g 3)-t (f 5)
    Y := t (f 4)-t (g 2)
    al := gmlo 3
    ah := bound 3
    bl := gmlo 2
    bh := bound 2
    sl := sr
    tl := d
    xl := rightAx
    yl := by linarith only [rightE.2,d,e]
    su := by
      rw [abs_of_nonneg (by linarith only [sr] : 0 ≤ Real.pi-t (g 3)+v)]
      linarith only [sl,b,c,d]
    tu := width _ _
    xu := width _ _
    yu := width _ _
    road := by linarith only [spaced 4 5 (by decide)]
    sa := rightSa
    ab := sep_swap (dist _ _ (gi.ne (show (2:Fin 4) ≠ 3 by decide)))
    ax := reverseSep (gf 3 5)
    byOuter := gf 2 4
    interior := ⟨i',j',si',sj',by linarith only [ij']⟩
  }
  have wb : sep L.b R.b (t (g 2)-t (g 1)) :=
    dist (g 1) (g 2) (gi.ne (show (1:Fin 4) ≠ 2 by decide))
  rcases le_total (r 1) (1647/1000) with h | h
  · apply Ring14.small L R pl h xl xh hsq c (width _ _) wb
    change 2 * (11613/10000) + (t (g 1)-t (f 2)) + (t (f 4)-t (g 2)) +
      (t (g 2)-t (g 1)) ≤ Real.pi
    linarith only [leftE.1,rightE.1]
  · apply Ring14.large L R h ph c (width _ _) wb
    · change t (g 0)-v + (t (g 1)-t (g 0)) +
        (Real.pi-t (g 3)+v + (t (g 3)-t (g 2))) + (t (g 2)-t (g 1)) = Real.pi
      ring
    · change t (g 0)-v + (t (f 1)-t (g 0)) +
        (Real.pi-t (g 3)+v + (t (g 3)-t (f 5))) + 4 * (4016/10000) ≤ Real.pi
      linarith only [spaced 1 2 (by decide),spaced 2 3 (by decide),
        spaced 3 4 (by decide),spaced 4 5 (by decide)]
