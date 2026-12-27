import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# An angular obstruction when the second radius is at least 1.70

Credit: @yi908478-oss with OpenAI ChatGPT and Codex.
Cut the projective circle at direction 6. Point 1 must be outside
the four middle directions. From its side, four successive estimates
using the second outer direction bound the first middle radius.
The third and fifth outer directions then bound the next two radii.
The resulting five gaps require a total angle of at least 3.147.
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
    (u : 3200/1000 ≤ a) (v : a ≤ 3785/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (2110/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_midmid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1990/1000 ≤ a) (v : a ≤ 3200/1000) (s : 1990/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (6356/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_tri199 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1000/1000 ≤ a) (v : a ≤ 1990/1000) (s : 1000/1000 ≤ b) (t : b ≤ 1990/1000) :
    gap (10520/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_six199 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1990/1000 ≤ a) (v : a ≤ 3200/1000) (s : 3740/1000 ≤ b) (t : b ≤ 3785/1000) :
    gap (3220/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_one187 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1870/1000 ≤ a) (v : a ≤ 3200/1000) (s : 1990/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (6200/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_tri187 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1000/1000 ≤ a) (v : a ≤ 1870/1000) (s : 1000/1000 ≤ b) (t : b ≤ 1870/1000) :
    gap (11270/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_tri220 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1000/1000 ≤ a) (v : a ≤ 1870/1000) (s : 1000/1000 ≤ b) (t : b ≤ 2200/1000) :
    gap (10140/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_six220 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2200/1000 ≤ a) (v : a ≤ 3200/1000) (s : 3740/1000 ≤ b) (t : b ≤ 3785/1000) :
    gap (4250/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_one170 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (5750/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_end300 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3000/1000) :
    gap (6850/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_six300 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3000/1000 ≤ a) (v : a ≤ 3200/1000) (s : 3740/1000 ≤ b) (t : b ≤ 3785/1000) :
    gap (5520/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3180 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3180/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (2006/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_push3180 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3180/1000) :
    gap (5868/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3160 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3160/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1890/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_push3160 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3160/1000) :
    gap (5983/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3141 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3141/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1774/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_push3141 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3141/1000) :
    gap (6093/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3126 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3126/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1670/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_push3126 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1700/1000 ≤ a) (v : a ≤ 1870/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3126/1000) :
    gap (6180/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3115 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3115/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1590/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_cap3090 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3090/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1390/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_finalBC {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2200/1000 ≤ a) (v : a ≤ 3126/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3115/1000) :
    gap (6520/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_finalCD {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2200/1000 ≤ a) (v : a ≤ 3115/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3090/1000) :
    gap (6560/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_finalDE {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2200/1000 ≤ a) (v : a ≤ 3090/1000) (s : 2200/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (6460/10000) x := by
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
      (∀ i, 2110/10000 ≤ |f i - x|) → False := by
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

theorem origin {x v : ℝ} (hx : 0 ≤ x) (h : gap v (0-x)) :
    v ≤ x ∧ v ≤ Real.pi - x := by
  unfold gap at h
  rw [zero_sub, abs_neg, abs_of_nonneg hx] at h
  exact h

/- Every interior slot is too short for point A. Its two adjacent
gaps in the cyclic order therefore meet the endpoints B and E. -/
set_option maxHeartbeats 1000000 in
theorem outside {A B C D E u v : ℝ}
    (budget : 31416/10000 < 2*u + 2*(6356/10000) + 2*v)
    (bl : u ≤ B) (eh : u ≤ Real.pi - E)
    (bc : 6356/10000 ≤ C-B) (cd : 6356/10000 ≤ D-C) (de : 6356/10000 ≤ E-D)
    (ab : gap v (B-A)) (ac : gap v (C-A)) (ad : gap v (D-A)) (ae : gap v (E-A)) :
    (v ≤ B-A ∧ v ≤ Real.pi-E+A) ∨ (v ≤ A-E ∧ v ≤ Real.pi-A+B) := by
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have side {x : ℝ} (h : gap v x) : v ≤ x ∨ v ≤ -x := by
    rcases le_total 0 x with hx | hx
    · exact Or.inl (by simpa only [abs_of_nonneg hx] using h.1)
    · exact Or.inr (by simpa only [abs_of_nonpos hx] using h.1)
  rcases side ab with p | p
  · exact Or.inl ⟨p, by linarith only [ae.2, le_abs_self (E-A)]⟩
  rcases side ac with q | q
  · exfalso
    linarith only [hp,budget,bl,eh,p,q,cd,de]
  rcases side ad with s | s
  · exfalso
    linarith only [hp,budget,bl,eh,bc,q,s,de]
  rcases side ae with t | t
  · exfalso
    linarith only [hp,budget,bl,eh,bc,cd,s,t]
  · exact Or.inr ⟨by linarith only [t], by linarith only [ab.2, neg_le_abs (B-A)]⟩

end Ring14

namespace Ring14

/- Each improvement of B-A places B closer to the second outer point.
This gives a smaller upper bound on the common radius b, which in
turn improves B-A. All four passes keep the same directions. -/
set_option maxHeartbeats 1500000 in
theorem cascade {a b A B X : ℝ}
    (al : 1700/1000 ≤ a) (ah : a ≤ 1870/1000)
    (bl : 2200/1000 ≤ b) (bh : b ≤ 3200/1000)
    (az : 0 ≤ A) (ab : 5750/10000 ≤ B-A) (small : B ≤ 6828/10000)
    (x : 7597/10000 ≤ X ∧ X ≤ 7755/10000)
    (sab : sep a b (B-A)) (sbx : sep b (5013/1000) (X-B)) :
    b ≤ 3126/1000 ∧ 6180/10000 ≤ B-A := by
  have pos : 0 ≤ B-A := by linarith only [ab]
  have sepX : 0 ≤ X-B := by linarith only [x.1,small]
  have wab : |B-A| ≤ Real.pi := by
    rw [abs_of_nonneg pos]
    linarith only [small,az,Real.pi_gt_three]
  have wbx : |X-B| ≤ Real.pi := by
    rw [abs_of_nonneg sepX]
    linarith only [x.2,az,ab,Real.pi_gt_three]
  have b3180 : b ≤ 3180/1000 := by
    by_contra! big
    have u := (row_cap3180 sbx wbx big.le bh le_rfl le_rfl).1
    rw [abs_of_nonneg sepX] at u
    linarith only [u,az,ab,x.2]
  have g3180 : 5868/10000 ≤ B-A := by
    have u := (row_push3180 sab wab al ah bl b3180).1
    rw [abs_of_nonneg pos] at u
    exact u
  have b3160 : b ≤ 3160/1000 := by
    by_contra! big
    have u := (row_cap3160 sbx wbx big.le bh le_rfl le_rfl).1
    rw [abs_of_nonneg sepX] at u
    linarith only [u,az,g3180,x.2]
  have g3160 : 5983/10000 ≤ B-A := by
    have u := (row_push3160 sab wab al ah bl b3160).1
    rw [abs_of_nonneg pos] at u
    exact u
  have b3141 : b ≤ 3141/1000 := by
    by_contra! big
    have u := (row_cap3141 sbx wbx big.le bh le_rfl le_rfl).1
    rw [abs_of_nonneg sepX] at u
    linarith only [u,az,g3160,x.2]
  have g3141 : 6093/10000 ≤ B-A := by
    have u := (row_push3141 sab wab al ah bl b3141).1
    rw [abs_of_nonneg pos] at u
    exact u
  have b3126 : b ≤ 3126/1000 := by
    by_contra! big
    have u := (row_cap3126 sbx wbx big.le bh le_rfl le_rfl).1
    rw [abs_of_nonneg sepX] at u
    linarith only [u,az,g3141,x.2]
  have g3126 : 6180/10000 ≤ B-A := by
    have u := (row_push3126 sab wab al ah bl b3126).1
    rw [abs_of_nonneg pos] at u
    exact u
  exact ⟨b3126,g3126⟩

end Ring14

namespace Ring14

/- Angles increase from A to E. X,Y,Z are the second, third and fifth
outer directions in the same order. The first four constraints place B
to the left of X. The other two interior directions C and D are close
to Y and Z, respectively, which bounds both of their radii. -/
set_option maxHeartbeats 1800000 in
theorem window {a b c d e A B C D E X Y Z : ℝ}
    (al : 1700/1000 ≤ a) (ah : a ≤ 1870/1000)
    (bl : 2200/1000 ≤ b) (bh : b ≤ 3200/1000)
    (cl : 2200/1000 ≤ c) (ch : c ≤ 3200/1000)
    (dl : 2200/1000 ≤ d) (dh : d ≤ 3200/1000)
    (el : 2200/1000 ≤ e) (eh : e ≤ 3200/1000)
    (az : 0 ≤ A) (ez : 5520/10000 ≤ Real.pi-E)
    (ab : 5750/10000 ≤ B-A) (ea : 5750/10000 ≤ Real.pi-E+A)
    (bc : 6356/10000 ≤ C-B) (cd : 6356/10000 ≤ D-C) (de : 6356/10000 ≤ E-D)
    (x : 7597/10000 ≤ X ∧ X ≤ 7755/10000)
    (y : 11613/10000 ≤ Y ∧ Y ≤ 11771/10000)
    (z : 11613/10000 ≤ Real.pi-Z ∧ Real.pi-Z ≤ 11771/10000)
    (sab : sep a b (B-A)) (sbc : sep b c (C-B))
    (scd : sep c d (D-C)) (sde : sep d e (E-D))
    (sbx : sep b (5013/1000) (X-B)) (scy : sep c (5013/1000) (Y-C))
    (sdz : sep d (5013/1000) (Z-D)) : False := by
  have hp := Real.pi_lt_d4
  have small : B ≤ 6828/10000 := by linarith only [hp,ez,bc,cd,de]
  obtain ⟨hB,hAB⟩ := cascade al ah bl bh az ab small x sab sbx
  have hC : c ≤ 3115/1000 := by
    by_contra! hc
    have near : |Y-C| < 1590/10000 := by
      apply abs_lt.mpr
      constructor <;> linarith only [y.1,y.2,az,ab,bc,cd,de,hp,ez]
    have w : |Y-C| ≤ Real.pi := by linarith only [near, Real.pi_gt_three]
    exact near.not_ge (row_cap3115 scy w hc.le ch le_rfl le_rfl).1
  have hD : d ≤ 3090/1000 := by
    by_contra! hd
    have near : |Z-D| < 1390/10000 := by
      apply abs_lt.mpr
      constructor <;> linarith only [z.1,z.2,az,ab,bc,cd,de,hp,ez]
    have w : |Z-D| ≤ Real.pi := by linarith only [near, Real.pi_gt_three]
    exact near.not_ge (row_cap3090 sdz w hd.le dh le_rfl le_rfl).1
  have wbc : |C-B| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith only [ab,bc,cd,de,az,ez,Real.pi_gt_three]
  have wcd : |D-C| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith only [ab,bc,cd,de,az,ez,Real.pi_gt_three]
  have wde : |E-D| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith only [ab,bc,cd,de,az,ez,Real.pi_gt_three]
  have hBC := (row_finalBC sbc wbc bl hB cl hC).1
  have hCD := (row_finalCD scd wcd cl hC dl hD).1
  have hDE := (row_finalDE sde wde dl hD el eh).1
  rw [abs_of_nonneg (by linarith only [bc] : 0 ≤ C-B)] at hBC
  rw [abs_of_nonneg (by linarith only [cd] : 0 ≤ D-C)] at hCD
  rw [abs_of_nonneg (by linarith only [de] : 0 ≤ E-D)] at hDE
  linarith only [hAB,hBC,hCD,hDE,ea,hp]

end Ring14

namespace Ring14

theorem reflected {a b x y : ℝ} (h : sep a b (y-x)) :
    sep a b (Real.pi - y - (Real.pi - x)) := by
  unfold sep
  rw [show Real.pi - y - (Real.pi - x) = -(y-x) by ring, Real.cos_neg]
  exact h

end Ring14

open Ring14

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H4]
  intro r θ hr base ring7 hθ hdist band low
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
  have h01 : r 0 ≤ r 1 := hr (by decide)

  have unit (i : Fin 14) : 1000/1000 ≤ r i := by linarith only [base i]
  have h2 : 1990/1000 ≤ r 2 := by
    by_contra! h
    have h1 : r 1 ≤ 1990/1000 := (hr (show (1:Fin 14) ≤ 2 by decide)).trans h.le
    have h0 := h01.trans h1
    have a := row_tri199 (dist 0 1 (by decide)) (width 0 1) (unit 0) h0 (unit 1) h1
    have b := row_tri199 (dist 0 2 (by decide)) (width 0 2) (unit 0) h0 (unit 2) h.le
    have c := row_tri199 (dist 1 2 (by decide)) (width 1 2) (unit 1) h1 (unit 2) h.le
    linarith only [triangle a b c,Real.pi_lt_d4]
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
  have hp := Real.pi_lt_d4
  have lx : 7597/10000 ≤ t (f 1) ∧ t (f 1) ≤ 7755/10000 := by
    constructor
    · linarith only [(edge 0).1,spaced 0 1 (by decide)]
    · linarith only [leftE.2,spaced 1 2 (by decide)]
  have rx : 7597/10000 ≤ Real.pi - t (f 5) ∧ Real.pi - t (f 5) ≤ 7755/10000 := by
    constructor
    · linarith only [(edge 6).2,spaced 5 6 (by decide)]
    · linarith only [rightE.2,spaced 4 5 (by decide)]
  have gmhi (i) : r (g i) ≤ 3785/1000 :=
    (hr (show g i ≤ 6 by have := gr i; omega)).trans band.2.le
  have gf (i j) : sep (r (g i)) (5013/1000) (t (f j) - t (g i)) := by
    rw [← fo j]
    exact dist _ _ (by have := gr i; have := fr j; omega)
  have s6 (i) : sep (r (g i)) (r 6) (0-t (g i)) := by
    rw [← h6]
    exact dist (g i) 6 (by have := gr i; omega)
  have w6 (i) : |0-t (g i)| ≤ Real.pi := by
    rw [← h6]
    exact width (g i) 6
  have bound (i) : r (g i) ≤ 3200/1000 := by
    by_contra! h
    have l : 2600/1000 ≤ r (g i) := by linarith only [h]
    have s := origin (ht (g i)).1 (row_midsix (s6 i) (w6 i) l (gmhi i) band.1 band.2.le)
    apply deny _ s.1 s.2
    intro j
    exact (row_bigout (gf i j) (width _ _) h.le (gmhi i) le_rfl le_rfl).1
  have gmlo (i) : 1990/1000 ≤ r (g i) :=
    h2.trans (hr (show (2:Fin 14).val ≤ (g i).val from (gr i).1))
  have ss (i j : Fin 4) (h : i ≠ j) := dist (g i) (g j) (gi.ne h)
  have steps (i j : Fin 4) (h : i < j) : 6356/10000 ≤ t (g j) - t (g i) := by
    have s := (row_midmid (ss i j h.ne) (width _ _)
      (gmlo i) (bound i) (gmlo j) (bound j)).1
    rw [abs_of_nonneg (sub_nonneg.mpr (gm h.le))] at s
    exact s
  have bc := steps 0 1 (by decide)
  have cd := steps 1 2 (by decide)
  have de := steps 2 3 (by decide)
  have s1 (i) := dist 1 (g i) (by have := gr i; omega)
  have hi : r 1 ≤ 1870/1000 := by
    by_contra! h
    have hi' : r 1 ≤ 3200/1000 :=
      (hr (show 1 ≤ g 0 by have := gr 0; omega)).trans (bound 0)
    have ends (i) := origin (ht (g i)).1
      (row_six199 (s6 i) (w6 i) (gmlo i) (bound i) band.1 band.2.le)
    have o (i) := row_one187 (s1 i) (width _ _) h.le hi' (gmlo i) (bound i)
    have hside := outside (u := 3220/10000) (v := 6200/10000) (by norm_num)
      (ends 0).1 (ends 3).2 bc cd de (o 0) (o 1) (o 2) (o 3)
    rcases hside with ⟨p,q⟩ | ⟨p,q⟩ <;> linarith only [bc,cd,de,p,q,hp]
  have h22 : 2200/1000 ≤ r 2 := by
    by_contra! h
    have e := row_tri187 (dist 0 1 (by decide)) (width 0 1) (unit 0)
      (h01.trans hi) (unit 1) hi
    have f' := row_tri220 (dist 0 2 (by decide)) (width 0 2) (unit 0)
      (h01.trans hi) (unit 2) h.le
    have g' := row_tri220 (dist 1 2 (by decide)) (width 1 2) (unit 1) hi (unit 2) h.le
    linarith only [triangle e f' g',hp]
  have lo (i) : 2200/1000 ≤ r (g i) :=
    h22.trans (hr (show (2:Fin 14).val ≤ (g i).val from (gr i).1))
  have ends (i) := origin (ht (g i)).1
    (row_six220 (s6 i) (w6 i) (lo i) (bound i) band.1 band.2.le)
  have o (i) := row_one170 (s1 i) (width _ _) low hi (lo i) (bound i)
  have hside := outside (u := 4250/10000) (v := 5750/10000) (by norm_num)
    (ends 0).1 (ends 3).2 bc cd de (o 0) (o 1) (o 2) (o 3)
  have far (i : Fin 4) (h : 3000/1000 ≤ r (g i)) :=
    origin (ht (g i)).1 (row_six300 (s6 i) (w6 i) h (bound i) band.1 band.2.le)
  rcases hside with ⟨ab,ea⟩ | ⟨ae,ba⟩
  · have el : 3000/1000 ≤ r (g 3) := by
      by_contra! h
      have m := (row_end300 (s1 3) (width _ _) low hi (lo 3) h.le).2
      linarith only [m,le_abs_self (t (g 3)-t 1),ab,bc,cd,de,hp]
    exact Ring14.window (A := t 1) (B := t (g 0)) (C := t (g 1))
      (D := t (g 2)) (E := t (g 3)) (X := t (f 1)) (Y := t (f 2)) (Z := t (f 4))
      low hi (lo 0) (bound 0) (lo 1) (bound 1) (lo 2) (bound 2) (lo 3) (bound 3)
      (ht 1).1 (far 3 el).2 ab ea bc cd de lx leftE rightE
      (s1 0) (ss 0 1 (by decide)) (ss 1 2 (by decide)) (ss 2 3 (by decide))
      (gf 0 1) (gf 1 2) (gf 2 4)
  · have bl : 3000/1000 ≤ r (g 0) := by
      by_contra! h
      have m := (row_end300 (s1 0) (width _ _) low hi (lo 0) h.le).2
      linarith only [m,neg_le_abs (t (g 0)-t 1),ae,bc,cd,de,hp]
    exact Ring14.window (A := Real.pi-t 1) (B := Real.pi-t (g 3))
      (C := Real.pi-t (g 2)) (D := Real.pi-t (g 1)) (E := Real.pi-t (g 0))
      (X := Real.pi-t (f 5)) (Y := Real.pi-t (f 4)) (Z := Real.pi-t (f 2))
      low hi (lo 3) (bound 3) (lo 2) (bound 2) (lo 1) (bound 1) (lo 0) (bound 0)
      (sub_nonneg.mpr (ht 1).2) (by linarith only [(far 0 bl).1])
      (by linarith only [ae]) (by linarith only [ba]) (by linarith only [de])
      (by linarith only [cd]) (by linarith only [bc]) rx rightE
      (by rw [sub_sub_cancel]; exact leftE)
      (reflected (s1 3)) (reflected (ss 3 2 (by decide))) (reflected (ss 2 1 (by decide)))
      (reflected (ss 1 0 (by decide))) (reflected (gf 3 5)) (reflected (gf 2 4))
      (reflected (gf 1 2))
