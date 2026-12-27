import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# Angular obstruction in the first low-second-radius chart

Credit: @yi908478-oss with OpenAI ChatGPT and Codex.
Use the projective circle of length π, cut at the direction of label 6.
Four interior points must occupy the spaces between two inner points and
the outer ring. The second and third sorted middle directions then give
incompatible bounds on the direction of label 0. All 16 angular estimates
follow from the same sine inequality and rational rectangle tests.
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
theorem row_low01 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1485/1000) (s : 1414/1000 ≤ b) (t : b ≤ 1550/1000) :
    gap (14360/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_low02 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1485/1000) (s : 1414/1000 ≤ b) (t : b ≤ 2600/1000) :
    gap (8450/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_low12 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1414/1000 ≤ a) (v : a ≤ 1550/1000) (s : 1414/1000 ≤ b) (t : b ≤ 2600/1000) :
    gap (8660/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_all01 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1550/1000) (s : 1414/1000 ≤ b) (t : b ≤ 1550/1000) :
    gap (14010/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_high02 {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1485/1000 ≤ a) (v : a ≤ 1550/1000) (s : 1485/1000 ≤ b) (t : b ≤ 2600/1000) :
    gap (8720/10000) x := by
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
    (u : 3200/1000 ≤ a) (v : a ≤ 3785/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (2110/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_midmid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 2600/1000 ≤ a) (v : a ≤ 3200/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (6356/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_onemid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1414/1000 ≤ a) (v : a ≤ 1550/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (4260/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_zeromid {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1550/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3200/1000) :
    gap (2480/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_nearout {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3075/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1200/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_nearzero {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1550/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3075/1000) :
    gap (4320/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_farout {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 3165/1000 ≤ a) (v : a ≤ 3200/1000) (s : 5013/1000 ≤ b) (t : b ≤ 5013/1000) :
    gap (1910/10000) x := by
  refine sep_gap h hx u v s t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sqdist, lower]

set_option maxHeartbeats 1600000 in
theorem row_farzero {a b x : ℝ} (h : sep a b x) (hx : |x| ≤ Real.pi)
    (u : 1263/1000 ≤ a) (v : a ≤ 1550/1000) (s : 2600/1000 ≤ b) (t : b ≤ 3165/1000) :
    gap (3100/10000) x := by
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

/-- The larger inner point is forced to an end of the interval. The smaller
inner point must therefore lie between the second and third middle angles. -/
theorem middle {A B C D u v : ℝ}
    (ha : 5190/10000 ≤ A) (hab : 6356/10000 ≤ B - A)
    (hbc : 6356/10000 ≤ C - B) (hcd : 6356/10000 ≤ D - C)
    (hd : 5190/10000 ≤ Real.pi - D)
    (hu : 0 ≤ u ∧ u ≤ Real.pi) (hv : 0 ≤ v ∧ v ≤ Real.pi)
    (huv : 14010/10000 ≤ |v-u| ∧ 14010/10000 ≤ Real.pi - |v-u|)
    (hub : 2480/10000 ≤ |B-u|) (huc : 2480/10000 ≤ |C-u|)
    (hva : 4260/10000 ≤ |A-v|) (hvb : 4260/10000 ≤ |B-v|)
    (hvc : 4260/10000 ≤ |C-v|) (hvd : 4260/10000 ≤ |D-v|) :
    B ≤ u ∧ u ≤ C := by
  have hp : Real.pi < 31416/10000 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have side {x r : ℝ} (h : r ≤ |x|) : r ≤ x ∨ r ≤ -x := by
    rcases le_total 0 x with hx | hx
    · exact Or.inl (by rwa [abs_of_nonneg hx] at h)
    · exact Or.inr (by rwa [abs_of_nonpos hx] at h)
  have ends : v ≤ 2908/10000 ∨ Real.pi - v ≤ 2908/10000 := by
    rcases side hva with h₁ | h₁
    · left
      linarith only [hp, h₁, hab, hbc, hcd, hd]
    rcases side hvb with h₂ | h₂
    · exfalso
      linarith only [hp, ha, h₁, h₂, hbc, hcd, hd]
    rcases side hvc with h₃ | h₃
    · exfalso
      linarith only [hp, ha, hab, h₂, h₃, hcd, hd]
    rcases side hvd with h₄ | h₄
    · exfalso
      linarith only [hp, ha, hab, hbc, h₃, h₄, hd]
    · right
      linarith only [hp, ha, hab, hbc, hcd, h₄]
  have upper : |v-u| ≤ Real.pi - 14010/10000 := by linarith only [huv.2]
  obtain ⟨hn, hpos⟩ := abs_le.mp upper
  have inner : 11102/10000 ≤ u ∧ 11102/10000 ≤ Real.pi - u := by
    rcases ends with h | h <;> rcases side huv.1 with h' | h'
    · exfalso
      linarith only [h, h', hu.1]
    · constructor <;> linarith only [h, h', hv.1, hn]
    · constructor <;> linarith only [h, h', hv.2, hpos]
    · exfalso
      linarith only [h, h', hu.2]
  constructor
  · rcases side hub with h | h
    · linarith only [hp, h, inner.1, hbc, hcd, hd]
    · linarith only [h]
  · rcases side huc with h | h
    · linarith only [h]
    · linarith only [hp, h, inner.2, ha, hab, hbc]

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

theorem inner {a b c u v w : ℝ}
    (lo : 1263/1000 ≤ a) (ab : a ≤ b)
    (hb : 1414/1000 ≤ b) (bb : b ≤ 1550/1000) (bc : b ≤ c)
    (s : sep a b (v-u)) (t : sep a c (w-u)) (z : sep b c (w-v))
    (p : |v-u| ≤ Real.pi) (q : |w-u| ≤ Real.pi) (r : |w-v| ≤ Real.pi) :
    2600/1000 ≤ c := by
  by_contra! h
  rcases le_total a (1485/1000) with ha|ha
  · have h1 := row_low01 s p lo ha hb bb
    have h2 := row_low02 t q lo ha (hb.trans bc) h.le
    have h3 := row_low12 z r hb bb (hb.trans bc) h.le
    linarith only [triangle h1 h2 h3,Real.pi_lt_d4]
  · have h1 := row_all01 s p lo (ab.trans bb) hb bb
    have h2 := row_high02 t q ha (ab.trans bb) (ha.trans (ab.trans bc)) h.le
    have h3 := row_high02 z r (ha.trans ab) bb (ha.trans (ab.trans bc)) h.le
    linarith only [triangle h1 h2 h3,Real.pi_lt_d4]

theorem enter {a r B E u : ℝ}
    (l : 11546/10000 ≤ B) (h : B ≤ 13514/10000)
    (e : 11613/10000 ≤ E ∧ E ≤ 11771/10000) (bu : B ≤ u)
    (al : 1263/1000 ≤ a) (ah : a ≤ 1550/1000)
    (rl : 2600/1000 ≤ r) (rh : r ≤ 3200/1000)
    (s : sep r (5013/1000) (E-B)) (t : sep a r (B-u))
    (q : |E-B| ≤ Real.pi) (p : |B-u| ≤ Real.pi) : 15708/10000 < u := by
  rcases le_total B (12800/10000) with hB|hB
  · have hb : r ≤ 3075/1000 := by
      by_contra! hg
      have he := (row_nearout s q hg.le rh le_rfl le_rfl).1
      have dist : |E-B| < 1200/10000 :=
        abs_lt.mpr (by constructor <;> linarith only [e.1,e.2,l,hB])
      exact dist.not_ge he
    have d := (row_nearzero t p al ah rl hb).1
    rw [abs_of_nonpos (sub_nonpos.mpr bu)] at d
    linarith only [l,d]
  · have hb : r ≤ 3165/1000 := by
      by_contra! hg
      have he := (row_farout s q hg.le rh le_rfl le_rfl).1
      have dist : |E-B| < 1910/10000 :=
        abs_lt.mpr (by constructor <;> linarith only [e.1,e.2,h,hB])
      exact dist.not_ge he
    have d := (row_farzero t p al ah rl hb).1
    rw [abs_of_nonpos (sub_nonpos.mpr bu)] at d
    linarith only [hB,d]

end Ring14

namespace Ring14

theorem reflected {a b x y : ℝ} (h : sep a b (y-x)) :
    sep a b (Real.pi - y - (Real.pi - x)) := by
  unfold sep
  rw [show Real.pi - y - (Real.pi - x) = -(y-x) by ring, Real.cos_neg]
  exact h

theorem mirror {x y : ℝ} (h : |y-x| ≤ Real.pi) :
    |Real.pi - y - (Real.pi - x)| ≤ Real.pi := by
  rw [show Real.pi - y - (Real.pi - x) = -(y-x) by ring, abs_neg]
  exact h

end Ring14

open Ring14

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1.H1]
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
  have hi : r 0 ≤ 1550/1000 := h01.trans low
  have hsq : 4 ≤ (r 0)^2 + (r 1)^2 := by
    have h := hdist 0 1 (by decide)
    change 4 ≤ (r 0)^2 + (r 1)^2 - 2*r 0*r 1*Real.cos (θ 1 - θ 0) ∧
      4 ≤ (r 0)^2 + (r 1)^2 - 2*r 0*r 1*(-Real.cos (θ 1 - θ 0)) at h
    linarith only [h.1,h.2]
  have hlo : 1263/1000 ≤ r 0 := by
    by_contra! q
    nlinarith only [hsq, pow_le_pow_left₀ (by linarith only [base 0] : 0 ≤ r 0) q.le 2,
      pow_le_pow_left₀ (by linarith only [base 1] : 0 ≤ r 1) low 2]
  have h1 : 1414/1000 ≤ r 1 := by
    by_contra! q
    nlinarith only [hsq, pow_le_pow_left₀ (by linarith only [base 0] : 0 ≤ r 0) (h01.trans q.le) 2,
      pow_le_pow_left₀ (by linarith only [base 1] : 0 ≤ r 1) q.le 2]
  have h2 := Ring14.inner hlo h01 h1 low (hr (show (1:Fin 14) ≤ 2 by decide))
    (dist 0 1 (by decide)) (dist 0 2 (by decide)) (dist 1 2 (by decide))
    (width 0 1) (width 0 2) (width 1 2)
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
  have bound (i) : r (g i) ≤ 3200/1000 := by
    by_contra! h
    apply deny _ (ends i).1 (ends i).2
    intro j
    exact (row_bigout (gf i j) (width _ _) h.le (gmhi i) le_rfl le_rfl).1
  have steps (i j : Fin 4) (h : i < j) : 6356/10000 ≤ t (g j) - t (g i) := by
    have d := (row_midmid (dist (g i) (g j) (gi.ne h.ne)) (width _ _)
      (gmlo i) (bound i) (gmlo j) (bound j)).1
    rw [abs_of_nonneg (sub_nonneg.mpr (gm h.le))] at d
    exact d
  have a := (ends 0).1
  have b := steps 0 1 (by decide)
  have c := steps 1 2 (by decide)
  have d := steps 2 3 (by decide)
  have e := (ends 3).2
  have sep0 (i) := dist 0 (g i) (by have := gr i; omega)
  have z (i) := (row_zeromid (sep0 i) (width _ _) hlo hi (gmlo i) (bound i)).1
  have o (i) := (row_onemid (dist 1 (g i) (by have := gr i; omega)) (width _ _)
    h1 low (gmlo i) (bound i)).1
  have j := row_all01 (dist 0 1 (by decide)) (width _ _) hlo hi h1 low
  obtain ⟨lu,ru⟩ := middle a b c d e (ht 0) (ht 1) j (z 1) (z 2) (o 0) (o 1) (o 2) (o 3)
  have hp := Real.pi_lt_d4
  have L := enter (B := t (g 1)) (u := t 0) (by linarith only [a,b]) (by linarith only [hp,c,d,e])
    leftE lu hlo hi (gmlo 1) (bound 1) (gf 1 2) (sep0 1) (width _ _) (width _ _)
  have R := enter (B := Real.pi - t (g 2)) (u := Real.pi - t 0)
    (by linarith only [d,e]) (by linarith only [hp,a,b,c])
    rightE (by linarith only [ru]) hlo hi (gmlo 2) (bound 2)
    (reflected (gf 2 4)) (reflected (sep0 2))
    (mirror (width _ _)) (mirror (width _ _))
  linarith only [L,R,hp]
