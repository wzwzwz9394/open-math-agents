import OMAReductions.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1

-- Step arxiv-2606.27606.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2606.27606.R1.H3.R1.H2.R1.H2.R1
-- Source: https://arxiv.org/pdf/2606.27606#page=7
-- Credit: @flash631

/-!
The pair estimate uses the unused product y i * y j - P i j, which is
nonnegative by hypothesis. It gives a lower bound for total payments by an
energy with entries corr i j = sqrt (min i j / max i j).

Append the points in increasing order. Correlations through the last point
multiply, so just one endpoint sum is needed to complete a square at each
stage. The total penalty is at most a quarter of the log of the ratio of
extreme indices. Restrict the energy to T and use log 54 ≤ 4.
-/

section

namespace SpanCertificate

lemma pair_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^3 ≤ y^3) : x ≤ y := by
  apply (Real.rpow_le_rpow_iff hx hy (show (0 : ℝ) < 3 by norm_num)).mp
  simpa only [Real.rpow_ofNat] using h

lemma pair_upper_plus (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1+t)^(-(5/3 : ℝ)) ≤ 1/(1+5*t/3+4*t^2/9) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+t), ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply pair_cube_le (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+t),
    show (5/3:ℝ) * (↑(3:ℕ):ℝ) = 5 by norm_num, Real.rpow_ofNat]
  have he : t^6 ≤ t^4 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  nlinarith only [he, sq_nonneg t, pow_nonneg ht.le 3, pow_nonneg ht.le 4, pow_nonneg ht.le 5]

lemma pair_upper_minus (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1-t)^(4/3:ℝ) ≤ (1-t)*(1-t/3-t^2/9) := by
  have hm := sub_nonneg.mpr ht1
  rw [show (4/3:ℝ) = 1+1/3 by norm_num,
    Real.rpow_add_of_nonneg hm (by norm_num) (by norm_num), Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hm
  have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le hm]
  apply pair_cube_le (by positivity) (by linarith)
  rw [← Real.rpow_mul_natCast hm, show (1/3:ℝ) * (↑(3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  nlinarith only [mul_nonneg (pow_nonneg ht.le 3) (sub_nonneg.mpr ht2),
    mul_nonneg (pow_nonneg ht.le 4) (sub_nonneg.mpr ht2), pow_nonneg ht.le 3]

noncomputable def pairA (t : ℝ) : ℝ :=
  (243+198*t+9*t^2-23*t^3-4*t^4)/(18*(t+3)*(4*t+3))

noncomputable def pairB (t : ℝ) : ℝ := (2*t^2+3*t)/(3*(1+t))

lemma pairA_bounds (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    5/6 ≤ pairA t ∧ pairA t ≤ (2 - (1+t)^(-(5/3 : ℝ)) - (1-t)^(4/3 : ℝ)) / (2*t) := by
  constructor
  · rw [pairA, le_div_iff₀ (by positivity)]
    have h : 0 ≤ 3 + (1-t)*(105+78*t+27*t^2+4*t^3) := by
      have : 0 ≤ 1-t := sub_nonneg.mpr ht1
      positivity
    linarith only [h]
  · have he : pairA t = (2-1/(1+5*t/3+4*t^2/9)-(1-t)*(1-t/3-t^2/9))/(2*t) := by
      unfold pairA
      field_simp
      ring
    rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [pair_upper_plus t ht ht1, pair_upper_minus t ht ht1]

lemma pairB_bounds (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    5/6 * t ≤ pairB t ∧ pairB t ≤ t * (1 - (t / (1 + t))^(5/3 : ℝ)/2) := by
  constructor
  · rw [pairB, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  · have he : pairB t = t-t^2/(3*(1+t)) := by
      unfold pairB
      field_simp
      ring
    rw [he]
    have hl := (OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.kernel_ratio_lower t ht ht1).2.1
    linarith only [hl]

-- A power-basis certificate obtained from two cumulative sums of the coefficients.
noncomputable def pairPoly (s : ℝ) : ℝ :=
  (1-s)^2 * (13122 + 11664*s + 31509*s^2 + 35802*s^3 + 10611*s^4 +
    s^5*(52767+6201*(1-s)) + 90522*s^7 + 54909*s^8) +
  (1-s) * (135432*s^9 + 6545*s^10 + 36173*s^11 + 17117*s^12 + 17405*s^13 +
    15700*s^14 + 15124*s^15 + 15100*s^16 + 15100*s^17) + 15084*s^18

set_option maxHeartbeats 1000000 in
lemma pair_square (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (3/2+s-pairA (s^2)-pairB (s^2))^2 ≤ pairA (s^2)*pairB (s^2) := by
  have hp : 0 ≤ pairPoly s := by
    have h := sub_nonneg.mpr hs1
    unfold pairPoly
    positivity
  have he : pairA (s^2)*pairB (s^2) - (3/2+s-pairA (s^2)-pairB (s^2))^2 =
      s^2 * pairPoly s / (324*(1+s^2)^2*(s^2+3)^2*(4*s^2+3)^2) := by
    unfold pairA pairB pairPoly
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

lemma ratio_compare (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let K := (2 - (1+t)^(-(5/3 : ℝ)) - (1-t)^(4/3 : ℝ)) / (2*t)
    let L := t * (1 - (t / (1 + t))^(5/3 : ℝ)/2)
    5/6 ≤ K ∧ 5/6 * t ≤ L ∧ 3/2 + Real.sqrt t ≤ K + L + Real.sqrt (K*L) := by
  dsimp only
  obtain ⟨ha,hK⟩ := pairA_bounds t ht ht1
  obtain ⟨hb,hL⟩ := pairB_bounds t ht ht1
  refine ⟨ha.trans hK, hb.trans hL, ?_⟩
  have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  have hp := pair_square _ (Real.sqrt_nonneg _) hs
  rw [Real.sq_sqrt ht.le] at hp
  have hroot := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq_eq_abs] at hroot
  have hge := (le_abs_self _).trans hroot
  have hmono := Real.sqrt_le_sqrt (mul_le_mul hK hL
    ((by positivity : 0 ≤ 5/6*t).trans hb) ((by norm_num : (0:ℝ) ≤ 5/6).trans (ha.trans hK)))
  linarith only [hK, hL, hge, hmono]

end SpanCertificate

end

section

open Finset

namespace SpanCertificate

-- The kernel rescaling follows @flash631's peng_kernel_bounds in reduction 380951.
lemma literal_pair :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ a b : ℕ, 0 < a → a ≤ b →
      5/6 ≤ K a b ∧ 0 ≤ K b a ∧
      Real.sqrt (a:ℝ)/Real.sqrt (b:ℝ) - 1/6 ≤ Real.sqrt (K a b*K b a) ∧
      3/2 + Real.sqrt (a:ℝ)/Real.sqrt (b:ℝ) ≤ K a b + K b a + Real.sqrt (K a b*K b a) := by
  intro w K a b ha hab
  let x : ℝ := a
  let y : ℝ := b
  let t : ℝ := x/y
  have hx : 0 < x := by dsimp only [x, y]; exact_mod_cast ha
  have hy : 0 < y := by dsimp only [x, y]; exact_mod_cast (ha.trans_le hab)
  have hxy : x ≤ y := by dsimp only [x, y]; exact_mod_cast hab
  have ht : 0 < t := div_pos hx hy
  have ht1 : t ≤ 1 := (div_le_iff₀ hy).mpr (by simpa using hxy)
  have hden : 0 < x+y := by positivity
  have hone : 0 < 1+t := by positivity
  have hleft : y/(x+y) = 1/(1+t) := by
    dsimp only [t]
    field_simp [hy.ne', hden.ne'] ; ring
  have hright : x/(x+y) = t/(1+t) := by
    dsimp only [t]
    field_simp [hy.ne', hden.ne'] ; ring
  have hdiff : (1-t) = (y-x)/y := by
    dsimp only [t]
    rw [sub_div, div_self hy.ne']
  have hdifference :
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) =
        y^3 * (1-t) ^ (4/3 : ℝ) := by
    by_cases hl : a < b
    · have hlt : x < y := by dsimp only [x, y]; exact_mod_cast hl
      have hd : 0 < y-x := sub_pos.mpr hlt
      have hpow : y^3 = y ^ (5/3 : ℝ) * y ^ (4/3 : ℝ) := by
        rw [← Real.rpow_add hy, show (5/3 : ℝ) + 4/3 = 3 by norm_num, Real.rpow_ofNat]
      simp only [if_pos hl, w, Nat.cast_sub hab]
      change (y-x)^3 * y ^ (5/3 : ℝ) / (y-x) ^ (5/3 : ℝ) = y^3 * (1-t) ^ (4/3 : ℝ)
      rw [mul_comm ((y-x)^3), mul_div_assoc, ← Real.rpow_ofNat (y-x) 3,
        ← Real.rpow_sub hd, show (3 : ℝ) - 5/3 = 4/3 by norm_num,
        hdiff, Real.div_rpow hd.le hy.le, hpow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hy (4/3 : ℝ))]
    · have heq : a = b := hab.antisymm (le_of_not_gt hl)
      have hxy' : x = y := by dsimp only [x, y]; exact_mod_cast heq
      have ht' : t = 1 := by dsimp only [t]; rw [hxy', div_self hy.ne']
      simp [if_neg hl, ht', Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  have hK : K a b = (2-1/(1+t) ^ (5/3 : ℝ)-(1-t) ^ (4/3 : ℝ))/(2*t) := by
    simp only [K, w, Nat.cast_add]
    change (2*y^3-y^3*y ^ (5/3 : ℝ) / (x+y) ^ (5/3 : ℝ) -
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0))/(2*x*y^2) = _
    rw [hdifference, mul_div_assoc, ← Real.div_rpow hy.le hden.le, hleft,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hone.le, Real.one_rpow]
    dsimp only [t]
    field_simp [hx.ne', hy.ne']
  have hL : K b a = t - t/2 * (t/(1+t)) ^ (5/3 : ℝ) := by
    simp only [K, w, Nat.cast_add]
    change (2*x^3-x^3*x ^ (5/3 : ℝ) / (y+x) ^ (5/3 : ℝ) -
      (if b < a then ((a-b : ℕ) : ℝ)^3 * w a / w (a-b) else 0))/(2*y*x^2) = _
    rw [if_neg (not_lt.mpr hab), sub_zero, add_comm y x, mul_div_assoc,
      ← Real.div_rpow hx.le hden.le, hright]
    dsimp only [t]
    field_simp [hx.ne', hy.ne']
  have hE : Real.sqrt (a:ℝ)/Real.sqrt (b:ℝ) = Real.sqrt t :=
    (Real.sqrt_div hx.le y).symm
  have bounds : 5/6 ≤ K a b ∧ 5/6*t ≤ K b a ∧
      3/2+Real.sqrt t ≤ K a b + K b a + Real.sqrt (K a b*K b a) := by
    rw [hK, hL, show t-t/2*(t/(1+t))^(5/3:ℝ) = t*(1-(t/(1+t))^(5/3:ℝ)/2) by ring]
    have hc := ratio_compare t ht ht1
    dsimp only at hc
    rw [Real.rpow_neg hone.le, ← one_div] at hc
    exact hc
  obtain ⟨h₁,h₂,h₃⟩ := bounds
  rw [hE]
  refine ⟨h₁, (by positivity : 0 ≤ 5/6*t).trans h₂, ?_, h₃⟩
  have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  have hs' : 5/6 * Real.sqrt t ≤ Real.sqrt (K a b*K b a) := by
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    simp only [← pow_two]
    rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt
      (mul_nonneg ((by norm_num : (0:ℝ) ≤ 5/6).trans h₁)
        ((by positivity : 0 ≤ 5/6*t).trans h₂))]
    refine le_trans ?_ (mul_le_mul h₁ h₂ (by positivity) ((by norm_num : (0:ℝ) ≤ 5/6).trans h₁))
    exact le_of_eq (by ring)
  linarith only [hs,hs']

end SpanCertificate

end

section

open Finset

namespace SpanCertificate

noncomputable def corr (i j : ℕ) : ℝ :=
  Real.sqrt ((min i j : ℕ) : ℝ) / Real.sqrt ((max i j : ℕ) : ℝ)

noncomputable def energy (J : Finset ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ J, ∑ j ∈ J, corr i j * y i * y j

noncomputable def endpoint (J : Finset ℕ) (y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ J, corr i m * y i

lemma corr_self (n : ℕ) (hn : 0 < n) : corr n n = 1 := by
  have hr : 0 < Real.sqrt (n : ℝ) := by positivity
  simp [corr, hr.ne']

lemma corr_symm (i j : ℕ) : corr i j = corr j i := by
  simp only [corr, min_comm, max_comm]

lemma corr_mult (i m n : ℕ) (hm : 0 < m) (him : i ≤ m) (hmn : m ≤ n) :
    corr i n = corr m n * corr i m := by
  have hr : 0 < Real.sqrt (m : ℝ) := by positivity
  simp only [corr, min_eq_left him, max_eq_right him, min_eq_left hmn,
    max_eq_right hmn, min_eq_left (him.trans hmn), max_eq_right (him.trans hmn)]
  rw [mul_comm, div_mul_div_cancel₀ hr.ne']

lemma corr_bounds (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    0 < corr m n ∧ corr m n ≤ 1 := by
  have hn := hm.trans_le hmn
  have hsn : 0 < Real.sqrt (n : ℝ) := by positivity
  rw [corr, min_eq_left hmn, max_eq_right hmn]
  exact ⟨by positivity, (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hmn))⟩

lemma endpoint_transfer (J : Finset ℕ) (y : ℕ → ℝ) (m n : ℕ) (hm : 0 < m)
    (hu : ∀ i ∈ J, i ≤ m) (hmn : m ≤ n) :
    endpoint J y n = corr m n * endpoint J y m := by
  rw [endpoint, endpoint, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [corr_mult i m n hm (hu i hi) hmn, mul_assoc]

lemma endpoint_insert (J : Finset ℕ) (y : ℕ → ℝ) (n : ℕ)
    (hn : 0 < n) (hnJ : n ∉ J) :
    endpoint (insert n J) y n = y n + endpoint J y n := by
  rw [endpoint, sum_insert hnJ, corr_self n hn, one_mul, endpoint]

lemma energy_insert (J : Finset ℕ) (y : ℕ → ℝ) (n : ℕ)
    (hn : 0 < n) (hnJ : n ∉ J) :
    energy (insert n J) y = energy J y + 2 * endpoint J y n * y n + y n ^ 2 := by
  have h : ∑ j ∈ J, corr n j * y n * y j = endpoint J y n * y n := by
    rw [endpoint, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [corr_symm n i]
    ring
  unfold energy
  rw [sum_insert hnJ]
  simp_rw [sum_insert hnJ]
  rw [sum_add_distrib, h, corr_self n hn]
  unfold endpoint
  rw [← sum_mul]
  ring

lemma variance_step (r p x d : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : (1-r)/(1+r) ≤ d) :
    2*x*(1-r)*p ≤ (1-r^2)*p^2 + d*x^2 := by
  have h : 0 ≤ (1-r)/(1+r) := div_nonneg (sub_nonneg.mpr hr1) (by positivity)
  have hid : (1-r^2)*p^2 + ((1-r)/(1+r))*x^2 - 2*x*(1-r)*p =
      ((1-r)/(1+r)) * ((1+r)*p-x)^2 := by
    field_simp
    ring
  linarith only [hid, mul_nonneg h (sq_nonneg ((1+r)*p-x)),
    mul_le_mul_of_nonneg_right hd (sq_nonneg x)]

lemma log_step (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (1-corr m n)/(1+corr m n) ≤ Real.log (n : ℝ) / 4 - Real.log (m : ℝ) / 4 := by
  have hn := hm.trans_le hmn
  have hsn : 0 < Real.sqrt (n : ℝ) := by positivity
  have hsm : 0 < Real.sqrt (m : ℝ) := by positivity
  obtain ⟨hr, hr1⟩ := corr_bounds m n hm hmn
  have hx : 0 ≤ 1/(corr m n)-1 :=
    sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by simpa using hr1))
  have hl := Real.le_log_one_add_of_nonneg hx
  rw [show 1+(1/corr m n-1) = 1/corr m n by ring, one_div, Real.log_inv] at hl
  have he : 2*(1/corr m n-1)/(1/corr m n-1+2) = 2*((1-corr m n)/(1+corr m n)) := by
    rw [show 1/corr m n-1+2 = (1+corr m n)/corr m n by field_simp; ring]
    field_simp
  simp only [one_div] at he
  rw [he] at hl
  have he' : Real.log (corr m n) = Real.log (m : ℝ)/2 - Real.log (n : ℝ)/2 := by
    rw [corr, min_eq_left hmn, max_eq_right hmn, Real.log_div hsm.ne' hsn.ne',
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
  linarith only [hl, he']

end SpanCertificate

end

section

open Finset

namespace SpanCertificate

def gapBudget (J : Finset ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ u ∈ J, ∀ v ∈ J, u < v → (∀ w ∈ J, u < w → w < v → False) →
    (1-corr u v)/(1+corr u v) ≤ L v - L u

lemma energy_running (y L : ℕ → ℝ) (x : ℝ) (J : Finset ℕ) (hp : 0 ∉ J)
    (hl : ∀ i ∈ J, 0 ≤ L i) (hb : gapBudget J L) (hn : J.Nonempty) :
    (endpoint J y (J.max' hn) - x)^2 ≤
      energy J y - 2*x*(∑ i ∈ J, y i) + (1+L (J.max' hn))*x^2 := by
  induction J using Finset.induction_on_max with
  | empty => simp at hn
  | insert n J hlt ih =>
    have hnJ : n ∉ J := fun h => (lt_irrefl n) (hlt n h)
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hp (h ▸ mem_insert_self n J))
    have hmax : (insert n J).max' hn = n := by
      refine le_antisymm (max'_le _ _ _ ?_) (le_max' _ _ (mem_insert_self n J))
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact (hlt i h).le
    rw [hmax, endpoint_insert J y n hn' hnJ, energy_insert J y n hn' hnJ,
      sum_insert hnJ]
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · have hpos := hl n (mem_insert_self n ∅)
      simp only [endpoint, energy, sum_empty]
      linarith only [mul_nonneg hpos (sq_nonneg x)]
    have hp' : 0 ∉ J := fun h => hp (mem_insert_of_mem h)
    have hb' : gapBudget J L := by
      intro u hu v hv huv h
      apply hb u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) huv
      intro w hw hu' hv'
      rcases mem_insert.mp hw with rfl | hw
      · exact (hlt v hv).asymm hv'
      exact h w hw hu' hv'
    have hi := ih hp' (fun i h => hl i (mem_insert_of_mem h)) hb' hJ
    let m := J.max' hJ
    have hm : m ∈ J := max'_mem _ _
    have hmn := hlt m hm
    have hm' : 0 < m := Nat.pos_of_ne_zero (fun h => hp' (h ▸ hm))
    have hu : ∀ i ∈ J, i ≤ m := fun i h => le_max' _ _ h
    obtain ⟨hr,hr1⟩ := corr_bounds m n hm' hmn.le
    have hstep := hb m (mem_insert_of_mem hm) n (mem_insert_self n J) hmn (by
      intro w hw hmw hwn
      rcases mem_insert.mp hw with rfl | hw
      · exact (lt_irrefl _) hwn
      exact (hu w hw).not_gt hmw)
    have hs := variance_step _ (endpoint J y m) x _ hr hr1 hstep
    rw [endpoint_transfer J y m n hm' hu hmn.le]
    change (endpoint J y m - x)^2 ≤ energy J y - 2*x*(∑ i ∈ J, y i) + (1+L m)*x^2 at hi
    linarith only [hi, hs]

lemma energy_bound (J : Finset ℕ) (hp : 0 ∉ J) (hn : J.Nonempty)
    (y L : ℕ → ℝ) (hl : ∀ i ∈ J, 0 ≤ L i) (hb : gapBudget J L) :
    (∑ i ∈ J, y i)^2 ≤ (1 + L (J.max' hn)) * energy J y := by
  let m := J.max' hn
  let Y := ∑ i ∈ J, y i
  have h : 0 < 1 + L m := add_pos_of_pos_of_nonneg zero_lt_one (hl m (max'_mem J hn))
  let x := Y/(1 + L m)
  have hv := (sq_nonneg _).trans (energy_running y L x J hp hl hb hn)
  change 0 ≤ energy J y - 2 * x * Y + (1 + L m) * x ^ 2 at hv
  have hx : (1+L m)*x = Y := mul_div_cancel₀ Y h.ne'
  have he : (1+L m) * (energy J y - 2*x*Y + (1 + L m)*x^2) =
      (1+L m)*energy J y - Y^2 + ((1+L m)*x - Y)^2 := by ring
  rw [hx, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  exact sub_nonneg.mp ((mul_nonneg h.le hv).trans_eq he)

lemma energy_log (J : Finset ℕ) (hp : 0 ∉ J) (hn : J.Nonempty) (y : ℕ → ℝ) :
    (∑ i ∈ J, y i)^2 ≤
      (1 + (Real.log (J.max' hn : ℝ) - Real.log (J.min' hn : ℝ))/4) * energy J y := by
  let L (i : ℕ) := (Real.log (i : ℝ) - Real.log (J.min' hn : ℝ))/4
  apply energy_bound J hp hn y L
  · intro i hi
    have ha : 0 < J.min' hn := Nat.pos_of_ne_zero (fun h => hp (h ▸ min'_mem J hn))
    have hai : (J.min' hn : ℝ) ≤ (i : ℝ) := by exact_mod_cast min'_le J i hi
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hai)) (by norm_num)
  · intro u hu v hv huv _
    have hpos : 0 < u := Nat.pos_of_ne_zero (fun h => hp (h ▸ hu))
    dsimp only [L]
    linarith only [log_step u v hpos huv.le]

end SpanCertificate

end

section

open Finset

namespace SpanCertificate

lemma power_span (J T : Finset ℕ) (h : T ⊆ J) (r s : ℕ) (hr : 0 < r)
    (y : ℕ → ℝ) (hT : T.Nonempty)
    (hw : (T.max' hT)^r ≤ 54^s * (T.min' hT)^r)
    (hp : 0 ∉ J) (hy : ∀ i ∈ J, 0 ≤ y i) :
    (r:ℝ) * (∑ i ∈ T, y i)^2 ≤ ((r:ℝ)+s) * energy J y := by
  have h54 : Real.log 54 ≤ 4 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 54)).mpr
    calc
      (54 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have ht : 0 ∉ T := fun ht => hp (h ht)
  have hmin : 0 < T.min' hT := Nat.pos_of_ne_zero (fun hz => ht (hz ▸ min'_mem T hT))
  have hmax : 0 < T.max' hT := Nat.pos_of_ne_zero (fun hz => ht (hz ▸ max'_mem T hT))
  have hw' : (T.max' hT : ℝ)^r ≤ (54 : ℝ)^s * (T.min' hT : ℝ)^r := by
    exact_mod_cast hw
  have hl := Real.log_le_log (by positivity) hw'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  have hb : (r:ℝ) * (1 + (Real.log (T.max' hT : ℝ) - Real.log (T.min' hT : ℝ))/4)
      ≤ (r:ℝ) + s := by
    linarith only [hl, mul_le_mul_of_nonneg_left h54 (Nat.cast_nonneg (α := ℝ) s)]
  have hc (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      0 ≤ corr i j * y i * y j :=
    mul_nonneg (mul_nonneg (by unfold corr; positivity) (hy i hi)) (hy j hj)
  have he : 0 ≤ energy T y :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => hc i (h hi) j (h hj)
  have hsub : energy T y ≤ energy J y := by
    unfold energy
    exact (sum_le_sum fun i hi =>
      sum_le_sum_of_subset_of_nonneg h (fun j hj _ => hc i (h hi) j hj)).trans
      (sum_le_sum_of_subset_of_nonneg h (fun i hi _ => sum_nonneg (hc i hi)))
  calc
    _ ≤ (r:ℝ) * ((1 + (Real.log (T.max' hT : ℝ) - Real.log (T.min' hT : ℝ))/4)
        * energy T y) :=
      mul_le_mul_of_nonneg_left (energy_log T ht hT y) (Nat.cast_pos.mpr hr).le
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ ((r:ℝ)+s) * energy T y := mul_le_mul_of_nonneg_right hb he
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)

end SpanCertificate

end

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1.DiscretePeng

namespace SpanCertificate

lemma pay_pair (A B C D d x y p e : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ d) (ha' : A*d ≤ C) (hb' : B*d ≤ D)
    (hp : 0 ≤ p) (hq : p ≤ x*y)
    (hbase : e-1/6 ≤ Real.sqrt (A*B))
    (hstrong : 3/2 + e ≤ A + B + Real.sqrt (A*B)) :
    d*(6*(e*x*y)+10*p) + d*(6*(e*y*x)+10*p) ≤
      (6*(C*y^2+2*D*p)+d*(x*y)) + (6*(D*x^2+2*C*p)+d*(y*x)) := by
  have ham : 2*Real.sqrt (A*B)*(x*y) ≤ B*x^2 + A*y^2 := by
    rw [Real.sqrt_mul ha]
    calc
      _ ≤ (Real.sqrt B*x)^2 + (Real.sqrt A*y)^2 := by
        nlinarith only [sq_nonneg (Real.sqrt B*x - Real.sqrt A*y)]
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt ha]
  have hm : 2*(e-1/6)*(x*y) + 10/3*p ≤ A*y^2 + B*x^2 + 2*(A+B)*p := by
    linarith only [ham, mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_right hstrong hp]
  linarith only [mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_right ha' (sq_nonneg y),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg x),
    mul_le_mul_of_nonneg_right ha' hp, mul_le_mul_of_nonneg_right hb' hp]

lemma pay_energy (J : Finset ℕ) (hp : 0 ∉ J) (d : ℝ) (hd : 0 < d)
    (C P : ℕ → ℕ → ℝ) (y : ℕ → ℝ)
    (hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i)
    (hb : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j ∧ P i j ≤ y i * y j) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    (∀ i ∈ J, ∀ j ∈ J, K i j ≤ C i j / d) →
    d*(6*energy J y + 10*(∑ i ∈ J, ∑ j ∈ J, P i j)) ≤
      6*(∑ k ∈ J, ∑ i ∈ J, (C k i * y i ^ 2 + 2 * C i k * P i k)) +
      d*(∑ i ∈ J, y i)^2 := by
  intro w K hc
  let G (i j : ℕ) := d*(6*(corr i j*y i*y j)+10*P i j)
  let F (i j : ℕ) := 6*(C i j * y j ^ 2 + 2 * C j i * P j i) + d*(y i*y j)
  have pair (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≤ j) :
      G i j + G j i ≤ F i j + F j i := by
    have hip := Nat.pos_of_ne_zero (fun h : i = 0 => hp (h ▸ hi))
    have bounds : 5/6 ≤ K i j ∧ 0 ≤ K j i ∧
        corr i j - 1/6 ≤ Real.sqrt (K i j*K j i) ∧
        3/2 + corr i j ≤ K i j + K j i + Real.sqrt (K i j*K j i) := by
      rw [corr, min_eq_left hij, max_eq_right hij]
      exact literal_pair i j hip hij
    obtain ⟨ha,hb',hx,hy⟩ := bounds
    have hn := (by norm_num : (0:ℝ) ≤ 5/6).trans ha
    simp only [G, F, corr_symm j i, ← hs i hi j hj]
    exact pay_pair _ _ _ _ _ _ _ _ _ hn hb' hd.le
      ((le_div_iff₀ hd).mp (hc i hi j hj)) ((le_div_iff₀ hd).mp (hc j hj i hi))
      (hb i hi j hj).1 (hb i hi j hj).2 hx hy
  have hg := OMA.R_arxiv_2606_27606_R1_H3_R1.rows_sum_pair_mono J G F
    (fun i hi j hj => by
      rcases le_total i j with hij | hji
      · exact pair i j hi hj hij
      · rw [add_comm (G i j), add_comm (F i j)]
        exact pair j i hj hi hji)
  rw [sq, sum_mul_sum]
  simpa only [G, F, energy, mul_sum, ← sum_add_distrib, mul_add] using hg

end SpanCertificate

end

open Finset SpanCertificate OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1.DiscretePeng

theorem OMA.solution : OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro J hp d hd C U V B hc hs hb P D T hT hne r s hr hw
  let y (i : ℕ) := (B i i : ℝ)
  let Q (i j : ℕ) := (B i j : ℝ)^2
  let W (i j : ℕ) := (C i j : ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have pos (i : ℕ) (hi : i ∈ J) := Nat.pos_of_ne_zero (fun h : i = 0 => hp (h ▸ hi))
  have hsym (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) : Q i j = Q j i := by
    dsimp only [Q]
    rw [hs i hi j hj]
  have hbound (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      0 ≤ Q i j ∧ Q i j ≤ y i * y j := by
    dsimp only [Q, y]
    exact ⟨sq_nonneg _, by exact_mod_cast hb i hi j hj⟩
  have he := pay_energy J hp d hd' W Q y hsym hbound (fun i hi j hj => by
    obtain ⟨hu, hv, hupp⟩ := hc i hi j hj
    exact kernel_upper i j d (U i j) (V i j) (C i j) (pos i hi) (pos j hj)
      hd hu hv hupp)
  have ht := power_span J T hT r s hr y hne hw hp (fun i _ => Nat.cast_nonneg _)
  have ht' : (d:ℝ) * (6*r*(∑ i ∈ T, y i)^2 +
      10*((r:ℝ)+s)*(∑ i ∈ J, ∑ j ∈ J, Q i j)) ≤
      ((r:ℝ)+s) * (6*(∑ k ∈ J, ∑ i ∈ J, (W k i * y i ^ 2 + 2 * W i k * Q i k)) +
        d*(∑ i ∈ J, y i)^2) := by
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (r:ℝ)+s),
      mul_le_mul_of_nonneg_left ht hd'.le]
  dsimp only [P, D]
  dsimp only [y, Q, W] at ht'
  exact_mod_cast ht'
