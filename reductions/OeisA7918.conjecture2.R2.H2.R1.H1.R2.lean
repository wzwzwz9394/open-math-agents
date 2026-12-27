import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1
import Mathlib

/-!
Dusart (2010), Theorem 5.2 with k = 3, from 90 million.
A linear lower bound for the error budget allows integer comparisons on a uniform mesh.
Each prime contributes one rounded weight, with total rounding loss bounded by the count.
Beyond the mesh we use Büthe's square-root estimate and a separate psi estimate.
The prime-power contribution on the infinite tail is discharged here.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H1.R1.lean
-- Credit: @bigdegenenergy
-- Credit: @kumagi

namespace OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R2

open Real Chebyshev Finset

/-- Integer inequalities at 1,280,001 endpoints. The weights round down at scale 10⁸. -/
def H1 : Prop :=
  let W := fun m : ℕ => ∑ p ∈ m.primesLE, ⌊100000000 * log (p : ℝ)⌋₊
  ∀ n : ℕ, n < 1280000 →
    let a := 90000000 + 125 * n
    let b := a + 125
    let e := 9600 * 14600 + 125 * n
    9600 * (100000000 * b) ≤ 9600 * W a + 100000000 * e ∧
    9600 * (W b + b.primesLE.card) ≤ 9600 * (100000000 * a) + 100000000 * e

-- Büthe, An analytic method for bounding psi, Theorem 2(b,c).
def H2 : Prop := ∀ x : ℝ, 250000000 ≤ x → x ≤ 10 ^ 19 →
  |theta x - x| ≤ (195 / 100 : ℝ) * sqrt x

-- Analytic tail with half the tolerance reserved for higher prime powers.
def H3 : Prop := ∀ x : ℝ, 10 ^ 19 ≤ x →
  |psi x - x| ≤ x / (2 * log x ^ 3)


theorem log_lower {x : ℝ} (hx : 90000000 ≤ x) : 8 ≤ log x := by
  apply (le_log_iff_exp_le (by linarith)).mpr
  have he : exp 8 = exp 1 ^ 8 := by simp
  rw [he]
  have e : exp 1 ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)
  exact (pow_le_pow_left₀ (exp_nonneg 1) e 8).trans ((by norm_num : (3 : ℝ)^8 ≤ 90000000).trans hx)

-- Once log a is at least twice the degree, the square root grows faster.
theorem log_pow_le_sqrt {a x c : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 < a)
    (hax : a ≤ x) (hlog : 2 * (k : ℝ) ≤ log a) (hc : 0 ≤ c)
    (hbase : c * log a ^ k ≤ sqrt a) : c * log x ^ k ≤ sqrt x := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have haLog : 0 ≤ log a := by linarith
  have hlogax := log_le_log ha hax
  let d := (log x - log a) / (2 * (k : ℝ))
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hlogax) (by positivity)
  have hscale : (2 * (k : ℝ)) * d = log x - log a := by
    dsimp only [d]
    field_simp [hkR.ne']
  have hstep : log x ≤ log a * (d + 1) := by
    linarith only [hscale, mul_le_mul_of_nonneg_right hlog hd]
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_left (add_one_le_exp d) haLog)
  have hpow := pow_le_pow_left₀ (haLog.trans hlogax) hstep' k
  have heq : exp d ^ k * sqrt a = sqrt x := by
    rw [← exp_nat_mul, sqrt_eq_rpow, sqrt_eq_rpow, rpow_def_of_pos ha,
      rpow_def_of_pos (ha.trans_le hax), ← exp_add]
    congr 1
    dsimp only [d]
    field_simp [hkR.ne']
    ring
  calc
    _ ≤ c * (log a * exp d) ^ k := mul_le_mul_of_nonneg_left hpow hc
    _ = (c * log a ^ k) * exp d ^ k := by rw [mul_pow]; ring
    _ ≤ sqrt a * exp d ^ k := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = sqrt x := (mul_comm _ _).trans heq

private theorem budget {x : ℝ} (hx : 90000000 ≤ x) (hy : x ≤ 250000000) :
    14600 + (x - 90000000) / 9600 ≤ x / log x ^ 3 := by
  let I := Set.Icc (90000000 : ℝ) 250000000
  let f := fun y : ℝ => y / log y ^ 3 - (y - 90000000) / 9600
  let g := fun y : ℝ => (log y - 3) / log y ^ 4 - 1 / 9600
  have hl : 18 ≤ log (90000000 : ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]
    rw [show exp 18 = exp 1 ^ 18 by simp]
    exact (pow_le_pow_left₀ (exp_nonneg 1)
      (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 18).trans (by norm_num)
  have hu : log (250000000 : ℝ) ≤ 20 := by
    rw [log_le_iff_le_exp (by norm_num)]
    rw [show exp 20 = exp 1 ^ 20 by simp]
    exact le_trans (by norm_num : (250000000 : ℝ) ≤ (27/10 : ℝ)^20)
      (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 20)
  have bounds : ∀ y ∈ I, 18 ≤ log y ∧ log y ≤ 20 := by
    intro y h
    exact ⟨hl.trans (log_le_log (by norm_num) h.1),
      (log_le_log (by linarith [h.1] : 0 < y) h.2).trans hu⟩
  have hd : ∀ y ∈ I, HasDerivAt f (g y) y := by
    intro y h
    have yp : 0 < y := by linarith [h.1]
    have lp : 0 < log y := by linarith [(bounds y h).1]
    have der := ((hasDerivAt_id' y).div ((hasDerivAt_log yp.ne').pow 3)
      (pow_ne_zero 3 lp.ne')).sub (((hasDerivAt_id' y).sub_const 90000000).div_const 9600)
    convert der using 1
    all_goals first | rfl | (simp only [g, Pi.pow_apply]; field_simp; ring)
  have mono : MonotoneOn f I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y h => (hd y h).continuousAt.continuousWithinAt)
      (f' := g) (fun y h => (hd y (interior_subset h)).hasDerivWithinAt) ?_
    intro y h
    obtain ⟨lo, hi⟩ := bounds y (interior_subset h)
    have lp : 0 < log y := by linarith
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (pow_pos lp 4)]
    have p := pow_le_pow_left₀ lp.le hi 3
    linarith only [lo, mul_le_mul_of_nonneg_right p lp.le]
  have ha : log (90000000 : ℝ) ≤ 55 / 3 := by
    have h : log ((90000000 : ℝ) ^ 3) ≤ 55 := by
      rw [log_le_iff_le_exp (by norm_num)]
      rw [show exp 55 = exp 1 ^ 55 by simp]
      exact le_trans (by norm_num : (90000000 : ℝ)^3 ≤ (2.718 : ℝ)^55)
        (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 55)
    rw [log_pow] at h
    norm_num at h
    linarith
  have hb : (14600 : ℝ) ≤ 90000000 / log 90000000 ^ 3 := by
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < log (90000000 : ℝ)) _)]
    linarith only [pow_le_pow_left₀ (by linarith) ha 3]
  have hm := mono (show (90000000 : ℝ) ∈ I from ⟨le_rfl, by norm_num⟩) ⟨hx, hy⟩ hx
  dsimp only [f] at hm
  linarith only [hm, hb]

private theorem rounded (m : ℕ) :
    let w := ∑ p ∈ m.primesLE, ⌊100000000 * log (p : ℝ)⌋₊
    (w : ℝ) ≤ 100000000 * theta m ∧
    100000000 * theta m ≤ (w : ℝ) + m.primesLE.card := by
  dsimp only
  rw [theta_eq_sum_primesLE_log, Finset.mul_sum, Nat.cast_sum]
  constructor
  · refine sum_le_sum fun p hp => Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg ?_))
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  · have hc : (m.primesLE.card : ℝ) = ∑ _p ∈ m.primesLE, (1 : ℝ) := by simp
    rw [hc, ← Finset.sum_add_distrib]
    exact sum_le_sum fun p _ => (Nat.lt_floor_add_one _).le

private theorem finite_range (h : H1) {x : ℝ}
    (hx : 90000000 ≤ x) (hy : x < 250000000) : |theta x - x| ≤ x / log x ^ 3 := by
  let y := (x - 90000000) / 125
  let n := ⌊y⌋₊
  let a : ℕ := 90000000 + 125 * n
  let b := a + 125
  let e : ℕ := 9600 * 14600 + 125 * n
  let W := fun m : ℕ => ∑ p ∈ m.primesLE, ⌊100000000 * log (p : ℝ)⌋₊
  have hf : (n : ℝ) ≤ y := Nat.floor_le (by dsimp [y]; linarith)
  have hnR : (n : ℝ) < 1280000 := by dsimp only [y] at hf; linarith
  have hn : n < 1280000 := by exact_mod_cast hnR
  have hax : (a : ℝ) ≤ x := by
    dsimp only [a]
    push_cast
    dsimp only [y] at hf
    linarith
  have hxb : x ≤ (b : ℝ) := by
    have hnext : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
    dsimp only [b, a]
    push_cast
    dsimp only [y] at hnext
    linarith
  have he : (e : ℝ) ≤ 9600 * (x / log x ^ 3) := by
    dsimp only [e]
    push_cast
    dsimp only [y] at hf
    linarith only [hf, budget hx hy.le]
  obtain ⟨hl, hu⟩ := h n hn
  have l : 9600 * (100000000 * (b : ℝ)) ≤ 9600 * (W a : ℝ) + 100000000 * e := by
    exact_mod_cast hl
  have u : 9600 * ((W b : ℝ) + b.primesLE.card) ≤
      9600 * (100000000 * (a : ℝ)) + 100000000 * e := by exact_mod_cast hu
  have lw : (W a : ℝ) ≤ 100000000 * theta a := (rounded a).1
  have uw : 100000000 * theta b ≤ (W b : ℝ) + b.primesLE.card := (rounded b).2
  exact abs_le.mpr ⟨by linarith only [lw, l, he, hxb, theta_mono hax],
    by linarith only [uw, u, he, hax, theta_mono hxb]⟩

private theorem middle_range (h : H2) {x : ℝ}
    (hx : 250000000 ≤ x) (hy : x ≤ 10 ^ 19) : |theta x - x| ≤ x / log x ^ 3 := by
  have log_upper : log (250000000 : ℝ) ≤ 20 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show exp 20 = exp 1 ^ 20 by simp]
    have he : (27 / 10 : ℝ) ≤ exp 1 := (by norm_num : (27 / 10 : ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le
    exact (by norm_num : (250000000 : ℝ) ≤ (27 / 10 : ℝ)^20).trans (pow_le_pow_left₀ (by norm_num) he 20)
  have hlog := log_lower (x := 250000000) (by norm_num)
  have hbase : (195 / 100 : ℝ) * log 250000000 ^ 3 ≤ sqrt 250000000 := by
    calc
      _ ≤ (195 / 100 : ℝ) * 20 ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) log_upper 3) (by norm_num)
      _ ≤ sqrt 250000000 := le_sqrt_of_sq_le (by norm_num)
  have hpow := log_pow_le_sqrt (k := 3) (by decide) (by norm_num) hx
    (by norm_num; linarith only [hlog]) (by norm_num) hbase
  refine (h x hx hy).trans ((le_div_iff₀ (pow_pos ?_ 3)).mpr ?_)
  · linarith [log_lower (show (90000000 : ℝ) ≤ x by linarith)]
  · calc
      (195 / 100 : ℝ) * sqrt x * log x ^ 3 = ((195 / 100 : ℝ) * log x ^ 3) * sqrt x := by ring
      _ ≤ sqrt x * sqrt x := mul_le_mul_of_nonneg_right hpow (sqrt_nonneg _)
      _ = x := mul_self_sqrt (by linarith)

/-- No additional asymptotic hypothesis is needed for the higher prime powers. -/
theorem prime_power_budget {x : ℝ} (hx : 10 ^ 19 ≤ x) :
    2 * sqrt x * log x ≤ x / (2 * log x ^ 3) := by
  have hlo := log_lower (x := 10 ^ 19) (by norm_num)
  have hhi : log ((10 : ℝ) ^ 19) ≤ 50 := by
    rw [log_le_iff_le_exp (by norm_num)]
    rw [show exp 50 = exp 1 ^ 50 by simp]
    exact le_trans (by norm_num : (10 : ℝ)^19 ≤ (27/10 : ℝ)^50)
      (pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 50)
  have hbase : 4 * log ((10 : ℝ)^19) ^ 4 ≤ sqrt (10 ^ 19) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hhi 4)
      (by norm_num : (0 : ℝ) ≤ 4)).trans (le_sqrt_of_sq_le (by norm_num))
  have hpow := log_pow_le_sqrt (k := 4) (by decide) (by norm_num) hx
    (by norm_num at hlo ⊢; exact hlo) (by norm_num) hbase
  have hp : 0 < log x := by linarith [log_lower (show 90000000 ≤ x by linarith)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (4 * log x ^ 4) * sqrt x := by ring
    _ ≤ sqrt x * sqrt x := mul_le_mul_of_nonneg_right hpow (sqrt_nonneg _)
    _ = x := mul_self_sqrt (by linarith)

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA7918_conjecture2_R2_H2_R1.H1 := by
  intro hFin hMid hPsi x hx
  by_cases hs : x < 250000000
  · exact finite_range hFin hx hs
  by_cases hm : x ≤ (10 : ℝ)^19
  · exact middle_range hMid (le_of_not_gt hs) hm
  have ht : (10 : ℝ)^19 ≤ x := (lt_of_not_ge hm).le
  have h1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 10^19).trans ht
  have hp := abs_le.mp (hPsi x ht)
  have hpower := (psi_sub_theta_le h1).trans (prime_power_budget ht)
  have hhalf : x / (2 * log x ^ 3) + x / (2 * log x ^ 3) = x / log x ^ 3 := by
    simp only [div_eq_mul_inv]
    ring
  have hlog : 0 < log x := by linarith [log_lower hx]
  have hnonneg : 0 ≤ x / (2 * log x ^ 3) := by positivity
  exact abs_le.mpr ⟨by linarith only [hp.1, hpower, hhalf],
    by linarith only [hp.2, theta_le_psi x, hhalf, hnonneg]⟩

end OMA.R_OeisA7918_conjecture2_R2_H2_R1_H1_R2
