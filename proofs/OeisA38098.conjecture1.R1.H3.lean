import OMAReductions.R_OeisA38098_conjecture1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Zhi-Wei Sun's conjecture (17 Oct 2015) https://oeis.org/A038098
-- Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/38098.lean
-- Finite split by @senamakel https://lefttosolve.com/p/OeisA38098.conjecture1.R1.H3
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA38098.conjecture1.R1.lean
-- The upper bound for the few large endpoints adapts my earlier estimates
-- https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H1.R1.H1
-- and finite counts https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H2.R1.H1
-- (reductions @Andyi955 and @PetrouilFan). Those use my weighted factorial
-- certificates https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H2.R2.H1
-- adapting @meishijin10086's estimates for the logarithm of a factorial
-- https://github.com/lefttosolve2/open-math-agents/pull/344810

/-!
We sweep the requested powers in increasing order, up to 18^8. We count
the integers without prime factors ≤ 3000 using periodic bit masks for
the eight invertible classes modulo 30. The number of set bits in a column
is read by reduction modulo 2^32−1. Any remaining composite is a product
of two primes. To bound the number of such products we group by the
smaller factor and enclose π at the quotient using a certified grid.
For a grid step of at most 256 the same masks give the exact difference
in prime counts by inspecting at most nine bits per residue.

Adjacent grid entries share a packed field. The sum of all the individual
uncertainties is small enough to unpack both bounds exactly. The state of
the sweep stores the previous base and lower prime count for each exponent.
At the few steps whose upper endpoint is very large we use the analytic
upper bound instead. Python and a short C sieve prepared the grid literals
and checkpoints. Lean checks the numerical bounds and coverage.
-/

namespace SunBlock
open Finset Real Chebyshev ArithmeticFunction

private noncomputable def F (n : ℕ) := Real.log (n.factorial : ℝ)
private noncomputable def chunks (n k : ℕ) := F (n+k) - F n - F k

private lemma factor_sum (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Icc 0 N, (Λ d) * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + Real.log (n+1 : ℕ) := by
      unfold F
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_comm]
    rw [h, ih (by omega), ← ArithmeticFunction.vonMangoldt_sum]
    have hd : (n+1).divisors = (Icc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true,
        mem_filter, mem_Icc, zero_le, true_and]
      exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hn,h⟩,And.right⟩
    rw [hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma chunks_sum (n k : ℕ) :
    chunks n k = ∑ d ∈ Icc 0 (n+k), (Λ d) *
      ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) := by
  unfold chunks
  rw [factor_sum _ _ (le_refl (n+k)),factor_sum (n+k) n (by omega),factor_sum (n+k) k (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

private lemma carry (n k d : ℕ) :
    0 ≤ ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ∧
    ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.pos_of_ne_zero hd
  have hl : n/d + k/d ≤ (n+k)/d := Nat.div_add_div_le_add_div
  have hu : (n+k)/d < n/d + k/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    have h₁ := Nat.mod_lt n h
    have h₂ := Nat.mod_lt k h
    nlinarith [Nat.div_add_mod n d, Nat.div_add_mod k d]
  constructor
  · have : (↑(n/d) : ℝ) + ↑(k/d) ≤ ↑((n+k)/d) := by exact_mod_cast hl
    linarith
  · have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) + ↑(k/d) + 1 := by
      exact_mod_cast (show (n+k)/d ≤ n/d+k/d+1 by omega)
    linarith

private lemma chunks_le (n k y : ℕ)
    (hy : ∀ d : ℕ, IsPrimePow d → y < d → d ≤ n+k → (n+k)/d ≤ n/d) :
    chunks n k ≤ ψ y := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  let S := (Icc 0 (n+k)).filter (· ≤ y)
  calc
    _ ≤ ∑ d ∈ S, Λ d := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_le_sum fun d hd => ?_
      split
      · exact mul_le_of_le_one_right vonMangoldt_nonneg (carry n k d).2
      next h =>
        by_cases hh : IsPrimePow d
        · have hle := hy d hh (by omega) (mem_Icc.mp hd).2
          refine mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg ?_
          have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) := by exact_mod_cast hle
          linarith [(show (0 : ℝ) ≤ ↑(k/d) by positivity)]
        · simp [vonMangoldt_eq_zero_iff.mpr hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)

private lemma chunks_eq (n k : ℕ) :
    chunks n k = log ((n+k).choose k : ℝ) := by
  unfold chunks F
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  ring

private lemma psi_gap (n k : ℕ) (h : k ≤ n) :
    ψ ↑(n+k) ≤ ψ n + chunks n k := by
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,chunks_sum]
  have hi : Icc 0 n = (Icc 0 (n+k)).filter (· ≤ n) := by ext; simp; omega
  rw [hi, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
  next hn =>
    have hd' := (mem_Icc.mp hd).2
    have hp : (1:ℝ) ≤ ↑((n+k)/d) := by
      exact_mod_cast (show 1 ≤ (n+k)/d from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa))
    rw [Nat.div_eq_of_lt (show n < d by omega),Nat.div_eq_of_lt (show k < d by omega)]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg hp

private lemma odd_row (k : ℕ) :
    (k+1+k).choose k ≤ 2^(k+k) := by
  have h : ({k,k+1} : Finset ℕ) ⊆ range (k+1+k+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := (k+1+k).choose) h (fun _ _ _ => Nat.zero_le _)
  have he := Nat.choose_symm (show k ≤ k+1+k by omega)
  rw [show k+1+k-k = k+1 by omega] at he
  rw [sum_insert (by simp), sum_singleton, he,Nat.sum_range_choose,
    show k+1+k = k+k+1 by omega, pow_succ] at ht
  rw [show k+1+k = k+k+1 by omega]
  omega

private lemma rough (n : ℕ) : ψ n ≤ (1.39 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · rw [psi_eq_zero_of_lt_two (by exact_mod_cast (show n < 2 by omega))]
      positivity
    let k := n / 2
    have hk : k + k ≤ n ∧ n ≤ k + k + 1 := by unfold k; omega
    have help (m : ℕ) (hm : k ≤ m) (he : n = m+k)
        (hc : (m+k).choose k ≤ 2^(k+k)) :
        ψ n ≤ (1.39 : ℝ) * n := by
      have hl := ih m (by omega)
      have hg := psi_gap m k hm
      rw [chunks_eq] at hg
      have ht : log ((m+k).choose k : ℝ) ≤ log ((2:ℝ)^(k+k)) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+k)) (by exact_mod_cast hc)
      rw [Real.log_pow] at ht
      have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show (0 : ℝ) ≤ k by positivity)
      rw [he]
      push_cast at *
      linarith
    by_cases eq : n = k+k
    · exact help k le_rfl eq (Nat.choose_le_two_pow _ _)
    · exact help (k+1) (by omega) (by omega) (odd_row k)
private noncomputable def T (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := Real.log_two_lt_d9
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx


/-- An entry (i,a) contributes a*i copies of log(⌊n/i⌋!). -/
private abbrev Blocks := List (ℕ × ℕ)
private def remSum (u : ℕ) : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => u%i*a + remSum u xs
private def weight : Blocks → ℕ
  | [] => 0
  | (_,a)::xs => a + weight xs
private def mass : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => i*a + mass xs
private def good (xs : Blocks) := xs.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 260))
private def binaryExponents : List ℕ := [0, 0, 65536, 103872, 131072, 152169, 169408, 183982, 196608, 207744, 217705, 226717, 234944, 242512, 249518, 256041, 262144, 267875, 273280, 278392, 283241, 287854, 292253, 296456, 300480, 304339, 308048, 311616, 315054, 318372, 321577, 324678, 327680, 330589, 333411, 336152, 338816, 341406, 343928, 346384, 348777, 351112, 353390, 355615, 357789, 359914, 361992, 364025, 366016, 367965, 369875, 371748, 373584, 375384, 377152, 378887, 380590, 382264, 383908, 385524, 387113, 388676, 390214, 391727, 393216, 394681, 396125, 397547, 398947, 400328, 401688, 403029, 404352, 405656, 406942, 408211, 409464, 410700, 411920, 413124, 414313, 415488, 416648, 417794, 418926, 420045, 421151, 422244, 423325, 424393, 425450, 426494, 427528, 428550, 429561, 430562, 431552, 432531, 433501, 434461, 435411, 436352, 437284, 438206, 439120, 440024, 440920, 441808, 442688, 443559, 444423, 445278, 446126, 446967, 447800, 448626, 449444, 450256, 451060, 451858, 452649, 453434, 454212, 454984, 455750, 456509, 457263, 458010, 458752, 459487, 460217, 460942, 461661, 462374, 463083, 463786, 464483, 465176, 465864, 466546, 467224, 467897, 468565, 469229, 469888, 470542, 471192, 471837, 472478, 473115, 473747, 474376, 475000, 475620, 476236, 476848, 477456, 478060, 478660, 479257, 479849, 480438, 481024, 481606, 482184, 482759, 483330, 483898, 484462, 485024, 485581, 486136, 486687, 487235, 487780, 488322, 488861, 489396, 489929, 490459, 490986, 491509, 492030, 492548, 493064, 493576, 494086, 494593, 495097, 495599, 496098, 496594, 497088, 497579, 498067, 498553, 499037, 499518, 499997, 500473, 500947, 501419, 501888, 502355, 502820, 503282, 503742, 504200, 504656, 505109, 505560, 506009, 506456, 506901, 507344, 507785, 508224, 508661, 509095, 509528, 509959, 510387, 510814, 511239, 511662, 512083, 512503, 512920, 513336, 513750, 514162, 514572, 514980, 515387, 515792, 516195, 516596, 516996, 517394, 517791, 518185, 518579, 518970, 519360, 519748, 520135, 520520, 520904, 521286, 521666, 522045, 522423, 522799, 523173, 523546, 523917, 524288, 524656, 525023, 525389, 525753]
private def lg (i : ℕ) := binaryExponents[i]?.getD 0
private def encloses (i : ℕ) := decide (2^lg i ≤ i^65536 ∧ i^65536 < 2^(lg i + 1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private lemma enclosed : (List.range 260).all (fun j => encloses (j+1)) = true := by
  decide +kernel
private def tally : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => lg i * a + tally xs
private noncomputable def logs (n : ℕ) : Blocks → ℝ
  | [] => 0
  | (i,a)::xs => (i:ℝ) * a * F (n/i) + logs n xs

private lemma remBound (u : ℕ) (xs : Blocks) (h : good xs = true) : remSum u xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.mod_lt _ h.1.1).le) (ih h.2)

private lemma logs_eq (n : ℕ) (xs : Blocks) (h : good xs = true) :
    logs n xs = ∑ d ∈ Icc 0 n, Λ d * ((↑(n/d):ℝ) * weight xs - remSum (n/d) xs) := by
  induction xs with
  | nil => simp [logs,weight,remSum]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [logs,ih h.2,factor_sum n _ (Nat.div_le_self n i),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul,weight,remSum]
    push_cast
    have he : (i:ℝ) * ↑(n/d/i) + ↑(n/d%i) = ↑(n/d) := by exact_mod_cast Nat.div_add_mod _ _
    linear_combination (Λ d * a) * he

private lemma weighted_upper (n : ℕ) (xs ys : Blocks) (hx : good xs = true) (hy : good ys = true)
    (he : weight xs = weight ys) (A B R : ℕ)
    (chk : ((List.range 3200).all fun i =>
      decide (remSum (i+1) ys + A ≤ remSum (i+1) xs + B)) = true)
    (hr : mass ys + A ≤ B + R) :
    logs n xs - logs n ys ≤ (B - (A:ℝ)) * ψ n + R * (1.39 * (n:ℝ) / 3200) := by
  have hsub : Icc 0 (n/3200) = (Icc 0 n).filter (· ≤ n/3200) := by
    ext d
    simp
    omega
  have tail : ψ (↑(n/3200) : ℝ) ≤ 1.39 * (n:ℝ) / 3200 := by
    have h : (↑(n/3200) : ℝ) * 3200 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3200
    linarith [rough (n/3200)]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg R)))
  rw [logs_eq n xs hx,logs_eq n ys hy,he,← sum_sub_distrib,
      psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,hsub,
      sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hd' : d = 0
  · simp [hd']
  have hl : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (mem_Icc.mp hd).2)
  split
  · have h : remSum (n/d) ys + A ≤ remSum (n/d) xs + B + R := by
      have := remBound (n/d) ys hy
      omega
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) + R := by exact_mod_cast h
    linear_combination Λ d * ht
  next h =>
    have hm : n/d < 3200 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      exact lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le (by decide)).mpr h'))
    have hc := of_decide_eq_true (List.all_eq_true.mp chk (n/d-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hl] at hc
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) := by exact_mod_cast hc
    rw [mul_zero]
    linear_combination Λ d * ht

private lemma lg_bound {i : ℕ} (hi : 0 < i) (hit : i ≤ 260) :
    lg i * Real.log 2 ≤ 65536 * Real.log (i:ℝ) ∧
    65536 * Real.log (i:ℝ) ≤ (lg i + (1:ℝ)) * Real.log 2 := by
  have h := List.all_eq_true.mp enclosed (i-1) (List.mem_range.mpr (by omega))
  change encloses (i-1+1) = true at h
  rw [Nat.sub_add_cancel hi, encloses, decide_eq_true_eq] at h
  have hl : (2:ℝ)^(lg i) ≤ (i:ℝ)^65536 := by exact_mod_cast h.1
  have hu : (i:ℝ)^65536 < (2:ℝ)^(lg i + 1) := by exact_mod_cast h.2
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log (by positivity) hu.le
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma piece {n i : ℕ} (hi : 0 < i) (hit : i ≤ 260) (hin : i ≤ n) :
    n * (Real.log n - 1) - n * (lg i + (1:ℝ)) * Real.log 2 / 65536 - i * (Real.log n + 1) ≤
      i * F (n/i) ∧
    i * F (n/i) ≤ n * (Real.log n - 1) - n * (lg i:ℝ) * Real.log 2 / 65536 + i * (Real.log n + 1) := by
  have h : (0:ℝ) < i := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hin
  have h1 : 1 ≤ (n:ℝ) / i := by rw [le_div_iff₀ h,one_mul]; exact_mod_cast hin
  have h2 : (n:ℝ) / i ≤ n :=
    div_le_self hn.le (by exact_mod_cast hi)
  obtain ⟨l,u⟩ := T_bounds h1
  have lt := Real.log_le_log (by positivity) h2
  have hT : T ((n:ℝ)/i) = F (n/i) := by
    unfold T F
    rw [floor_div_nat hn.le, Nat.floor_natCast]
  rw [hT] at l u
  obtain ⟨hl,hu⟩ := lg_bound hi hit
  have he : (i:ℝ) * ((n:ℝ)/i * Real.log ((n:ℝ)/i) - (n:ℝ)/i) = n*(Real.log n - 1) - n*Real.log i := by
    rw [Real.log_div hn.ne' h.ne']
    field_simp
    ring
  constructor
  · linear_combination (i:ℝ) * l + (i:ℝ) * lt + (n:ℝ)/65536 * hu - he + h.le
  · linear_combination (i:ℝ) * u + (i:ℝ) * lt + (n:ℝ)/65536 * hl + he

private theorem logs_bounds {n : ℕ} (hn : 260 ≤ n) (xs : Blocks) (hx : good xs = true) :
    n*(Real.log n - 1) * weight xs - n * ((tally xs:ℝ) + weight xs) * Real.log 2 / 65536 -
      mass xs * (Real.log n + 1) ≤ logs n xs ∧
    logs n xs ≤ n*(Real.log n - 1) * weight xs - n * (tally xs:ℝ) * Real.log 2 / 65536 +
      mass xs * (Real.log n + 1) := by
  induction xs with
  | nil => simp [weight,logs,mass,tally]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨l,u⟩ := piece hx.1.1 hx.1.2 (hx.1.2.trans hn)
    obtain ⟨l',u'⟩ := ih hx.2
    rw [weight,logs,mass,tally]
    push_cast
    constructor
    · linear_combination (a:ℝ) * l + l'
    · linear_combination (a:ℝ) * u + u'
private def posL : List (ℕ × ℕ) := [(1, 9999999999), (6, 1666666667), (10, 1000000000), (14, 714285714), (15, 666666667), (21, 476190476), (22, 376392832), (25, 4631724), (26, 384615385), (32, 40532561), (33, 303030303), (34, 255969354), (35, 105342997), (38, 209828220), (39, 78072190), (44, 39076311), (46, 167619480), (48, 79491), (49, 28755500), (51, 60357125), (55, 104890956), (56, 3067472), (57, 133270388), (58, 45444647), (60, 51695019), (62, 59948827), (63, 6523492), (64, 6440729), (69, 12673563), (74, 47503802), (84, 70289390), (85, 27389736), (86, 36814310), (91, 4361385), (95, 9828435), (97, 1918308), (100, 4601455), (101, 17307174), (106, 26730809), (111, 27634437), (115, 60726960), (119, 36515305), (126, 5013886), (129, 3864152), (131, 5854346), (132, 2243332), (133, 13523783), (136, 9537073), (139, 2655922), (142, 12974024), (144, 598950), (146, 19800684), (150, 6458425), (151, 3974411), (155, 5906454), (160, 26517009), (161, 7427054), (166, 16209412), (167, 1837348), (173, 7198957), (180, 26925416), (194, 2018362), (197, 1363922), (203, 9502437), (209, 11500421), (210, 30260580), (218, 6356079), (219, 12420139), (223, 9390390), (225, 18244525), (235, 24912691), (236, 9772715), (242, 7104784), (245, 17017037), (247, 8992739), (252, 1646112), (258, 12961686), (259, 1589399)]
private def negL : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 769230769), (16, 81065122), (17, 511938709), (19, 526315789), (23, 360027926), (24, 4824713), (28, 162014318), (29, 188399968), (30, 513544697), (31, 148182551), (37, 99648781), (40, 25457195), (42, 270664473), (43, 200746329), (45, 102081313), (47, 102897760), (50, 2315862), (52, 29649801), (53, 53461617), (59, 54626790), (61, 10579710), (66, 112962852), (67, 11514163), (70, 85592839), (71, 25948048), (72, 46953827), (73, 67815885), (76, 3322836), (78, 44342499), (79, 1055540), (81, 11718906), (82, 14785314), (83, 32418823), (89, 5714940), (93, 23623546), (98, 61871890), (104, 13928603), (105, 36217124), (109, 12186854), (110, 48730968), (114, 48858636), (127, 5009416), (130, 15493859), (141, 4863492), (154, 10388017), (177, 5370948), (192, 1563693), (193, 1374949), (199, 15390524), (202, 2071452), (206, 21946836), (213, 8346087), (230, 1487654), (231, 12984780), (238, 10879446), (241, 21859141)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testL : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negL + 0 ≤ remSum (n+1) posL + 10000000177)) = true := by
  decide +kernel
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpL (n : ℕ) (hn : 260 ≤ n) :
    0.959 * n - 51 * (Real.log n + 1) ≤ ψ n := by
  have gposL : good posL = true := by decide +kernel
  have wposL : weight posL = 17737264251 := by decide +kernel
  have mposL : mass posL = 257163710511 := by decide +kernel
  have tposL : tally posL = 2159858774807986 := by decide +kernel
  have gnegL : good negL = true := by decide +kernel
  have wnegL : weight negL = 17737264251 := by decide +kernel
  have mnegL : mass negL = 247640213277 := by decide +kernel
  have tnegL : tally negL = 3077262547984958 := by decide +kernel
  have he : weight posL = weight negL := wposL.trans wnegL.symm
  have l := (logs_bounds hn posL gposL).1
  have r := (logs_bounds hn negL gnegL).2
  have hh := weighted_upper n posL negL gposL gnegL he
    0 10000000177 237640213100 testL (by rw [mnegL])
  rw [wposL, mposL, tposL] at l
  rw [wnegL, mnegL, tnegL] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpU (n : ℕ) (hn : 260 ≤ n) :
    ψ n ≤ 1.039 * n + 51 * (Real.log n + 1) := by
  have gposU : good posU = true := by decide +kernel
  have wposU : weight posU = 17128357742 := by decide +kernel
  have mposU : mass posU = 255139872568 := by decide +kernel
  have tposU : tally posU = 2913950601578971 := by decide +kernel
  have gnegU : good negU = true := by decide +kernel
  have wnegU : weight negU = 17128357742 := by decide +kernel
  have mnegU : mass negU = 209136221958 := by decide +kernel
  have tnegU : tally negU = 1940990931108779 := by decide +kernel
  have he : weight posU = weight negU := wposU.trans wnegU.symm
  have l := (logs_bounds hn posU gposU).1
  have r := (logs_bounds hn negU gnegU).2
  have hh := weighted_upper n posU negU gposU gnegU he
    9999999128 0 219136221086 testU (by rw [mnegU])
  rw [wposU, mposU, tposU] at l
  rw [wnegU, mnegU, tnegU] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]




private def rep : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,j+1 => (fun z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p j))) (rep p j)

private lemma rep_bits (p j i : ℕ) (hp : 0 < p) :
    (rep p j).testBit i = true ↔ i < p * 2^j ∧ p ∣ i := by
  induction j generalizing i with
  | zero =>
    simp only [rep,pow_zero,mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro he
      subst i
      exact ⟨hp,dvd_zero p⟩
    intro h
    by_contra hn
    exact h.1.not_ge (Nat.le_of_dvd (by omega) h.2)
  | succ j ih =>
    rw [rep]
    show (rep p j ||| (rep p j <<< (p <<< j))).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    by_cases h : p * 2^j ≤ i
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right p _)]
      omega
    omega

private def bit (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

private lemma weigh (x j : ℕ) :
    x % 2^j = ∑ i ∈ range j, bit x i * 2^i := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [sum_range_succ, ← ih, pow_succ]
    rw [Nat.mod_mul,bit,Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_lt (x / 2^j) (by decide : 0 < 2)
    by_cases hh : x / 2^j % 2 = 1
    · simp [hh]
    simp [show x / 2^j % 2 = 0 by omega]

private def takeBits (x n : ℕ) : ℕ := Nat.land x (Nat.shiftLeft 1 n - 1)

private lemma takeBits_bits (x n i : ℕ) :
    (takeBits x n).testBit i = true ↔ x.testBit i = true ∧ i < n := by
  change (x &&& (1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]

private def col (x n j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (takeBits x n) j) (rep 32 13) % 4294967295

private lemma meq_sum {f g : ℕ → ℕ} {n m : ℕ}
    (h : ∀ i ∈ range n, f i ≡ g i [MOD m]) :
    ∑ i ∈ range n, f i ≡ ∑ i ∈ range n, g i [MOD m] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi; omega)))).add
      (h n (mem_range.mpr (by omega)))

private lemma col_ok (x n j : ℕ) (hn : n ≤ 262144) (hj : j < 32) :
    col x n j = ∑ i ∈ range n, if i%32 = j then bit x i else 0 := by
  · let y := (takeBits x n >>> j) &&& rep 32 13
    have A (i : ℕ) :
        y.testBit i = true ↔ x.testBit (j+i) = true ∧ j+i < n ∧ 32 ∣ i := by
      unfold y
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
        takeBits_bits,rep_bits 32 _ _ (by decide)]
      change (x.testBit (j+i) = true ∧ j+i < n) ∧ i < 262144 ∧ 32 ∣ i ↔ _
      constructor
      · rintro ⟨⟨h,ht⟩,_,hd⟩; exact ⟨h,ht,hd⟩
      · rintro ⟨h,ht,hd⟩; exact ⟨⟨h,ht⟩,by omega,hd⟩
    have hm : y = y % 2^n := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < n
      · simp [hi]
      have h : y.testBit i ≠ true := fun t => by have := (A i).mp t; omega
      simp [hi,Bool.eq_false_iff.mpr h]
    have mw : y ≡ ∑ i ∈ range n, bit y i [MOD 4294967295] := by
      nth_rw 1 [hm]
      rw [weigh]
      apply meq_sum
      intro i _
      by_cases h : y.testBit i = true
      · obtain ⟨d,hd⟩ := ((A i).mp h).2.2
        have he : 2 ^ i ≡ 1 [MOD 4294967295] := by
          rw [hd,pow_mul]
          simpa using (show 2^32 ≡ 1 [MOD 4294967295] by decide).pow d
        simpa using he.mul_left (bit y i)
      simp [bit,h,Nat.ModEq]
    have hh : (∑ i ∈ range n, bit y i) < 4294967295 := by
      calc
        _ ≤ ∑ _i ∈ range n, (1 : ℕ) := by
          apply sum_le_sum
          intro i _
          unfold bit; split <;> decide
        _ < 4294967295 := by simpa using (show n < 4294967295 by omega)
    change y % 4294967295 = _
    rw [show y % 4294967295 = _ from mw, Nat.mod_eq_of_lt hh]
    simp only [bit,← ite_and]
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun i _ => j+i) (fun i _ => i-j) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter,mem_range,A]
      intro i hi
      have ht := Nat.dvd_iff_mod_eq_zero.mp hi.2.2.2
      exact ⟨hi.2.2.1,by omega,hi.2.1⟩
    · simp only [mem_filter,mem_range,A]
      intro i hi
      rw [show j+(i-j) = i by omega]
      exact ⟨by omega,hi.2.2,hi.1,Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
    · intros; omega
    · simp only [mem_filter,mem_range]; intros; omega
    · intros; rfl


private def rank (x n : ℕ) : ℕ :=
  Nat.rec 0 (fun i z => col x n i + z) 32

set_option maxHeartbeats 1800000 in
private lemma rank_ok (x n : ℕ) (hn : n ≤ 262144) :
    rank x n = ∑ i ∈ range n, bit x i := by
  have h (k : ℕ) : Nat.rec 0 (fun i z => col x n i + z) k = ∑ i ∈ range k, col x n i := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,← ih,add_comm _ (col x n k)]
  refine (h 32).trans ?_
  have he : (∑ i ∈ range 32, col x n i) =
      ∑ j ∈ range 32, ∑ i ∈ range n, if i%32 = j then bit x i else 0 :=
    sum_congr rfl (fun j hj => col_ok _ _ _ hn (mem_range.mp hj))
  rw [he,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mem_range, Nat.mod_lt i (by decide : 0 < 32)]
private abbrev Row := ℕ × ℕ × ℕ

private def cut (p d : ℕ) : ℕ := takeBits (rep p d) (p+262144)
private def fire (q p v d : ℕ) :=
  Nat.shiftRight (cut p d) (Nat.mod (Nat.mul q v) p)
private def stripe (q : ℕ) : List Row → ℕ
  | [] => 0
  | (p,v,d)::ps => Nat.lor (fire q p v d) (stripe q ps)

private def valid (r : Row) : Prop :=
  1 < r.1 ∧ r.1 ≤ 3000 ∧ 30*r.2.1 % r.1 = 1 ∧ 262144 + r.1 ≤ r.1 * 2^r.2.2 ∧ r.1.Prime

private def complete (ps : List Row) : Prop :=
  (∀ r ∈ ps, valid r) ∧ ∀ d, 2 ≤ d → d ≤ 3000 → d ∣ (30*(ps.map Prod.fst).prod)^3000

private def clean (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ 3000 → ¬p ∣ x

private lemma offset {p v : ℕ} (hp : 1 < p) (hv : 30*v%p = 1) (q i : ℕ) :
    p ∣ q*v%p+i ↔ p ∣ q+30*i := by
  have h : 30*v ≡ 1 [MOD p] := hv.trans (Nat.mod_eq_of_lt hp).symm
  have a : (q*v%p+i)*30 ≡ q+30*i [MOD p] := by
    calc
      _ ≡ (q*v+i)*30 [MOD p] := ((Nat.mod_modEq _ _).add_right _).mul_right _
      _ = q*(30*v)+30*i := by ring
      _ ≡ q+30*i [MOD p] := by simpa using (h.mul_left q).add_right (30*i)
  have b : (q+30*i)*v ≡ q*v%p+i [MOD p] := by
    rw [show (q+30*i)*v = q*v+(30*v)*i by ring]
    simpa using (Nat.mod_modEq (q*v) p).symm.add (h.mul_right i)
  exact ⟨fun d => Nat.modEq_zero_iff_dvd.mp
    (a.symm.trans (dvd_mul_of_dvd_left d 30).modEq_zero_nat),
    fun d => Nat.modEq_zero_iff_dvd.mp
      (b.symm.trans (dvd_mul_of_dvd_left d v).modEq_zero_nat)⟩

private lemma stripe_ok (q i : ℕ) (hi : i < 262144) (ps : List Row)
    (h : ∀ r ∈ ps, valid r) :
    (stripe q ps).testBit i = true ↔ ∃ r ∈ ps, r.1 ∣ q+30*i := by
  induction ps with
  | nil => simp [stripe]
  | cons r ps ih =>
    obtain ⟨p,v,d⟩ := r
    have h1 := h (p,v,d) (by simp)
    simp only [valid] at h1
    have ht := Nat.mod_lt (q*v) (show 0 < p by omega)
    have hd : q*v%p + i < p*2^d := by omega
    change ((takeBits (rep p d) (p+262144) >>> (q*v%p)) ||| stripe q ps).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftRight, takeBits_bits,and_iff_left (show q*v%p+i < p+262144 by omega),
      rep_bits p _ _ (by omega),and_iff_right hd,offset h1.1 h1.2.2.1,
      ih (fun r hr => h _ (by simp [hr]))]
    simp

private lemma in_prod {p : ℕ} (hp : p.Prime) (ps : List Row) :
    p ∣ (ps.map Prod.fst).prod → ∃ r ∈ ps, p ∣ r.1 := by
  induction ps with
  | nil => simp [hp.not_dvd_one]
  | cons r ps ih =>
    rw [List.map_cons,List.prod_cons,hp.dvd_mul]
    rintro (h|h)
    · exact ⟨r,by simp,h⟩
    obtain ⟨s,hs,v⟩ := ih h
    exact ⟨s,by simp [hs],v⟩

private lemma clean_iff {q i : ℕ} (hq : Nat.Coprime 30 q) (hi : i < 262144)
    {ps : List Row} (h : complete ps) :
    clean (q+30*i) ↔ (stripe q ps).testBit i ≠ true := by
  rw [Ne, stripe_ok q i hi ps h.1]
  constructor
  · rintro hc ⟨r,hr,he⟩
    have hs := h.1 r hr
    obtain ⟨hx,hy,_⟩ := hs
    exact hc _ (Nat.minFac_prime (show r.1 ≠ 1 by omega))
      ((Nat.minFac_le_of_dvd hx (dvd_refl r.1)).trans hy) ((Nat.minFac_dvd r.1).trans he)
  intro hn p hp ht hd
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow (h.2 p hp.two_le ht)) with ha|ha
  · have hb : p ∣ q := (Nat.dvd_add_left (dvd_mul_of_dvd_left ha i)).mp hd
    exact hp.not_dvd_one (hq.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  obtain ⟨r,hr,hp'⟩ := in_prod hp ps ha
  have h1 := h.1 r hr
  -- The table records primes, so divisibility identifies the row.
  have he : p = r.1 := ((Nat.dvd_prime h1.2.2.2.2).mp hp').resolve_left hp.ne_one
  exact hn ⟨r,hr,he ▸ hd⟩

open scoped Classical

private noncomputable def alive (x : ℕ) := if clean x then (1 : ℕ) else 0

private noncomputable def total (x : ℕ) := ∑ i ∈ range (x+1), alive i

private def width (x r : ℕ) : ℕ := (x+30-r)/30

private noncomputable def row (x r : ℕ) := ∑ i ∈ range (width x r), alive (r+30*i)

private lemma nonrow (x : ℕ) (h : ¬Nat.Coprime 30 x) : alive x = 0 := by
  simp only [alive, ite_eq_right_iff]
  intro hc
  have h1 : Nat.gcd 30 x ≠ 1 := h
  have hd := Nat.gcd_dvd_left 30 x
  have hv := Nat.gcd_dvd_right 30 x
  have hp := Nat.minFac_prime h1
  have hs := (Nat.minFac_dvd _).trans hd
  exact False.elim (hc _ hp (by have := Nat.le_of_dvd (by decide : 0 < 30) hs; omega)
    ((Nat.minFac_dvd _).trans hv))

private def units : Finset ℕ := {1,7,11,13,17,19,23,29}

private lemma total_row (x : ℕ) : total x = ∑ r ∈ units, row x r := by
  have ht : units = (range 30).filter fun r => Nat.Coprime 30 r := by decide +kernel
  rw [ht,sum_filter,row_expansion]
where
  row_expansion : (∑ r ∈ range 30, if Nat.Coprime 30 r then row x r else 0) = total x := by
    calc
      _ = ∑ r ∈ range 30, ∑ i ∈ range (x+1), if i%30 = r then alive i else 0 := by
        apply sum_congr rfl
        intro r hr
        rw [← sum_filter]
        have hr' := mem_range.mp hr
        split
        · unfold row
          refine sum_bij' (fun i _ => r+30*i) (fun i _ => i/30) ?_ ?_ ?_ ?_ ?_
          · simp only [mem_filter,mem_range,width]; intros; omega
          · simp only [mem_filter,mem_range,width]; intros; omega
          · intros; omega
          · simp only [mem_filter,mem_range]; intros; omega
          · intros; rfl
        next hc =>
          symm
          apply sum_eq_zero
          intro i hi
          have he := (mem_filter.mp hi).2
          rw [← he] at hc
          exact nonrow i (by rw [Nat.Coprime,Nat.gcd_rec 30 i,Nat.gcd_comm];exact hc)
      _ = _ := by
        rw [sum_comm,total]
        apply sum_congr rfl
        intro i _
        simp [mem_range,Nat.mod_lt i (by decide : 0 < 30)]

private def segment (ps : List Row) (q n : ℕ) := n - rank (stripe q ps) n

private lemma segment_ok {ps : List Row} (h : complete ps) {q n : ℕ}
    (hq : Nat.Coprime 30 q) (hn : n ≤ 262144) :
    segment ps q n = ∑ i ∈ range n, alive (q+30*i) := by
  have eh : (∑ i ∈ range n, bit (stripe q ps) i) +
      (∑ i ∈ range n, alive (q+30*i)) = n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, (1 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        simp only [bit,alive,clean_iff hq ((mem_range.mp hi).trans_le hn) h]
        cases (stripe q ps).testBit i <;> simp
      _ = n := by simp
  rw [segment, rank_ok _ _ hn]; omega


private lemma pi_next (x : ℕ) :
    (x+1).primeCounting = x.primeCounting + if (x+1).Prime then 1 else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split
  · rw [card_insert_of_notMem (show x+1 ∉ x.primesLE from Nat.notMem_primesBelow _)]
  simp

private lemma pi_le (x : ℕ) : x.primeCounting ≤ x := by
  induction x with
  | zero => simp
  | succ x ih => rw [pi_next]; split <;> omega

private def wheel : ℕ := 0x1fb792495d7d27c55cad76f8bbb39983874f2b4eafc67912c7ed6e04a68d463b99f48052de468eb1a9347a53674de1d5d65ecb22bad7037bca0d315a4852d80ad55ffac3955318b96238e9a8e148474cd1700c403dec4aad2045eb9995fb4655f95570515f7b693410bd1d593ff6700fb4ac6aa0ba9c0ad07244ae228dd72cf7fca7865da0f0a55260515d39da1032ffb8c94ddf30f5663c7fa9e73c52d077419316055c251663b0e0650020b95ce1c141a35e5ed0bc0b64af31a0a05a2755e1aa227211154c53bf44408375074af60175f907a0f662e438092775793583546db2fa9e4ff1e280119f707120cfaa8a40e61129171d936b43a46d88c76e57c76650d9d11924a5c4d16aa58a1f17c29e4e048192a6fe3f63df5f4304d0de93b099d736712506347b5256198ac60462babf3789aca1d3cbef1ea12ac576796b34a800c2e62350f6e73fafadeadc76fe6280a0be0d42062b4ea4816d567c1023b5cea5fc85da89e7ed22ae161a50e2056187e8b44838f71c293da7b02cad16553852a4a21c1bd0ea74267060aa0b2f8e427a12f3367244250143f3765a422ef6351a069c1a4b83274f592f93c6d3d592d6f54f363ac63f79e97a8f84c5792267ab03f129ad13858434ef42a8a9bcf041ca3b8479568ff2504d405a77e74cb9bdc12da36a08fac2c8526dc69c1d6494bd464c52d4be19f5fb719ce6be3dcfe08985d5b52da5ec3a8bd1f8008db33c02c7bb9b662cb26e133e3fe1e6463a4662c70b582c3bc421c876b61ec5446ede4ba29f65bc1c54e4783a9343033eb85b1bd59db8d3147b76eca81fe3dc3c9fa706f786ff50940b04ec6b41f04821cc55b0c499966d0c023aa196a80092a67d2883c8517908260a987c4ae44793a9d5d15517cdd5898122552cda6f23a2c403e2bcf82f93780b0e588acc033e54c5b61b911f5ea8c60edcc651224d03987444f6b7a6e70764eb8be13e2adb79ebe18a694c258658dfdd04b234cf63ea98d64fa44f7d8156bfe36b1813d6730275e9359a4966867d9f2b554c07d7aaed13a57cbe6710526b54af3e7c9d17c908595600fe69000d60c34f6f950abbf74ffb53a63e8507bcd58c656614ab5189450f8ecbc22da68a18f36880515b62ecac40760206d2676508ba3d688d315102cd383729e5267a889f9a39e5b806f30253340fb7d226983ce78c3c9a8f2b5965f8f77359affdb8476d6a8ce1ba8fe1229aed7034b11832d6d13ac9106fa24a803d5d020626882949330bda4dbeab4642f2fbb5b1a4373a1e58e06fa997da5a88b80aa8223ff2cafce63e157edc1d1b894dd130736c36a2947d568bd1c7b9e9ef79fcb8875121e8cd6d870a6570d9baed2ccc0ef45b5157deb0d21af10ff4d4446576df8e8d307ef5ebbcd16a948eeb3f816d544504ce05beb590db2759042187d957c42852931c709d19671e2c3b974d708376881a983d41eedcc9c70be3cb3e058b098bae5bbf26eff502aa686df684256801684d20fc7f47a388a55ea3f1427f53c8a8ef795d6f9c5cb6534f02156caa90c072ba9325944f47116ff7a90aa7eb8ba2f5430fb9acfd8186758729589defb9ce90b4370e87947f140d6902371a98a9db8f0b5f13ddb328e314d8f6b2713fd43d8bc1daf4b2c1b1d31f8d7afb7ac8c17136bede40933d34dd0d62a405d790c9e6b1da2c79d634efa261d0f84c7bd2678a4384c432d702bd029c4e47da12d0d0fc3d70f6018c1e1fdc343b1ac77cb58a76c4d41534d12a0f3bfdaa0560b15f071e9ba1beab29b488f2912fcbdb199a72818f4f7d7b14a0f28022a9d0f4f909ebcf2dbb7697726c82ffcf6e23b8f500dd2ab5d720c5123b94e80d47628ffcb867b96692b3231880789a346b2a7eab0d13b0b2e1640f0aed33d227616c84594c228fc4c7665cc8501b096e077a44cebe1d845df713c7b0e6e8b1a01427b41d9ef907ad2df7dc1fbf2ef7307066abe4f5f23641404a4bd06dd15132b55a875451e43036d16a6265c10018c399a1e24338f2ddbcca31323037e89de2fe0789073a900b0d2de035a99f01eb9a698484a1ee41ecc38be06503ccbd06434af34946285b3ea25336ee596f7ad9d609e3a56330d95d49a9828e81e3c359da67ac1ecc908f5996ac82dc6fb6a6547c3cf060f2cfec3311536418ec7b276efb74996a89f2a2ebb736bbf195486a57d0590a74855b88b39b9e2287a6a8ec3fc4c314b7257aeb8d0093838ad6b7395203c9d85ba80ef4ec6a9e356829cc227073499461b44b06bb066cbda88b171e7f34ba08f32f16cb6b3c68a7b8f8a10a3d50fa89200068e793f883d456a4a47cf451b113c25ba6d439b16f2481df99db0dd91aa4354465ec4e5ded5f80c6eab2cb630054a362445ad82c72e1c48754ca0b1b93066a2f67a34cb950d43c1d1867d3322b3dadfc6a2f4238bbcbdf04b2300cd2bde39026ed0e49b3526028546b471548613e5ab05620308db0b98a887c0a95ba3f255e8eddc0005ce17e6ed230898a5d4666518682e0de92ccef3f87eef3b17d507fa61eaf085ebb4b07aa7f5d16ce1f9ae52d6e3398969e86ad5ead8ee89d496a675303c87b18b36359175b8fb341e864d572ba8e6252cea935f313c6a4bf20183ced80b461fff8bd45ffef2945644977bbcf85d10dbee0532cbaf6e41b0d43de28078fc50d7f03bdcce0227b6d2f48fa0dc285e6d4ad37cdc1bdbc96264e6252ae6d5131978cf100458f6e8e3170040ea401e790fa6ec58438599fb65b78459e14e4516bdc9504e41fd169ff6a958522e02e03ded0f6b815828c7c39a8876ec0451ea342d251164aac93311559acc2c8ed3e326075483d73471d694464741859c896af55f043454499bbf9185a3d0e04b48703060feaa5d61b28b0ea3079c0d777057f75747ce998ba512587c6d928b1a489ff99c0e5614fe0f5e4092fa79701d9c3fc24c0bc05b790da88d89bdaec6c9708d369a6a06edd00aca8db2fc6840ddd760f4c75d8227ccafb97180bbcb288e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 5000 in
private lemma factorial_check : wheel = (2000:ℕ).factorial := by decide +kernel

private def little : ℕ := 119622220865480194561963161495657715064383733760000000000

private def tick (q : ℕ) : Bool :=
  if Nat.ble q 2000 then
    if Nat.ble q 45 then decide q.Prime else Nat.beq (Nat.gcd q little) 1
  else Nat.beq (Nat.gcd q wheel) 1

private lemma precise (q b v : ℕ) (hb : 1 ≤ b) (hw : v = b.factorial) (hy : b < q)
    (hq : q ≤ b*b) : Nat.beq (Nat.gcd q v) 1 ↔ q.Prime := by
  rw [hw]
  constructor
  · intro h
    have hg := Nat.eq_of_beq_eq_true h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d h₁ h₂ hd
    have h : Nat.sqrt q < b+1 := Nat.sqrt_lt.mpr (by nlinarith)
    have ht : d ∣ 1 := hg ▸ Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
    have := Nat.le_of_dvd (by omega : 0 < 1) ht
    omega
  intro hp
  have h := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hy.not_ge)
  rw [h.gcd_eq_one]
  exact Nat.beq_refl _

private lemma tick_ok (q : ℕ) (hq : q ≤ 4000000) : tick q ↔ q.Prime := by
  simp only [tick,Nat.ble_eq]
  split_ifs
  · exact decide_eq_true_iff
  · exact precise q 45 little (by decide) (by decide +kernel) (by omega) (by omega)
  exact precise q 2000 wheel (by decide) factorial_check (by omega) hq

private def count : ℕ → ℕ → ℕ → ℕ
  | 0,_,u => u
  | n+1,x,u => count n (x+1) (u+(tick (x+1)).toNat)

private lemma counted (x n : ℕ) (h : x+n ≤ 4000000) :
    (x+n).primeCounting = count n x x.primeCounting := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [show x+(n+1) = x+1+n by omega, ih (x+1) (by omega), count, pi_next]
    have ht := tick_ok (x+1) (by omega)
    cases he : tick (x+1) <;> simp_all [Bool.toNat]

private def bigP (u n : ℕ) := n.primesLE \ u.primesLE

private lemma bigP_mem {p u n : ℕ} : p ∈ bigP u n ↔ p.Prime ∧ u < p ∧ p ≤ n := by
  simp only [bigP,mem_sdiff,Nat.mem_primesLE]
  grind

private lemma bigP_card (u n : ℕ) : #(bigP u n) = n.primeCounting - u.primeCounting := by
  by_cases h : u ≤ n
  · have hs : u.primesLE ⊆ n.primesLE := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      grind
    rw [bigP,card_sdiff_of_subset hs,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have he : bigP u n = ∅ := by ext; rw [bigP_mem];simp;omega
  rw [he,card_empty, Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting (le_of_not_ge h))]

private lemma no_small {p : ℕ} (hp : p.Prime) : clean p ↔ 3000 < p := by
  constructor
  · intro h
    exact lt_of_not_ge (fun e => h _ hp e (dvd_refl p))
  intro hl q hq he hh
  exact (Nat.ne_of_lt (he.trans_lt hl)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hh)

private noncomputable def semis (n : ℕ) :=
  (range (n+1)).filter (fun x => 1 < x ∧ ¬ x.Prime ∧ clean x)

private lemma parts {n : ℕ} (hn : 3000 ≤ n) :
    total n + Nat.primeCounting 3000 = 1 + n.primeCounting + #(semis n) := by
  have h : (range (n+1)).filter clean = insert 1 (bigP 3000 n ∪ semis n) := by
    ext x
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_insert,mem_union,bigP_mem,semis]
    by_cases hx : x.Prime
    · rw [no_small hx]
      have := hx.two_le
      grind
    by_cases hx1 : x = 1
    · subst x
      have hc : clean 1 := fun _ h _ => h.not_dvd_one
      grind
    have hz : clean x → x ≠ 0 := by rintro hc rfl; exact hc 2 Nat.prime_two (by decide) (dvd_zero _)
    grind
  have hi : 1 ∉ bigP 3000 n ∪ semis n := by simp [semis,bigP_mem]
  have hd : Disjoint (bigP 3000 n) (semis n) := by
    rw [disjoint_left]
    intro x hx hxs
    exact (mem_filter.mp hxs).2.2.1 (bigP_mem.mp hx).1
  have he : total n = #((range (n+1)).filter clean) := by
    simp [total,alive]
  have := Nat.monotone_primeCounting hn
  rw [he,h,card_insert_of_notMem hi,card_union_of_disjoint hd,bigP_card]
  omega

private lemma two_primes {n x : ℕ} (hn : n < 3000^3) (hx : x ∈ semis n) :
    x.minFac ∈ bigP 3000 (Nat.sqrt n) ∧
      x / x.minFac ∈ bigP (x.minFac-1) (n / x.minFac) := by
  simp only [semis,mem_filter,mem_range,Nat.lt_succ_iff] at hx
  obtain ⟨hle,hx,hp,hc⟩ := hx
  have hf := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Nat.minFac_dvd x
  have ht : 3000 < x.minFac := lt_of_not_ge (fun h => hc _ hf h hd)
  have hb := Nat.minFac_le_div (show 0 < x by omega) hp
  have hh := Nat.minFac_sq_le_self (show 0 < x by omega) hp
  rw [bigP_mem,bigP_mem]
  refine ⟨⟨hf,ht,Nat.le_sqrt.mpr (by simpa [sq] using hh.trans hle)⟩,?_,by omega,
    Nat.div_le_div_right hle⟩
  by_contra he
  let q := x / x.minFac
  have hq : 3000 < q := ht.trans_le hb
  have hq' := Nat.minFac_prime (show q ≠ 1 by omega)
  have hqd : q.minFac ∣ x := (Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd hd)
  have hl : 3000 < q.minFac := lt_of_not_ge (fun h => hc _ hq' h hqd)
  have he' := Nat.minFac_sq_le_self (n:=q) (by omega) he
  have hm : 3000^3 ≤ x := by
    calc
      _ = 3000 * (3000^2) := by norm_num
      _ ≤ x.minFac * q := Nat.mul_le_mul ht.le ((Nat.pow_le_pow_left hl.le 2).trans he')
      _ = x := Nat.mul_div_cancel' hd
  omega

private lemma pair_ok {n p q : ℕ} (hp : p ∈ bigP 3000 (Nat.sqrt n))
    (hq : q ∈ bigP (p-1) (n/p)) : p*q ∈ semis n ∧ (p*q).minFac = p := by
  obtain ⟨hp,hl,_⟩ := bigP_mem.mp hp
  obtain ⟨hq,h₁,h₂⟩ := bigP_mem.mp hq
  have ht := hq.two_le
  have hm : p*q ≤ n := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp h₂
  have hd : p ∣ p*q := dvd_mul_right _ _
  have hb : p < p*q := by nlinarith
  have lt : 1 < p*q := by omega
  have A (d : ℕ) (h : d.Prime) (e : d ∣ p*q) : p ≤ d := by
    rcases h.dvd_mul.mp e with e|e
    · rw [(Nat.prime_dvd_prime_iff_eq h hp).mp e]
    rw [(Nat.prime_dvd_prime_iff_eq h hq).mp e]
    omega
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),lt,?_,?_⟩,?_⟩
  · intro he
    exact hb.ne ((Nat.prime_dvd_prime_iff_eq hp he).mp hd)
  · intro d h he e
    have := A d h e
    omega
  exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    (A _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma semis_sum {n : ℕ} (hn : n < 3000^3) :
    #(semis n) = ∑ p ∈ bigP 3000 (Nat.sqrt n),
        ((n/p).primeCounting - (p-1).primeCounting) := by
  simp_rw [← bigP_card]
  rw [← card_sigma (σ:=fun _ : ℕ => ℕ)]
  refine card_bij' (fun x _ => ⟨x.minFac,x/x.minFac⟩) (fun pq _ => pq.1*pq.2)
    ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_sigma.mpr (two_primes hn hx)
  · intro pq h
    exact (pair_ok (mem_sigma.mp h).1 (mem_sigma.mp h).2).1
  · intro x _
    exact Nat.mul_div_cancel' (Nat.minFac_dvd x)
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    have he := (pair_ok hp hq).2
    dsimp only at *
    rw [he,Nat.mul_div_cancel_left _ (bigP_mem.mp hp).1.pos]

private def atI (w i : ℕ) := Nat.land (Nat.shiftRight w (20*i)) 1048575
private def val (s w q : ℕ) :=
  Nat.land (Nat.shiftRight w (Nat.mul 20 (Nat.shiftRight q s))) 1099511627775

private lemma val_ok (s w q : ℕ) :
    val s w q = atI w (q/2^s) + 1048576 * atI w (q/2^s+1) := by
  let r := q/2^s
  change ((w >>> (20*(q >>> s))) &&& ((2:ℕ)^40-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow q s,
    show (2:ℕ)^40 = (2:ℕ)^20 * 2^20 by decide, Nat.mod_mul]
  have he (j : ℕ) : atI w j = (w >>> (20*j)) % (2:ℕ)^20 := by
    change ((w >>> (20*j)) &&& ((2:ℕ)^20-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [he,he,Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 20]
  rfl

private def estimate (q z : ℕ) : Prop :=
  ∃ l u : ℕ, l ≤ q.primeCounting ∧ q.primeCounting ≤ u ∧ u ≤ 4000000 ∧
    u ≤ l+100 ∧ z = l + 1048576 * u

private def correct (b e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ q, b ≤ q → q < e → estimate q (f q)

private def Slice (s w b n : ℕ) : Prop :=
  correct (b*2^s) ((b+n)*2^s) (val s w) ∧
  ((b+n)*2^s).primeCounting = atI w (b+n)

private lemma combine {b c e : ℕ} {f g : ℕ → ℕ} (h : correct b c f) (h' : correct c e g) :
    correct b e (fun q => bif Nat.blt q c then f q else g q) := by
  intro q hq he
  change estimate q (bif Nat.blt q c then f q else g q)
  by_cases ht : q < c
  · rw [Nat.blt_eq.mpr ht,cond_true]
    exact h q hq ht
  rw [show Nat.blt q c = false by simp [← Bool.not_eq_true,Nat.blt_eq,ht],cond_false]
  exact h' q (by omega) he

private def z379 (q : ℕ) := Nat.lor (fire q 2647 1500 7) (Nat.lor (fire q 2657 620 7) (Nat.lor (fire q 2659 975 7) (Nat.lor (fire q 2663 1154 7) (Nat.lor (fire q 2671 2582 7) (Nat.lor (fire q 2677 1517 7) (Nat.lor (fire q 2683 2057 7) (Nat.lor (fire q 2687 627 7) (Nat.lor (fire q 2689 986 7) (Nat.lor (fire q 2693 1167 7) (Nat.lor (fire q 2699 90 7) (Nat.lor (fire q 2707 1534 7) (Nat.lor (fire q 2711 1717 7) (Nat.lor (fire q 2713 2080 7) (Nat.lor (fire q 2719 997 7) (Nat.lor (fire q 2729 91 7) (Nat.lor (fire q 2731 2640 7) (Nat.lor (fire q 2741 1736 7) (Nat.lor (fire q 2749 1008 7) (Nat.lor (fire q 2753 1193 7) (Nat.lor (fire q 2767 1568 7) (Nat.lor (fire q 2777 648 7) (Nat.lor (fire q 2789 93 7) (Nat.lor (fire q 2791 2698 7) (Nat.lor (fire q 2797 1585 7) (Nat.lor (fire q 2801 1774 7) (Nat.lor (fire q 2803 2149 7) (Nat.lor (fire q 2819 94 7) (Nat.lor (fire q 2833 2172 7) (Nat.lor (fire q 2837 662 7) (Nat.lor (fire q 2843 1232 7) (Nat.lor (fire q 2851 2756 7) (Nat.lor (fire q 2857 1619 7) (Nat.lor (fire q 2861 1812 7) (Nat.lor (fire q 2879 96 7) (Nat.lor (fire q 2887 1636 7) (Nat.lor (fire q 2897 676 7) (Nat.lor (fire q 2903 1258 7) (Nat.lor (fire q 2909 97 7) (Nat.lor (fire q 2917 1653 7) (Nat.lor (fire q 2927 683 7) (Nat.lor (fire q 2939 98 7) (Nat.lor (fire q 2953 2264 7) (Nat.lor (fire q 2957 690 7) (Nat.lor (fire q 2963 1284 7) (Nat.lor (fire q 2969 99 7) (Nat.lor (fire q 2971 2872 7) (Nat.lor (fire q 2999 100 7) (0))))))))))))))))))))))))))))))))))))))))))))))))
private def z331 (q : ℕ) := Nat.lor (fire q 2251 2176 7) (Nat.lor (fire q 2267 529 7) (Nat.lor (fire q 2269 832 7) (Nat.lor (fire q 2273 985 7) (Nat.lor (fire q 2281 2205 7) (Nat.lor (fire q 2287 1296 7) (Nat.lor (fire q 2293 1758 7) (Nat.lor (fire q 2297 536 7) (Nat.lor (fire q 2309 77 7) (Nat.lor (fire q 2311 2234 7) (Nat.lor (fire q 2333 1011 7) (Nat.lor (fire q 2339 78 7) (Nat.lor (fire q 2341 2263 7) (Nat.lor (fire q 2347 1330 7) (Nat.lor (fire q 2351 1489 7) (Nat.lor (fire q 2357 550 7) (Nat.lor (fire q 2371 2292 7) (Nat.lor (fire q 2377 1347 7) (Nat.lor (fire q 2381 1508 7) (Nat.lor (fire q 2383 1827 7) (Nat.lor (fire q 2389 876 7) (Nat.lor (fire q 2393 1037 7) (Nat.lor (fire q 2399 80 7) (Nat.lor (fire q 2411 1527 7) (Nat.lor (fire q 2417 564 7) (Nat.lor (fire q 2423 1050 7) (Nat.lor (fire q 2437 1381 7) (Nat.lor (fire q 2441 1546 7) (Nat.lor (fire q 2447 571 7) (Nat.lor (fire q 2459 82 7) (Nat.lor (fire q 2467 1398 7) (Nat.lor (fire q 2473 1896 7) (Nat.lor (fire q 2477 578 7) (Nat.lor (fire q 2503 1919 7) (Nat.lor (fire q 2521 2437 7) (Nat.lor (fire q 2531 1603 7) (Nat.lor (fire q 2539 931 7) (Nat.lor (fire q 2543 1102 7) (Nat.lor (fire q 2549 85 7) (Nat.lor (fire q 2551 2466 7) (Nat.lor (fire q 2557 1449 7) (Nat.lor (fire q 2579 86 7) (Nat.lor (fire q 2591 1641 7) (Nat.lor (fire q 2593 1988 7) (Nat.lor (fire q 2609 87 7) (Nat.lor (fire q 2617 1483 7) (Nat.lor (fire q 2621 1660 7) (Nat.lor (fire q 2633 1141 7) (z379 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z283 (q : ℕ) := Nat.lor (fire q 1873 1436 8) (Nat.lor (fire q 1877 438 8) (Nat.lor (fire q 1879 689 8) (Nat.lor (fire q 1889 63 8) (Nat.lor (fire q 1901 1204 8) (Nat.lor (fire q 1907 445 8) (Nat.lor (fire q 1913 829 8) (Nat.lor (fire q 1931 1223 8) (Nat.lor (fire q 1933 1482 8) (Nat.lor (fire q 1949 65 8) (Nat.lor (fire q 1951 1886 8) (Nat.lor (fire q 1973 855 8) (Nat.lor (fire q 1979 66 8) (Nat.lor (fire q 1987 1126 8) (Nat.lor (fire q 1993 1528 8) (Nat.lor (fire q 1997 466 8) (Nat.lor (fire q 1999 733 8) (Nat.lor (fire q 2003 868 8) (Nat.lor (fire q 2011 1944 8) (Nat.lor (fire q 2017 1143 8) (Nat.lor (fire q 2027 473 8) (Nat.lor (fire q 2029 744 8) (Nat.lor (fire q 2039 68 8) (Nat.lor (fire q 2053 1574 8) (Nat.lor (fire q 2063 894 8) (Nat.lor (fire q 2069 69 7) (Nat.lor (fire q 2081 1318 7) (Nat.lor (fire q 2083 1597 7) (Nat.lor (fire q 2087 487 7) (Nat.lor (fire q 2089 766 7) (Nat.lor (fire q 2099 70 7) (Nat.lor (fire q 2111 1337 7) (Nat.lor (fire q 2113 1620 7) (Nat.lor (fire q 2129 71 7) (Nat.lor (fire q 2131 2060 7) (Nat.lor (fire q 2137 1211 7) (Nat.lor (fire q 2141 1356 7) (Nat.lor (fire q 2143 1643 7) (Nat.lor (fire q 2153 933 7) (Nat.lor (fire q 2161 2089 7) (Nat.lor (fire q 2179 799 7) (Nat.lor (fire q 2203 1689 7) (Nat.lor (fire q 2207 515 7) (Nat.lor (fire q 2213 959 7) (Nat.lor (fire q 2221 2147 7) (Nat.lor (fire q 2237 522 7) (Nat.lor (fire q 2239 821 7) (Nat.lor (fire q 2243 972 7) (z331 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z235 (q : ℕ) := Nat.lor (fire q 1499 50 8) (Nat.lor (fire q 1511 957 8) (Nat.lor (fire q 1523 660 8) (Nat.lor (fire q 1531 1480 8) (Nat.lor (fire q 1543 1183 8) (Nat.lor (fire q 1549 568 8) (Nat.lor (fire q 1553 673 8) (Nat.lor (fire q 1559 52 8) (Nat.lor (fire q 1567 888 8) (Nat.lor (fire q 1571 995 8) (Nat.lor (fire q 1579 579 8) (Nat.lor (fire q 1583 686 8) (Nat.lor (fire q 1597 905 8) (Nat.lor (fire q 1601 1014 8) (Nat.lor (fire q 1607 375 8) (Nat.lor (fire q 1609 590 8) (Nat.lor (fire q 1613 699 8) (Nat.lor (fire q 1619 54 8) (Nat.lor (fire q 1621 1567 8) (Nat.lor (fire q 1627 922 8) (Nat.lor (fire q 1637 382 8) (Nat.lor (fire q 1657 939 8) (Nat.lor (fire q 1663 1275 8) (Nat.lor (fire q 1667 389 8) (Nat.lor (fire q 1669 612 8) (Nat.lor (fire q 1693 1298 8) (Nat.lor (fire q 1697 396 8) (Nat.lor (fire q 1699 623 8) (Nat.lor (fire q 1709 57 8) (Nat.lor (fire q 1721 1090 8) (Nat.lor (fire q 1723 1321 8) (Nat.lor (fire q 1733 751 8) (Nat.lor (fire q 1741 1683 8) (Nat.lor (fire q 1747 990 8) (Nat.lor (fire q 1753 1344 8) (Nat.lor (fire q 1759 645 8) (Nat.lor (fire q 1777 1007 8) (Nat.lor (fire q 1783 1367 8) (Nat.lor (fire q 1787 417 8) (Nat.lor (fire q 1789 656 8) (Nat.lor (fire q 1801 1741 8) (Nat.lor (fire q 1811 1147 8) (Nat.lor (fire q 1823 790 8) (Nat.lor (fire q 1831 1770 8) (Nat.lor (fire q 1847 431 8) (Nat.lor (fire q 1861 1799 8) (Nat.lor (fire q 1867 1058 8) (Nat.lor (fire q 1871 1185 8) (z283 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z187 (q : ℕ) := Nat.lor (fire q 1153 884 8) (Nat.lor (fire q 1163 504 8) (Nat.lor (fire q 1171 1132 8) (Nat.lor (fire q 1181 748 8) (Nat.lor (fire q 1187 277 8) (Nat.lor (fire q 1193 517 8) (Nat.lor (fire q 1201 1161 8) (Nat.lor (fire q 1213 930 8) (Nat.lor (fire q 1217 284 8) (Nat.lor (fire q 1223 530 8) (Nat.lor (fire q 1229 41 8) (Nat.lor (fire q 1231 1190 8) (Nat.lor (fire q 1237 701 8) (Nat.lor (fire q 1249 458 8) (Nat.lor (fire q 1259 42 8) (Nat.lor (fire q 1277 298 8) (Nat.lor (fire q 1279 469 8) (Nat.lor (fire q 1283 556 8) (Nat.lor (fire q 1289 43 8) (Nat.lor (fire q 1291 1248 8) (Nat.lor (fire q 1297 735 8) (Nat.lor (fire q 1301 824 8) (Nat.lor (fire q 1303 999 8) (Nat.lor (fire q 1307 305 8) (Nat.lor (fire q 1319 44 8) (Nat.lor (fire q 1321 1277 8) (Nat.lor (fire q 1327 752 8) (Nat.lor (fire q 1361 862 8) (Nat.lor (fire q 1367 319 8) (Nat.lor (fire q 1373 595 8) (Nat.lor (fire q 1381 1335 8) (Nat.lor (fire q 1399 513 8) (Nat.lor (fire q 1409 47 8) (Nat.lor (fire q 1423 1091 8) (Nat.lor (fire q 1427 333 8) (Nat.lor (fire q 1429 524 8) (Nat.lor (fire q 1433 621 8) (Nat.lor (fire q 1439 48 8) (Nat.lor (fire q 1447 820 8) (Nat.lor (fire q 1451 919 8) (Nat.lor (fire q 1453 1114 8) (Nat.lor (fire q 1459 535 8) (Nat.lor (fire q 1471 1422 8) (Nat.lor (fire q 1481 938 8) (Nat.lor (fire q 1483 1137 8) (Nat.lor (fire q 1487 347 8) (Nat.lor (fire q 1489 546 8) (Nat.lor (fire q 1493 647 8) (z235 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z139 (q : ℕ) := Nat.lor (fire q 823 631 9) (Nat.lor (fire q 827 193 9) (Nat.lor (fire q 829 304 9) (Nat.lor (fire q 839 28 9) (Nat.lor (fire q 853 654 9) (Nat.lor (fire q 857 200 9) (Nat.lor (fire q 859 315 9) (Nat.lor (fire q 863 374 9) (Nat.lor (fire q 877 497 9) (Nat.lor (fire q 881 558 9) (Nat.lor (fire q 883 677 9) (Nat.lor (fire q 887 207 9) (Nat.lor (fire q 907 514 9) (Nat.lor (fire q 911 577 9) (Nat.lor (fire q 919 337 9) (Nat.lor (fire q 929 31 9) (Nat.lor (fire q 937 531 9) (Nat.lor (fire q 941 596 9) (Nat.lor (fire q 947 221 9) (Nat.lor (fire q 953 413 9) (Nat.lor (fire q 967 548 9) (Nat.lor (fire q 971 615 9) (Nat.lor (fire q 977 228 9) (Nat.lor (fire q 983 426 9) (Nat.lor (fire q 991 958 9) (Nat.lor (fire q 997 565 9) (Nat.lor (fire q 1009 370 9) (Nat.lor (fire q 1013 439 9) (Nat.lor (fire q 1019 34 9) (Nat.lor (fire q 1021 987 9) (Nat.lor (fire q 1031 653 8) (Nat.lor (fire q 1033 792 8) (Nat.lor (fire q 1039 381 8) (Nat.lor (fire q 1049 35 8) (Nat.lor (fire q 1051 1016 8) (Nat.lor (fire q 1061 672 8) (Nat.lor (fire q 1063 815 8) (Nat.lor (fire q 1069 392 8) (Nat.lor (fire q 1087 616 8) (Nat.lor (fire q 1091 691 8) (Nat.lor (fire q 1093 838 8) (Nat.lor (fire q 1097 256 8) (Nat.lor (fire q 1103 478 8) (Nat.lor (fire q 1109 37 8) (Nat.lor (fire q 1117 633 8) (Nat.lor (fire q 1123 861 8) (Nat.lor (fire q 1129 414 8) (Nat.lor (fire q 1151 729 8) (z187 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z91 (q : ℕ) := Nat.lor (fire q 499 183 10) (Nat.lor (fire q 503 218 10) (Nat.lor (fire q 509 17 10) (Nat.lor (fire q 521 330 9) (Nat.lor (fire q 523 401 9) (Nat.lor (fire q 541 523 9) (Nat.lor (fire q 547 310 9) (Nat.lor (fire q 557 130 9) (Nat.lor (fire q 563 244 9) (Nat.lor (fire q 569 19 9) (Nat.lor (fire q 571 552 9) (Nat.lor (fire q 577 327 9) (Nat.lor (fire q 587 137 9) (Nat.lor (fire q 593 257 9) (Nat.lor (fire q 599 20 9) (Nat.lor (fire q 601 581 9) (Nat.lor (fire q 607 344 9) (Nat.lor (fire q 613 470 9) (Nat.lor (fire q 617 144 9) (Nat.lor (fire q 619 227 9) (Nat.lor (fire q 631 610 9) (Nat.lor (fire q 641 406 9) (Nat.lor (fire q 643 493 9) (Nat.lor (fire q 647 151 9) (Nat.lor (fire q 653 283 9) (Nat.lor (fire q 659 22 9) (Nat.lor (fire q 661 639 9) (Nat.lor (fire q 673 516 9) (Nat.lor (fire q 677 158 9) (Nat.lor (fire q 683 296 9) (Nat.lor (fire q 691 668 9) (Nat.lor (fire q 701 444 9) (Nat.lor (fire q 709 260 9) (Nat.lor (fire q 719 24 9) (Nat.lor (fire q 727 412 9) (Nat.lor (fire q 733 562 9) (Nat.lor (fire q 739 271 9) (Nat.lor (fire q 743 322 9) (Nat.lor (fire q 751 726 9) (Nat.lor (fire q 757 429 9) (Nat.lor (fire q 761 482 9) (Nat.lor (fire q 769 282 9) (Nat.lor (fire q 773 335 9) (Nat.lor (fire q 787 446 9) (Nat.lor (fire q 797 186 9) (Nat.lor (fire q 809 27 9) (Nat.lor (fire q 811 784 9) (Nat.lor (fire q 821 520 9) (z139 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z43 (q : ℕ) := Nat.lor (fire q 211 204 11) (Nat.lor (fire q 223 171 11) (Nat.lor (fire q 227 53 11) (Nat.lor (fire q 229 84 11) (Nat.lor (fire q 233 101 11) (Nat.lor (fire q 239 8 11) (Nat.lor (fire q 241 233 11) (Nat.lor (fire q 251 159 11) (Nat.lor (fire q 257 60 10) (Nat.lor (fire q 263 114 10) (Nat.lor (fire q 269 9 10) (Nat.lor (fire q 271 262 10) (Nat.lor (fire q 277 157 10) (Nat.lor (fire q 281 178 10) (Nat.lor (fire q 283 217 10) (Nat.lor (fire q 293 127 10) (Nat.lor (fire q 307 174 10) (Nat.lor (fire q 311 197 10) (Nat.lor (fire q 313 240 10) (Nat.lor (fire q 317 74 10) (Nat.lor (fire q 331 320 10) (Nat.lor (fire q 337 191 10) (Nat.lor (fire q 347 81 10) (Nat.lor (fire q 349 128 10) (Nat.lor (fire q 353 153 10) (Nat.lor (fire q 359 12 10) (Nat.lor (fire q 367 208 10) (Nat.lor (fire q 373 286 10) (Nat.lor (fire q 379 139 10) (Nat.lor (fire q 383 166 10) (Nat.lor (fire q 389 13 10) (Nat.lor (fire q 397 225 10) (Nat.lor (fire q 401 254 10) (Nat.lor (fire q 409 150 10) (Nat.lor (fire q 419 14 10) (Nat.lor (fire q 421 407 10) (Nat.lor (fire q 431 273 10) (Nat.lor (fire q 433 332 10) (Nat.lor (fire q 439 161 10) (Nat.lor (fire q 443 192 10) (Nat.lor (fire q 449 15 10) (Nat.lor (fire q 457 259 10) (Nat.lor (fire q 461 292 10) (Nat.lor (fire q 463 355 10) (Nat.lor (fire q 467 109 10) (Nat.lor (fire q 479 16 10) (Nat.lor (fire q 487 276 10) (Nat.lor (fire q 491 311 10) (z91 q))))))))))))))))))))))))))))))))))))))))))))))))
private def z0 (q : ℕ) := Nat.lor (fire q 7 4 16) (Nat.lor (fire q 11 7 15) (Nat.lor (fire q 13 10 15) (Nat.lor (fire q 17 4 14) (Nat.lor (fire q 19 7 14) (Nat.lor (fire q 23 10 14) (Nat.lor (fire q 29 1 14) (Nat.lor (fire q 31 30 14) (Nat.lor (fire q 37 21 13) (Nat.lor (fire q 41 26 13) (Nat.lor (fire q 43 33 13) (Nat.lor (fire q 47 11 13) (Nat.lor (fire q 53 23 13) (Nat.lor (fire q 59 2 13) (Nat.lor (fire q 61 59 13) (Nat.lor (fire q 67 38 12) (Nat.lor (fire q 71 45 12) (Nat.lor (fire q 73 56 12) (Nat.lor (fire q 79 29 12) (Nat.lor (fire q 83 36 12) (Nat.lor (fire q 89 3 12) (Nat.lor (fire q 97 55 12) (Nat.lor (fire q 101 64 12) (Nat.lor (fire q 103 79 12) (Nat.lor (fire q 107 25 12) (Nat.lor (fire q 109 40 12) (Nat.lor (fire q 113 49 12) (Nat.lor (fire q 127 72 12) (Nat.lor (fire q 131 83 11) (Nat.lor (fire q 137 32 11) (Nat.lor (fire q 139 51 11) (Nat.lor (fire q 149 5 11) (Nat.lor (fire q 151 146 11) (Nat.lor (fire q 157 89 11) (Nat.lor (fire q 163 125 11) (Nat.lor (fire q 167 39 11) (Nat.lor (fire q 173 75 11) (Nat.lor (fire q 179 6 11) (Nat.lor (fire q 181 175 11) (Nat.lor (fire q 191 121 11) (Nat.lor (fire q 193 148 11) (Nat.lor (fire q 197 46 11) (Nat.lor (fire q 199 73 11) (z43 q)))))))))))))))))))))))))))))))))))))))))))

private structure Table where
  lst : List Row
  mask : ℕ → ℕ
  ok : ∀ q, mask q = stripe q lst

private def before (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 3000
  | j+1 => f j

private def listing (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
    Nat.blt (before f j) (f j) && Nat.ble (f j) 105000 &&
    tick (f j) && Nat.beq (count (f j - before f j) (before f j) 0) 1 && listing f j

private lemma count_shift (x n c : ℕ) : count n x c = count n x 0 + c := by
  suffices ∀ d, count n x (d+c) = count n x d + c by simpa using this 0
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    intro d
    rw [count,count,add_right_comm d,ih]

private lemma listed {f : ℕ → ℕ} (h₀ : Nat.primeCounting 3000 = 430)
    {j : ℕ} (h : listing f j = true) :
    (before f j).primeCounting = 430+j ∧ 3000 ≤ before f j ∧
    ∀ i < j, 3000 < f i ∧ (f i).Prime ∧ before f i < f i ∧
      (f i-1).primeCounting = 430+i ∧ (before f i).primeCounting = 430+i := by
  induction j with
  | zero => simp [before,h₀]
  | succ j ih =>
    simp only [listing,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hc⟩,h⟩ := h
    obtain ⟨ht,hh,hi⟩ := ih h
    have hprime := (tick_ok _ (by omega : f j ≤ 4000000)).mp hp
    have hpi := counted (before f j) (f j - before f j) (by omega)
    rw [count_shift,hc,ht,Nat.add_sub_of_le ha.le] at hpi
    have hs := pi_next (f j-1)
    rw [Nat.sub_add_cancel (by omega),if_pos hprime] at hs
    rw [before]
    refine ⟨by omega,by omega,?_⟩
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with he|rfl
    · exact hi i he
    exact ⟨by omega,hprime,ha,by omega,ht⟩

private lemma immediate {a b p : ℕ} (hap : a < p) (hpp : p.Prime)
    (he : a.primeCounting = (p-1).primeCounting) :
    bigP a b = if p ≤ b then insert p (bigP p b) else ∅ := by
  have excl (q : ℕ) (hq : q.Prime) (ha : a < q) : p ≤ q := by
    by_contra h
    have h₁ := Nat.monotone_primeCounting (show a ≤ q-1 by omega)
    have h₂ := Nat.monotone_primeCounting (show q ≤ p-1 by omega)
    have hs := pi_next (q-1)
    rw [Nat.sub_add_cancel (by omega),if_pos hq] at hs
    omega
  ext q
  split <;> simp only [bigP_mem,mem_insert,notMem_empty] <;> grind

private def pairWidth (x p : ℕ) := (x/p).primeCounting - (p-1).primeCounting
private def cost (x a : ℕ) := ∑ p ∈ bigP a (Nat.sqrt x), pairWidth x p

private def rest (j m : ℕ) := (430+j)*m + (m*(m-1))/2
private lemma rest_succ (j m : ℕ) : rest j (m+1) = 430+j + rest (j+1) m := by
  cases m with
  | zero => simp [rest]
  | succ m =>
    simp only [rest,Nat.add_sub_cancel]
    ring_nf
    omega

private def agg (f look : ℕ → ℕ) (x k : ℕ) : ℕ :=
  Nat.rec 0 (fun i z => (fun p => bif Nat.ble (Nat.mul p p) x then
    Nat.add (Nat.add (look (Nat.div x p)) 18446744073709551616) z else 0)
    (f (Nat.sub 9592 i))) k

private def okA (k j cost z : ℕ) : Prop :=
  ∃ m l u : ℕ, m ≤ k ∧ u ≤ 4000000*m ∧ u ≤ l+100*m ∧
    z = l+1048576*u+18446744073709551616*m ∧
    l ≤ cost + rest j m ∧ cost + rest j m ≤ u

private lemma okA.empty (k j : ℕ) : okA k j 0 0 :=
  ⟨0,0,0,by simp [rest]⟩

private lemma okA.add {k j cost z z' q : ℕ} (h : okA k (j+1) cost z)
    (he : estimate q z') (hp : 430+j ≤ q.primeCounting) :
    okA (k+1) j (q.primeCounting-(430+j)+cost) (z'+18446744073709551616+z) := by
  obtain ⟨m,l,u,hm,hu,hl,hz,ha,hb⟩ := h
  obtain ⟨a,b,ha',hb',hc,hd,he'⟩ := he
  refine ⟨m+1,l+a,u+b,by omega,by omega,by omega,by omega,?_,?_⟩ <;>
    rw [rest_succ] <;> omega

private lemma agg_ok {f look : ℕ → ℕ} (h₀ : Nat.primeCounting 3000 = 430)
    (hf : listing f 9593 = true) (hlast : f 9592 = 104987)
    (hlook : correct 3000 3673344 look) (x : ℕ) (hx : x ≤ 11019960576) :
    ∀ k ≤ 9593, okA k (9593-k) (cost x (before f (9593-k))) (agg f look x k) := by
  have pr := (listed h₀ hf).2.2
  intro k
  induction k with
  | zero =>
    intro _
    have hs : Nat.sqrt x < 104987 := Nat.sqrt_lt.mpr (by omega)
    have he : bigP (before f (9593-0)) (Nat.sqrt x) = ∅ := by
      change bigP (f 9592) (Nat.sqrt x) = ∅
      rw [hlast]
      ext p;rw [bigP_mem];simp;omega
    rw [cost,he,sum_empty]
    exact okA.empty _ _
  | succ k ih =>
    intro hk
    let j := 9592-k
    obtain ⟨ht,hp,he,hj,hb⟩ := pr j (by unfold j;omega)
    have hz := ih (by omega)
    rw [show 9593-k = j+1 by unfold j;omega,before] at hz
    have ha : agg f look x (k+1) =
        (bif Nat.ble (f j*f j) x then look (x/f j)+18446744073709551616+agg f look x k else 0) := rfl
    rw [show 9593-(k+1) = j by unfold j;omega,ha,cost, immediate he hp (hb.trans hj.symm)]
    by_cases hm : f j ≤ Nat.sqrt x
    · have hg := Nat.le_sqrt.mp hm
      rw [if_pos hm, Nat.ble_eq.mpr hg,cond_true, sum_insert (by simp [bigP_mem]),pairWidth,hj]
      have hu : f j ≤ x / f j := (Nat.le_div_iff_mul_le hp.pos).mpr hg
      have hv : x / f j < 3673344 := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr;omega
      apply okA.add hz (hlook _ (by omega) hv)
      rw [← hj]
      exact Nat.monotone_primeCounting (by omega)
    have hn : Nat.ble (f j*f j) x = false := by
      rw [← Bool.not_eq_true,Nat.ble_eq,← Nat.le_sqrt]
      exact hm
    rw [if_neg hm,hn,cond_false,sum_empty]
    exact okA.empty _ _

private def extract (tot z : ℕ) : ℕ × ℕ :=
  let m := z / 18446744073709551616
  let r := z % 18446744073709551616
  let u := (r+1048576)/1048577
  let l := r-1048576*u
  let v := tot+429+rest 0 m
  (v-u,v-l)

private lemma extract_ok {x z : ℕ} (h₀ : Nat.primeCounting 3000 = 430)
    (hx : 3000 ≤ x) (hu : x ≤ 11019960576)
    (h : okA 9593 0 (cost x 3000) z) :
    (extract (total x) z).1 ≤ x.primeCounting ∧
      x.primeCounting ≤ (extract (total x) z).2 := by
  obtain ⟨m,l,u,hm,hh,hw,he,ha,hb⟩ := h
  have hr : z / 18446744073709551616 = m := by omega
  have hs : (z % 18446744073709551616+1048576)/1048577 = u := by omega
  have ht := parts hx
  rw [h₀,semis_sum (by omega)] at ht
  change total x + 430 = 1 + x.primeCounting + cost x 3000 at ht
  simp only [extract,hr,hs]
  omega

private def interval (f look : ℕ → ℕ) (x v : ℕ) : ℕ × ℕ :=
  bif Nat.blt x 3000 then (count x 0 0,count x 0 0)
    else extract v (agg f look x 9593)

private structure Data (f look : ℕ → ℕ) (ps : Table) : Prop where
  h₀ : Nat.primeCounting 3000 = 430
  hf : listing f 9593 = true
  last : f 9592 = 104987
  grid : correct 3000 3673344 look
  cover : complete ps.lst

private lemma interval_ok {f look : ℕ → ℕ} {ps : Table} (d : Data f look ps) {x : ℕ}
    (hx : x ≤ 11019960576) :
    (interval f look x (total x)).1 ≤ x.primeCounting ∧
      x.primeCounting ≤ (interval f look x (total x)).2 := by
  rw [interval]
  by_cases ht : x < 3000
  · rw [Nat.blt_eq.mpr ht,cond_true]
    have he : Nat.primeCounting x = count x 0 0 := by simpa using counted 0 x (by omega)
    exact ⟨he.ge,he.le⟩
  rw [show Nat.blt x 3000 = false by simp [← Bool.not_eq_true,Nat.blt_eq,ht],cond_false]
  exact extract_ok d.h₀ (by omega) hx (agg_ok d.h₀ d.hf d.last d.grid x hx 9593 le_rfl)

private def D : ℕ := 7864320
private def takeCol (mask n : ℕ) := n - rank mask n

private def sample (ps : Table) (b r u : ℕ) :=
  takeCol (ps.mask (r+30*b)) (width u r)

private def sample8 (ps : Table) (b u : ℕ) :=
  sample ps b 1 u + sample ps b 7 u + sample ps b 11 u + sample ps b 13 u +
  sample ps b 17 u + sample ps b 19 u + sample ps b 23 u + sample ps b 29 u

set_option maxHeartbeats 1200000 in
private lemma sample_ok {ps : Table} (h : complete ps.lst) {b r u : ℕ}
    (hr : Nat.Coprime 30 r) (hr₁ : 0 < r) (hr₂ : r < 30) (hu : u ≤ D) :
    row (30*b) r + sample ps b r u = row (30*b+u) r := by
  have hq : Nat.Coprime 30 (r+30*b) := by simpa using hr
  have hn : width u r ≤ 262144 := by unfold D at hu; unfold width;omega
  have h₁ : width (30*b) r = b := by unfold width;omega
  have h₂ : width (30*b+u) r = b + width u r := by unfold width;omega
  rw [sample,ps.ok]
  change row (30*b) r + segment ps.lst (r+30*b) (width u r) = _
  rw [segment_ok h hq hn,row,row,h₁,h₂,sum_range_add]
  apply congrArg
  apply sum_congr rfl
  intro i _
  congr 1;ring

private lemma tile_ok {ps : Table} (h : complete ps.lst) (b : ℕ) {u : ℕ} (hu : u ≤ D) :
    total (30*b) + sample8 ps b u = total (30*b+u) := by
  have e : sample8 ps b u = ∑ r ∈ units, sample ps b r u := by
    simp [units,sample8,add_assoc]
  rw [total_row,total_row,e,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hc : units = (range 30).filter fun r => Nat.Coprime 30 r := by decide +kernel
  have g := mem_filter.mp (hc ▸ hr : r ∈ (range 30).filter fun r => Nat.Coprime 30 r)
  exact sample_ok h g.2 (by simp [units] at hr;omega) (mem_range.mp g.1) hu

private def slot (s k : ℕ) :=
  Nat.land (Nat.shiftRight s (44*k)) 17592186044415
private def move (s k e : ℕ) :=
  s + Nat.shiftLeft (e-slot s k) (44*k)

private lemma slot_eq (s k : ℕ) : slot s k = s / (17592186044416^k) % 17592186044416 := by
  change ((s >>> (44*k)) &&& ((2:ℕ)^44-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul];rfl

private lemma adj {B q e : ℕ} (h : q%B ≤ e) (he : e < B) :
    (q+(e-q%B))%B = e ∧ (q+(e-q%B))/B = q/B := by
  have hn := Nat.mod_add_div q B
  have e' : q+(e-q%B) = e + B*(q/B) := by omega
  rw [e',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt he,zero_add]
  exact ⟨rfl,rfl⟩

private lemma move_ok {s k e : ℕ} (h : slot s k ≤ e) (he : e < 17592186044416)
    (j : ℕ) : slot (move s k e) j = if j=k then e else slot s j := by
  let B := 17592186044416
  have hp : 0 < B := by decide
  have hn (i : ℕ) : 0 < B^i := by positivity
  have hg : move s k e = s + B^k*(e-slot s k) := by
    rw [move,Nat.shiftLeft_eq',Nat.shiftLeft_eq,pow_mul,mul_comm];rfl
  rw [slot_eq,slot_eq,hg]
  change (s+B^k*(e-slot s k))/B^j%B = if j=k then e else s/B^j%B
  rcases lt_trichotomy j k with h₁|rfl|h₂
  · rw [if_neg h₁.ne]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₁
    rw [show B^k = B^j*(B*B^d) by rw [hd,pow_add,pow_succ,mul_assoc],
      mul_assoc,Nat.add_mul_div_left _ _ (hn _),mul_assoc,Nat.add_mul_mod_self_left]
  · rw [if_pos rfl,Nat.add_mul_div_left _ _ (hn _),slot_eq] at *
    exact (adj h he).1
  · rw [if_neg h₂.ne']
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₂
    rw [hd,pow_add,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (hn _)]
    rw [slot_eq] at h ⊢
    rw [(adj h he).2]

private def idx (e : ℕ) := e%4096+1
private def lower (e : ℕ) := e/4096
private def recordAt (e v : ℕ) := idx e + 4096*v

private def falls (k n : ℕ) : Prop :=
  ((n+1)^k).primeCounting * n^k < (n^k).primeCounting * (n+1)^k

private def Entry (k e : ℕ) : Prop :=
  lower e ≤ ((idx e)^k).primeCounting ∧ ∀ n, 2 ≤ n → n < idx e → falls k n

private def Ready (s : ℕ) : Prop := ∀ k, Entry k (slot s k)

private def allow (k e l u : ℕ) :=
  Nat.blt (idx e) 4096 && Nat.ble e (recordAt e l) &&
  Nat.blt (recordAt e l) 17592186044416 &&
  (Nat.blt (idx e) 2 || Nat.blt (u*(idx e)^k) (lower e*(idx e+1)^k))

private lemma advance {s k l u : ℕ} (h : Ready s)
    (hv : l ≤ ((idx (slot s k)+1)^k).primeCounting ∧
      ((idx (slot s k)+1)^k).primeCounting ≤ u)
    (ha : allow k (slot s k) l u = true) :
    Ready (move s k (recordAt (slot s k) l)) := by
  simp only [allow,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at ha
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := ha
  intro j
  rw [move_ok hb hc]
  split
  next he =>
    subst j
    have hi : idx (recordAt (slot s k) l) = idx (slot s k)+1 := by
      change (idx (slot s k)+4096*l)%4096+1 = _
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    have hl : lower (recordAt (slot s k) l) = l := by unfold lower recordAt;omega
    rw [Entry,hi,hl]
    refine ⟨hv.1,?_⟩
    intro n hn ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with he|he
    · exact (h k).2 _ hn he
    subst n
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hv.2)
      (lt_of_lt_of_le (hd.resolve_left (by omega)) (Nat.mul_le_mul_right _ (h k).1))
  exact h j

private structure Frame where
  b : ℕ
  v : ℕ
  s : ℕ

private def Good (a : Frame) : Prop := a.v = total (30*a.b) ∧ Ready a.s

private lemma initial : Good ⟨0,0,0⟩ := by
  constructor
  · simp [total,nonrow 0 (by decide)]
  intro k
  simp [slot,Entry,lower,idx]; intros; omega

private def dispatch (f look : ℕ → ℕ) (ps : Table) (b v s k : ℕ)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq k 0 then
    next (b+262144) (v+sample8 ps b D) s
  else
    let e := slot s k
    let x := (idx e+1)^k
    let u := x-30*b
    Nat.ble (30*b) x && Nat.ble u D && Nat.ble x 11019960576 &&
      (let z := interval f look x (v+sample8 ps b u)
       allow k e z.1 z.2 && next b v (move s k (recordAt e z.1)))

private def push (f look : ℕ → ℕ) (ps : Table) (a : Frame) (k : ℕ)
    (next : Frame → Bool) : Bool :=
  dispatch f look ps a.b a.v a.s k (fun b v s => next ⟨b,v,s⟩)

private lemma push_ok {f look : ℕ → ℕ} {ps : Table} (d : Data f look ps)
    {a : Frame} (h : Good a) (k : ℕ) {next : Frame → Bool}
    (g : push f look ps a k next = true) : ∃ b, Good b ∧ next b = true := by
  unfold push dispatch at g
  cases he : Nat.beq k 0 <;> simp only [he,cond_false,cond_true,Nat.ble_eq,Bool.and_eq_true] at g
  · obtain ⟨⟨⟨ha,hb⟩,hc⟩,hl,hg⟩ := g
    refine ⟨_,?_,hg⟩
    refine ⟨h.1,advance h.2 ?_ hl⟩
    rw [h.1,tile_ok d.cover _ hb,Nat.add_sub_of_le ha]
    exact interval_ok d hc
  · refine ⟨_,?_,g⟩
    refine ⟨?_,h.2⟩
    dsimp only
    rw [h.1,tile_ok d.cover _ le_rfl, Nat.mul_add]
    rfl


private def sweep (f look : ℕ → ℕ) (ps : Table) (b : Frame)
    (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ t v s => Nat.beq t b.b && Nat.beq v b.v && Nat.beq s b.s)
    (fun _ prev z t v s => dispatch f look ps t v s (Nat.land z 63) (prev (Nat.shiftRight z 6))) n

private def run (f look : ℕ → ℕ) (ps : Table) (b : Frame)
    (n z : ℕ) (a : Frame) : Bool :=
  sweep f look ps b n z a.b a.v a.s

private theorem run_ok {f look : ℕ → ℕ} {ps : Table} (d : Data f look ps)
    {b : Frame} {n z : ℕ} {a : Frame} (hc : run f look ps b n z a = true) (ha : Good a) :
    Good b := by
  induction n generalizing z a with
  | zero =>
    change (Nat.beq a.b b.b && Nat.beq a.v b.v && Nat.beq a.s b.s) = true at hc
    simp only [Bool.and_eq_true,Nat.beq_eq] at hc
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hc
    unfold Good at *
    rwa [h₁,h₂,h₃] at ha
  | succ n ih =>
    change push f look ps a (Nat.land z 63) (run f look ps b n (Nat.shiftRight z 6)) = true at hc
    obtain ⟨a',h',he⟩ := push_ok d ha _ hc
    exact ih he h'

private def fill (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1
private def repf (w n : ℕ) : ℕ := Nat.div (fill (w*n)) (fill w)
private def expand (z w n : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 => (fun x k => Nat.land (Nat.lor x (Nat.shiftLeft x ((20-w)*k)))
           (Nat.mul (fill (w*k)) (repf (20*k) (2*n/k)))) (expand z w n j) (n >>> (j+1))
private def accum (z w d m v : ℕ) :=
  takeBits (Nat.mul (repf 20 m) (Nat.add v (Nat.shiftLeft (expand z w (2^d) d) 20))) (20*m)
private def rows : List Row := [
(7,4,16),(11,7,15),(13,10,15),(17,4,14),(19,7,14),(23,10,14),(29,1,14),(31,30,14),(37,21,13),(41,26,13),(43,33,13),(47,11,13),
(53,23,13),(59,2,13),(61,59,13),(67,38,12),(71,45,12),(73,56,12),(79,29,12),(83,36,12),(89,3,12),(97,55,12),(101,64,12),(103,79,12),
(107,25,12),(109,40,12),(113,49,12),(127,72,12),(131,83,11),(137,32,11),(139,51,11),(149,5,11),(151,146,11),(157,89,11),(163,125,11),(167,39,11),
(173,75,11),(179,6,11),(181,175,11),(191,121,11),(193,148,11),(197,46,11),(199,73,11),(211,204,11),(223,171,11),(227,53,11),(229,84,11),(233,101,11),
(239,8,11),(241,233,11),(251,159,11),(257,60,10),(263,114,10),(269,9,10),(271,262,10),(277,157,10),(281,178,10),(283,217,10),(293,127,10),(307,174,10),
(311,197,10),(313,240,10),(317,74,10),(331,320,10),(337,191,10),(347,81,10),(349,128,10),(353,153,10),(359,12,10),(367,208,10),(373,286,10),(379,139,10),
(383,166,10),(389,13,10),(397,225,10),(401,254,10),(409,150,10),(419,14,10),(421,407,10),(431,273,10),(433,332,10),(439,161,10),(443,192,10),(449,15,10),
(457,259,10),(461,292,10),(463,355,10),(467,109,10),(479,16,10),(487,276,10),(491,311,10),(499,183,10),(503,218,10),(509,17,10),(521,330,9),(523,401,9),
(541,523,9),(547,310,9),(557,130,9),(563,244,9),(569,19,9),(571,552,9),(577,327,9),(587,137,9),(593,257,9),(599,20,9),(601,581,9),(607,344,9),
(613,470,9),(617,144,9),(619,227,9),(631,610,9),(641,406,9),(643,493,9),(647,151,9),(653,283,9),(659,22,9),(661,639,9),(673,516,9),(677,158,9),
(683,296,9),(691,668,9),(701,444,9),(709,260,9),(719,24,9),(727,412,9),(733,562,9),(739,271,9),(743,322,9),(751,726,9),(757,429,9),(761,482,9),
(769,282,9),(773,335,9),(787,446,9),(797,186,9),(809,27,9),(811,784,9),(821,520,9),(823,631,9),(827,193,9),(829,304,9),(839,28,9),(853,654,9),
(857,200,9),(859,315,9),(863,374,9),(877,497,9),(881,558,9),(883,677,9),(887,207,9),(907,514,9),(911,577,9),(919,337,9),(929,31,9),(937,531,9),
(941,596,9),(947,221,9),(953,413,9),(967,548,9),(971,615,9),(977,228,9),(983,426,9),(991,958,9),(997,565,9),(1009,370,9),(1013,439,9),(1019,34,9),
(1021,987,9),(1031,653,8),(1033,792,8),(1039,381,8),(1049,35,8),(1051,1016,8),(1061,672,8),(1063,815,8),(1069,392,8),(1087,616,8),(1091,691,8),(1093,838,8),
(1097,256,8),(1103,478,8),(1109,37,8),(1117,633,8),(1123,861,8),(1129,414,8),(1151,729,8),(1153,884,8),(1163,504,8),(1171,1132,8),(1181,748,8),(1187,277,8),
(1193,517,8),(1201,1161,8),(1213,930,8),(1217,284,8),(1223,530,8),(1229,41,8),(1231,1190,8),(1237,701,8),(1249,458,8),(1259,42,8),(1277,298,8),(1279,469,8),
(1283,556,8),(1289,43,8),(1291,1248,8),(1297,735,8),(1301,824,8),(1303,999,8),(1307,305,8),(1319,44,8),(1321,1277,8),(1327,752,8),(1361,862,8),(1367,319,8),
(1373,595,8),(1381,1335,8),(1399,513,8),(1409,47,8),(1423,1091,8),(1427,333,8),(1429,524,8),(1433,621,8),(1439,48,8),(1447,820,8),(1451,919,8),(1453,1114,8),
(1459,535,8),(1471,1422,8),(1481,938,8),(1483,1137,8),(1487,347,8),(1489,546,8),(1493,647,8),(1499,50,8),(1511,957,8),(1523,660,8),(1531,1480,8),(1543,1183,8),
(1549,568,8),(1553,673,8),(1559,52,8),(1567,888,8),(1571,995,8),(1579,579,8),(1583,686,8),(1597,905,8),(1601,1014,8),(1607,375,8),(1609,590,8),(1613,699,8),
(1619,54,8),(1621,1567,8),(1627,922,8),(1637,382,8),(1657,939,8),(1663,1275,8),(1667,389,8),(1669,612,8),(1693,1298,8),(1697,396,8),(1699,623,8),(1709,57,8),
(1721,1090,8),(1723,1321,8),(1733,751,8),(1741,1683,8),(1747,990,8),(1753,1344,8),(1759,645,8),(1777,1007,8),(1783,1367,8),(1787,417,8),(1789,656,8),(1801,1741,8),
(1811,1147,8),(1823,790,8),(1831,1770,8),(1847,431,8),(1861,1799,8),(1867,1058,8),(1871,1185,8),(1873,1436,8),(1877,438,8),(1879,689,8),(1889,63,8),(1901,1204,8),
(1907,445,8),(1913,829,8),(1931,1223,8),(1933,1482,8),(1949,65,8),(1951,1886,8),(1973,855,8),(1979,66,8),(1987,1126,8),(1993,1528,8),(1997,466,8),(1999,733,8),
(2003,868,8),(2011,1944,8),(2017,1143,8),(2027,473,8),(2029,744,8),(2039,68,8),(2053,1574,8),(2063,894,8),(2069,69,7),(2081,1318,7),(2083,1597,7),(2087,487,7),
(2089,766,7),(2099,70,7),(2111,1337,7),(2113,1620,7),(2129,71,7),(2131,2060,7),(2137,1211,7),(2141,1356,7),(2143,1643,7),(2153,933,7),(2161,2089,7),(2179,799,7),
(2203,1689,7),(2207,515,7),(2213,959,7),(2221,2147,7),(2237,522,7),(2239,821,7),(2243,972,7),(2251,2176,7),(2267,529,7),(2269,832,7),(2273,985,7),(2281,2205,7),
(2287,1296,7),(2293,1758,7),(2297,536,7),(2309,77,7),(2311,2234,7),(2333,1011,7),(2339,78,7),(2341,2263,7),(2347,1330,7),(2351,1489,7),(2357,550,7),(2371,2292,7),
(2377,1347,7),(2381,1508,7),(2383,1827,7),(2389,876,7),(2393,1037,7),(2399,80,7),(2411,1527,7),(2417,564,7),(2423,1050,7),(2437,1381,7),(2441,1546,7),(2447,571,7),
(2459,82,7),(2467,1398,7),(2473,1896,7),(2477,578,7),(2503,1919,7),(2521,2437,7),(2531,1603,7),(2539,931,7),(2543,1102,7),(2549,85,7),(2551,2466,7),(2557,1449,7),
(2579,86,7),(2591,1641,7),(2593,1988,7),(2609,87,7),(2617,1483,7),(2621,1660,7),(2633,1141,7),(2647,1500,7),(2657,620,7),(2659,975,7),(2663,1154,7),(2671,2582,7),
(2677,1517,7),(2683,2057,7),(2687,627,7),(2689,986,7),(2693,1167,7),(2699,90,7),(2707,1534,7),(2711,1717,7),(2713,2080,7),(2719,997,7),(2729,91,7),(2731,2640,7),
(2741,1736,7),(2749,1008,7),(2753,1193,7),(2767,1568,7),(2777,648,7),(2789,93,7),(2791,2698,7),(2797,1585,7),(2801,1774,7),(2803,2149,7),(2819,94,7),(2833,2172,7),
(2837,662,7),(2843,1232,7),(2851,2756,7),(2857,1619,7),(2861,1812,7),(2879,96,7),(2887,1636,7),(2897,676,7),(2903,1258,7),(2909,97,7),(2917,1653,7),(2927,683,7),
(2939,98,7),(2953,2264,7),(2957,690,7),(2963,1284,7),(2969,99,7),(2971,2872,7),(2999,100,7)]
private def t3000 : ℕ := Nat.shiftLeft (accum 0x10401000040400001410010400000401001000440040410011040410441401400000010440400040050410001011440000401401400050000011000401050050041001410001000040040400011050401440001010000000401011000050000041000001010041041410041010410401400401050410040001011040450000010040040401401010010050041040010441010000440000410000001000400440000410001401411050440041010410040440000001051000010401011040010051441400040000000401011041000000441400450000450400001051040051040410410000000440010040010410001410010000011440001001010040440010400000041041400411000040400400050050441040011401040411400401040010010401000000040011001411440000040400011050000400400410041050450001000041040400041001400000451040010050000410441000050010010400010041010050040000001010401401410050050050401000001000051000411400040041400410001050000041410450010000040000440050450440001011000401440010050000411000401410000041040401011040011400400041040411040010050040050041411401040040400001451010001000010400050001401400440050441041400000040051400001011010400441001440000010001401000010440041001011000440401 1 13 4201 430) 60000
private def t7200 : ℕ := Nat.shiftLeft (accum 0x1400010000041000450000401001000000050400001000401000011000411040000000040000450040010400011000050050000000440000001401010450000451000400010050000040401010000450400001050050011441401000010001040410001040010040010001000401000400401010410401000011040050001000400000050440011001040000040401010010050000000441040440440000410010441000000040010411000001450000441040410010000450440411000000001001001050010040401000041000440001010041010000400410411000041401001041010001041400401040410440410001040011001011010040051000000440010400001001011010401401400400040410000000051010400000411411000001400001051000000440000410050041001410440010410040000440000041441010410010450000000040040050001401011000010000010011000011040400000050000040400041050400440000441000400400410040010001400001011040040040410011040440000010001000011401401000040051000010440050050040000400000401040410001010050000001040050400041410401040000000401010040001000411040050000440000441040040440010411010000040400000050001001400401000451000011400000040400001001000411401010050010001440410440000400400010011010440401410000040441400401410000050000001400000001040001010050400041000440040050400411001040400441001400010441001400001010050001001040050441001000400000000440410010040010400410450000051401410041040010400001051000440400010051000010001400410010440041010011040011040001040040000040401050010001441400000050400401011040000001040000450010050401400440000440001010411040041040411011010400041001440010050001010040000450041010010000000041000440050440000001401010401000001001040011440011040000411401401000040040441000400000410401011410010041000400001050001000000040050011040400410000451040010010010410000011000000051001000441000440441011000010440001000440050411001401411010410040401411000050400010001040001000001000050001401001401000400000010441010041440 1 13 7201 919) 144000
private def t14400 : ℕ := Nat.shiftLeft (accum 0x14020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29 1 13 7201 1686) 144000
private def t28800 : ℕ := Nat.shiftLeft (accum 0x110108001400444011000104044444050200040508111008011414104510411105010540000544014441208150101010145400544011101440504500140108401000454448109104144101105104004004100054108001440114040111054500041400114100404055009100401144644510010004144111118005451104100014100440404101400104044004650100100011104245000110100444400505200041100540444008100144010140004114404005140005100408501009014150140640040114055200115010114404444010001001040504141004110011040051110004410540215005100414004540400108014100140545205401008004014004004140115005005000504101450005400144051050105045444014001014044544100408114050040144004104104508110110004501000515108104441000140100000511200001104200115040401049011100500401051100141004150044101114008140451014101404001500115010444044505010410144405504108554400401058100100500501441019001044150040000450504001140204401104050111105040004144104010100104014010005540008504105000050100510015014045104014108000540400100510214444444054108005400040605400104404104415054004150404101054005104140000451210010140510141201401500150011008044000415501204010244401041015411108040110000101108204009104150544050000009041400510140110054500115504104005440410105001410104104404005110140011440105001004500005110514044401041014011444200009005450100240444104441100445115100010104204054011410044544440104040404001055114404400211001005000040040404104144008214000204500500415404115010108044440010511044115400104040008104054005440044100418101144000550104200140004110544000004404441119000010544100011105110104040450105044100511000005104104101009108105100504100004450100215400014044000044014115010444044410114011044150104100450500115109000110104550415110005000100048104400000041555100040604110400214441404141055004505204440100200104000001159005000144010044201105444240008004010500111010118400000011500110440040405041004404040440014204014104105105110050000541444005104404504449114101200010041204004004114119115001544140441110114200100418105151040110004111440100640408109140404544404210005100111401104000504115015215010004501510104104100050454004444000101045011544204601048105000140114405101004104144005014105504541010114410004240000008101044500404204114504100154000100144400000114004144040141111401504144004008405004510101100040544505454004411104044444004510004504004110440108500004114011040454408015044000011551104440240140515104000600500101105004240410114105040104404051111514048050440211001540400004000055404000101100405540505104008410144504140005000104044400105500544000011104444404050408000100040150005111010408155051104545100405004104011240201150005004100501444104010140104005104054140140014215050444104104101550504101141114404144004414114441500140551101000004440108005114044411041100500104110051011140040154505110404104200444108401240010510200000044000001015405000555050100041440505104011010544011411100140100010544104511204150014000040204100501014401600104004018111100444510200404508400045005450508100444010041504104509011154004150004108141500000005005410040005005110405004510050204405448101104004000544641455110105100444445000105104100554204441400004004114450108000510111405044440514204054048004040015400244510040009104400044104210115200150015104100204451005215040604600005105004108440408008011144610050110444140000010111011400100500200441600104015110100500444018105401144000000005510040145410004515444500149005510200011444105014000510045100404108151441110044140004115104441144000101009011044150050100500108004014015104008141004114141100240545200410404050044004100540001514105010104001504014000108401140104145400114004011004144411454010114404504040110441504144111210040040500119100010104045044004510140144 2 13 7201 3136) 144000
private def t57600 : ℕ := Nat.shiftLeft (accum 0x454644160095050411504544865504216605614500059101105014545501870244105908451554519001451315160104420105204904444025854014014816a95528155d11114a50444415121001421048684405104041408650a11a45511454612405045240810a1641651241015514880151644161004185102509420052550092005425d514502505148104061555a45424845500011211554840110110119120104208951724540145004812458460904894419241520510454216518114414466554754051914512010550044861300c11508150064514959105484445194505208551900551431510815444002014900010644409144545011491944411254450690111829209474580400d01102554519455931109491018510015449514544501400611415520160051959044409564950056184414201404058144911445208215515659144421128504940108904224801904252064505515998408504242444004221541419944104540928051148001500901106585008114214154444818000434601541654310520540514490195465114460984655451541250c05442851505445454194954415121554069001645550e14141515049540014555105409144060406465514415549144518041554510501541121405145509914201684544150954604440515552010449510150685550509211554a5611060501891051541060514495455250434805415410054110481811815405671109401041420090d58118025141690042104444162414450044d548108405460955640809100490805155945104119024604912154010454152124551550058941565001161454551059215514045419825524114268501560121054419245904211408055155a10144a5084096211141480450590491054946156444120420412100142047050a91014424055430a540550584951500540948141d05524911558925411550054580555d6445404598464441814150541961101414681481054401501a01445034452590106502540846660850045154111910492150044182121811012851502034620041451546851084465076185115904489121800052914590c0685115152550111454189101119489509604141215542a9105500475014801051424054440220502145014011045011315514509444160118525518942436161501548104461546024180855444542114558001950405514521002015506054554145625116465415250924150094500081500668110111542456245045804496101602120049558014516814550621020028048504548911820040518611955224080d4011591610980419414150151515141055042140552454910041555895048050645a20401046161055110411900508946070401446446520562801051490141515c555490005125a0252848445441091446461554016855002045408950560021185504485471d44142590051551c49044d94255014450851441114545061495455640805111095420191531a414400291419914554014045531155151844815429414411500600511945115680115500904528481915024100450645115055648410454514904805054415151565604824225925224118024645046960511520054421844214241505910920444248109110c1861442115414054291140191425401426842440444442550549545464092261410050c915544451168458441050156000464255849045548d44040614611884124180c60155510159525502451460414601455508014508558150955545405544805611454445001401601121861149549924020408155525609010610252405008520505882900a040688185095454549554545104294145008149104645561819a5050d2041195441450452646461492810451045046058458150560915049042550455493148950551165011814121650130805445010401100a56060864082000c611904915015025501105754402415464548508111109459819005104410510564051415115410549290544514861954504105218555165056614418044544682522504225444146550546414504954840514548464541904509560050404405904095209404854604445a1051023614555458571441054951480845241050a4555905461504149149201448440511605646140115022014500548540580849044514215440445402545615085682545664116055514919255251408048404548250200a805820550511151504814945511506194021040821c100458840e1111551528845101514501051512555890465061891054214a0150505401155050152080148725140144591545125598400485405444451244206409006154694055445145005104115455454290a4049105418708654950014462544551915581a152085a400040215151552011815180414255555811500416564861090594841505148415515941565452501 2 13 7201 5835) 144000
private def t115200 : ℕ := Nat.shiftLeft (accum 0x322212221032110122221211102230020031212331232002222122121120123011111113221222130110020121212231221031122201011323011320231310122122111123100222012011210200111110110021211302322212131311132200021121212131122101110100213010131231100203222101310120311112210201111122103121010131213111020220222111210123030031312020012320220214000421212201111121132110111112121210221220021122121002112302122211221102131111111110033101040021202101103111121211120321222332000120212212131222011221042001201120211021121011111123222011003022122021222302201110121201124102302111130121220230000221022231210002331010010314132102221111132001021231102011222212121010102221100020220423121112222132121221122210131202121122101221102011011131221222311101123111112130212221202131013231122000020121011131232011103011210111111112213111100320022020231141322011132112012012020212102301211122221111140111220112010211301121020120112132111110022121202220202111040201011102121320122031120221002222100211001110210212022222130113120211122221320022110111111302113002122231213111211211101130002212202120112100221221130213212022121111212100231312111100001221201221002022221021000210121212022110111012023023200213011213032101311013021201021221210241311110213210102022301212301111300211120011213111131021121222211221323011121132121012114112012211122013221111221021141220231231211101020212120211210201201120222021030112321320131111213111311013120221031222200111122020121032120211323223111112040221121041012102112210022231100330201001002213001121221113120300331222240101022132121330102011201110110041221022121312232101122011113111221212121021113011201131021201110222110222013201240222001100031302011122231112112102114001001412012111000212213122321111230201010011131221211121120112221112032021111021010221221121011112001221130211222132101331321202122021221102410211210120120120310221211012113101132211012200212020111320010111202032220211030131211010123210203112011322023111311120120103212122111220111102111101110131112240200234101101121121221112011222122103111222022110112210221023131210020212211221121122121101020203222031322120022112220122110022031120120212123101121122201211011011122110023211112113012310231220020311502111000210211212111210231112211120313021141103101121221220111230322010210121120111021011003010211112132102111140013320221221210120131212021023111321111101201122210111212132112031221121230011103313132020020111303130031301221122101312121011201040221201223102011222321340100012021021201113112021311100022210222223003103121141031101000221212121220011021111020202222111312022011212112121211122222031231310201312021031000220311023111132211120132301121110120211222111122321100121220100003111113212210111110121123101111120131131231201020131231241122211100201023110021312221131113110001211102201022122310222023011222212211311123111311331111021233112111010310231102101232202141113022012011230011031211231112202121121101022112211113021112112130312030210121020013201101240022331120132122320210110110120221111122212121121201021222213211112131130201211111121121131410222211212231101103132211201130012112020122110003121113211110022021200200111010132021011111200213031111111212131222220210101031112222312300123210122031311123112112222122120302112030121032112210111314122032212000310123303121131031120122120221112111212202110122132201121220200120111101111131032020112111112201102220010313011321020123212021102122113214112032122141201122221211030323021230221122102030222121210101112112112111112121011000110123011120131211202011321012122211201103211121012212131011012211142121130022202121131031222212011131032002000030022220122203001211122220100133012101212032211322112110033111122212110411230111210320002211221123021122032220022211122120210021111310102301022041110120212122130232022012211102203110201232310212231221011310212120131320112203121013132111120203120111030241102220121111213102220021221200102121212012120012212041011011201222112001111220221111002232001121210111123120021011132221003120220112211041312240221111023311120210213123303010011102220220141111112130011011310112101310221101034021012212231013210131122120021202101022131021110012002211111111211131210111021231122111211231121202021211143001111330202113010213220121010410132021122002111230222002012212111220223021032222121221121311121112011002231120000111112012141121031020123141010121122213110310112103121112110023101122221120102121122112212122232130110220111221210300021121211104211220201111031212330213130040122210313021211211120012132300212100311011211121011222101021131231121101121113210202131111031002012220012131112220212100312100221121210311012022142242121121112212112021210022021012223211222001113101200121120032210002221112112000010212212221123221302123121111120214101221110231131010311121200311131111311130212103032011120112112022122121202030122321112013121211010012311101112102042112222111222023110010021212300022032030124211220210121222020311002241221001211122220101131123101120131130212202113212131222221211211301301121402123110101212132111241021022111110110213121220101230401202101153011102322102121112212030112222110003101223140110422112121131011231032231221112230123020121131203031011122112111221211021021040141101220111102010121112230212121122021301121202220221230203211130122012104012202023120112011311121110240011121131112310112212011111412221212021101221130222113021103131232121211002212012110121102122113021130022012221210301113202021121130202122023011050101021111131101030032220021212202112121332210211012003042001112031011001231103030201312011211002222330101112112101110102312130130131211122120022212040113142132100212211111201201312222112202112210103002022212211221211320322103120022133011221112121222111102200132121121202111032131020213102012220222130314120101220031111011011112131112030112002122113320121131131202121103111311212032101211222012120121022200221031110212031122222110211122212121200102322101213102021222201201301232221213132132212111222102021212110201122112101201232012223321011114131121311122111222011121121221020311222011111111310112300012110211123220213112122110041230022210102021211101231221101212012102111302131132102122012221121013310120411000331231212311013221102120221211222201022112012111011321301120131221311022111110232032101210231120220102121031030221010011222120010221332020213022121212230111320221110211321210131022102002022211010221311132303211211111041103131002221111223222110222210022011240112112021232112310421121022211302200121012012102221211112232232032202111202012020212222221102120120130012112000312001231221021211021114122101013130021321011212020333002140211002130131231223020021210121122112031111321102142011111401013001120252111321110112031022122000250141021122122211100112311210111221201322022121121211411131321011211112211012112111120222102222201122012012022111114122101401130122112302211111233120232111120002100221012221321212113111123231221010131210013013310142212223101231221220212221020100222201112201122121012131211132030111232112211222312111221120011201110132103101310213221300020124111121201302132012121120011302222110012130301310102033002311022302221222123031120021212300131013121111221220202210131212122221111213002121220101101401211311121210122110131121310021112102034222223322101121132121111030111020333012112 4 13 7201 10888) 144000
private def t230400 : ℕ := Nat.shiftLeft (accum 0x403225122031422312232353102312222023430214223432232122155532314022334331212225002512043221312312243313302352315232242242233032313433442322321122123133522223212512333343414324323122223432313222222331222323252211342333133023343321021232414333212122121421131331611122122323203231435133314522232122234212311332224515621313333151434152522333243401233215232501242324423433215112533212313212011242302334231422142432131312313520230534132222225130412113221232323323403311223133232213243123201233123132233315432212322451522043311524223332531251411433213433044425324343112625330134233302232235422243222243123114233231131232332424134212412434024341332423234212224213423424222513332231311332111433234122232322522321234311311313213221314311343213312332233313411224033322233333111432123231332333213314517211441323324431213352443214213303233432343313402232141233235221213325226240334314222304330233324324242332342244213442512242322114242233323133342153433541123241221224201123214346233223431434344241234223311212114322133315232122131414402434523213142022132254323251211432225231254413123120421321322133042134333021221233333134323032422213344313321342223104143234331532124144222123235321234433044422125513314111440122333233204642211302212715301134422312124422332220434313112413331445322212132124203511411552253312322243015041434353322330212223624115212433431413243223333322313323342401422034111121321343471113321413024513124133433423221311213343323233321353534223224233423331154311215212333113331230102323334431232122211035331320303222533434414211421542335223223211512332434112123242323214323342323134211423532333322141333233324213113332331233225231222343231336221322422332514233232421133434433112122022230232306351122340403221224223422324522223503223235221224243004230121011542432223235041154213332133313332120423241131351322143252201334411234422310433424133222123122422023233132303432132141033331411123213424312242233223033422334332233104323423422142231222313341523252333125144133212315322035222314152313223322514100042253241231424224213233122420123232213315120433234422333212431621423232122321422321323232421225422642311421422433351342324505113222323312526341542312325222333241211134431323232244240332226222012344435221333252134441224231323452213204231424242333222412521023430231333162422132302132323321231321222225313225122111134143232215422424055214213323322104362231251324123415222131332324134114312324432242323333115432333324221411331223253321314233432324331222311421212324132122243123125233433314130232333243221303312123403343242411304143332134412333143322401432504333313232241333323212133324231322012424222223532202433221341212233245323315422341211313123313441222133132424323324212641345335124233423531131140233402333424333221122223303134024331264212133223443342341023314405411332142342242202124121322135425233133201133131115152314443000323323324413152132140130212122331323241303222242213231422223213412443220213433233423332221214235223124433442303421301425223332534322322310323313223353441224312333215223412051332315134224421332230225232315222125522335323123410533323301243121301134452404322441242431341225013425405402522031134421353100222113222024423500332202121143123232232322532315213252145223443143213331137142302412301224432543532203241323322332144130403122124124220323122432111431423231322336321333011213435440324224332124025252516113321721343143223350223422151112342322242234141113412523453233311433221414234323121233233424231223543314213353313312054220223211503135415413312122341363420143232312242322320332511463211343311224632412243122332402203314344217112324111323422511536332223243222222314353342423332101233113212433333423132421122303324546121221423053212333442113425241431322121234321232312332245132350226214312323312343223410245232220522156223412242522132423131221525312112514116332221112221422432312112312422401521225333443453003131552213234313322214433331122334132244313524343122302154235122131324123332232233222222322533432132125333321332153232214222332231203424412222534224332312414323232123221304125330033154232223433313214204354022343234241223202343313433331112422423422323523323024134343223123135324223321214232412125303203244232121425123224531323316154250442332121235232410223515432230122021254421314331244351323224311332433113354414224323333133453124025234312123302421313332232254014202251233324015211425340341320531214524223044143124421042336304421224203415113134312413231243231442533233150334214224352243223224243212514314343132222413353442221136212315432234304241440513311423233243421533221433223322523233214142221242342523334112314023332231212424034323223141155134131544323032523345211132443222512224511403325134321214333356103424130222323430244012314331152211422232422631204332512323142134141131223322312432432232352133332514313411222223451312361120532231113330114242241214321541422414133344123412043333424214224321321314223420333225343422141035133344323343132134434332221422244322312322342433433126244111414245333342321223612123102513232110514423214233340144323311515303324304233533424206132144142332213422330223522123241434222142223420212423234233112133322242503233314134113226203332421132122241252302434433144143204114431322232515532313102312142222432213313532322542124012322234434334213342122213232431112421221413343302312233224422233342132323124052240143321333203332314413224224224311342213616043332432023314217332225033313232123323243233542444321431224402333223314233311232112252311321222302123345135233041102134332232435334112201211423420131434234243242102512223422221413526433233342333123513522421411243322133514213101302334412422423230550241032441332302253142513435222542530041342433311322345332223503633320215214422412423213213133335312340321033251123115334223234433321232125323233210522224125233230402134415023132342342321135223322342241421353435203123242334323422412315223224224622343113112420313334343222334213214034113211032431223253242421323222123313235525325201342223522322232314322230433313233144113322432344215222423513413322322104241323331245141243422334315135533122125411101232322123203352342606453443443242243321124434232204632111423231422223634321143324400425223330405323431143324135511234221122342302333324144253123032433503430252431343212142112532422342214331332343411501212424133423034323223021242433134223313224323341212144112152420243233261233133312205342103442112324432532333422432213532332226112143221215314325331323212232303212232422422222310353223342425113315331245123210526243424333432442222021232401422322125413431453225414232524211303122123245041341223122333224223441114331533211233224444213224553135135113352533111121330212301312443331532223221333326313223314421130263343322441323332252225233514314232334216232133432133210321327303532423422521123324333412124142213433233253143032501431332032351233324441342443513315222321314331042433415332120431534022122314232343123442412231242330244351531244225314222625113224421324322342224213230331603233253232341413313335213234125223122312424322433302323323341343515143512411432403221111224332153232321360242433203225132422131323222224224211413334131122222412242542232525132234323113432363331222423201315232312041442331422301313334132232332233341210232342304233520122253424322435112031333241431522222322321 4 13 7201 20476) 144000
private def t460800 : ℕ := Nat.shiftLeft (accum 0x3544356546455661357566424655543432663653664563463474566434775664525366665443353484438753632648522437717447653846374630543333243625423555662225a54263365664752434757656244446335233593465744554576537726953669652355545456724765576442755744648647327434476444253855465848665235539334353444565344364346554644533555624542585355664624744a4225646452744622541458143455344565477563453365755457355553334385375136327476752457745454335445483587543653443446634577434626645336365546745785464344566654434442346545813633446553286447463367463645446269535535445644452566663463587475145563655635353334654574447334464447548373464273637336445644334346554565466465729246463675352894424574546456567435352965258422632674536333574644427557484256773666782533366764346464465230575537453265252255554764695554433653413443275664364473475645546444465582547564734564565466243645666644844555637532444253854568464624766365625447354565678275653361333353564352576557775457656355344245576656255547930476555175544464255566462435337454384547371646443848365527565447545542b4344655635375232633855338636375633353353454577267143466624257446446576556344334325748645754365263452646437765574464354427442744825365676942741437816424565354225355654616353748a1545852257346463745462734632566875377555323550546854486438434614557335834365583524334943656637802666254435535545237335657534346467356465463463552447337357540373624554463545543633666376a174833662276579555633355537544375676445351747635512465624764835227124647477444535354335554665743664356554365555567554667454824571336546356874553566415376774913776634647545239325268537166734456764534276563974665457241436126754534394583334364567378536443352775454605737454644335655366436354587354425445386465323275355765735454367446344574356352447687453733588325467466545334557426744533544443465724745453533245264645744646336646754865665446634546556552546177454335433755644234582642535553456334486337858564465746345484564624253532655265337676354354782535244875666365375364357275845624374826421554665318857734775563263552453449664349546648361553455544565555465564645466152657445422666574343555a44547723854457553444657427433446344555446347455955724543444675746563122aa56326554737342372253636583a445345747656555658175424634725525466673172444555657539257354932827355276268637363532773245745534455543535257344746454334557555753564644543654643474356543546462357476364447456616674343846753363491825635554653453569466452286353923741653575524654767455476533635646775755525553436534658645466565444465654345528345146553464567a258336754335764465843552478845443644565476445564656436256445375544423533745362564624164634537655544773373434748658471747653743245264582554533855545566574345957646437374255233774283654126646484355937646435471464665256564544336446543634449547632665341545445353566334633635236554343144569454334827434675354384273474525566452264655354454464543646586466655654245475344545555456842735665554343038643458645265238665766266556355634474455845325376638434464631741578444647747342549525457825735334424465265776364452458946637334724344447644363585447446268355651673754345443583347353564777625336267574165565566874534444446762846443346532676866765536443548744563468462344475545354534378335434344354744442653645556456543343569635473644674547654257513336335645144638566535573363476453543666475464352554769424757476423465764746454556326551337545556568856573534343645474665543546665745572315523485574785556552757575543662453747615266554666764563523454857744442646544463565555526145338455656634532432756482155552574466725466636564555476227326455673466724773535166739644463174866437621753633655356866355657577443464285334533345653525427864446165572664444755447435555355555368583285946563325544357682238456456434855348447273734633678673185554344331474246566544473555546554726573544354586555547866634549437534554a2a648535635332526266252537586446242465445664664077443467734386942434455652525427549655574464935423256676577345354546635564626455735574453783393248362654654555472122546535647276564436344537726632355666245456535466765255389544545474a36344a523563545736373654555355475333454453638446655595165656655635675543446266663267354764752634236575463366453557534477253335325567345753475367466444467366736565651445253755646855667336328655407435674634841274435450534677395764452575562455133775467446566564573465747442562635592446536673765124583756567638444a545713845552343675556324625246742577533458244464476336625236745862518666435535554331633453337350455836564764543536654443557355755635445597532437646666436774547266155366454346553455363a55473568364668536561437527366234373548466474464424373457714346338363635456342744574543575833362652455432936244565461477454743675456644882336763146452537661554666354473634473534754554664576654263465655314646375471347434763433554693356567457555754466745686344575546665524543627865432626546254565484458634547546331673668664724464624435635a566464435632436354656485755546635663477526536661742414a3488573662465435425945732385545455465384665345753045986634843335364645565455575647455754342538653754832744555872536444745537643527564564336533654355628653846352374862764334825749333426337766856652655646565635442337493656657556166747475544534454563454526635263664136554762365536353448533653546273635556745476676546366757564574636436641b575473536425975546573374424265446373747467426653944446236644555565455565575437567553366271445636479553543644374638565645334675425565645456433379565535753754646574543566437254663544627445476452584552444567358748365528429655442544644565715849592155864686564461277478435364345346844846537355623435644348481833464447252468675655446614552469574555356324347423477753676744687432572443142463355634755644842697854555476744538363545534776145564344575365256225673888565337843634334733335552744668574335256644553665758315676436564436336426745548456355354566474764554445554452965745435746367654476554455235564667565526355415673327554755627275742244654565634453242646377646552387582663555285414579654365469345655342455745546557631264555253485573256672664458295315574352155454677675545764765558245465624536434645158534364448945464333366644833574656646654472761466307355545275745824587346816375354456566635645425635454555544463374555727437775456555484645745458537616b5625235264675734446556745242435565663646357555374754673854735745255651786325557256457455546562469434553466844542728686467572855286467647834455558533264453124946737246654854437731746645576735757644333325555444657555863642635471635745845645866354544438643356554564455628446353741763474555665475363155346936647467846652565427547357466355447645523526456455235265644553524544963758537245655765453544a6464463856553754565544346454556477527546455634441934742456549379357744843543876644746366454663644545794625265844463502772565565638555338553356753474546568454546455553554575643677952645558452964362756255765647735573532544436423655222545355544565444684465554842434667747385372562574744454528757634622874832559555713565455642576773554a5266544458435733633336455555536545356757767644677456248364557547337568625253a655475145446536354646554655585554466363664459468467754444655543565652347656865543548554846785854355544433646434473466446435424473856893854564457574556664627737661243824758564344545433266346564445964 4 13 7201 38516) 144000
private def t921600 : ℕ := Nat.shiftLeft (accum 0xd090b0b080c09090b09070809080a090a07080b080808040b0c080a070d070608060a0608090709090a0809060a060a0c0507060b0605090a070707080806090c070b080a070a09070c090a0a07090809040708090b0b0a0a0b070b0909080c08070d090b060a060a0a0d0a06090905080d0c0a0c0606070d0806080b0a070b09080b09080d07080c07090b0a060a0b0d070c0e060807080d0b0a070c0d0805090b08080908080a07070a0609090a0a0d090a090907090d07080906070906080b0b08070b05090806070a080907060708070a0a080d07090a0d0a070808090c0909060b0c070909080a0705090908080c09060a080a070a0a07070a07080a0a080a070b0c07080c0a0d09080908080a07040c0c09080b07090a080b07080c0a0c080a0a090c090808090c08060a0d0807080406080b0a0a0b0b05070d08040809080a0b0708080806080a0d080909090b07080a0907070a0b0d070c0c0b080d0b080c050608090907080a060805070d070b080b0c0709080b080c0b07080d050d05080907090b0a09060809090b0a0b0a070d070a08090909090c0a090d050b080508090807070a06060c0a060b0706080a070a0c090a090809090a0a0a0606090a090709080a080a0c07070c04050c0a080c0809090a0a060c0a070b07050c080c070a040b0807090c0a0c090b0a050c07080a0909080a090b090d090d0909060a06050b090908060a080b0a08080b0c060a07060a080a090a09080b0c0b0f040b09090908090b080b0807070607060c070a090b0b050a08060d080a09060807090c07070a0b080e09050a0a0a080a0c060b06070b0b06090b080b0a080c0407080709080a060a0c0a0b0d07080909090a050a070c08070906070c0a050809040908080b080709060707040a090a0708070a0806050c0c08090b070609090907070b0808080a0b05060a0b0a0a06080807060a0b0b070a030e0a080b080706090e090c08090d0709070c0d0508070a0b060a090b0909090a0608070d0d0d0e090a09070b080a0c06070708070c090e09090b0a0b0c050a080d080a08070a0409090a080b0709050a0b0b0908070908080a0b0b0506080709080a0a060907090a060b0a0d08060b0b0b0b080b060d080a0a0c070b0806070a0a0806050d08090b07080a0a050e0806090a070807090a090708070c0a070b07040a0a0a0d0808080a0f05080c050709090808060d0a080706070b060a0c04090a0b090b070907070807080a0b090b070a080a0e060a090c0b090a0907060a05090c07090a0b0b0d07070608080b0608070508060a0908070b080a09090d080907070a070b05090a0b0b0c070909080a03060a0d070d0b080b07050609090809060a070b090d090909080e070b090607060c0a090a09090b07090b07070a06050a08050a08090d040d0907080906070b0a060e040d080b0b0807080b090a070d0607090a0b08090a0a070c09090707060b0b080b090a060a0a050609090d080a09090908080b0707090707050907080b0d09070707080a0d0a0c0b09080a050b0b070a080a08090c0909090b090b0b09060808090c0b0a0a070c0d080b0506070a0b080b09060d0909090a0806070908080a0b0d0607070e0809090809090a0708050e09080b080a0b09090a0608090a07090a0a0a080a06080706090a0608050a0b0c0808080d0609070909060b0909080a0a090d070a1006070d0909070a070d070703070808050a040c0807080b090908060b070c06070b080a0b0908090b080806090c07080c080a0a0b0d060d0a0a0b060b070a070a070a0b070c080707060b090b0a070c070a1008080d070808070a0d08090a070a0b0a06080d0905060b0108090a08080a050a080e0b080506090b09090a0c0d070908090a080a07090d0c0d090c0c06060b0c060b0e0a060c09070c0b030a0d070c06080905020909090709090909080a0b0c0c0a0908080c05090906080b06060c080a070a0a050a090a0707080a090a04080c0707090a060a0507060b0a0f070c07040d0a0c09030d08090e090a0c0908040a0c0b0a0409090c0b060c0e0d0809090904080807090a070c060709060e0809090c090a0b0b090d08070808040b080706080a0908070908070a0c070a080a0b0a070d080a0a0b05090a07090a07090b0607100a0907090a08080c0b08090c060809090a08090706050a080b090609080a0d09070707090a080707090405070d04060d08080408040c090b0a090a070d0708080b07080b0a0b080a0a080c0b09090c0a04080d0c080c08090b080a090a080a0b05090809080a060611060b0608040b090a090c09090609060d0b0a040e0a0c0906080e0d0707060c0b0b0b0a0d070a080a0a0904070b080b0908070c080609060b0b08090c0a0907060906090d080b080a080a0709090b0b070709090c07080b07080b06080d0a0b0a0b060b0909070509070a080f0806070b070a0d0708070a090a070c090b0d050906070b080a020a08050b070808090906080a08090b0b070c0c060b0b070a0b0808070d0605090905080c0b0a0705080b08090907080c070b0d0a080b0805080a070c0709080a0507070c090c0c080b080c0a0c08090a1109060a0d060e03080b0e0d080c080b090808060b0c080708050a0a0708060909080c050b0907090e080a0b050e05050907080d0708060b0b07090d08090c0b0b06080d0a09060a060a080b07080a0a0d05090709070a060707080a060a0706070808090d08090e070b0c07060d0d080806080b0d0a070b0b07050607090c070809060808050a0b0c0806050f0609080d09070a070f0807040e090a0906060a0c0509060908090a07080b07080b0b0e0607080a09080c0808090b060d07060509050c0707090e070a0b050c09090b0806080a07070b0c070b080907060a090809090f080b0808050a0b0608090b0b0b09070a0e0a070809060a0f08090909090a07090609070d0b070d04050908080c0606060809090b090b080e04070a0a0a060c09090a070b0b0c090908080d030d090707090f080c0d07040508080a07090308090a09060c0908090708050c070b080a090d090908090e0a0a070e0806060808080c09060f0809080b0a09060a090c0d0a050b0f08080907060a0908060909070b0e050a0c08080e060b07060d080c0606040a0a060a09080b0b0a090a06060e0a05090b080a090a09080a0a0b0a0a0c050b080a0909040a0c0c07080a080c0b0b090a0903060c08060b0b080606090709090a0805060c06080b0a0b0906090d04070b0c0c0706070c0d090908090809060808060c09090a0a0c0b07070a080a0808090a0d0607090b090d090b0a0c06080b09060707080b0a09080a0b0a08080808080b0408080a08080908050a0609060b090d0207090a0b0907090d09070b06090c060809080b090b0a0807080c0606040b070a080809090c05070a0a0b050b0b080c090b0c07070a0c0d080c07040a070a0a040a07080a0c030a080908060b0a0a090a0608070b0a090909050a09060c08070a070b080c09090a080809080c070a090a0c080b070608060706080c0b090708080b060c0c0b070c0a0509080a060e060a09090a08060c0709080d070a0f09090c05080b080708080f090e070a09080907070b0707050a090a0b0a0d07090907090c070b090b0b0b0b0e0b0b0706090b090a080a0c070a0c080808040a0a090d070b0b0808040a0c0d060c0c060e0606060a07090d05070808090b09080608080909050d0a07050c070d09090a0a090907080b070708090b09090b090b0606100a0c0d0706080a080a06080f090b090b0909070709080a0b070a0c0908070d0a090a0c0b0a0a0a0709050d070a09050b0a050b0a080c09090b090c03070c0509070a040c0605090c090c0909070a090a090b0b080a09070b09090b0a0b070a050808080a090b0a080a07080c0a090a040e0b0c09090709080a0d0909080b090a070e0d0a0a060a070b09080a0506090c050707090708070c0a0b0707090909070a0e0909090d060a0808080c0b0b0a070a070706070908060a0a090b0a080a090708090d0a04090207080608080b0b080a090b07090b0909070a090c0c09090b070d0508070c0a0a0a040b0a050c0708090a0a0a090b09090b0d0a0b0b09070b080b0609060c0b0d0509070808090608070b0909080a0b0a05060b08080b08070a0a060608080c0b08080a0a0b110a09090b0d05080a0d06080c0a05090a0a08070d080d0705080a0b03070a090a0a0a0a0a0a08080d070a0d07080b07080c06060806060d090709090b0d080c09090807080a0d0a070a090b09090a0c0c080a060707090609080b0a070a070c060b080a070808070c09080d060a080b080b0c07070608070a060b0b080a0d0c0706050a0b0a0a0909080c0d030b0808060c080a0a0908060d09070d0b0a09090a0c09090a060b0b0c07060a0b09080c0b090709070b090a090c0b0a0b0b0b0707080806070e090d090906090a0a090806050c060b07080b0c07060a0a0c080a080c11060c06090b08080a090b0a0a0b0a05060d080708100d090908070a0707080a09050a0b0a070a070a0c070b0608080c08090a09070b0b080709040906080a0c0808070a0b0e050709090a0803080b0c080808060a080809030708070a060806080a090807090b070e0c070c0b090c080a09080708090c090c0708090c0807090a09080a0a08070c0a0b0707070a0609080e0a0b080b0a070a090a060608050a08080a080c0909080a0a060806090d070a0c090a06050a06090a090907070b0b06090708070b080808080808080a090c0f0c0b050b050c0a0b090c0e0a08070a080a090e0a090c0c08080a0e070a0b0c06080a090a0908080908071209080b080a090a080a0808080a080409030a0a0b09060b0a0b0c090a0808080b07090a090c0906050909080b080a0a0b0806070809090a0b080808090a090d0c05070d080d0d0b08090508090b08080a08090906070805070907050b090a06090a0e0b09090a070c07080e05090b070b0b0808090b090b0c08070b0c0c0a0b080b0c060b090609080e070c07090b0a0808080a0c07090b0b080a060a0906070b0b060b0c060809080a08090808080d06040a0b0a08080b0a09070b080c0608090a090b070a060b0b0a0d050c08060c08050c090b0b0c0a0a050808070706070b0b0c07080905090c0c080b0b05090b0a0b080809070a0b0b06090a0807090a050c090c080a080a0c080a080b0808090608090d07080b0d0a08070a0808070207080b0a0b0b070a0c0b0b0b070b0f05090a080709050c080c0b080905070d080b0b0906050a0c0a070b080507090e0c070a0b0a0a0c050d0a050a02060809080d07061009060709080a08090a09070c070709090a040a0b050b0b08060a08090b08070b0707080c070a090a0a060a0a09080b080d0a090c08070d07070a08080e07090e050c090a090b07080a0a070c0c080c0b03070a090b070c0a05080c07090d08090b0e06080a060b0a07050607090b0d020b0a080c0b06090b05080c090a0c08090707090d0a0c0b050a0808070a08090708060c09080a0709090a0a080c080b08080a0505080709080b0a0c080b0a090a08060a0906090a0908070f0708070b0609080a08090c090c08090d090d1006090a0b090f0b0a070b0904020d070b07090c05060b07080c0b0d050a060a09090a09090c0a09090b080a09080b05070d080c0a070b08070905090a06090a0a0b080a060b0606070d070d06090b05070a09090a0b090c06090a090a0a0b090a0e09060a070d040b080d090b060709050b060c06070c090a09070c0b0a0909060a0b0809070809060907060c0a070b0a090b090b0d09080806050c0d09080a050c0b080a0b070909080a0a0c070a0908070b0c070b0809070508060a0805070b0b0c0d0a0a08070d0909070b060a090b060c0a0b0509090609070a0b0b0706090b0a070a07080e080809090b090306080b0c07070709090a070a07080b08090909070b0c0a0a080a070810090d080b09080b0809090c07090b08090d090a09070c09090b080909090609080a060a08040b0a09090c0b090a0b0a0a0c0709090a0a050a0a0907080a05090c0b0b06090c0b040a0c070c070a07080b08080708090a090a090807080b0a0d0a0b0609060706080707070a07080a0909080b0b090a0e030a050a0b0c080909070a0c0a0c0709070f090a090a0a0509070a080b0c070d08060b0809080c09080a07060b060c0b070a0b0c0b0c0c050c0b09080e080c0b08050906070b09070a080c0c060d070b0a070a0a070a0c05070a0809050b0c0a0909080808070c0b05060810080b0c060e090d0a0905080b070e070c0d0c0a060808030b09080a060c0b0d08080a0d09080b0e0a0808090708030b0b070a040a060d080e07070905080809080a070d05090a080b0a070b0a080e080b080909090a0e080a080b0a0a0808080708100e0d0809080b0908060508080b09080d08090b0d0c070a090b06060b0c040708070b090c08050c0d09050c040c0808070b080b0908090c0c0907080a0d070b08080b090a050b0b090c0a050d0b080708050708080709090b0c08080b06080907080704070d0b070808080a06080a080705090c09090c0d0b0b090706090d0906090807070b090e080a09070a0a0b09070d080806070a0706060d0b0b070b070b0d060a0c06090c0b0c060705080d0a0a060b060a080a080a090b0a09040c080609070b0c04090b090b090607080406120f0b09070a08060909080a070c050a0909060b0a090f0c0b080b0a08050a05080b080b0909080b070d080b080b060e080d0807070c0a0d0c070a090a07090a0e0c090808080a0e06070f040a0a080b0809090a0a0709090706080a090a0607040a0c070b07050f09070a0c080a050d0a0a050608080708080a060b040e0c080a080809060a09070a080b090a09070809060a0b0b0a0806090b08050a0a0c0a0d05080a090509070b0a090b090807060a0e09090c07060b090a0808070d0708040b090b0a0a080a090609090d0a0a080909080c0807080b090d09060b0b0807090c0a0b09080b06080809090b0a08080b0908070b0a080b070d0a0b0a090d0b0808060b070608060d070b0b0c070f03080b0709070d0b080b0b0a07090a090c09090a09080f08040a080a070b050b080d0e0a090809080c0e0b050b080d0b050d070c090906110b08080c0a07080b08090a0b070b050a0c090c0a070a07070a080d080b0a0a0a080a030d07070a060b08080a0b08050e070a0809070a0809070b0c0b07070d08060b080a0b08070d0b06080a090a06070d0c08070c0807090a090c080809060f0b0506080c0a0b09050d0b050a0609090d0b09060e0c0d0a0b0f080b050b090a080d090c090c0906070b090c08090a050808080b090909090e0b090907080a0b08080c0c0b050b0a080a0c070d0f040f070809080a09060a080a0c06080609090b0610090a080b080607080a0a050b080e090a090c0c0b080a080a0a09070c0a080a070d060c08070907060707070a0c090d0b0811090808080508050b0807090a0b080c07090a0b0b080a06060a0706090e090a0808070a0a0908080709080c080e0b0709080b090b030c08060d060b080b080a0a08090409070d090807070b060b070a0a0909090a0c090a040a0a090d09060b0b07080a0b0c050d0b060a080d08090c0d0805060b0b0b070b0a090b08090c08080c0509070c080b08080b07090e0e0a070c080808070a090e0a08080a0b080a0b08050a0906090b090c08070a080809090a080d060d0b0a0b070307070908070a0b08070707060b0a090c0c0c0e080c0708050a0a08050806080d0b060807070a0b0a0d0b0a060a0a0a09050a0b08090507070b0d0b0b050a0a0a0a0b080b05090b07070908070b09090c0a0c0b060d09060b0a0a090b091107090a0a090709090c06090a0a0908060a0d0d0c080a09090d040d0905080a0b09090a090d08060b071107080d06090c0d08080a0b080907080c06090a0a0c0a07090a0b0a080a090c080e0709030c07070b080b0b080a0b0a0e090909040609070b060a070c0809090a070a0b0809080c0a0509080a0b070d060b08090b0b0c0b07060c0d071009080a0a0a0b0908050e0a0a0907080b0a0c0b090f0e0b0608080a07090706060b0608070a070b0c0d05070a0a0c0a070b0906070a0709090b0a0e06090909060a040a0c070a0b0a09060a090a0807090e070a09030a0a0b050d08090c0b05070d09080b0d070b090d0a0b0c080a0a0b080c0c0a0a0407070a080a0a0b0607080906080909080c070c0b06080e0b0b080e0b0d09080908080b0709080a08090a0b0c0b040709070b03090909080c0b0c070807050d0c0b0a0909090d0c060b07080b0c07090b0b09070a0b0a09090a080a09070a070c0806090c0909050a080b0a0809090a09090a0f090a0d0709090c0a0906080706040a0a0a0c070b07080706050a0d0b090809090908070c0a0a050e0c080a090a0a08070c07070a070909070a080d090b0b09060b0a09080707080a080b0c080e020c070c07090a060a08080a070a09090a080c0a0808070a070706080a09080a0a0b0c06080e0909090a060908050e090b08090b0a0d0809080707080a090607090b0a070c0b060f08070c0a0c080b0b0b09050a0b0609070b07090a0a080c080a090a0a0b0810080709060b0c090706070809080a050a0c08070c070c0908080b08080808080a09070e0b0a0905070c0b090906090e0709090a0e08030c09090e0b060b0c090b0a0b0906050708080c090609080b08090807080d0809080c0a0c0908090a0607070a0e0c050b080a070909090c070b070a0a08080b080b0a090c0c0d070909090a0708070807080a0c0a0a09070a0b09070b09080908070b0d0c0d0b0907080b060c070b0e080c0a08090c0b0b060809060807080c070a0a0a080d0709070a080a0a0c09070e09040e060a0909060c0b09080b0a0a0907070805090d0d0d090b0a070a0b050b09090a090c08080907070908060b0a0d0d060b0d040b0c090c080a0d0b080909090a0b08060b0a0f0d0807050a090d0b090a040a090a07080a08070b09080c060a0b0d090b0a0d070a0809090a0c0a0a0c09060d060b0c0a0907070a090709080c09090a090909090a080b0a070c0b0f0909080907090d0808080b090d0706080c0b09080b0c08080c070608090b08090a060a070a080710060c0a08060a0c0b07080a090d060b0d0909080b07080608090b0908090b0b0704090607080d0a0a0a0e07070d080b080a0a0a0908070c060908100707080a09060d090a0a050b090a040a0a0b090709090c090a0b09060a0a0a060a070707030a0a0b09090a0908090a0c0c0a08080707080a070807060b0b08070a09080b090909080b0e09070d0b090c07060907070b070a0a08070a080b0b0a0d080a070a0c0b0b0c0d08060a09080b0a0909090c0908080809070b0b0b0a0b0b0a060b0a06050a0806080c0c0c05090807090b080c080d08080b070c0908090b0c07090b090809080e0b0608070c090d0d0a070a100a070a0906090a090a0909060c090a040d08090c0c08070c070b07060b070c0b080704050b07080b0c09040a0c0a09090a0908090b0a080a07080c0509070a0b0a0a08080b0c0906070c070a060d0b090b080d070c080f060b0a0c040a080a0705080b09070b0a0b09060f0507080b0908090907090b0b0908080b050707090a0c0c070907060f06090a0a090d0a0809080809090d08090b0f070a0a0a0b0a08090a0b060a090b06080b08080b090509080c060e0a0a0d0907070708090b0a0a080b0805080a0a080a08090a0d090b0b08080c0b0c0707090908080b09070d0a070d070d0b060905090b0709080909050d0a0709090d090a090c090c07090a090a08030c0b090607070a09080a0b0a070d080a070b09090a0f09090e080b09070b0e08080c0c080d0905050d0a070d060e090b09 8 13 7201 72848) 144000
private def t1843200 : ℕ := Nat.shiftLeft (accum 0x1211151312160a141113140e0f14101113180e10120e0f0e11100e111310101710180c10120d12111815120e110f110e0e10130d110d150f0d0f12121211151110151410181013121011130b100d121211140c0e0f0c0c0d1511130c0f100f1110120c1010110b13111213121010150a110d1014150e0c130d0f1014170f1013110c170e1311100c1215150e0c110f1013100f0b140e10120e0d140c15161113120e130e0e16130b15110d111613100f15130c1011101214140f0f0d120e161314140c110e161613150f131414130d0f11110f0e0f0c131310161511101112110f10100e150e12151310130f1611180f0f11130f0f101214141510150f0f0f161015141215120c1510111313130e16100d110e14110d1210110e1415180e12100e121112120e120f16170f121113101010151214120f11150d1112120f0b0b120d1110131215110e0e0f10110f0f161214151014140f0f11110e0e121615100b15140f0f1015120e111210140d120f0e0e140e13140c0f1110101114170f100e11120e100f1411100b0b13130c121111140f13140f160f0f10100f161413140e1010110f1213121315110e130e15101512110d0d120e140c130e131013141410110d1213100f0f13141312100e1516140e110c0e1111170d0e1314120c111113100c0f100e120f0f111312160f1211131310100d19160e0b121112110e11130e0f1215110f0913101012150f0f0e0c0f1014100e10120f0f0e1216131212140c1212160d0e16130f0f0e181411140e11120b10110e101615101110110a0b150f0d140d110e14120f0e110f100f12100e0f0f1413100d1214121510101110120f0d130c100d0f0f12101214120f100e10170c16130e16121015150f14100d1113150d0c14110f1114100e0c0812151015110f1112101812141512100d150d170c0f0d0d0f0e11151410131014100d0a120f13110f1111100c12141111120e1211161010101510121614130e0e120e1110120e1111100a11160f121111110e0e0e0e12101610150e100b0d110f0e101611120f101214100b11111012101311100f0a110e140c0f0c0d181111150f10151014110e11140e0e1008141112120f0f17121013140f0d0e16101115110f120e12130a0f1212120e0c140d130f150f0f150f0e0d0e12110e12130e0e13140e110f111012101315130f12110e10140f0c0f0e0d110f10140e1a1210180e11170e101013110d0e0e110b1212140d18120f1712111014120e1015111011140c1210121412130a15101013141214131116131312120e0d0c17110e131413110f12131314111010120e0d13100e1210120e121115130c141610110f1113101312150e13130d0a14111312100c0f131613120f100f10130a11161112111110130c160c13090e10131712100f1111121014141213121612110f0e1116151312110f0d0b1615100e0e14110a100e10161614130d1612131311151010150e1213120e10110f0b120e111314131210141013130f1214140f120e11170e120d090f13120e140e13101310121112100e0e1216150f1613120c14110e14121a0e100c1014160b0e15140e0e101116120d0d100f110e111413140f1317151012130b0f16111213120f100e0c150c130d15100b140e171211101014111413101012170d1213130e0e1619180f131119120d160f100d0e0e0e0f0f17100f150d15110d140c0e0f0e0d130f12110d0d110d14120e101113120c0f0e1a120c0f0e0c1010111413140c11101015111310131211150b1113100f1011110f0b1711091312100d1215150f121115190e15101111111114140c10140f14140e150d0d12130f11110b11110f1313110d1010100e101311100e100e17111015101013140d110f0e121014150b17140e1514160d0e0a12141115141111140d0f11110f130f10110e0f130f120a12101712100f1013140d1112101413120b130f101713111111120d12101112141614150e0c13110a11181311121211131413100f0e11160f0e0d16120e110d12100c140d0c0d1211110d1012101714101310110d13140c131110120e0e0f0f0e0f1115160c150a170e141611130e1213140d1213100f131610110f10100f140e0f10151212141513090d0f110f141115110c0d0e0d0c15111613141410150e131413141213110f1316100a1012140e11130f130a1211130f13130d0d1014121210111210120f121214180e1311100e11120d1214100e120e1011120e1515101b11140c0f10160d121410121010140d121710110e0e13140f0d0e131010140c1510111111150f1012110f0f120e11101213131110111611130d11110f121113100f10120f0e1016100e0d0e130d140e111011111414120f150e151015150e17121211140c0e1411150f1313140f121111120d1211100d0f1516120c1213170f130e0e14110e1110160f100f1214101212130f0c150e12150e10151013110c110d13110f15140e11120f141019120d1510111714120c0b110e0e10111312170d111413140f0f150f17140d0f14101116170f160f0f0e0d13110e0d0e12150f110f171714101013120f1616120f12131510101014130e121412130f101210100f171010101212111211111113150e100f0c151112190f1414120d13120e111410121014110f1607120e16160f141213171111140f0e13170e0c140b0f0c170d12130f131011140d0f140f10091311131210100f0f151411121616110f15101312101114110e0d110b11130f101310191212141414150f11110f1c110d15100c0d0e0d1311110c1114140f10110d0c0e111012150f131613110e140e0e0d18131315120f1311121216170d0e13111213130f0e1114140f12100b170f140f1110140d14141010130d0d0a171712150a100e160f120c111113150f1411120d0f120d120f1013110d111112110e12111511130d13110e0d0d1218140e151013160e0f12190a0d1814101210101011140e0d140d0f0f1312150c1612100f0e0f12131211150d10120e0f1416141312120f1213160f12101211131211130c160f1410110c140d0d1013121311120e1611120c1215121513130c10120e12141013120f151110100f1313181217101011130f0b0b10100815110a19110d100e0b140e101515131312100d0d110f140f0f130f160e12131215120f0f140e0f1812101413111515131311100e110f13140f16121110100d10140d13100c13111214170f110f140f10111314110c1114120f141313110c1115131611141b130a101010111113161013111310141113111412130e1314140e1112110f1017140b0e0f0f0e0c0f0f120f100d16140f1313131211110c0d15111714110d11130d120f1510110d140f0d100f1212111412111611120e120b13130c1015130e10110f130d0d0f14171110150b111110100e160e0d151015151411110f1611120f121312100f0e1010130c10161511150f0d140d0e130f0a130f14111111120f1310151011100f11120e14160f0b0e0f111611120f10111414101215110d131216100e0e1410100f100d111411120e1312150f1111111306140f101213140f0f100d11130f0e1011111510100e12130a171216100f191112130d1213140d0e11101313101213120e110b101312130d0f1312111317121315110f10111016100d10150f0f1210101016191214110c1211160c170c1411110c1311121112140e141313120e1313130c0e0d0f0f11121111100e110b1216120f111511121312150e0f13101314140d1310141015121312131114110f0d151013120e0e10160f10120e141411130e0f0f111015150f0f100d0e12120e111711110f1013121112101018101316090f151112161111130f0e13150e150e141515110b101515140f16110d110f130f1210110d0f0f0d0d15130f120f11120f130d0d10110f180d18120e1615101011101115150e15120d0e12110f0e12150f0b180d1114121312130e100c0f120a1410110b110e10120f1116101211141113170d1412141510121110141211100e130e0c1413130e0e100e1116101314101312110e0f120e140b100c14101213121311130e12130f0c111313171111150e0c150c1218120e150e15111615101110130d0f12160f101015110a1113100f13131110130d100d15120f0e10140c15121512130f12120f140f1113130e1213120f140f180d130e12130c15110c111212140e131415160d1611110b130e0c111313110f150d0e0e1610150f0f0f161312100b140b0f121210111312121016100d13121114110c13111312130e0e1213171212100d10110f0f15170e0f1412120f151111100f12140c100c1310140f1115110e0c100e13100e10101514131015140f130e0d1210151010110e0d0f100d0f14170e130c15141013131b100b130f13150f1210120e150d111111170e180e0f110f11100d12110e111616110a0e0e0d130f13170c111511170e0f13110f0e151012101010121116120f0b161611141012121218100c110e110f140a0d130e140c15151512130d10190d0d100b16160d140e0f121014140e13171314130d0e11150e14151312121712170f14101117100f130e151012131513120f11110c0e130b0e0f0e10150f11100e0f151111170e101513101411140c1417101110171210120e14100f15131511120c131110110f13100c13111713121214160d0f111a13110f141018131411151512120c100d101113130e120e151110131415140f1911101013111110110f13101513141415150d180d0d17120f0f0f0d110f170f0e1116110f0d1213130d1219101511120c11120e0c1310100e110d0e0d18130e12170d111310121215111511140f13100f0d180f0f1313110e11111312100e100d131213111513120a0b12140f13101413110d1410180c0f10131413101612100f0b0a160e160f16140c11131312150c1311111116100e0c141013120f150f131511131115121310121311141010111110100e160f1515130e100d190f0c1110120d11100f130f15150e160e150f130d100e11100e110e13101516111211110f0f12120b1313110f120d0e17171212141511110e1211161210170f0e1017140e0f0f150b10120e0f0e150c0d11150d10120f110e151016140f1214150a0f10121216141110110e0b1312120d130d120e120b0f101113131610180b120e120a0f1212100f0e0c13121318121712101313141410110f0f17130d130f0f180f101211111513110f130e140e130e1312120e1216150c121311150c110e190e120e2013100f1311120d0f14081413110f10110f13150e13160c10130f1615130f120d150e17110f110b171314140f0f150f160f110e121011111310141215121216110e0e16120e161210120e0e1512141110120e161211110e1011160d130e12151010111317140d1110120f120d100e151511140f11180d11160e1412120f0c121013140f120c130e09100e14110f110f16110d11110d130d0f130d1517131413180d160d10130d0c1510130e0e12140d120d150f141412130c101416150f1612150c15121215111213120f0f0d0f1013151510110e160f150d14110f0f121611131410140f08111818121211110c1612161011120d1110111b1014150b13131012120f110f0f0e140f1110111211140d0c101312110d0c17180f121213190e1710151213141116140e10130f0f1110120f13120e0f120f0d1015131310130f16120f11160d160f0f0f0c1412160d0b110f12100d131113160e180d0e171313160b11181412130c12130e171011160c151114110c0f1116101112120f0e15101010100e1110121111150f111111120e0e1016101210120d0e13120e13140f121210111011110e181411100f11120f1a140f12121111130e130e0f160f1010100c121210151510110f1414110e0e16140f130f0f130e160d0f10111413140f140e1314141116131a100e100e131012101113151510111514121214101213101612110e12110b1415180e11110e1317130f120e0f0e101612131414150b121313130f0c0e0f120f11151112130f11140c15140e141310141411141310111010121212110d0f100d1310101513111312140f131410171010170d121011100d0f10121314151512120f100d0d0f0f150f1411121110101b0d1310160d10100f1410100d121411100a11150e121519120e100d0d131112120e0e111611160f110f0a14101010150d1412111111111914141217170f0e0f0d0e10111019110e0d121414141314171314131415110f1014100d13130d1410120f15140c13130f0e0e140f0c11080f1814140f12141010130f1413140e1312111611101410120e12140c130d190f120b0d161513100e0f1314111513110f1312100f101b140f101212140c0e171210120e1111111313140f12121412130d110d13131612140d130f0e110d12120e0f1212141110140e120c0d1514111713130e1811150e15111311170d1111140713160f100f140f11151012101115140f0b12140f12130d160d141410140c101011190d0c0e0d1315121210130e121314130b14180d12100c111113120d120d150e140d11130c1219150f161210100f1410100d150c101215190e0f171013111215141111110f1014120d1211150c120f1111100f18111416140f1711170c100e0e121611140d191011130e13110f110e1013141312150e121517120d1012110f100f0e13170f1719110e11110f0d15100d13130e0e120f0f1014101512131116110d14110c13110e101312131211100f0e101013110f1212111411111215111014140c150e0f100e120f0e1115121413111610130f130f14130c1012121016141112121110190e0f140e160d121511131612101412110f0f0c161019100c0d0e17150e0f0e0e0f111813110f0e0e13111312150c10140f1613121213120b110f10120e0f13101610130a19151610160e181311130f140e110c110d12180f0e0c100f1411110e1114140f0f15151810100f131212130f161312131417120e100c13130d1112100f12121413111213180f13170e1013110f11131210110e13110f131415130d130e0a1111140a0c161713180d111309150d11120f14111114100e1710131112110f1310160915150e1213161511101412170b15140f1211110e1111111014161311101116141111110f14130b0b151511130e1612140d1012101013120c1010141317110f0f101310111114111611130e0d0815110f130e10140f0f121412120e13151113101015121310150c1110110f1110120f14130c15130f141013130a1612171411160e14140d120d1112120f0e0f101111110f1212111712151311161411100d100d110f10130f17120e1113160d0a151410110d1110141110151210121210100b0f170f0f110d1615110d131010140e120c0f0b1413100f1a111110130e1413131513140f14160e110f130d12110c1112101310170f110b0f150f14121513131013151213111015100e1813121113130b0e12111412120c10101613100f111116101212111111130d171311100e180d12130f121411141010111414140f0d0f101313100c0d0f130f101011130d13100f11101014100e111416130d110e12100d131212121115121112141210121314150e19130e131613151010160d121612111112131312121511120c0d18151410141312110e110f10120d1111191412120e101211121710161210111413161313121213130f13121015170f110f0e15111112100e0f0c130b11111117121216120f120c1114111213160e181310081611131210100f0e0f1314111512100f100f141211140e0f140e101110101515121510101314140f180f1310100f1212160e0c140f131411110f121210151314190d1314150d1013131612110f0e1415110e141017130f10110f0b1710110f101310100f120d121112111013130f1215150f0c0f0f0b13110e0f1216130c0f0d1113151816180f10130f140d140d181416160f0e11130d131113111512120f160f160e0f101212111c0e0e120d0e120911150b0d14140b13150f14130f11110e11130e15151210151111130c140f101016140e11141412111216140e101111150e1211121013111214121412120c0f110c150c11160f10101411160b100e1513120e13190c13171411131210100c1410130e110d151a11151211110f0f1315130d140e0f1119150f140e130f11100d1012140c140e10100f131212150d141510140f12100d0f1412120f130f1a14131113171612101611100e161215120e13130e120f181114120d14141115100e0e0e10121212150e13100e13111013120c10141310161716130f12120d14131216121110111213170f10110c13140f13101113121113190f151112100e0f110e13130e150e16120e16110e10130e0d1714160d14151113140e10151211151116140e100d121014110e1410131112160c1011130c17110f15100b0f10121314140d15131b0c0f111317120e13111311150f130f0d0f1411110f14121014130f0c150f181014130b0f171111161211140f1312101315150c10121412130e111218111411101311130e190d110f14140f1411100c111415100b140f0f0f0e1613121312101214180c0d0f0e170e1311111117170d1311151115140f14130c17130c1112110d141315160b11120e120f0e1312111112131613141012140e0f11100f1010171011110d12140f0f0f160d10130d1514140d1210150e17121111141213110f0f0f1312150e1312110f120f14151217151013101111150f0f160e0f0f141411141013130e17121312141313140e0c1012141212101313110e161010110e120f14130f1314111212120f0e0f130d120d12180d121412130e0f130e0e140f1611131213171211110c0e0e1415171310110f1112110d0e141213111011110e121415101110121217131814180f0c1311100e1312121111141012121611131313101211100f19110d0d0f130f11121114130f120f17140f1314140e14130d1017140e0e1213120c12111510150f111515111315160d1614110f12130e11111709120f1a100d130d121514161615130f0f170e130f131516111011111310111212160c101711100d12150e130f1211101614121311180f15181213131011101212100e19140c1412121114130f13101317130d0d100f121018140d1314140f11130d140f0f140d14151011121017150e1410180e0f160e1910100f1b1210121010180e10121b110f100e121210110e0c0f16130f141112120b140e120c13160f0d12100f100f161010100f1413120c1411150e111110120d0e1115140e131117121313130d1413140e131013140c0f130e0e13120f110f141210111418141311160e1114101111140d140d0e1512140e0c0d131311160f11131017160b1317121212111211121113150e1015150e1017111110121214151515120f13140d120f101312140e140d130f14141011110f10130b12131214150f100e150f16160f1011121412121415131217160f14141111120f1012130f181013110a11140e14131412120f0d150c1010111212131611131013131514111111170b1710111014141412110f0e1715110f14130c1517121011181413140f1113120e140e111211140e1511110e13101213140c140d0d1116130c0e13121113111311120d140f1215150f1310130f0c11160f14150e181310130f12140e1314140d121b14110d11150d130e18101212111215140c16150e100d13180f0b1112131211151912150e120d120f10131314110c141a091513161010121713130e0e0e1311121013111014130f131311130e0d11120f16101315110d15141014151016181212160d0e131812140e12101112110f121611121110141313130e141113140f150a0e1617141114141416101316100f0e111314171514110d0f110c13111714120d0f1412170f111311160d13101313101314101210 8 13 7150 138069) 144000
private def ps : ℕ := accum 0x100c06060e1006140c0a1202120418020c0a060c02100e0606060406080a020412080c101a040e120a0206060a0e160c06020c2a12060a020c1614040c020c0a0626040602181804060c0c021804060612021c06060e0c0c060604020a020a02040c20060a0e1618020418020a0e122e14040c060c0c06081806160806040606080414121c0c0e061c020c0a0602041e08100e0c100234060e2206061e1218060204080a021206240612100e160210021e04060c120c120e041806023c160204060e060420040e061804080408060a14040210140a0e0418020a1e0816080c1002062206020a08040c0e0402060a140c0a120e04021602060a02100c0804060c020c0a0e06120a08041a0c0604061802041a0a0812160206040e0412080c120a0c0e10080412080c180402040e0a020c06060a12140a080c10060e040c06080a1e06060206062e0c0204060e0a0c020a0816020402041208120c18060c0a0c06180e0606040e06360612060c0a020c121606081e04061404141c080412200a020a0e0402060a080a0e0a0c1e06080a020c1002040e0a1410060c08041e18060e04060e1002161406220c080618100c02120a200610061404060c140604060608100614061c0c02060402120a0c0612140c041a04060804081602041a0a121e08160804060e060412021e1c0c1202060a080a200a08180a0204020c0a060e06041a0c1206040e060c120a06080a0210020a0204060e0402120c1c020616062406020c040216140616020c0618180a02120a0e0c100c060608060a0e0a080412020a08161404020412021c0c06180608061c240e061614180a06180602160e0606120c04082404080a020a0204020c1018020a062a12180e1602240402180402060a080402180c0a022404060c0c061a0a06020604022818021218120a121a0a06020a0206180a0e160822120e040204080a060e061614040e24060414040216020a080a0606080a02061c061a0406122a0c020618041a0a140406080a080406080c0c121818100602061e04080c06041a0a020a0c12020c0a080c281214060a1a040c0c02100c020a12060606140a08040c26060a020a02060a1a0a06080604060632120408040e06100c080c0a080414180408040612020c0a060c080a0e1e0c0a061808060606041206020c060a0c020c180a0c140406080402040c0824060c060406200a02101a040e10180206040e040812040804061814040e100624021c080a060e0a0c020c04020a02101e060e1006020606061602121c02060c04060c0210120c08180a0c062010021e0406020a141006081018020a0e0408041208040e0a020a080402101418100216180216141002122e08160614120402041806140604020406021024080c180606220806040c140402120604020a020a1e0c080a120c0602120a060806061206062e08061c02060a0e0616061a04020408120a0c080a020a0c0608100e060a08060a020a020c0a06020c041e0c0c020a062c040e0a0c06021c0c060c020c04020408060604060e10060e1c12080604060602100e0a0204140a18080418061a0a081806061c020604060804120c24061a040e0a020406140a0e041416080c1222080a1e080604021e0c100e061e040204140a0c0e0406060804022416060606081e040606081e060a140406020a020a0206160210022e0e0a0c080c0618100e0604060e181006080a02120a0626121606061202120c060a0c021210240e0402040c0c1208041e021e0402041206020c062818080a0810080c0a0e040206040e0a0e16060e121002040806160804020604060c06060e04141006080a020618120a060c020a0c0e040c080640080a020a0204140610080402061804021c060602060c0a0e120a060c0e040e0606060a08220c0e0a1404081806040e04060e24100e040606060e040c020c060a14040806060418120e1210060e0a0606080a1802040204060206041218060c08280e0402040608220210022a180a0e0616020624040c0e1228020a06140c1c0212040e0c2208280c180e0a20120c04020a0e040c02100c0e06180604081014160806041a10080412021204060804081606020a02060a18020418020406060210060602120a081e0a06060e041418160e06040e060c041404021c020a1806021c02100c020c04140c1608041802120c0c0a080c0a0204360804060806181e0c040e0a0e0a0812040c30021c0c08060c16060216080a0e0a06080c120a0e0a080a020c04020a120c0e0402041206060806041e08040e04080a1206060e04021c060828020a060c083a0216060e2406040606020a02180c1e121006080c16020612040c06020c0604140616120806041a12100204080a02101e0c06021c02120a06260c040608060a0c0206220c0e0c0c060a020406140c0c0a060c120c020a060e1c062a020a021e100210061a0a0e060c060c0406120e06041202281e08120a020c0604120e0406080606060a0e060a020c1c021c020406082410080a06020a0c080a021014060604062016060206061e0618040e1e060c0a080c12040c0e0a14160e040c181202100c1a0a0c021204080c060c100204142814060c0a06060608060a06020a061a10021c0c1a04020a0e0a020406020c041a28141008040c0608040c180e06061012181a0a0c0206240a18020c0606061204021c020402162a06120e0604080a140406020a120216080606040c020606241c060e0c0a020a2006160c061404060804020a0e04060c080a0c020a3806100c02060a080402041e02040e0a0606020a1202100e10060816121a04080c0c0a1404020c0c060412020a080a082a06040602040e060a082e0612120c081c020c0604060c1808060a022a060a14040210080a061a0c12040e0606160204020a080402040c0c1a0a1404060606020c220e10020c0a060e060402100c020a180c0e04020406020c061602060a0804200a140a0e160210021602121614120610060c0c081608060a0c0c06020a0c02100e04060e0402061e041e06140c1216020a08060618042004020c1006060e04020c060604020a18080c3a02040204120c180204060804080c0a12020a0c06260c1e1206040c0c02040e0c0a080c040e0a081204060e120a021c080606160602040806160810181404082a0a02240c0a120804020a14040e100e0606060406022a1008060a0626040614100e0a060602100c021606020c0a080c1c020a1a221406180604061206121208041a0a020c060604061202101416140a080a0e0a081006081212041e061a040e0a1a0c040e0a0c0e040c080406020c0a0206160c0614040614040e0406060602061006080412020a020618100c022206080a08040810061a0c0a0204020c060402180c0a14040e0c0424080c0c16060c06060e0c1c020c06180606180a02180a06020a121404060e0414101412060610021218040612121202041208040e06060a081612021210080a02180a1e0e0616020604060c12062c04020a12061404080a0228081c0204060206040c1a0406121e0e10140c180406060806180c0a0c02040e060414060c0c0a02061c06060e040c020606060a08182a061804020a020c0a0e060a080610120c08100e0c04060602100c0c02060c10181a042604080c04023412080406140606040e0408040e0c04061812080a020c10020a020406080c221e0c020c0a0e06060a1404060c0212121204081606021c02040e06041e06060e040608161a0c0a060204080c0a06020a060c1e020610061404140604121a0c0a0804200a0e060a080a021804240c0e0618060c0a060c02061608061804020a08060c0a08061206062206060c06140c041e080a06020a140412060c0e1210063008280806061e0c10021204021206040c14040e06040c06080c04060804060c020a2406141e04180606080c060c0a06020a0c0204140604241208040e1e06040c0c02061e0a26040c0e0c041806140a06021002160204020a26040206161e06020a020c041406040c0c140606040c0810060810080a0c06020c060c0606100c02120c10141606020408061608100e240418060c020c0a1814040602120a06080a06020c0a021804060606020604020a1806180204080c0418121404060806040e0a1e080c0a14100c0c02060a020a0c06020c1002060c0a0c020a0e040602121e0a0e10180c0816140406120c06020c12060a02160c0816060c02061602060c0a061e0c020616180608040c081216080408061006021002040e061002100204060c140c060a0c140a0602040620120a02120c1612020a0e0402060c1e0c040216021c0c060e10081e1e2412280204020a0806040612080418020c0604081e0414043204020a08060c120604021c0c020610080a2406061e020a080a081e10140a08060402060a02102a0206160e06041206060810020c0c040e0a1406160e100e1804080a0e060a0206060418020406260a121416121e0212160c08060402240a0e061c020c0c100c060c121e06080c06040e040602041a0a08100e0a0e0a0c060c06060e0402060a080a0e0a141c140c0c060c0a020a080c0a06080c0c0604080418060e0402060a020a0816140604201210020a0e100c0204021602060c0c040c020a081218060c0408060a0c121a040e0a02040c08041e06060e0a020a140c0c061c0c020a060c080c040e1e0a0e0c1008061002100c0804060e0a081804060812120a1406040c020c040624081620121e0c060408181c02040e060c0414060408240a0212060616020616120e10080402060412140c101e020a02040606020c0a1406040e040c080a0c0602100606080402100216121e020a0e0406060e0c0a0e041a040e100612020a121a0a140406020414060c0604080a020a12080a1404021008061c120e0a0602120a0c020612042006120a0212101e08100e0c04021c06060804080a0c020a0e280e0a061e020c061e0412082806081002120408220608061c02100e04021c0e120a0e041a040e06060a141c141006062606040c02100e0604060c080c12060a080a060606021204080a02120c060406020a020a12120806061606060e0604140412020a0c06020c0a0608060a060e04020c12041e061e0c02121e12040e0a06120606081c02280204020a021e0a020612061804080a1808120a120c080a0c08160e0418060e06060a0e06060a120e0a061a06040e0604060824061012200414040c08040218280e0606060a02121c020406020a14120a0e0406081606080c0406020c060c1006121e080a120612062018061606060e100608060a06080606040e04061416020606041808040e06040c020616180806160210060e040602220608160816080c2a10020a0c0816082206080c04140628080a060e0402040c020a02120a260a120e060a020414040608100e0a12020a020a0608060604060c320c060c0c04240806100e100e0a140a06060e1804120c02061c06082802060c0a06061404020a0206062404080c040e120a0e0616082208101e180c060c081206040e06100806160206040816020604061e0e0604121a040c1802040e06040216020a0806060a080a02060a0834080a1404060c020a020a0e10080a08120406060e0a0608060a021606020a020c060c0c041406100804020604083a2a02100806100806100c06060812041a120a021606061206061a1e0418020a020c0a06080a020c0a02041a100804261c0606020c060408060412021002041212020a1a06060408060c040e160e041a041406100212160606080a14060a02040608160e06040806040c080a0c0e040804240806100c021c02180a06140a1e0e1008060a06120210021c0e040c020a080a1202120a020c060a0e0604080c0c0a080c040e0c0604260604061406060a0c06020a020c040212100e100608040218040606140a0612020a0e060a08041a04120c0206161a0a0204080a06020c0a0204060e0a06060e10080a06080a1a160c1e02040e0a021c020a1208041212080a0c020606061c0c021e06060a1412100204061202040812160606080604020406080606181e0c04060e060a080604021606020a020a060e0a20060c120a0e120c10021c0c12081608040204021216200a060e0a020406061e0810140a080618060c0406021c0c081204060e0a0816020a1a04081212041e0c08060610180608041e06061410020606101202040e040c060212040e04020418140606100206040602180604060e1008040812060a081222180c0e040c0c060c140a08180a0c18020a08061c080c0c04061202060406140408120c06160806040e1c0c0212060c18040e0604060606020c0402161202161404181a0c0412080406140412061a040e0a12020a021c06021e040810020a0c02120c040c0804020a0812041e0e041208060406060e1210020c0604120216140406180e0c0a0e06060a020c0612061c0804121a04080406080a020c0c060a0c2004142a04080a060228080c0a02160806040c0e160c0602040e0a06140612160c020a0618060c120e040216080c1006080616020a060e0a020a0e060a1202121c0206160804060e0c0a06120608060c040e0c0c12040608100602060c0c0a0206040602060618160c0204020c161404140610020a0c0e040204180c060e040216260a020c040c1e080412020c0616060e100212060a080a060c200c04060e0c1210180c1404141c060204061e0206040c0e0a062402121206061804060e04120804080a14040e0a021e04060e1e12060610020604080a08060a081002040e0a02160602220e04020a06021c0e06120a0c080c04060c02041a0a06020c100e100c02041806060e0a06260a020a0602061812040e040812040c06021002160204180602180a120210081e0c040602061006020c121002040806160c0c0e0604020c0a060c021014062812060c020a020a180204080a0c06020c06040612023402040c0c021804081204120816020606041a06040602060a0e0c1804020a0e0c120c0418020c120a0c0c08121804060810061a0a020a120c0618140606240408060c040806100608160c0c0e06120a020a060c022202041404020a02121602040e0a060e0a080a0c06140a0606080606040620120a0c020a120206120a020c160806060406080a120e100e121c0c0204060806040812061c02060a18140424180e120c0c0a060816020a02060424020c06041404140c040602100e0604060e120a021006080a1a0c04080a0c060e060406021c0c121e020c0a1202061606020a18080a140c04020a120606081e040602120c0a021606200a080c060406320612060a0c0806040204260c0406060e1e0a060e040608120a120e0a02120c040c080a1406060a2a06060e0a0e0c10120204080a020a0e040812040c0e24060a021216020604060224061008280614040c0804060e0c0a081006080c100804140a0c080c0402120c0c120a020c041a060406080a02041e08100e060604020c0c060406081e04201c06020a0e063a0c020604020406081c0e04020c0a080c1c020604080a0c02100c060c0c0206041406040e0406020a080a141602160e3408040204020412062004061416080a0210060e04020a060c02041e0218120c0618060a0e10080402063c0a020616080c0a180e10060c0c120812100e0a1a040c020c12060a0e0a0c06080a06080616022404060c020a081804060e061008060a080a0602040806060a1206021e160c06020c18180a08040e060402040608060418020406060c060e0a0c06081008060a0218120c04020c0c040606020a0c12081e0c060a020a12140402040e10020c0a020406060e100806040608100c02061e040818060a0216080a20060c0a0804060e060406020606040e1e060412020606100c0c0e0a1e020c0a020618060a0822120c06060e0a020406080a020c060402100c06020a0e0420041406040810060612140c0c0a060618060e040c0e0402060c0604060c0e100804080c1e0a020436020a120c06080612100c020a0c080606040c0c1a040204241a040608360606180c04061214040c08060a021602040c0c0606181802061204140604081210081c0e04060806060a06020a020616080c0a080c1006080a06180804081c08040c1a0c060c0a140a020604260a0804140a0c0e0a02040810021206040c082a0a020604020a080a080a12020412060e06060406080a20040212041a10060c06140a02040e0c1206060a0c060c120c081012020a08060a0204080610060210020c0a1202060a180206040e2a2802060402102610061412040206040e040c06080c1602060c12040806060a0e041e061e0e1006081c0e040204140406062c0a080a080a08061012020c1002221e1206021c0608060a0e0c10020a060204060c020a080c060406080406141006120e0c120a0602041202100804021e04140a140610020a080a0c141006140a1a04080a1202060a0612061a040c020604060c020c0a060e0a0e0c0c10020406020c060c0a1208040c06080606120a060816080c040c0804080a0c02041a040e0604020a06122c060a140a0216060608061008060c0a0c0c0812041a0a0e0616020a0e0a0606181404020408060a0608060c120a0c0c02120a060c0c0206160602041a0c060610023406360e06040212041a06040204060c02101e0c020a0e040c06080c120a0e0c040606140a020c0a061806141e0c0604080c0c0604080a06020c0a060218042a12020c0a1406100e060616020402160c1a1204020a080a08120a060806061002121206040c02062206061206020a020c040c020c120a0812160c02060a0e0a08060a02040e0a06060206160e04021c0c0c020a060c02043e041206020c161e06140406080c120412080606160210020c061204020a06020a12080a1820060408060402040c020a0206040806100e0408120a06080a08041e0e04060c0e12060402040c020c060a0c0228180c0804080a02120a021e060610080a0212040c08060a0e0606040c020c10020610060216121a0406021c020408060408161e0204060e0622060e0c0a0206100806040602180402180406060c0c18020c060a020a140406020604060c0e04020c0604022404060e04140a0c02060a0e10021602120a06060806040206160212060c0a080a063210080a0e0a021e12061602120a0c020402160c1404060806101406120a061404020a0e04021608040848040204081614040606020c1e0604080604020a0608041a04060204120602040810021e0a020a060c0c060e061e06061608040614120c0a020a06020a020a0c080616080a061e0e060406080c060a0c06060626101202040e0a0c080c04021602121204180c02161406120406060e16020a060c120c08060a060c081602040e060406060602120c0c1210021606180c14060424020606040c0e040e100e1c02060c1206220c0206160804120c0c060804021e06041a120a140a0608060c0a020a020414100806061008060a1212080c0a0c02060a0c06060e060a06020616180e041a06040204081e120c1006060c081608040810061404060e04120c060216060c08060a1206020408060c0406020c0406060c06020c0a02060414040e06100e100806041202060a0624021e0a020a08060402300a080a1202120c1c0c020a020a060c0c0614040812040e100608060402160210080a200414040608060406020c0606040c020604020420040602101406100e061c021e0a020a021216060216080c060412020a1e0618081e100204060c060c021c0e060c24101202040c0e04060602100c0e06120606160602041406120a020a0210020c0a060c080c120612160602060604020a02060604020c160608061e06120c04121a0c04080a140a0c0608060a080606100e0a081204080c041a04020a020c0a12060e0606060a080c1606020408101e0c0c08040e0402100c12080406020c060a0e1006120206161202061608040c0608100e0a0e06060a0e04060c0c06020c0604021014040e34020606040608100c021212060a080604120c0204022808060406080a1e060c02060a06140604060e0a0e1014040212180a0206040e0a1404020a120c12080406140c0a060c0e040e10180c060806060c1c080c121614040e060a080a1208041a0412020606100c06020c16080c241e04080a06140610020a120e040c0804020406060806060a0c060e06040c06080c04060e1c0c06020a06060806040c18020408060c0c10060608060402161e020a0602061e0402040e0604060c0e040204080a0206160c180e0c100e121c020c120606060a0e04020c0a12181206020408100608100c0e120c060a080402040c020a02060406080a140a021206100e0618060a020624060414040608120a020c0604080a02060c0a120804021002062802041206020a140a12020c10060608180c060a0c02120624040c08040204020c0c122404120c0204060e04060c0210020c0606040c0c0206040e0a06060e1012060812120c0a0804080a0212040e040c0e060a060c020a0e0c120a0c0c021e04020a020a020a080604021c0602040e04060204060e220e0c0604060804021e06120402041e06081614060a120204080a0606080604120e060c1606021c08040204020a120212040c080a081204020a0806100828021210020c060402040c0c020a0e0c1216020c100c061e0c02060a0c0c0218040222020a1404080604140a020406060806041a0a12080c10020c121206040c0c02040e06060406060c12080c041206020a0e04020c060a020c0c0a080616021606080a0216060c08100e0406020c0c0a080a020a06143406060e06060c060a020a18060c0606060206060a060804020402040e0c04060206280e0a080c1006080a0c060c060204180212061002122206020604120e0612040816060e0c1c0204020c1e0a14240604060e1008060c0c060c0a0c080a18141806041e0c021002040e0a0c140406080406060e0c041208040e0c0c100204060c02120c040212040606060c080a0c14060a0204060216080c10020a0204021c18020604060c02120a06020a02060c0a120c0c020a14100206160c020a08100618020c0a021e040e0a0210020604120c140a0c06020606060412060c0c0210080402040612080a080606041206022212081602040c02061008160e060a080610180606080402060a1206060210140606040612020c0604081c0c02060c1818040c060c1a040602120c04060210020c0c041e06060806120a1a0606041802040e060604061e0c06020c0a060e121c060e0412020606180402042a020c10080606040e0402040204181a060a12020c160e040606060c02060412240608060606040e06060c0a020402042c040804060c0204020c0a0c0612020c0a080a0e100e041406060a08040c0e0c0a0806040c020a12020a0606080a020a060206041208060a1206060e0c0c0a02060a0e060a0806040c08160e041e0e0c0604080a061a0604080a0210080c040608100e0408040806060604060806040e100e0c040e060402061c021c020406020606040e100e0a120c020a0608040804060c021216060e0402120a0c1e0206160e0a14040e060406241404020a0e06120412020a021e041e020a08060402120402040e120a0216080a08120402061606020a020c04020406020a141006080610060e0a0e100e0a0e0c0a080606060a1404060c02100e1c0206040e040c0618080a080c0a021e0406060804080414060c0604061e0e060604180204021204060608060c1204020604080604240c0c06020c0a080a12060e0412080a0608120c060606041206020a0c060608100606020c0a0608060604080610060e040c0804080a0c02041a040e06160c080408060a020a020c10080622020408061806040206041802160602041a0414060a020a060c020606040e06060a140418060204060806060c060402220c0c0210020a080414180c04140406081c02160810060602060c041404060e0c0c060a0e1002160804060c0c08060c040608041a101404020a020a120c02041406040c020a020a14180a06080610080a021c060c020610060206060a06200a080a120e0604060c021204140406060c08040e0606040816081c02100c020c0a0e0402041404021c08160c0e0604020a080a020c10020408060604140c120c04080604080a020616080406020c0a020616021c02220612080a020610060e040c0c02060c06040c06080c04060c02120604060c0216080a02100c060c020604060c0e240408060c0a0e060c06060402160204020a02060a06060e06160602040e0408120a02041410020c060c06040c06080c04060e040612060c18080a06020c10020406021c02060c0a0804061e061404020c0a02060a020c0414041208060604060c06060806040804080610060c02040e0a0210080a1404020a06080c22060e040c0206041e020a08060a180c060e0402040e0406140604020a020a120c0804060e1806060a080402060c0a060e160602101e0c020c0406080c0612040204060e0c0c060618041e02040c0e04060e040804060804140604120e040c020606040c020a0206040806060a080a0206041202061210061218120210020a0c020a0e1e060406080a0602040e060a12081602060c06180a0c0e040c08060c04060806060406020a021e060408100c0206061008040204140a020a02100218040e0a06020a020a060c020610120c0812040602060a020412081e0a08041202160618080a06060602060a06080606060a020c0a060206060a12080406080402180a0c080a020a080c0a020a06060e06040608120414061c0e0c04140610020a020604060206040c060806060a08041e06020414060a0804060e0a02040204060210200a080406061a0406020c04021204020616060204060c020406080606061e040e0a0e06061002060c18040204120c080a08040e061c060606020c060412080c10020a02060406060e04020a06080604020c0a060e0c060a1e0e040c0206040204180812040602120c0c060a060602060402101206060810060c0218040204060e0a02120606040612020c0c06120a06080a020a1e08060a020a02060a020a020a02060a181202040e060402100c06020c06100602160602060604020c1614040c0206040206041208040e0a02040e0a021206040e0a0206160606080a0804060e04020c100606080604060e0a020a0c020a06020604020a060c08160204020408101406100210020a020c040c020604060606021c0c02040216080408060c04060c02041a10020a1406040c060c08040e04080a 8 14 9593 3001
private def num (i : ℕ) := Nat.land (Nat.shiftRight ps (Nat.mul 20 i)) 1048575
private def lookup (q : ℕ) := (bif Nat.blt q 115200 then (bif Nat.blt q 14400 then (bif Nat.blt q 7200 then val 0 t3000 q else val 0 t7200 q) else (bif Nat.blt q 28800 then val 1 t14400 q else (bif Nat.blt q 57600 then val 2 t28800 q else val 3 t57600 q))) else (bif Nat.blt q 460800 then (bif Nat.blt q 230400 then val 4 t115200 q else val 5 t230400 q) else (bif Nat.blt q 921600 then val 6 t460800 q else (bif Nat.blt q 1843200 then val 7 t921600 q else val 8 t1843200 q))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private def scheme : Table := ⟨rows,z0,fun q => by rfl⟩

private def validB (r : Row) :=
  decide (1 < r.1 ∧ r.1 ≤ 3000 ∧ 30*r.2.1 % r.1 = 1 ∧
        262144+r.1 ≤ r.1 * 2^r.2.2) && tick r.1

private lemma validB_ok {r : Row} (h : validB r = true) : valid r := by
  rw [validB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := h
  exact ⟨ha,hb,hc,hd,(tick_ok _ (by omega)).mp he⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma rowsValid : ∀ r ∈ rows, valid r := by
  have h : rows.all validB = true := by decide +kernel
  exact fun r hr => validB_ok (List.all_eq_true.mp h _ hr)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
private lemma rows_ok : complete rows := by
  have hh : (3000:ℕ).factorial ∣ (30*(rows.map Prod.fst).prod)^3000 := by decide +kernel
  exact ⟨rowsValid, fun d hd he => (Nat.dvd_factorial (by omega) he).trans hh⟩

-- To verify the grid, each residue only needs a window of at most nine bits.
private def weight9 (x : ℕ) := Nat.land (Nat.shiftRight 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 (Nat.mul 4 x)) 15

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma weight9_ok (x : ℕ) (hx : x < 512) :
    weight9 x = ∑ i ∈ range 9, bit x i := by
  have h : ∀ j : Fin 512, weight9 j.val = ∑ i ∈ range 9, bit j.val i := by decide +kernel
  exact h ⟨x,hx⟩

private def pieces (ps : Table) (r a d : ℕ) :=
  d - weight9 (takeBits (Nat.shiftRight (ps.mask r) a) d)

private lemma pieces_ok {ps : Table} (h : complete ps.lst) {r a d : ℕ} (hr : Nat.Coprime 30 r)
    (ha : a+d ≤ 262144) (hd : d ≤ 9) :
    pieces ps r a d = ∑ i ∈ range d, alive (r+30*(a+i)) := by
  let v := takeBits (ps.mask r >>> a) d
  have hv : v < 512 := by
    have ht : v = (ps.mask r >>> a) % 2^d := by
      change ((ps.mask r >>> a) &&& (1 <<< d) - 1) = _
      rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
    rw [ht]
    exact (Nat.mod_lt _ (by positivity : 0 < 2^d)).trans_le (Nat.pow_le_pow_right (by decide) hd)
  have he : weight9 v = ∑ i ∈ range d, bit v i := by
    rw [weight9_ok v hv]
    symm
    apply sum_subset (range_mono hd)
    intro i _ hi
    simp only [mem_range] at hi
    simp [bit,v,takeBits_bits,hi]
  have ht : weight9 v + (∑ i ∈ range d, alive (r+30*(a+i))) = d := by
    rw [he,← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range d, (1 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        have hi := mem_range.mp hi
        simp only [bit,v,alive,takeBits_bits,hi,and_true,Nat.testBit_shiftRight,
          ps.ok,clean_iff hr (show a+i < 262144 by omega) h]
        cases (stripe r ps.lst).testBit (a+i) <;> simp
      _ = _ := by simp
  change d - weight9 v = _
  omega

private def chunk (ps : Table) (x y r : ℕ) :=
  pieces ps r (width x r) (width y r - width x r)

private def eight (ps : Table) (x y : ℕ) :=
  chunk ps x y 1 + chunk ps x y 7 + chunk ps x y 11 + chunk ps x y 13 +
  chunk ps x y 17 + chunk ps x y 19 + chunk ps x y 23 + chunk ps x y 29

private lemma grid_delta {ps : Table} (h : complete ps.lst) {x y : ℕ}
    (hx : x ≤ y) (hy : y ≤ 4000000) (hd : y ≤ x+256) :
    total x + eight ps x y = total y := by
  have e : eight ps x y = ∑ r ∈ units, chunk ps x y r := by
    simp [units,eight,add_assoc]
  rw [total_row,total_row,e,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hc : units = (range 30).filter fun r => Nat.Coprime 30 r := by decide +kernel
  have g := (mem_filter.mp (hc ▸ hr : r ∈ (range 30).filter fun r => Nat.Coprime 30 r)).2
  have hw : width x r + (width y r - width x r) = width y r := by unfold width;omega
  rw [chunk,pieces_ok h g (by unfold width;omega) (by unfold width;omega),row,row,
    ← sum_range_add,hw]

private lemma small_total {x : ℕ} (hx : 3000 ≤ x) (hu : x ≤ 4000000) :
    total x + Nat.primeCounting 3000 = 1 + x.primeCounting := by
  have he : bigP 3000 (Nat.sqrt x) = ∅ := by
    ext p
    simp only [bigP_mem,notMem_empty,iff_false]
    have h : Nat.sqrt x < 3001 := Nat.sqrt_lt.mpr (by omega)
    omega
  rw [parts hx,semis_sum (by omega),he,sum_empty,add_zero]

private lemma next_grid {ps : Table} (h : complete ps.lst) (x d : ℕ)
    (hx : 3000 ≤ x) (hy : x+d ≤ 4000000) (hd : d ≤ 256) :
    (x+d).primeCounting = x.primeCounting + eight ps x (x+d) := by
  have h₀ := small_total hx (by omega)
  have h₁ := small_total (by omega : 3000 ≤ x+d) hy
  have h₂ := grid_delta h (by omega : x ≤ x+d) hy (by omega)
  omega

private def gridC (s w b : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    Nat.beq (atI w (b+n) + eight scheme ((b+n)*2^s) ((b+n+1)*2^s)) (atI w (b+n+1)) &&
    Nat.ble (atI w (b+n+1)) (atI w (b+n)+100) &&
    gridC s w b n

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma certify {s w b n : ℕ} (hb : (b*2^s).primeCounting = atI w b)
    (hc : 3000 ≤ b*2^s ∧ 2^s ≤ 256 ∧ (b+n)*2^s ≤ 4000000 ∧ gridC s w b n = true) :
    Slice s w b n := by
  induction n with
  | zero => exact ⟨fun _ h₁ h₂ => False.elim (h₂.not_ge h₁), hb⟩
  | succ n ih =>
    obtain ⟨hb₀,hw,hu,h⟩ := hc
    rw [gridC,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    rw [← add_assoc,Nat.succ_mul] at hu
    obtain ⟨hv,he⟩ := ih ⟨hb₀,hw,Nat.le_of_add_right_le hu,h.2⟩
    have hx : ((b+n+1)*2^s).primeCounting = atI w (b+n+1) := by
      have hl : 3000 ≤ (b+n)*2^s :=
        hb₀.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      have hc := h.1.1
      rw [Nat.succ_mul] at hc
      rw [Nat.succ_mul,next_grid (ps:=scheme) rows_ok _ _ hl hu hw,he,hc]
    refine ⟨?_,hx⟩
    intro q hq hq'
    rw [← add_assoc] at hq'
    by_cases hl : q < (b+n)*2^s
    · exact hv q hq hl
    have hp : 0 < 2^s := by positivity
    have hi : q / 2^s = b+n := by
      have ht := (Nat.le_div_iff_mul_le hp).mpr (not_lt.mp hl)
      have hs : q / 2^s < b+n+1 := (Nat.div_lt_iff_lt_mul hp).mpr hq'
      omega
    refine ⟨_,_,Nat.monotone_primeCounting (not_lt.mp hl),Nat.monotone_primeCounting hq'.le,?_,?_,?_⟩
    · exact (pi_le _).trans (by rw [Nat.succ_mul];exact hu)
    · rw [he,hx];exact h.1.2
    rw [val_ok,hi,he,hx]

private lemma extend {s w b n : ℕ} (m : ℕ) (h : Slice s w b n)
    (hc : 3000 ≤ (b+n)*2^s ∧ 2^s ≤ 256 ∧ ((b+n)+m)*2^s ≤ 4000000 ∧ gridC s w (b+n) m = true) :
    Slice s w b (n+m) := by
  have ht := certify h.2 hc
  unfold Slice
  rw [← add_assoc]
  refine ⟨?_,ht.2⟩
  intro q hq he
  by_cases hl : q < (b+n)*2^s
  · exact h.1 q hq hl
  exact ht.1 q (not_lt.mp hl) he
set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private lemma nThree : Nat.primeCounting 3000 = 430 := by
  have h := counted 0 3000 (by omega)
  rw [show Nat.primeCounting 0 = 0 by simp] at h
  exact h.trans (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private lemma verified : Data num lookup scheme ∧ Nat.primeCounting 262144 = 23000 := by
  have g3000 : Slice 0 t3000 3000 4200 := by
    have h : Slice 0 t3000 3000 1400 :=
      certify (nThree.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    exact h
  have g7200 : Slice 0 t7200 7200 7200 := by
    have h : Slice 0 t7200 7200 1400 :=
      certify (g3000.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g14400 : Slice 1 t14400 7200 7200 := by
    have h : Slice 1 t14400 7200 1400 :=
      certify (g7200.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g28800 : Slice 2 t28800 7200 7200 := by
    have h : Slice 2 t28800 7200 1400 :=
      certify (g14400.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g57600 : Slice 3 t57600 7200 7200 := by
    have h : Slice 3 t57600 7200 1400 :=
      certify (g28800.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g115200 : Slice 4 t115200 7200 7200 := by
    have h : Slice 4 t115200 7200 1400 :=
      certify (g57600.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g230400 : Slice 5 t230400 7200 7200 := by
    have h : Slice 5 t230400 7200 1400 :=
      certify (g115200.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 1400 h (by decide +kernel)
    have h := extend 200 h (by decide +kernel)
    exact h
  have g460800 : Slice 6 t460800 7200 7200 := by
    have h : Slice 6 t460800 7200 768 :=
      certify (g230400.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 768 h (by decide +kernel)
    have h := extend 288 h (by decide +kernel)
    exact h
  have g921600 : Slice 7 t921600 7200 7200 := by
    have h : Slice 7 t921600 7200 384 :=
      certify (g460800.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 384 h (by decide +kernel)
    have h := extend 288 h (by decide +kernel)
    exact h
  have g1843200 : Slice 8 t1843200 7200 7149 := by
    have h : Slice 8 t1843200 7200 192 :=
      certify (g921600.2.trans (by decide +kernel)) (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 192 h (by decide +kernel)
    have h := extend 45 h (by decide +kernel)
    exact h
  have d : Data num lookup scheme :=
    ⟨nThree,by decide +kernel,by decide +kernel,
      (combine (combine (combine g3000.1 g7200.1) (combine g14400.1 (combine g28800.1 g57600.1))) (combine (combine g115200.1 g230400.1) (combine g460800.1 (combine g921600.1 g1843200.1)))),rows_ok⟩

  have h : Nat.primeCounting 262144 = 23000 :=
    (certify (s:=5) (w:=t230400) (b:=7200) (n:=992)
      (g115200.2.trans (by decide +kernel)) (by decide +kernel)).2.trans (by decide +kernel)
  exact ⟨d,h⟩

private lemma facts : Data num lookup scheme := verified.1
private lemma seed : Nat.primeCounting 262144 = 23000 := verified.2

private lemma weakening {x : ℕ} (hx : 0 < x) :
    Real.log x ≤ 0.00002 * x + 16 := by
  have hpos : 0 < (x : ℝ) := by exact_mod_cast hx
  have he := Real.log_le_sub_one_of_pos (show 0 < (x:ℝ)/2^16 by positivity)
  rw [Real.log_div hpos.ne' (by positivity),Real.log_pow] at he
  norm_num at he
  linarith [Real.log_two_lt_d9]

private lemma dyadic (x : ℕ) (hx : 262144 ≤ x) :
    12.47 ≤ Real.log x := by
  have hp : (2:ℝ)^18 ≤ x := by exact_mod_cast hx
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private lemma psi_step (x : ℕ) :
    ψ (↑(x+1 : ℕ) : ℝ) = ψ x + Λ (x+1) := by
  have hψ (y : ℕ) : ψ y = ∑ d ∈ range (y+1), Λ d := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast]
    congr 1
    ext d
    simp only [mem_range,mem_Icc]
    omega
  rw [hψ, sum_range_succ, hψ]

-- Bounding the remainder in partial summation. Its increment is at most
-- π(x)/x because the log of each new prime cancels on the two sides.
private lemma diff (x : ℕ) (hx : 262144 ≤ x) :
    (x.primeCounting : ℝ) * Real.log x ≤ ψ x + 0.096*x + 12000 := by
  induction x, hx using Nat.le_induction with
  | base =>
    rw [seed]
    have he : Real.log (262144:ℝ) = 18*Real.log 2 := by
      rw [show (262144:ℝ) = 2^18 by norm_num,Real.log_pow]
      norm_num
    have hl := sharpL 262144 (by decide)
    norm_num at hl ⊢
    linarith only [he,hl,Real.log_two_lt_d9]
  | succ x hx ih =>
    have ht : (262144:ℝ) ≤ x := by exact_mod_cast hx
    have hpos : 0 < (x:ℝ) := by linarith
    have h₁ := sharpU x (by omega)
    have h₂ := weakening (x:=x) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left (dyadic x hx) (Nat.cast_nonneg x.primeCounting)
    have h₄ : (x.primeCounting:ℝ) ≤ 0.096*x := by linarith only [ih,ht,h₁,h₂,h₃]
    have h₅ : Real.log ((x:ℝ)+1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by positivity) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      exact le_of_eq (by field_simp; ring)
    have h₆ : (x.primeCounting:ℝ) * (Real.log ((x:ℝ)+1) - Real.log x) ≤ 0.096 := by
      refine (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _)).trans ?_
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
      exact h₄
    rw [pi_next,psi_step]
    split
    next h =>
      rw [vonMangoldt_apply_prime h]
      push_cast
      linarith only [ih,h₆]
    push_cast
    linarith only [ih,h₆,show 0 ≤ Λ (x+1) from vonMangoldt_nonneg]

private lemma log_step {x : ℝ} (hx : 0 < x) :
    x*(Real.log (x+1) - Real.log x) ≤ 1 := by
  rw [← Real.log_div (by positivity) hx.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx.le).trans ?_
  exact le_of_eq (by field_simp; ring)

-- A second application of the increment estimate, now weighted by
-- log(x+1). The explicit remainder has order x/log x.
private lemma diff₂ (x : ℕ) (hx : 262144 ≤ x) :
    (x.primeCounting : ℝ) * Real.log x ≤ ψ x + 1.3*x/Real.log x + 10000 := by
  induction x, hx using Nat.le_induction with
  | base =>
    rw [seed]
    have he : Real.log (262144:ℝ) = 18*Real.log 2 := by
      rw [show (262144:ℝ) = 2^18 by norm_num,Real.log_pow]
      norm_num
    have hg : (27000:ℝ) ≤ 1.3*262144 / Real.log 262144 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      linarith only [he,Real.log_two_lt_d9]
    have hl := sharpL 262144 (by decide)
    norm_num at hl ⊢
    linarith only [he,hl,Real.log_two_lt_d9,hg]
  | succ x hx ih =>
    have ht : (262144:ℝ) ≤ x := by exact_mod_cast hx
    have hp : 0 < (x:ℝ) := by linarith
    have ha := dyadic x hx
    have hb : 0 < Real.log (x:ℝ) := by linarith
    have hc : 0 < Real.log ((x:ℝ)+1) := Real.log_pos (by linarith)
    have hd : (x.primeCounting:ℝ) * (Real.log ((x:ℝ)+1) - Real.log x) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (show (x.primeCounting:ℝ) ≤ x by exact_mod_cast pi_le x)
        (sub_nonneg.mpr (Real.log_le_log hp (by linarith)))).trans (log_step hp)
    have he : (x.primeCounting:ℝ) * Real.log ((x:ℝ)+1) ≤ 1.19*x := by
      linarith only [hd,ht,sharpU x (by omega),diff x hx,weakening (x:=x) (by omega)]
    have hf : (x.primeCounting:ℝ) * (Real.log ((x:ℝ)+1) - Real.log x) ≤
        1.19 / Real.log ((x:ℝ)+1) := by
      rw [le_div_iff₀ hc]
      have hg := mul_le_mul_of_nonneg_right he
        (sub_nonneg.mpr (Real.log_le_log hp (show (x:ℝ) ≤ x+1 by linarith)))
      linarith only [hg,log_step hp]
    have hg : 1.3*(x:ℝ)/Real.log x + 1.19/Real.log ((x:ℝ)+1) ≤
        1.3*((x:ℝ)+1)/Real.log ((x:ℝ)+1) := by
      field_simp
      linarith only [log_step hp,ha]
    rw [pi_next,psi_step]
    split
    next h =>
      rw [vonMangoldt_apply_prime h]
      push_cast
      linarith only [ih,hf,hg]
    push_cast
    linarith only [ih,hf,hg,show 0 ≤ Λ (x+1) from vonMangoldt_nonneg]

private lemma pi_upper₂ (x : ℕ) (hx : 4000000 ≤ x) :
    (x.primeCounting:ℝ) * Real.log x ≤ 1.043*x + 1.3*x/Real.log x := by
  have ht : (4000000:ℝ) ≤ x := by exact_mod_cast hx
  linarith only [ht,sharpU x (by omega),diff₂ x (by omega),weakening (x:=x) (by omega)]

-- Give each prime up to x/2 one extra log 2, and each prime up to
-- x/4 another log 2. Only the primes up to sqrt x can overflow.


private def enough (x l y b : ℕ) : Prop :=
  0 < b ∧ 2^b ≤ y^10 ∧
    (1043 * (6931*b) * 100000 + 1300 * 100000^2) * x <
      1000 * (6931*b)^2 * l

private lemma tail_bound {x l y b : ℕ} (hx : 0 < x) (hl : l ≤ x.primeCounting)
    (hy : 10^10 ≤ y) (ht : enough x l y b) :
    y.primeCounting * x < x.primeCounting * y := by
  obtain ⟨hb,he,hh⟩ := ht
  have h₀ : (0 : ℝ) < x := by exact_mod_cast hx
  have h₁ : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  have he' : (2:ℝ)^b ≤ (y:ℝ)^10 := by exact_mod_cast he
  have h := Real.log_le_log (by positivity) he'
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  let r : ℝ := 6931*b / 100000
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ Real.log y := by
    unfold r
    linarith only [h,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h₂.le]
  have hz := pi_upper₂ y (by omega)
  have hd := div_le_div_of_nonneg_left (show 0 ≤ (1.3:ℝ)*y by positivity) hr hr'
  have hc : (y.primeCounting:ℝ) * r ≤ 1.043 * y + 1.3 * y / r := by
    linarith only [hz,hd,mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg y.primeCounting)]
  have he'' : (1043 * (6931*(b:ℝ)) * 100000 + 1300 * 100000^2) * x <
      1000 * (6931*(b:ℝ))^2 * l := by exact_mod_cast hh
  have hg : (1.043*r + 1.3)*(x:ℝ) < (l:ℝ)*r^2 := by
    unfold r
    linarith only [he'']
  have hf : (y.primeCounting:ℝ)*r^2 ≤ (1.043*r+1.3)*y := by
    have hz' := mul_le_mul_of_nonneg_right hc hr.le
    rw [add_mul,div_mul_cancel₀ _ hr.ne'] at hz'
    linarith only [hz']
  have final : (y.primeCounting:ℝ) * x < (l:ℝ)*y := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hr).le
    linarith only [mul_le_mul_of_nonneg_right hf h₀.le,mul_lt_mul_of_pos_right hg h₁]
  exact lt_of_lt_of_le (show y.primeCounting*x < l*y by exact_mod_cast final)
    (Nat.mul_le_mul_right y hl)


private def addFrame (a : Frame) (t v z : ℕ) : Frame :=
  ⟨262144*t,v,a.s+Nat.shiftLeft z 132⟩

private def c0 : Frame := ⟨0,0,0⟩
private def c1 := addFrame c0 0 0 0xac00100000061001000000360010000001f00100000081002000000ac003000000d2005000000d900a
private def c2 := addFrame c0 0 0 0x4040010000023400100000135001000000ac001000000610010000034f0020000014700200000234003000003d9005000004cd009000005b1016
private def c3 := addFrame c0 0 0 0xdb80010000076c001000004040010000023400100000135001000000ac001000008b30020000034f0020000076c003000012d500500000db800700000fd400d00001183022
private def c4 := addFrame c0 0 0 0x198e00100000db80010000076c00100000404001000002340010000013500100001750002000008b30020000198e00300001df700400002b5a00600002578009000027260110000290302f
private def c5 := addFrame c0 0 0 0x59d800100002fdb0010000198e00100000db80010000076c001000004040010000023400100003ee100200001750002000008b30020000198e00300001df700400002b5a006000055be00b000051200150000562203e
private def c6 := addFrame c5 0 0 0x5125001000067d00010000417400100002e7e001000025c20010000443c0040000447d00f
private def c7 := addFrame c0 0 0 0xa97e001000059d800100002fdb0010000198e00100000db80010000076c001000004040010000ab9e00200003ee100200001750002000059d80030000815e00400005f6b0050000ab9e0080000edff00e0000fcab01d0000fb0d05c
private def c8 := addFrame c0 0 0 0x140690010000a97e001000059d800100002fdb0010000198e00100000db80010000076c001000004040010000ab9e00200003ee100200014069003000059d80030000815e00400010095006000132a20090001406900f0001671c0200001855506c
private def c9 := addFrame c8 0 0 0x1d39f0010000000000000000000000000000000000000000000000016da8001000000000000000d5390010000e79a0020000bcaf0040000a73500f
private def c10 := addFrame c0 0 0 0x25fdb001000140690010000a97e001000059d800100002fdb0010000198e00100000db80010000076c0010001d7a30020000ab9e00200003ee100200014069003000239310040001ef0600500025fdb007000207db00a0002c4c90120002dafe02700031b3d08c
private def c11 := addFrame c10 0 0 0x1436d0010000be780010001365400400013be1012
private def c12 := addFrame c0 0 0 0x4840b00100025fdb001000140690010000a97e001000059d800100002fdb0010000198e00100000db800100051a0d0020001d7a30020000ab9e0020004840b00300014069003000239310040001ef0600500051a0d0080005251700c0005781f0150005328d02e00057e270ac
private def c13 := addFrame c12 0 0 0x422be0010000000000000000000000000141650010001d8ee0040001bfd6012
private def c14 := addFrame c0 1 530823 0x89bc30010004840b00100025fdb001000140690010000a97e001000059d800100002fdb0010000198e00100000db800100051a0d0020001d7a30020000ab9e0020004840b0030001406900300023931004000611c400600051a0d0080007c88c00d000833570170008b7b2035000931310cf
private def c15 := addFrame c14 1 530823 0x8ab2a0010007fdc100100000000000000509f4001000000000000001b83c0010002aa6100400021e62010
private def c16 := addFrame c15 1 530823 0xe27fd00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab360010001fe4d00100025c5c0030002bc4b012
private def c17 := addFrame c0 2 1029198 0x10726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d800100002fdb0010000198e001000e35b500200051a0d0020001d7a3002001072640030004840b0030009eb93004000a36f200500107264007000a24010090010726400f000e35b501a0010726403f0010a0ed100
private def c18 := addFrame c17 2 1029198 0x8c809001000000000000005a3e5002000313f300300037b23012
private def c19 := addFrame c18 3 1539987 0x6ac3d00100036aa700100037b270030003ebfc012
private def c20 := addFrame c19 3 1539987 0x3dd7d0010005549d0040004a5b6013
private def c21 := addFrame c0 4 2057945 0x1f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d800100002fdb0010000198e001000e35b500200051a0d0020001d7a3002001072640030004840b0030009eb93004000a36f2005001072640070012ec0a00a001fe43f011001f7d2701f0020e3fd04c00214af8148
private def c22 := addFrame c21 5 2580499 0x1b3a7c00100000000000000e9081001000000000000004e3b7001000514670030005141a011
private def c23 := addFrame c22 6 3106499 0x27ae8200100000000000000000000000000000000000000000000000000000000000000000000000000000001755ac00100000000000000b5aed001000579ae0010005a1c00030005369e010
private def c24 := addFrame c0 7 3635078 0x1f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d800100002fdb0010027c810002000e35b500200051a0d0020001d7a300200107264003002cc81a0040009eb930040025716e0060027c81000800217c8b00b002b3f2c012002ff5a90220031d3880550031f8d417b
private def c25 := addFrame c24 8 4165836 0x2cd45d00100000000000000000000000017341c001000000000000006ca470010006dbab00300069105011
private def c26 := addFrame c0 9 4698514 0x3c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d800100002fdb0010027c810002000e35b500200051a0d002003c63ea00300107264003002cc81a0040036bff00050025716e0060027c8100080038b0a700c0039c13c013003e47bd024003da1bd05a003fa4db19d
private def c27 := addFrame c26 10 5232641 0x853db001000800d80030008995d013
private def c28 := addFrame c27 11 5768063 0x1251c300100092ee90010008beae0030008ceaf012
private def c29 := addFrame c28 13 6841860 0x3021520010000000000000000000000000a1bf20010009881f0030008ef72011
private def c30 := addFrame c29 14 7380663 0x23b3b40010016e2fa00100000000000000a5daf003000a21bf012
private def c31 := addFrame c30 16 8459322 0xb1794001000b3c23003000ad900012
private def c32 := addFrame c0 17 8999982 0x7404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d8001006fe0cd0020027c810002000e35b500200051a0d002003c63ea00300107264003002cc81a0040036bff0005007404ed0070057e962009005c645b00d0062f5f9015007124b80290079aac306c007938c9207
private def c33 := addFrame c32 19 10082775 0x1c4c2d001000d48090010008a4e8002000c41e3012
private def c34 := addFrame c33 21 11167479 0x354d9200100000000000000e7b1d001000dcd31003000c4ae4011
private def c35 := addFrame c34 23 12254580 0xfc536001000edbd5003000dcba4012
private def c36 := addFrame c35 26 13887178 0x22af090010011210e001000a8119002000dc603011
private def c37 := addFrame c36 28 14977147 0x5c93b10010000000000000000000000000000000000010b687003000f68ed012
private def c38 := addFrame c37 31 16614608 0xbba62f0010000000000000000000000000000000000000000000000000000000002a2764001001294df001000bcd8d002000e6c4c010
private def c39 := addFrame c38 33 17707590 0x1421100010012badb00300110ff7012
private def c40 := addFrame c0 36 19348488 0xdf3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001000059d8001006fe0cd0020027c810002000e35b500200df3ec3003003c63ea00300cc1893004002cc81a00400ea44f3006007404ed00700b47d1300a00df3ec300f00cc189301800ea44f303000e5e9ba08000ea21bf28f
private def c41 := addFrame c40 39 20991261 0x14e23d0030012af80012
private def c42 := addFrame c41 42 22635468 0x32dc1800100177b60001000eae00002001283d7011
private def c43 := addFrame c42 45 24281084 0x194dd4001001732ec00300136013011
private def c44 := addFrame c43 48 25927921 0xfc0b160010000000000000000000000000000000000000000000000000000000001b3cd5001001045c30020014434a011
private def c45 := addFrame c44 51 27576050 0x13b8342001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7d82d0010000000000000000000000003ce86f001000000000000019af2e00300129caa00f
private def c46 := addFrame c45 54 29225184 0xa81fc4001006e455200100000000000001d44be0010011fb030020014a3fe010
private def c47 := addFrame c46 58 31425592 0x12b16f002001160ef00d
private def c48 := addFrame c0 61 33077043 0xdf3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001013bdd1a002006fe0cd0020027c810002000e35b500200df3ec3003003c63ea00300cc18930040128d33000500ea44f3006013bdd1a008015c9cd700b014d8415010018457c301b0172f9bd0350182bd00093018729e5311
private def c49 := addFrame c48 65 35279148 0x21abcd00100142a450020012a77800d
private def c50 := addFrame c0 69 37483062 0x1ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001013bdd1a002006fe0cd0020027c810002000e35b500200df3ec3003003c63ea00300cc18930040128d33000500ea44f3006013bdd1a008015c9cd700b014d8415010018457c301b0194a58a03601abd73509701b192c632e
private def c51 := addFrame c50 73 39688125 0x240c080010015bb860020018a229010
private def c52 := addFrame c51 77 41894851 0x55b75c00100268ddf001001689380020017ea1200f
private def c53 := addFrame c52 81 44101776 0x99ac75001000000000000000000000000175adc0020017069100e
private def c54 := addFrame c53 85 46309818 0x292adf001001833ae0020017bd8100e
private def c55 := addFrame c54 89 48518695 0x1910520020016ad8200d
private def c56 := addFrame c55 93 50727954 0x64cf30001002becaa0010019f2ed00200174dba00d
private def c57 := addFrame c56 97 52937987 0x1ad63f0020017ed2100d
private def c58 := addFrame c57 101 55148881 0x2ecc26001000dc4c30010018957200d
private def c59 := addFrame c58 105 57360668 0x122ebcc001000000000000000000000000000000000001c3fe50020017437700c
private def c60 := addFrame c59 109 59572547 0x31d876001001d32150020015d06800b
private def c61 := addFrame c60 113 61784627 0x75ea6b00100000000000000ef53b001001853f900c
private def c62 := addFrame c61 117 63997590 0xd24f3b001000000000000034fe83001001ea9220020016cfdf00b
private def c63 := addFrame c62 121 66210515 0xfb3a600100174a6500b
private def c64 := addFrame c63 125 68424563 0x202d380020017c7be00b
private def c65 := addFrame c64 129 70639071 0x1cbfd8400100000000000000000000000000000000000384e8d00100107aec00100160ead00a
private def c66 := addFrame c65 133 72854073 0x10bec70010018bb0800b
private def c67 := addFrame c0 137 75069104 0x33e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb001000140690010000a97e001013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec3003003c63ea00300cc18930040128d330005033e0f370070307da9e009027f88a300c02b97fc5012033e0f3701f033e0f3703f033db9a70b403405de3400
private def c68 := addFrame c67 141 77285018 0x118b39001001758d300a
private def c69 := addFrame c68 145 79500253 0x11d08f00100155884009
private def c70 := addFrame c69 149 81716286 0x37e386a00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f609a0010024711e0020018244b00a
private def c71 := addFrame c70 153 83932112 0x12a43700100161636009
private def c72 := addFrame c0 157 86148325 0x33e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00100014069001037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00400cc18930040128d330005033e0f370070307da9e009027f88a300c02b97fc5012033e0f3701f037d6fd104003ab19830ba03b1ba6542f
private def c73 := addFrame c72 161 88365102 0x4328890010013368c0010016caab009
private def c74 := addFrame c73 165 90582174 0x11b3ea8001009f074d00100000000000001383480010017278e009
private def c75 := addFrame c74 169 92799566 0x13cafa001001780a9009
private def c76 := addFrame c75 173 95017524 0x471b5900100287f2d0020017e15d009
private def c77 := addFrame c76 177 97235035 0x14ae89001001582d9008
private def c78 := addFrame c77 181 99452599 0x14fee50010015cef5008
private def c79 := addFrame c78 185 101670688 0x4b334700100154d590010018e0af009
private def c80 := addFrame c79 189 103889045 0x1e32c0100100000000000000000000000000000000000159c5f00100166eba008
private def c81 := addFrame c80 193 106108065 0x15f0620010016ba73008
private def c82 := addFrame c81 197 108326638 0xb773870010000000000000163c4a00100170553008
private def c83 := addFrame c82 201 110545575 0x4f7f6000100168c8f00100146093007
private def c84 := addFrame c83 205 112764611 0x16e1be001001794cd008
private def c85 := addFrame c84 209 114983861 0x17332e0010017e184008
private def c86 := addFrame c85 213 117202749 0x1784d600100152231007
private def c87 := addFrame c86 217 119422478 0x53ef5e0010017dcc80010018731f008
private def c88 := addFrame c87 221 121641911 0x1831740010015a35b007
private def c89 := addFrame c88 225 123861773 0x18865c0010015e15b007
private def c90 := addFrame c89 229 126081971 0x18df8300100161f40007
private def c91 := addFrame c90 233 128301682 0x177ef6000100000000000005897d100100000000000001658eb007
private def c92 := addFrame c91 237 130521843 0xd2bcad001000000000000019334b00100169695007
private def c93 := addFrame c92 241 132741671 0x198a9e0010016d408007
private def c94 := addFrame c93 245 134961810 0x19e6ec001001710e5007
private def c95 := addFrame c94 249 137182269 0x5d6298001001a3dfc00100175261007
private def c96 := addFrame c0 253 139402734 0x33e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00100014069001037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00400cc189300405ca9030006033e0f370070307da9e0090462b4a400d054cadcd014056746b802205ac502104705cdfb0f0d205d0d4f44e8
private def c97 := addFrame c96 257 141623797 0x1af89c0010017c81b007
private def c98 := addFrame c97 261 143844451 0x149062006
private def c99 := addFrame c98 265 146064867 0x626c15001001b5048001001839b9007
private def c100 := addFrame c99 269 148285863 0x1bafba0010014f94e006
private def c101 := addFrame c100 273 150506457 0x1c0ac20010018adf5007
private def c102 := addFrame c0 277 152727624 0x6439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00100014069001037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00406586cd700505ca9030006033e0f370070307da9e0090462b4a400d054cadcd01406586cd7023060ebc3604806586cd70d706586cd750f
private def c103 := addFrame c102 281 154948402 0x158926006
private def c104 := addFrame c103 285 157169303 0x67a102001001cc83e0010015bbf3006
private def c105 := addFrame c104 289 159390986 0x1d2b1b0010015ed71006
private def c106 := addFrame c105 293 161612298 0x1d922900100161e59006
private def c107 := addFrame c106 297 163833441 0x1648ca006
private def c108 := addFrame c107 301 166054646 0x3d0e41700100000000000000000000000000000000000000000000001debd700100167a78006
private def c109 := addFrame c108 305 168275985 0x6d0e54001001e4ff50010016ac4f006
private def c110 := addFrame c109 309 170497470 0x1eb3500010016dc40006
private def c111 := addFrame c110 313 172719031 0x170c18006
private def c112 := addFrame c111 317 174940611 0x1f17d300100135c41005
private def c113 := addFrame c112 321 177162454 0x1ec609c0010000000000000000000000001f7e3100100176783006
private def c114 := addFrame c113 325 179384651 0x72a9db0010000000000000179aa3006
private def c115 := addFrame c114 329 181606603 0x306a9a1001000000000000112f1ae00100000000000001fe6cc0010013d341005
private def c116 := addFrame c115 333 183828444 0x204b540010017f2b6006
private def c117 := addFrame c116 337 186050124 0x141963005
private def c118 := addFrame c117 341 188272268 0x20b06b001001850a1006
private def c119 := addFrame c118 345 190494152 0x78807400100211be2001001469b9005
private def c120 := addFrame c0 349 192715954 0x6439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00100014069001037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00406586cd700505ca9030006033e0f3700706d8beb500a07695e4500e07390e69015076b5e8502407ce95db04c07cb75e60e307e8b672577
private def c121 := addFrame c120 353 194937933 0x217fbb0010014b587005
private def c122 := addFrame c121 357 197160104 0x21ef6d0010014d974005
private def c123 := addFrame c122 361 199382392 0x14fced005
private def c124 := addFrame c123 365 201604910 0x22596800100195ee9006
private def c125 := addFrame c124 369 203826999 0x7e89970010022c600001001549e7005
private def c126 := addFrame c125 373 206049091 0x156dfa005
private def c127 := addFrame c126 377 208271199 0x233223001001590f8005
private def c128 := addFrame c127 381 210493232 0x15b743005
private def c129 := addFrame c128 385 212714965 0x138575f0010000000000000239ce00010015d6f2005
private def c130 := addFrame c129 389 214937522 0x240c500010015fe0f005
private def c131 := addFrame c130 393 217160039 0x84cd2700100000000000001624ed005
private def c132 := addFrame c131 397 219381972 0x247c660010016439d005
private def c133 := addFrame c132 401 221604372 0x166b91005
private def c134 := addFrame c133 405 223826626 0x24ee330010016900d005
private def c135 := addFrame c134 409 226049059 0x255f7e0010016b59a005
private def c136 := addFrame c135 413 228271195 0x124256004
private def c137 := addFrame c136 417 230493410 0x8b47cf0010025cde50010016f546005
private def c138 := addFrame c137 421 232715855 0x171d78005
private def c139 := addFrame c138 425 234938557 0x264026001001740d3005
private def c140 := addFrame c139 429 237160904 0x26b7760010012b3a6004
private def c141 := addFrame c140 433 239383313 0x27d3924001000000000000000000000000000000000001783ae005
private def c142 := addFrame c141 437 241605800 0x272bf60010017aa11005
private def c143 := addFrame c142 441 243828388 0x130beb004
private def c144 := addFrame c0 445 246050784 0x6439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00406586cd700505ca903000609ef3c4100806d8beb500a07695e4500e09b6478d01608a3b5e402509ef3c4105009ef3c410f209f7008e5ed
private def c145 := addFrame c144 449 248273733 0x161b83d00100000000000000000000000013403c004
private def c146 := addFrame c145 453 250496600 0x281873001001832b7005
private def c147 := addFrame c146 457 252719083 0x13749a004
private def c148 := addFrame c147 461 254941919 0x288dd8001001874a7005
private def c149 := addFrame c148 465 257164890 0x13af0b004
private def c150 := addFrame c149 469 259387472 0x2907160010018b99c005
private def c151 := addFrame c150 473 261610131 0x98fffe001000000000000013e2fc004
private def c152 := addFrame c151 477 263832959 0x298248001001400a8004
private def c153 := addFrame c152 481 266055781 0x191ce5005
private def c154 := addFrame c153 485 268278268 0x29fa91001001432db004
private def c155 := addFrame c154 489 270500986 0x2a733100100144c69004
private def c156 := addFrame c155 493 272723541 0x146447004
private def c157 := addFrame c156 497 274946601 0x2aef4a0010019a21c005
private def c158 := addFrame c157 501 277168998 0xa0309500100000000000001498af004
private def c159 := addFrame c158 505 279391585 0x2b6b3d0010014b97a004
private def c160 := addFrame c159 509 281614081 0x14cc07004
private def c161 := addFrame c160 513 283836305 0x2be5d70010014e689004
private def c162 := addFrame c161 517 286059018 0x1a46ee005
private def c163 := addFrame c162 521 288281372 0x18f47de00100000000000002c670c00100151ebf004
private def c164 := addFrame c163 525 290504498 0x153c19004
private def c165 := addFrame c164 529 292727148 0x15531c004
private def c166 := addFrame c165 533 294949478 0xa79ebf001002ce90e00100156927004
private def c167 := addFrame c166 537 297172365 0x158880004
private def c168 := addFrame c0 541 299394959 0x6439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020027c810002033e0f3700300df3ec300303a98cbc00406586cd700505ca903000609ef3c4100806d8beb500a07695e4500e09b6478d0160b94b5ff0270bd00b930530befd03d0fe0bffd60c653
private def c169 := addFrame c168 545 301617683 0x15bab7004
private def c170 := addFrame c0 549 303840086 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700300df3ec300303a98cbc00406586cd700505ca903000609ef3c4100806d8beb500a0c1db9ac00f09b6478d0160b94b5ff0270bd00b930530c1db9ac0ff0c2b615665b
private def c171 := addFrame c170 553 306063145 0x15ee7e004
private def c172 := addFrame c171 557 308286280 0x2e70170010016097c004
private def c173 := addFrame c172 561 310508734 0x161f9f004
private def c174 := addFrame c173 565 312731343 0xaf5cff001002eed2300100163874004
private def c175 := addFrame c174 569 314954017 0x10bb9e003
private def c176 := addFrame c175 573 317176820 0x2f7007001001666d1004
private def c177 := addFrame c176 577 319399573 0x1680f0004
private def c178 := addFrame c177 581 321622493 0x169cc9004
private def c179 := addFrame c178 585 323845075 0x32facae0010000000000000000000000002ff9630010016b5b4004
private def c180 := addFrame c179 589 326067811 0x111866003
private def c181 := addFrame c180 593 328290507 0x307b160010016e1d8004
private def c182 := addFrame c181 597 330513401 0x16ffdf004
private def c183 := addFrame c182 601 332735946 0xb74ec50010031058d001001716d5004
private def c184 := addFrame c183 605 334959013 0x1c166cc00100000000000000000000000011649a003
private def c185 := addFrame c184 609 337181280 0x318cfa001001744b0004
private def c186 := addFrame c185 613 339403923 0x176155004
private def c187 := addFrame c186 617 341626422 0x1196db003
private def c188 := addFrame c187 621 343848916 0x3213c500100178e11004
private def c189 := addFrame c188 625 346071311 0x17a94a004
private def c190 := addFrame c189 629 348294049 0x329dfc0010011d0e5003
private def c191 := addFrame c190 633 350516690 0x17d7dd004
private def c192 := addFrame c0 637 352739081 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700300df3ec300303a98cbc00406586cd700505ca903000609ef3c4100806d8beb500a0c1db9ac00f0ce5f43b0170d561ccb0280df63cd40560e05671e1090e0729f76ae
private def c193 := addFrame c192 641 354961972 0x1209d4003
private def c194 := addFrame c193 645 357184245 0x181e14004
private def c195 := addFrame c194 649 359406776 0x33b5f600100122c4a003
private def c196 := addFrame c195 653 361629222 0x185132004
private def c197 := addFrame c196 657 363851832 0x7955fdd001000000000000000000000000000000000000000000000034420300100124f37003
private def c198 := addFrame c197 661 366074393 0x188061004
private def c199 := addFrame c198 665 368296847 0x1270c9003
private def c200 := addFrame c199 669 370519548 0x34cec70010018aece004
private def c201 := addFrame c200 673 372742110 0xc808b300100000000000001297eb003
private def c202 := addFrame c201 677 374964459 0x355dff0010018dd4a004
private def c203 := addFrame c202 681 377186756 0x12b7d6003
private def c204 := addFrame c203 685 379409081 0x190e77004
private def c205 := addFrame c204 689 381631503 0x35ebb40010012dc6c003
private def c206 := addFrame c205 693 383853710 0x12eb9d003
private def c207 := addFrame c206 697 386076281 0x367e3100100195581004
private def c208 := addFrame c207 701 388298868 0x1f851d1001000000000000000000000000130da6003
private def c209 := addFrame c208 705 390521158 0x131e60003
private def c210 := addFrame c209 709 392743656 0x370b3000100199abe004
private def c211 := addFrame c210 713 394966184 0xd0cb7e00100000000000001345de003
private def c212 := addFrame c211 717 397188857 0x37a6f400100135510003
private def c213 := addFrame c212 721 399411738 0x19dfa8004
private def c214 := addFrame c213 725 401633932 0x1379ac003
private def c215 := addFrame c214 729 403856399 0x3838450010013866b003
private def c216 := addFrame c0 733 406078889 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700300df3ec300303a98cbc00406586cd700505ca903000609ef3c410080e6e1e9200b0c1db9ac00f0ce5f43b0170f4e6e9c0290f8f11050580feae02b11210097d2c700
private def c217 := addFrame c216 737 408300813 0x13a949003
private def c218 := addFrame c217 741 410523304 0x38c68f0010013bd0b003
private def c219 := addFrame c218 745 412745362 0x13cabb003
private def c220 := addFrame c219 749 414967869 0x395d140010013dd4c003
private def c221 := addFrame c220 753 417190296 0xd9daf800100000000000001a8fb9004
private def c222 := addFrame c221 757 419412256 0x140101003
private def c223 := addFrame c222 761 421635463 0x39f49700100141022003
private def c224 := addFrame c223 765 423857408 0x1422a3003
private def c225 := addFrame c224 769 426079011 0x142e85003
private def c226 := addFrame c225 773 428301610 0x3a8b01001001b02ca004
private def c227 := addFrame c226 777 430523802 0x101045ee00100000000000000000000000000000000000000000000000000000000000000000004099076001000000000000000000000000000000000001456bd003
private def c228 := addFrame c227 781 432746528 0x1468a3003
private def c229 := addFrame c228 785 434968921 0x3b2a7f00100147547003
private def c230 := addFrame c229 789 437191477 0x14881a003
private def c231 := addFrame c230 793 439413742 0x3bbf97001001492fd003
private def c232 := addFrame c231 797 441635493 0xe33780001000000000000014a3f5003
private def c233 := addFrame c232 801 443858466 0x14b82d003
private def c234 := addFrame c233 805 446080248 0x23484e000100000000000003c58ad0010014c747003
private def c235 := addFrame c234 809 448302030 0x14d33a003
private def c236 := addFrame c235 813 450524276 0x1be011004
private def c237 := addFrame c236 817 452746046 0x3cf1720010014f902003
private def c238 := addFrame c237 821 454967891 0x15084a003
private def c239 := addFrame c238 825 457190151 0x151b85003
private def c240 := addFrame c0 829 459412656 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd700505ca903000609ef3c410080e6e1e9200b0c1db9ac00f10ef84b10181182f37c02a114c237d05a11ff42e111b1207f40a74b
private def c241 := addFrame c240 833 461634965 0x153d87003
private def c242 := addFrame c241 837 463857151 0x154d26003
private def c243 := addFrame c242 841 466079207 0xeccf4d001003e33d400100155f34003
private def c244 := addFrame c243 845 468301326 0x156e76003
private def c245 := addFrame c244 849 470523510 0x157c50003
private def c246 := addFrame c245 853 472745499 0x3eced9001000e5f55002
private def c247 := addFrame c246 857 474967072 0x1596f9003
private def c248 := addFrame c247 861 477189457 0x15aab1003
private def c249 := addFrame c248 865 479411469 0x3f6af20010015bb36003
private def c250 := addFrame c249 869 481633512 0x15c99e003
private def c251 := addFrame c250 873 483854997 0x15d996003
private def c252 := addFrame c251 877 486077004 0x4008120010015e719003
private def c253 := addFrame c252 881 488299061 0x15ff23003
private def c254 := addFrame c253 885 490520716 0xf6bd790010000000000000160a85003
private def c255 := addFrame c254 889 492742669 0x71eab630010000000000000000000000000000000000040ac7d00100161cd1003
private def c256 := addFrame c255 893 494964613 0x162fc3003
private def c257 := addFrame c256 897 497186492 0xed28a002
private def c258 := addFrame c257 901 499408446 0x4154be00100164dde003
private def c259 := addFrame c258 905 501629837 0x165987003
private def c260 := addFrame c259 909 503851978 0x1669ef003
private def c261 := addFrame c260 913 506073438 0x41f36c001001679a4003
private def c262 := addFrame c261 917 508294921 0x168a95003
private def c263 := addFrame c262 921 510516323 0xf1082002
private def c264 := addFrame c0 925 512738500 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd700505ca903000609ef3c410080e6e1e9200b133c650f01010ef84b101813f917ca02b132fb04305c1402427f1231400a8fa790
private def c265 := addFrame c264 929 514959932 0x16b5d0003
private def c266 := addFrame c265 933 517181905 0x16cd84003
private def c267 := addFrame c266 937 519403302 0x100fd4b00100000000000000f39ed002
private def c268 := addFrame c267 941 521624879 0x433ecb0010016e420003
private def c269 := addFrame c268 945 523846880 0x16fadd003
private def c270 := addFrame c269 949 526068415 0x170821003
private def c271 := addFrame c270 953 528290232 0x43e540001000f6396002
private def c272 := addFrame c271 957 530511473 0x17260d003
private def c273 := addFrame c272 961 532733038 0x173083003
private def c274 := addFrame c273 965 534954301 0x448c5a00100174588003
private def c275 := addFrame c274 969 537175397 0xf8a04002
private def c276 := addFrame c275 973 539396767 0x17637d003
private def c277 := addFrame c276 977 541617929 0x452fa2001001772f7003
private def c278 := addFrame c277 981 543839497 0xfab15002
private def c279 := addFrame c278 985 546061094 0x10b80310010000000000000178f72003
private def c280 := addFrame c279 989 548282619 0x17a1f1003
private def c281 := addFrame c280 993 550504065 0x45e03c001000fc9ce002
private def c282 := addFrame c281 997 552725749 0x17c120003
private def c283 := addFrame c282 1001 554946940 0x17cf1e003
private def c284 := addFrame c283 1005 557168472 0x468aa8001000fe5eb002
private def c285 := addFrame c284 1009 559389960 0x17ed60003
private def c286 := addFrame c285 1013 561611278 0x17fd00003
private def c287 := addFrame c286 1017 563832954 0x473a1900100100a6f002
private def c288 := addFrame c0 1021 566054501 0xc1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd700505ca903000609ef3c410080e6e1e9200b133c650f01010ef84b101813f917ca02b153c2dbf05e15e6c78312a15fbda7b7d1
private def c289 := addFrame c288 1025 568276159 0x5118b0400100000000000000000000000000000000000182a00003
private def c290 := addFrame c289 1029 570497282 0x102946002
private def c291 := addFrame c290 1033 572718398 0x47e628001001844ed003
private def c292 := addFrame c291 1037 574939651 0x11669dc00100000000000001039eb002
private def c293 := addFrame c292 1041 577160980 0x1861ba003
private def c294 := addFrame c293 1045 579382418 0x488faf001001879a2003
private def c295 := addFrame c294 1049 581603562 0x105b61002
private def c296 := addFrame c295 1053 583825467 0x1894f3003
private def c297 := addFrame c296 1057 586046667 0x2bdcc3d001000000000000000000000000106bbe002
private def c298 := addFrame c297 1061 588267617 0x4943ce0010018b02b003
private def c299 := addFrame c298 1065 590489019 0x107ffe002
private def c300 := addFrame c299 1069 592709968 0x18cca0003
private def c301 := addFrame c300 1073 594931205 0x49f2ca00100109335002
private def c302 := addFrame c301 1077 597151957 0x18e9f5003
private def c303 := addFrame c302 1081 599373282 0x10a456002
private def c304 := addFrame c303 1085 601594747 0x190958003
private def c305 := addFrame c304 1089 603816067 0x4aa01f0010010bab0002
private def c306 := addFrame c0 1093 606036874 0x1775ec070010c1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd70051775ec0700709ef3c410080e6e1e9200b133c650f01016010fb501916b6e40702c1774306c0601755141112f1775ec077ff
private def c307 := addFrame c306 1097 608257602 0x10cd7b002
private def c308 := addFrame c307 1101 610478725 0x4b567c0010019421f003
private def c309 := addFrame c308 1105 612699517 0x10de6f002
private def c310 := addFrame c309 1109 614920530 0x1961b3003
private def c311 := addFrame c310 1113 617141101 0x10f4e8002
private def c312 := addFrame c0 1117 619362310 0x1775ec070010c1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd70051775ec0700709ef3c410080e6e1e9200b133c650f01016010fb501916b6e40702c1774306c06017ec6e7a13117f4aa7b80e
private def c313 := addFrame c312 1121 621583116 0x110b1d002
private def c314 := addFrame c313 1125 623804192 0x199cd1003
private def c315 := addFrame c314 1129 626025134 0x111b8d002
private def c316 := addFrame c315 1133 628245678 0x4cbe300010019b65f003
private def c317 := addFrame c316 1137 630466663 0x113115002
private def c318 := addFrame c317 1141 632687289 0x19d53b003
private def c319 := addFrame c318 1145 634908204 0x4d70f700100114675002
private def c320 := addFrame c319 1149 637129353 0x114e1a002
private def c321 := addFrame c320 1153 639350117 0x12d139c001000000000000019fdfd003
private def c322 := addFrame c321 1157 641570990 0x115ffc002
private def c323 := addFrame c322 1161 643791415 0x4e2c12001001a1cfe003
private def c324 := addFrame c323 1165 646012151 0x117214002
private def c325 := addFrame c324 1169 648232500 0x117aa7002
private def c326 := addFrame c325 1173 650453141 0x1a4738003
private def c327 := addFrame c326 1177 652674256 0x4edb4400100119267002
private def c328 := addFrame c327 1181 654895219 0x1a6a3a003
private def c329 := addFrame c328 1185 657115827 0x11a39b002
private def c330 := addFrame c329 1189 659336393 0x11ad07002
private def c331 := addFrame c330 1193 661556831 0x4f9cb8001001a8d4e003
private def c332 := addFrame c331 1197 663777670 0x11c196002
private def c333 := addFrame c332 1201 665998433 0x11c723002
private def c334 := addFrame c333 1205 668218744 0x30ba8d8001000000000000050549e001001abb77003
private def c335 := addFrame c334 1209 670439278 0x11da5c002
private def c336 := addFrame c0 1213 672660086 0x1775ec070010c1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd70051775ec0700709ef3c410080e6e1e9200b133c650f01016010fb501919c28cdf02d19da303506219c3964d13719e64b8a847
private def c337 := addFrame c336 1217 674880748 0x1ae612003
private def c338 := addFrame c337 1221 677101519 0x510e730010011f85e002
private def c339 := addFrame c338 1225 679321970 0x120185002
private def c340 := addFrame c339 1229 681542874 0x1b122f003
private def c341 := addFrame c340 1233 683763408 0x121740002
private def c342 := addFrame c341 1237 685984180 0x51d20a00100121ff5002
private def c343 := addFrame c342 1241 688204647 0x1b3921003
private def c344 := addFrame c343 1245 690425023 0x123110002
private def c345 := addFrame c344 1249 692645316 0x123a46002
private def c346 := addFrame c345 1253 694865856 0x5287140010012413a002
private def c347 := addFrame c346 1257 697086507 0x1b71ae003
private def c348 := addFrame c347 1261 699306697 0x1253a3002
private def c349 := addFrame c348 1265 701527235 0x125fce002
private def c350 := addFrame c349 1269 703747202 0x53483700100126701002
private def c351 := addFrame c350 1273 705968182 0x11301b8f001000000000000000000000000000000000000000000000145279b00100000000000001ba932003
private def c352 := addFrame c351 1277 708188026 0
private def c353 := addFrame c352 1281 710408177 0
private def c354 := addFrame c353 1285 712628582 0x5405dd00100000000000
private def c355 := addFrame c354 1289 714848540 0
private def c356 := addFrame c355 1293 717068929 0
private def c357 := addFrame c356 1297 719288977 0
private def c358 := addFrame c357 1301 721508980 0
private def c359 := addFrame c358 1305 723729140 0
private def c360 := addFrame c0 1309 725949554 0x1775ec070010c1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd70051775ec070071b1f57d00090e6e1e9200b133c650f01016010fb501919c28cdf02d1b1f57d00631b604bf213c1b248fe686a
private def c361 := addFrame c360 1313 728169939 0
private def c362 := addFrame c361 1317 730390136 0
private def c363 := addFrame c362 1321 732610324 0
private def c364 := addFrame c363 1325 734829986 0
private def c365 := addFrame c364 1329 737050606 0
private def c366 := addFrame c365 1333 739269967 0x64f024600100000000000000000000000000000000000000000000
private def c367 := addFrame c366 1337 741489867 0
private def c368 := addFrame c367 1341 743709702 0
private def c369 := addFrame c368 1345 745929980 0
private def c370 := addFrame c369 1349 748149834 0xe413f52001000000000000000000000000000000000000000000000000000000000000000000
private def c371 := addFrame c370 1353 750369857 0
private def c372 := addFrame c371 1357 752589813 0
private def c373 := addFrame c372 1361 754809905 0
private def c374 := addFrame c373 1365 757029142 0
private def c375 := addFrame c374 1369 759249359 0
private def c376 := addFrame c375 1373 761469545 0x36043ca001000000000000000000000000000000000
private def c377 := addFrame c376 1377 763689457 0
private def c378 := addFrame c377 1381 765908932 0
private def c379 := addFrame c378 1385 768128800 0
private def c380 := addFrame c379 1389 770348716 0
private def c381 := addFrame c380 1393 772568507 0
private def c382 := addFrame c381 1397 774787756 0
private def c383 := addFrame c382 1401 777007793 0
private def c384 := addFrame c0 1401 777007793 0x1775ec070010c1db9ac00106439f1d001033e0f3700101ae2dc200100df3ec3001007404ed001003c63ea001001f7d270010010726400100089bc30010004840b00100025fdb00109ef3c41002037ee1e8002013bdd1a002006fe0cd0020c1db9ac003033e0f3700310ef84b100403a98cbc00406586cd70051775ec070071b1f57d00091caf5de400c1dc1bfc10111c5011fb01a1d22d0a902e1b1f57d00631b604bf213c1b248fe686a


private lemma jump {a : Frame} (h : Good a) (b : Frame) (n z : ℕ)
    (p : run num lookup scheme b n z a = true) : Good b :=
  run_ok facts p h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private lemma reached192 : Good c192 := by
  have h : Good c0 := initial
  have h := jump h c1 24 0xc414a0c31840c90c42050c70c40c6143103 (by decide +kernel)
  have h := jump h c2 24 0xc31033431431080c30c418c0c50c40c72c3 (by decide +kernel)
  have h := jump h c3 24 0x1830c40c314f0c40c30c40c90c51ce0c6103 (by decide +kernel)
  have h := jump h c4 24 0x1831031430c31031c30c42100c314a0c3103 (by decide +kernel)
  have h := jump h c5 24 0x4831431030c30c40cb0c31440c30c34440c3 (by decide +kernel)
  have h := jump h c6 24 0xc40c30c31080c31430c40c30c31c40c3189 (by decide +kernel)
  have h := jump h c7 24 0x1030c50c31030c30c40c30c31431063130c3 (by decide +kernel)
  have h := jump h c8 24 0xc30c31030c30c414a5030c60c31030c30c7 (by decide +kernel)
  have h := jump h c9 24 0xc51030c31830c42030cd0c31030c50c3103 (by decide +kernel)
  have h := jump h c10 24 0xc30c30c40c50c30c40c30c30c75440c30c9 (by decide +kernel)
  have h := jump h c11 24 0xc30c31030c30c31030c31430c40c31830c4 (by decide +kernel)
  have h := jump h c12 24 0xc50c30c40c61ce0c30c31030c32d60c40c5 (by decide +kernel)
  have h := jump h c13 24 0xc31030c31430c40c30c30c42030c30c3103 (by decide +kernel)
  have h := jump h c14 24 0xc30c31035c30c30c51030030c31831030c3 (by decide +kernel)
  have h := jump h c15 24 0x1030c30c31030c30c91c310314a0c30c3103 (by decide +kernel)
  have h := jump h c16 24 0x3c30c40c30c30c31030c30c31031430c30c6 (by decide +kernel)
  have h := jump h c17 24 0xc310620c6030c30c31000c30c30c40c30c5 (by decide +kernel)
  have h := jump h c18 24 0xc31431030c31c30c31030c30c31030c3143 (by decide +kernel)
  have h := jump h c19 24 0xc30c31431840c30030c31030c30c30c40c3 (by decide +kernel)
  have h := jump h c20 24 0xc31030c30c31440c30c30c31030c30c30c4 (by decide +kernel)
  have h := jump h c21 24 0xc31030c30c60c56431030c30c31030030c3 (by decide +kernel)
  have h := jump h c22 24 0xc31030c90c30031431030c30c31030c30c7 (by decide +kernel)
  have h := jump h c23 24 0x1030031830c30c51030c30c30c42100c30c3 (by decide +kernel)
  have h := jump h c24 24 0x31030c30c31431030c30c30c40c32c30c3 (by decide +kernel)
  have h := jump h c25 24 0x71030c30c314a0c40c30c30c31030c30c3 (by decide +kernel)
  have h := jump h c26 24 0xc00c30c50c40c30cd6830c31030c30c60c3 (by decide +kernel)
  have h := jump h c27 24 0xc30c31430031030c30c30c40c30c30c3103 (by decide +kernel)
  have h := jump h c28 24 0xc30c50c30c40c30c00c31831030c30c30c4 (by decide +kernel)
  have h := jump h c29 24 0xc50030c31080c30c30c30c40c30030c30c4 (by decide +kernel)
  have h := jump h c30 24 0xc30c60c40c30c00c30c40c30c31c30c40c3 (by decide +kernel)
  have h := jump h c31 24 0xc30c40030c30c30c40c30c30c00c40c3143 (by decide +kernel)
  have h := jump h c32 24 0x1030c30c30c40c30c96c00c30c31050c3443 (by decide +kernel)
  have h := jump h c33 24 0xc30c30c40c30c00c31831440c30c30c3003 (by decide +kernel)
  have h := jump h c34 24 0xc70c31030c30c01430c40c30c30c30c4003 (by decide +kernel)
  have h := jump h c35 24 0xc40c30c50c30c31000c30c30c31030c00c3 (by decide +kernel)
  have h := jump h c36 24 0x1430030c30c40c30c30030c31030c31830c0 (by decide +kernel)
  have h := jump h c37 24 0xc30c40c30030c30c31080c30030c30c3103 (by decide +kernel)
  have h := jump h c38 24 0x18c0030c30c30c40c00c30c30c50c40c00c3 (by decide +kernel)
  have h := jump h c39 24 0xc30c31030030c30c50c31000c30c30c30c4 (by decide +kernel)
  have h := jump h c40 24 0x52830c30c31030030c30c310739c0c00c3 (by decide +kernel)
  have h := jump h c41 24 0x30c40c30c30030c31030c30030c30c40c3 (by decide +kernel)
  have h := jump h c42 24 0x30c30c30c01030c30c30030c41430c3183 (by decide +kernel)
  have h := jump h c43 24 0xc00c40c30c30031430c40c30c00c30c3103 (by decide +kernel)
  have h := jump h c44 24 0xc50c30030c40c30c00c30c32c40c00c30c3 (by decide +kernel)
  have h := jump h c45 24 0x1030c30030c30c40c00c30c3189483003103 (by decide +kernel)
  have h := jump h c46 24 0xc31080c30c00c30c31440c00c30c70c00c3 (by decide +kernel)
  have h := jump h c47 19 0xc40c30c00c30c31030030c30c0 (by decide +kernel)
  have h := jump h c48 24 0xc30c60c40030c30c00c30c40c00c30c50c3 (by decide +kernel)
  have h := jump h c49 20 0x30c31030050c30c30030c40c3003 (by decide +kernel)
  have h := jump h c50 23 0xc30dd0c01030c30c00c30c40c00c30c3 (by decide +kernel)
  have h := jump h c51 23 0xc30c30030c40c30030c30c50031030c3 (by decide +kernel)
  have h := jump h c52 23 0xc31430c00c31831030030c30c00c3103 (by decide +kernel)
  have h := jump h c53 21 0xc30c30030c40c00c30c30070c30c4 (by decide +kernel)
  have h := jump h c54 21 0xc30c30031431030030c30c00c3103 (by decide +kernel)
  have h := jump h c55 19 0xc30c00c40c30030c30c00c3103 (by decide +kernel)
  have h := jump h c56 21 0xc60c30040c30c01430c30031030c3 (by decide +kernel)
  have h := jump h c57 19 0xc40c30030c30030c31000c30c3 (by decide +kernel)
  have h := jump h c58 19 0xc30c00c30c30041430c30030c3 (by decide +kernel)
  have h := jump h c59 19 0xc30c00c42030c00c30c00c30c4 (by decide +kernel)
  have h := jump h c60 18 0x40c30030c50c00c30c40030c3 (by decide +kernel)
  have h := jump h c61 18 0x31830c00c31030030c30030c3 (by decide +kernel)
  have h := jump h c62 19 0xc41430c00c30030c30031070c3 (by decide +kernel)
  have h := jump h c63 16 0x30c30030c40030c30030c3 (by decide +kernel)
  have h := jump h c64 17 0xc40c30030c30030c40030c3 (by decide +kernel)
  have h := jump h c65 17 0xc30031030c90030c50c00c3 (by decide +kernel)
  have h := jump h c66 16 0x30c30030c30031030030c3 (by decide +kernel)
  have h := jump h c67 21 0xc314628f7840c00c30030c3003103 (by decide +kernel)
  have h := jump h c68 15 0xc30c00c40c00c30c00c3 (by decide +kernel)
  have h := jump h c69 14 0x30c00c30c00c40c00c3 (by decide +kernel)
  have h := jump h c70 18 0x40c30c04c31430030c00c40c3 (by decide +kernel)
  have h := jump h c71 14 0x30c40030c30030c00c3 (by decide +kernel)
  have h := jump h c72 15 0xc30031033400c30c00c3 (by decide +kernel)
  have h := jump h c73 15 0xc30030c50031030030c3 (by decide +kernel)
  have h := jump h c74 16 0x30c60030c00c70c40030c3 (by decide +kernel)
  have h := jump h c75 14 0x30c00c30030c30040c3 (by decide +kernel)
  have h := jump h c76 16 0x31030c01430c00c30030c4 (by decide +kernel)
  have h := jump h c77 13 0xc40c00c30030c00c3 (by decide +kernel)
  have h := jump h c78 13 0xc40c00c30030c00c3 (by decide +kernel)
  have h := jump h c79 15 0xc50c00c40c00c30c00c3 (by decide +kernel)
  have h := jump h c80 14 0x30c00c42030030c00c3 (by decide +kernel)
  have h := jump h c81 13 0xc30031030030c00c3 (by decide +kernel)
  have h := jump h c82 14 0x30c60031030030c00c3 (by decide +kernel)
  have h := jump h c83 13 0xc30031000c50c00c3 (by decide +kernel)
  have h := jump h c84 13 0xc30031030030c00c3 (by decide +kernel)
  have h := jump h c85 13 0xc30031030030c00c3 (by decide +kernel)
  have h := jump h c86 12 0x30c01030c00c00c3 (by decide +kernel)
  have h := jump h c87 14 0x30c01030c00c3003143 (by decide +kernel)
  have h := jump h c88 12 0x30c40030c00c3003 (by decide +kernel)
  have h := jump h c89 12 0x31030030c00c00c3 (by decide +kernel)
  have h := jump h c90 12 0x40c30030030c00c3 (by decide +kernel)
  have h := jump h c91 13 0xc30030030c00c50c7 (by decide +kernel)
  have h := jump h c92 13 0xc30030030c00c6103 (by decide +kernel)
  have h := jump h c93 12 0x30c00c00c31000c3 (by decide +kernel)
  have h := jump h c94 12 0x30c00c30040c00c3 (by decide +kernel)
  have h := jump h c95 13 0xc30031030031400c3 (by decide +kernel)
  have h := jump h c96 12 0x31000cb0c00c3003 (by decide +kernel)
  have h := jump h c97 12 0x40c30030030c00c3 (by decide +kernel)
  have h := jump h c98 10 0x30030c00c3003 (by decide +kernel)
  have h := jump h c99 13 0xc30050c00c30040c3 (by decide +kernel)
  have h := jump h c100 11 0xc00c30040c3003 (by decide +kernel)
  have h := jump h c101 12 0x30c01030c00c00c3 (by decide +kernel)
  have h := jump h c102 14 0x31063030030030c00df (by decide +kernel)
  have h := jump h c103 10 0x30c00c00c3003 (by decide +kernel)
  have h := jump h c104 12 0x30030c00c50040c3 (by decide +kernel)
  have h := jump h c105 11 0xc00c40c00c00c3 (by decide +kernel)
  have h := jump h c106 11 0x1030030c00c00c3 (by decide +kernel)
  have h := jump h c107 10 0x30030c00c00c3 (by decide +kernel)
  have h := jump h c108 12 0x30032430030040c3 (by decide +kernel)
  have h := jump h c109 12 0x3003103003003143 (by decide +kernel)
  have h := jump h c110 11 0x1030c00c00c00c3 (by decide +kernel)
  have h := jump h c111 10 0x30c00c00c3003 (by decide +kernel)
  have h := jump h c112 10 0x3003003103003 (by decide +kernel)
  have h := jump h c113 12 0x31000c30030031c3 (by decide +kernel)
  have h := jump h c114 11 0xc30030031400c3 (by decide +kernel)
  have h := jump h c115 12 0x30030030c6004203 (by decide +kernel)
  have h := jump h c116 11 0xc30040c00c00c3 (by decide +kernel)
  have h := jump h c117 9 0xc00c00c3003 (by decide +kernel)
  have h := jump h c118 11 0xc3003003003103 (by decide +kernel)
  have h := jump h c119 11 0xc50031000c3003 (by decide +kernel)
  have h := jump h c120 10 0x30c00c00c00c3 (by decide +kernel)
  have h := jump h c121 10 0x30030c00c0103 (by decide +kernel)
  have h := jump h c122 10 0x30040c00c3003 (by decide +kernel)
  have h := jump h c123 9 0xc00c00c00c3 (by decide +kernel)
  have h := jump h c124 11 0xc30030031000c3 (by decide +kernel)
  have h := jump h c125 11 0xc40030c5003003 (by decide +kernel)
  have h := jump h c126 9 0xc00c3003003 (by decide +kernel)
  have h := jump h c127 10 0x3003003103003 (by decide +kernel)
  have h := jump h c128 9 0xc00c00c3003 (by decide +kernel)
  have h := jump h c129 11 0xc00c00c60c00c4 (by decide +kernel)
  have h := jump h c130 10 0x30040c00c3003 (by decide +kernel)
  have h := jump h c131 10 0x30031400c3003 (by decide +kernel)
  have h := jump h c132 10 0x3003003103003 (by decide +kernel)
  have h := jump h c133 9 0xc00c00c3003 (by decide +kernel)
  have h := jump h c134 10 0x30030c00c00c4 (by decide +kernel)
  have h := jump h c135 10 0x30c0103003003 (by decide +kernel)
  have h := jump h c136 8 0x3003003003 (by decide +kernel)
  have h := jump h c137 11 0x1430030040c00c3 (by decide +kernel)
  have h := jump h c138 9 0xc00c00c3003 (by decide +kernel)
  have h := jump h c139 10 0x30c00c00c0103 (by decide +kernel)
  have h := jump h c140 9 0x103003003003 (by decide +kernel)
  have h := jump h c141 10 0x70c00c00c3003 (by decide +kernel)
  have h := jump h c142 10 0x3103003003003 (by decide +kernel)
  have h := jump h c143 8 0x3003003003 (by decide +kernel)
  have h := jump h c144 13 0xc00c414a503003003 (by decide +kernel)
  have h := jump h c145 9 0xc00c6003003 (by decide +kernel)
  have h := jump h c146 10 0x3003003103003 (by decide +kernel)
  have h := jump h c147 8 0x3003003003 (by decide +kernel)
  have h := jump h c148 10 0x30030c0103003 (by decide +kernel)
  have h := jump h c149 8 0x3003003003 (by decide +kernel)
  have h := jump h c150 10 0x30c00c00c0103 (by decide +kernel)
  have h := jump h c151 9 0xc00c5003003 (by decide +kernel)
  have h := jump h c152 9 0xc00c00c00c4 (by decide +kernel)
  have h := jump h c153 9 0xc00c3003003 (by decide +kernel)
  have h := jump h c154 9 0xc00c00c00c4 (by decide +kernel)
  have h := jump h c155 9 0x103003003003 (by decide +kernel)
  have h := jump h c156 8 0x3003003003 (by decide +kernel)
  have h := jump h c157 10 0x31000c00c00c3 (by decide +kernel)
  have h := jump h c158 9 0x143003003003 (by decide +kernel)
  have h := jump h c159 9 0x103003003003 (by decide +kernel)
  have h := jump h c160 8 0x3003003003 (by decide +kernel)
  have h := jump h c161 9 0x103003003003 (by decide +kernel)
  have h := jump h c162 9 0xc00c00c3003 (by decide +kernel)
  have h := jump h c163 10 0x40c6003003003 (by decide +kernel)
  have h := jump h c164 8 0x3003003003 (by decide +kernel)
  have h := jump h c165 8 0x3003003003 (by decide +kernel)
  have h := jump h c166 10 0x30050c00c00c4 (by decide +kernel)
  have h := jump h c167 8 0x3003003003 (by decide +kernel)
  have h := jump h c168 9 0xc00c00c0103 (by decide +kernel)
  have h := jump h c169 8 0x3003003003 (by decide +kernel)
  have h := jump h c170 12 0x3003003108420003 (by decide +kernel)
  have h := jump h c171 8 0x3003003003 (by decide +kernel)
  have h := jump h c172 9 0xc00c00c4003 (by decide +kernel)
  have h := jump h c173 8 0x3003003003 (by decide +kernel)
  have h := jump h c174 10 0x31400c4003003 (by decide +kernel)
  have h := jump h c175 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c176 9 0xc4003003003 (by decide +kernel)
  have h := jump h c177 8 0x3003003003 (by decide +kernel)
  have h := jump h c178 8 0x3003003003 (by decide +kernel)
  have h := jump h c179 10 0x30031c00c00c4 (by decide +kernel)
  have h := jump h c180 7 0x3003003 (by decide +kernel)
  have h := jump h c181 9 0xc00c00c4003 (by decide +kernel)
  have h := jump h c182 8 0x3003003003 (by decide +kernel)
  have h := jump h c183 10 0x30031000c5003 (by decide +kernel)
  have h := jump h c184 8 0x3180003003 (by decide +kernel)
  have h := jump h c185 9 0x103003003003 (by decide +kernel)
  have h := jump h c186 8 0x3003003003 (by decide +kernel)
  have h := jump h c187 7 0x3003003 (by decide +kernel)
  have h := jump h c188 9 0xc00c00c0103 (by decide +kernel)
  have h := jump h c189 8 0x3003003003 (by decide +kernel)
  have h := jump h c190 8 0x3004003003 (by decide +kernel)
  have h := jump h c191 8 0x3003003003 (by decide +kernel)
  have h := jump h c192 10 0x31000c00c0143 (by decide +kernel)
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private lemma reached : Good c384 := by
  have h : Good c192 := reached192
  have h := jump h c193 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c194 8 0x3003003003 (by decide +kernel)
  have h := jump h c195 8 0x3003004003 (by decide +kernel)
  have h := jump h c196 8 0x3003003003 (by decide +kernel)
  have h := jump h c197 9 0xc9004003003 (by decide +kernel)
  have h := jump h c198 8 0x3003003003 (by decide +kernel)
  have h := jump h c199 7 0xc0003003 (by decide +kernel)
  have h := jump h c200 9 0xc00c00c0103 (by decide +kernel)
  have h := jump h c201 8 0x30050c0003 (by decide +kernel)
  have h := jump h c202 9 0xc0103003003 (by decide +kernel)
  have h := jump h c203 7 0xc00c0003 (by decide +kernel)
  have h := jump h c204 8 0x3003003003 (by decide +kernel)
  have h := jump h c205 8 0x3003003004 (by decide +kernel)
  have h := jump h c206 7 0xc0003003 (by decide +kernel)
  have h := jump h c207 9 0xc4003003003 (by decide +kernel)
  have h := jump h c208 8 0x30030000c6 (by decide +kernel)
  have h := jump h c209 7 0x3003003 (by decide +kernel)
  have h := jump h c210 9 0xc00c00c4003 (by decide +kernel)
  have h := jump h c211 8 0x3003005003 (by decide +kernel)
  have h := jump h c212 8 0x4003003003 (by decide +kernel)
  have h := jump h c213 8 0x3003003003 (by decide +kernel)
  have h := jump h c214 7 0xc00c0003 (by decide +kernel)
  have h := jump h c215 8 0x3004003003 (by decide +kernel)
  have h := jump h c216 8 0x3003003003 (by decide +kernel)
  have h := jump h c217 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c218 8 0x30030000c4 (by decide +kernel)
  have h := jump h c219 7 0xc0003003 (by decide +kernel)
  have h := jump h c220 8 0x4003003003 (by decide +kernel)
  have h := jump h c221 9 0xc00c0143003 (by decide +kernel)
  have h := jump h c222 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c223 8 0x30040c0003 (by decide +kernel)
  have h := jump h c224 7 0xc0003003 (by decide +kernel)
  have h := jump h c225 7 0x3003003 (by decide +kernel)
  have h := jump h c226 9 0xc00c0103003 (by decide +kernel)
  have h := jump h c227 9 0xc73800c00c0 (by decide +kernel)
  have h := jump h c228 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c229 8 0x30030000c4 (by decide +kernel)
  have h := jump h c230 7 0xc0003003 (by decide +kernel)
  have h := jump h c231 8 0x40c0003003 (by decide +kernel)
  have h := jump h c232 8 0x30000c0143 (by decide +kernel)
  have h := jump h c233 7 0x3003003 (by decide +kernel)
  have h := jump h c234 9 0x1000c6003003 (by decide +kernel)
  have h := jump h c235 7 0x3003003 (by decide +kernel)
  have h := jump h c236 8 0x3003003003 (by decide +kernel)
  have h := jump h c237 8 0x30040c00c0 (by decide +kernel)
  have h := jump h c238 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c239 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c240 8 0x30031000c0 (by decide +kernel)
  have h := jump h c241 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c242 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c243 9 0xc00c0103140 (by decide +kernel)
  have h := jump h c244 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c245 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c246 7 0x30040c0 (by decide +kernel)
  have h := jump h c247 7 0x3003003 (by decide +kernel)
  have h := jump h c248 7 0x3003003 (by decide +kernel)
  have h := jump h c249 8 0xc0103003 (by decide +kernel)
  have h := jump h c250 7 0xc0003003 (by decide +kernel)
  have h := jump h c251 7 0xc0003003 (by decide +kernel)
  have h := jump h c252 8 0x30000c4003 (by decide +kernel)
  have h := jump h c253 7 0xc00c0003 (by decide +kernel)
  have h := jump h c254 8 0x31400c0003 (by decide +kernel)
  have h := jump h c255 9 0xc00c42000c0 (by decide +kernel)
  have h := jump h c256 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c257 6 0xc00c0 (by decide +kernel)
  have h := jump h c258 8 0xc4003003 (by decide +kernel)
  have h := jump h c259 7 0xc0003003 (by decide +kernel)
  have h := jump h c260 7 0xc00c0003 (by decide +kernel)
  have h := jump h c261 8 0x30040c0003 (by decide +kernel)
  have h := jump h c262 7 0xc00c00c0 (by decide +kernel)
  have h := jump h c263 6 0xc00c0 (by decide +kernel)
  have h := jump h c264 9 0x1030000c6003 (by decide +kernel)
  have h := jump h c265 7 0xc0003003 (by decide +kernel)
  have h := jump h c266 7 0xc00c0003 (by decide +kernel)
  have h := jump h c267 7 0x3003005 (by decide +kernel)
  have h := jump h c268 8 0xc00c0103 (by decide +kernel)
  have h := jump h c269 7 0xc0003003 (by decide +kernel)
  have h := jump h c270 7 0xc00c0003 (by decide +kernel)
  have h := jump h c271 7 0x3003100 (by decide +kernel)
  have h := jump h c272 7 0x3003003 (by decide +kernel)
  have h := jump h c273 7 0xc0003003 (by decide +kernel)
  have h := jump h c274 8 0x3003100003 (by decide +kernel)
  have h := jump h c275 6 0xc00c0 (by decide +kernel)
  have h := jump h c276 7 0xc0003003 (by decide +kernel)
  have h := jump h c277 8 0x31000c0003 (by decide +kernel)
  have h := jump h c278 6 0xc00c0 (by decide +kernel)
  have h := jump h c279 8 0x3005003003 (by decide +kernel)
  have h := jump h c280 7 0xc00c0003 (by decide +kernel)
  have h := jump h c281 7 0x3003004 (by decide +kernel)
  have h := jump h c282 7 0xc0003003 (by decide +kernel)
  have h := jump h c283 7 0xc00c0003 (by decide +kernel)
  have h := jump h c284 7 0x30040c0 (by decide +kernel)
  have h := jump h c285 7 0xc0003003 (by decide +kernel)
  have h := jump h c286 7 0xc00c0003 (by decide +kernel)
  have h := jump h c287 7 0x1000c00c0 (by decide +kernel)
  have h := jump h c288 7 0xc0003003 (by decide +kernel)
  have h := jump h c289 8 0x30030000c7 (by decide +kernel)
  have h := jump h c290 6 0xc00c0 (by decide +kernel)
  have h := jump h c291 8 0x3003000103 (by decide +kernel)
  have h := jump h c292 7 0x1400c00c0 (by decide +kernel)
  have h := jump h c293 7 0xc0003003 (by decide +kernel)
  have h := jump h c294 8 0x30040c0003 (by decide +kernel)
  have h := jump h c295 6 0x30000c0 (by decide +kernel)
  have h := jump h c296 7 0xc00c0003 (by decide +kernel)
  have h := jump h c297 7 0x31800c0 (by decide +kernel)
  have h := jump h c298 8 0x3003000103 (by decide +kernel)
  have h := jump h c299 6 0xc00c0 (by decide +kernel)
  have h := jump h c300 7 0xc0003003 (by decide +kernel)
  have h := jump h c301 7 0x40c00c0 (by decide +kernel)
  have h := jump h c302 7 0xc0003003 (by decide +kernel)
  have h := jump h c303 6 0xc0003 (by decide +kernel)
  have h := jump h c304 7 0xc0003003 (by decide +kernel)
  have h := jump h c305 7 0x3004003 (by decide +kernel)
  have h := jump h c306 10 0x32e1005003003 (by decide +kernel)
  have h := jump h c307 6 0xc0003 (by decide +kernel)
  have h := jump h c308 8 0x40c0003003 (by decide +kernel)
  have h := jump h c309 6 0xc0003 (by decide +kernel)
  have h := jump h c310 7 0xc0003003 (by decide +kernel)
  have h := jump h c311 6 0xc0003 (by decide +kernel)
  have h := jump h c312 8 0x3000103003 (by decide +kernel)
  have h := jump h c313 6 0xc00c0 (by decide +kernel)
  have h := jump h c314 7 0xc0003003 (by decide +kernel)
  have h := jump h c315 6 0xc00c0 (by decide +kernel)
  have h := jump h c316 8 0x3003000103 (by decide +kernel)
  have h := jump h c317 6 0x30000c0 (by decide +kernel)
  have h := jump h c318 7 0xc00c0003 (by decide +kernel)
  have h := jump h c319 7 0x1030000c0 (by decide +kernel)
  have h := jump h c320 6 0xc0003 (by decide +kernel)
  have h := jump h c321 8 0x30000c0143 (by decide +kernel)
  have h := jump h c322 6 0xc00c0 (by decide +kernel)
  have h := jump h c323 8 0x30040c0003 (by decide +kernel)
  have h := jump h c324 6 0x30000c0 (by decide +kernel)
  have h := jump h c325 6 0xc0003 (by decide +kernel)
  have h := jump h c326 7 0xc0003003 (by decide +kernel)
  have h := jump h c327 7 0x30040c0 (by decide +kernel)
  have h := jump h c328 7 0xc00c0003 (by decide +kernel)
  have h := jump h c329 6 0x30000c0 (by decide +kernel)
  have h := jump h c330 6 0xc00c0 (by decide +kernel)
  have h := jump h c331 8 0x3003000103 (by decide +kernel)
  have h := jump h c332 6 0x30000c0 (by decide +kernel)
  have h := jump h c333 6 0xc0003 (by decide +kernel)
  have h := jump h c334 9 0x1031800c0003 (by decide +kernel)
  have h := jump h c335 6 0x30000c0 (by decide +kernel)
  have h := jump h c336 7 0x30000c5 (by decide +kernel)
  have h := jump h c337 7 0xc0003003 (by decide +kernel)
  have h := jump h c338 7 0x1030000c0 (by decide +kernel)
  have h := jump h c339 6 0xc0003 (by decide +kernel)
  have h := jump h c340 7 0xc00c0003 (by decide +kernel)
  have h := jump h c341 6 0x30000c0 (by decide +kernel)
  have h := jump h c342 7 0x1000c0003 (by decide +kernel)
  have h := jump h c343 7 0xc00c0003 (by decide +kernel)
  have h := jump h c344 6 0x30000c0 (by decide +kernel)
  have h := jump h c345 6 0xc00c0 (by decide +kernel)
  have h := jump h c346 7 0x40c0003 (by decide +kernel)
  have h := jump h c347 7 0xc0003003 (by decide +kernel)
  have h := jump h c348 6 0x30000c0 (by decide +kernel)
  have h := jump h c349 6 0xc0003 (by decide +kernel)
  have h := jump h c350 7 0x40c0003 (by decide +kernel)
  have h := jump h c351 9 0xc014a003003 (by decide +kernel)
  have h := jump h c352 4 0 (by decide +kernel)
  have h := jump h c353 4 0 (by decide +kernel)
  have h := jump h c354 5 0x100000 (by decide +kernel)
  have h := jump h c355 4 0 (by decide +kernel)
  have h := jump h c356 4 0 (by decide +kernel)
  have h := jump h c357 4 0 (by decide +kernel)
  have h := jump h c358 4 0 (by decide +kernel)
  have h := jump h c359 4 0 (by decide +kernel)
  have h := jump h c360 4 0 (by decide +kernel)
  have h := jump h c361 4 0 (by decide +kernel)
  have h := jump h c362 4 0 (by decide +kernel)
  have h := jump h c363 4 0 (by decide +kernel)
  have h := jump h c364 4 0 (by decide +kernel)
  have h := jump h c365 4 0 (by decide +kernel)
  have h := jump h c366 5 0x1c0 (by decide +kernel)
  have h := jump h c367 4 0 (by decide +kernel)
  have h := jump h c368 4 0 (by decide +kernel)
  have h := jump h c369 4 0 (by decide +kernel)
  have h := jump h c370 5 0x240000 (by decide +kernel)
  have h := jump h c371 4 0 (by decide +kernel)
  have h := jump h c372 4 0 (by decide +kernel)
  have h := jump h c373 4 0 (by decide +kernel)
  have h := jump h c374 4 0 (by decide +kernel)
  have h := jump h c375 4 0 (by decide +kernel)
  have h := jump h c376 5 0x180 (by decide +kernel)
  have h := jump h c377 4 0 (by decide +kernel)
  have h := jump h c378 4 0 (by decide +kernel)
  have h := jump h c379 4 0 (by decide +kernel)
  have h := jump h c380 4 0 (by decide +kernel)
  have h := jump h c381 4 0 (by decide +kernel)
  have h := jump h c382 4 0 (by decide +kernel)
  have h := jump h c383 4 0 (by decide +kernel)
  have h := jump h c384 1 0x8 (by decide +kernel)
  exact h

private def close (e k : ℕ) : Bool :=
  let x := (idx e)^k
  let y := (idx e+1)^k
  let b := Nat.log2 (y^10)
  Nat.ble (10^10) x ||
    (Nat.ble (10^10) y && Nat.blt 0 b && Nat.ble (2^b) (y^10) &&
      Nat.blt ((1043*(6931*b)*100000+1300*100000^2)*x)
        (1000*(6931*b)^2*lower e))

private lemma finish {s : ℕ} (h : Ready s)
    (hc : ∀ j : Fin 31, close (slot s (j.val+3)) (j.val+3) = true)
    {k n : ℕ} (hk : 2 < k) (hn : 2 ≤ n) (hu : n^k < 10^10) : falls k n := by
  have hb : k < 34 := by
    by_contra h₀
    have hl : 2^34 ≤ n^k := (Nat.pow_le_pow_left hn 34).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  let j : Fin 31 := ⟨k-3,by omega⟩
  have hc := hc j
  rw [show j.val+3 = k by unfold j;dsimp;omega] at hc
  obtain ⟨hl,hg⟩ := h k
  by_cases hn' : n < idx (slot s k)
  · exact hg _ hn hn'
  have hd : (idx (slot s k))^k < 10^10 :=
    (Nat.pow_le_pow_left (by omega) k).trans_lt hu
  simp only [close,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hc
  obtain ⟨⟨⟨hy,hi⟩,he⟩,hp⟩ := hc.resolve_left (by omega)
  have hn'' : n = idx (slot s k) := by
    by_contra h₁
    have he : (idx (slot s k)+1)^k ≤ n^k := Nat.pow_le_pow_left (by omega) _
    omega
  subst n
  exact tail_bound (by positivity) hl hy ⟨hi,he,hp⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma all {k n : ℕ} (hk : 2 < k) (hn : 2 ≤ n) (hu : n^k < 10^10) :
    falls k n :=
  finish reached.2 (by decide +kernel) hk hn hu

end SunBlock

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1.H3 := by
  intro k hk n hn hu
  have he := SunBlock.all hk hn hu
  unfold SunBlock.falls at he
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast he
