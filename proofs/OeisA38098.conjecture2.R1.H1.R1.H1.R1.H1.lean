import OMAReductions.R_OeisA38098_conjecture2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Zhi-Wei Sun's conjecture of 17 Oct 2015 on https://oeis.org/A038098
-- and the Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/38098.lean
-- Reductions by @Andyi955 and @PetrouilFan
-- https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H1.R1.H1
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA38098.conjecture2.R1.H1.R1.lean
-- Reuses the weighted factorial certificates from my Erdős 677 proof
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H2.R2.H1
-- and its adaptation of @meishijin10086's estimates of log factorial
-- https://github.com/lefttosolve2/open-math-agents/pull/344810
-- The counts between consecutive squares also occur in my sibling
-- proof https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H2.R1.H1
--
-- Here we prove strict comparison, including an unbounded region with
-- both indices free. If 2 ≤ m and m^8 ≤ n^7 then π(n²)/n² < π(m²)/m².
-- If m ≤ 800 the conclusion holds as soon as 7m < 6n. The proof uses
-- partial summation with a remainder bounded by induction, two-sided
-- estimates for ψ and a finite table of upper bounds for suffixes of
-- the prime densities. Lean checks the tables generated with Python.
namespace PrimeRate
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

private def wheel : ℕ := 0x37473413c1c17415de4ff44e003927b341faedc70f721f6a18e742657aae683873870dbeb5027defaa5c8e204d386cfa61c55cc34443fcfd2c7360ced2c1254cd62ae192e222c88554ac84d6516c37c242d42fbeb7c1e631bfd066b6822c2dbc708a55c7db8ae12c5c3cf43bee95ae8424c5d4ff6179273618aa92cd066a805185739c7ced8adf037e6f2d4ffa2d533e45063483abeb8ad36ed5d99400a18b9eef4bc478f33f3ba9c101336e102714e389fbcad5721d286afde18903a67adba7367943a3b16a292ed5a226978ffd3b9f975f77492f6439076f9a6fc939f37c164097b98262088cf5f49358cd38a656f30a21c2d9258ee8057e48e9d3f8902eaada03f5ac9d3547f93c7cdd3844812af19e11ebcd59ccbad423c48bc4b554a8e6737370db8ddf4f9d1ad0ff1772ef96ff31c5b9b56a55b02887e3c11ba33dc33691e79c7ea70e58d950acb962eaed43082e5ea8812ba050cee0847d62a20375ae17b910c7b1e4897b371f58c1362d6068ac3eb065f33f42d000a94f4a12c614108f99284d186fb64f58b89d7999a419471c2d546535036c8c0cd5a6c453b73c3e97bc948f435892e59640d8a9bc21942d9a2dea727b9c90e4f0b2f743525c8b94083439272ff1ca7940ebe94673136a10acf91d1b288346a51580d5535201ab41ac82e05d6f46b611f7b35129b7a6411f7af23759559e7909eb488307fad2787e50892e0a8caa4fe2fd830891041992654e5d132ea51d553bc3f84e612d03e18d9678724a618e59de8e976f18c08e290af633e6afa79582d8ae05e1dcb81f2c49e7dd6e30d6ac17782e6fcc74aa39ab611cec15f9f4306fca281aa365ba7cf809c04223b7beae0474935203c61ccadf17cfabf0b8cb6f93f05d3b27b887b26900229b70446482c2be8465a055019f04735d79383e6006baa733855998d34c371eb79360eaf50a7e6a5ef7d2cd1d481747fe0fd214c368c16c0822ec3c348d48d5d760af4f0027156788c43872939cdf369d63fe02196e515b79823dbf9fa588d0b46ce0521c98b18fc573b73db4e57daac85dc6b40e43274d70934ba20bef5b586fd173e490f1dedf864cccc75c22a8600af57192d28d744e690df1ca66a134081f35a96f57e96a3415c06deb79aaaa60059c1d7aff62bceaf714c8815e0738b3f1419917eae461c4f6272fd095dec4bc4d88e8af12b07815ea459c9d3736e2da9312c93ef30aef71a9ab41db46acdd324e448d04f99723625ab8d338aca1b82c89e4e76cc392c65cc660ee18992f0e7f0289abd01aafde3c465b2321e8fa5a1fe900f91deb827d0abcb6876cbffd627044fa9768ec11521d6c0702f5b80040403302436eafaa78caa8310b17fbd603704638f32646b18df60f1f67a9868a732ee4210df9df4d9befd2b6240dbe316cc580c7e6cdb41008be2df99bc83ab2bf36effa05ff6d8d90a84c55be7f7e0eb2ad3a6701a8d6cdc598df6d50cfc222bba063bfb73a321f0f7334b5e822c269e23252b58c70ffb76eaa0a640681cc59a16abb54a61527fc2af3246534e3ded8ef4da78c3bedc77aba9d14dad193edcf0a51ac58d6b36d3a1a4b22bc33afcfa2004485742b014dd290f21013d7116a4a088d7e2443a869f17a2bbace16c83f63a86a05300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 5000 in
private lemma factorial_check : wheel = (1200:ℕ).factorial := by decide +kernel

private def little : ℕ := 10333147966386144929666651337523200000000

private def tick (q : ℕ) : Bool :=
  if Nat.ble q 1200 then
    if Nat.ble q 35 then decide q.Prime else Nat.beq (Nat.gcd q little) 1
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

private lemma tick_ok (q : ℕ) (hq : q ≤ 1440000) : tick q ↔ q.Prime := by
  simp only [tick,Nat.ble_eq]
  split_ifs
  · exact decide_eq_true_iff
  · exact precise q 35 little (by decide) (by decide +kernel) (by omega) (by omega)
  exact precise q 1200 wheel (by decide) factorial_check (by omega) hq

private def count : ℕ → ℕ → ℕ → ℕ
  | 0,_,u => u
  | n+1,x,u => count n (x+1) (u+(tick (x+1)).toNat)

private lemma counted (x n : ℕ) (h : x+n ≤ 1440000) :
    (x+n).primeCounting = count n x x.primeCounting := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [show x+(n+1) = x+1+n by omega, ih (x+1) (by omega), count, pi_next]
    have ht := tick_ok (x+1) (by omega)
    cases he : tick (x+1) <;> simp_all [Bool.toNat]

private def suffixTable : ℕ := 0x747be10747f2e07482fd07483c607484850748a260748b190748c4807491d3074979f0749df2074a7d8074a927074ac16074af8b074b64e074bcc5074c0fb074c140074c140074c358074c8d4074cd71074d0e7074d5be074db68074dded074de24074e24b074e869074eb5e074ed6f074f40b074f6e7074fa0407500d6075010107506540750827075105107516240751b120751e830751f97075238c07529860752db8075327807539400753d0f0753fa8075415407545a207548b70754e24075533e07556870755bdf075617c07563c607566ec0756da70756f8807576d00757d7707581f8075827f07585b8075884b0758cf807592d607599e8075a056075a056075a431075a6d4075aaaa075ae28075b2db075b2db075b5ee075bc65075c376075c3ed075c4f9075c8ce075ce7d075d333075d55a075dd79075e81d075ea7c075ee68075f2ee075f8b3075fe1e076033007605fa0760a040760bc30760d7707615450761a22076223707629f30762dc007631d707638300763d8607640330764523076490e0764a4c0764f210764f9e076510e0765471076591f0766019076636007666f30766d2a0766d2a0766d63076727c076727c076792f0767d7e0767e5e07684a30768a330768f6207695900769b07076a22d076a633076a925076acbf076aeeb076b379076b7a4076c2be076c51a076c984076d058076d618076d618076db7f076dc31076dd30076e208076e6d6076eb9a076f167076f450076f450076f557076fe91077026107709650770e370770f04077147a07719890771c600772274077253507729bf077301407730800773a7007741c6077461f0774c4807750ed07758800775cb2077625807768b30776cc60776e8e07777cf0777da507781ef07782660778e8f07792bb077973d077996a0779fbf077a2fa077a5c7077ac60077afdb077b2e7077ba8b077bc57077bc57077c3aa077c54e077c748077ce4c077d092077d3f8077dd9f077e0f0077e62e077ec92077f1bc077f80d077fd88078062a0780f9307811bd078197907819ee0781ec3078245c0782aba0782d67078300607835720783e8107845130784aca0784f3b07854720785baf07865c707867fb0786af407870c9078783e0787f40078819d07887b20788e2807894950789a8a0789a8a0789d02078a266078a6e4078aae9078b1de078bec9078c5ae078c5ae078c5ae078c5d3078cf1d078d5c6078e0bc078e446078e910078edcf078f1a0078fa38078fd80079019b079093207910bf07912ef079150f0791c780791cb207927260792f5507931a307933e007936f50793f6907941ee07944640794bcd0794cc707953a20795da8079630e07967060796c52079771d0797a010797cd4079861d0798c9007991900799d130799fa2079a222079ac1d079afea079b23d079b4f9079b898079b8d0079c46f079c767079cf98079d64c079d994079dd48079eb18079eb18079f336079fd85079fd8507a045307a07a207a0bdc07a0f8907a13a507a1ca507a1f2607a251207a297107a30c107a348307a39b607a3edb07a48fc07a4d8507a548607a58f107a5dcf07a629d07a634507a6b8907a6d1307a6f0e07a77ac07a81cc07a820807a88f107a8ec207a92f407a9abf07aa51c07ab10507ab8ae07ac26807ac6cc07ace4f07acfeb07ad5b707adaeb07ae1ab07ae85c07aecd807af3f607af7c807af8d207afe2007b09e607b11d207b1a3d07b218307b271507b29d507b2e2b07b326e07b33da07b376a07b3ece07b474307b527807b565607b5d8307b5f8d07b68dd07b6fdc07b73f407b791e07b807f07b873f07b8f1607b8f1607b955e07b9d0507ba24b07baa6707bad3807bb2df07bbd2407bc6c607bc9e507bce1d07bd79307bd81907be0d807be69007bee0007bf56007bf9b207c035907c08bb07c0d7007c12ae07c160607c1ffb07c277307c359607c400307c43a107c490307c4ef007c538e07c5eed07c6a4107c762907c7c6407c83cf07c8d0c07c945707c9ffd07c9ffd07ca0eb07ca7eb07cae3607cb8ea07cbb3807cc00207cc9e107ccbee07cd3b907cda2707ce1cf07cea0d07cf19407cf51707cf9d407d012107d0e5207d1ace07d1ace07d1af207d233807d296907d2b7e07d34e407d3c3207d400b07d473207d51af07d51dc07d555b07d5b8107d650307d6f2707d730007d7aeb07d8bd107d8bd107d92f107d970f07da65907dabb807db5f507db9bf07dc04907dc60807dd0b207dd9dd07de3af07de91d07df09f07dfc6607e0a4d07e0a4d07e15e507e1dc107e24ce07e2bc507e34de07e401e07e40e607e460907e51cd07e53c507e5ba207e62aa07e639007e639507e72ac07e74c507e823607e88b507e922f07e9d2107ea4eb07ea5a507eb12007ec38f07ec4c507ec6a507ecf7907ed9cb07ed9cb07ee18a07eeb9b07ef26807ef5eb07ef95107eff0307f17f507f20bd07f249207f2c5b07f34dd07f379007f48e707f48e707f48e707f56a407f58c807f5ba107f5e5b07f67a807f75e907f75e907f78e707f8bfe07f9ace07fa1e407fac4c07fb77a07fbd6b07fcb0407fd96a07fdc7907fdf6707fef4c07ffe4408010b108010b108010b108017010801a0608026b608037cd0804290080429008046b008046b00804c120804e19080591f08064f9080746b0807a960807ddd0808b3508093d208097ab0809c51080ad0b080b087080b5c4080c825080cb44080d11b080d7c7080da7e080ee64080fc7408104a10810dab081224b0812c2108132ea08139940814bf7081546608159bc08159bc0815e000815ee608168b00817b7408187140818d8708193d80819d19081a950081b467081bb43081cc59081d50d081d50d081dec7081e3f1081f48c08202f90821be90822701082275208230050823abe082455a082455a0825d7c0826b060826ea30828056082931108293110829b8d0829f8d082a8f6082aee3082bec3082c46b082cb0c082d4ee082e0f6082e974082f2f4082fd78083123d08317e90831b190832aec083327908339e0083495e083507f08358a7083669d0836755083789f0837b66083819b08393c20839c1b083a7f6083a7f6083a7f6083b0e1083b378083c384083c5c2083ce0e083db35083e83e083f526083ff6508412670841b1c0841b1c08421c008421c008431f608435ea084441d084561f08469590846df80847e51084893c0849eae084aeb2084b52e084c0e1084c198084dffd084eb4408501590850159085147208521e608521e608528d608539fd08546ce085591f0855e930855f8e08577240858d3908590840859ace085a7d1085b339085b339085b674085be53085cee0085d072085e0ac085f6bf0860539086138c08618a3086269d08643b2086452a08655c1086619208671dc08671dc0868bc008698710869871086a961086ad90086b978086bd2f086ca4a086ddac086e0b9086ed46086f65f086fd9d08716bd0872434087421708746eb0875a8f0876fbf08784cf0879b710879b710879b71087a0da087afdd087c228087c820087d850087dc0c087f2df087fef7088102c088102c0881734088209508839fa0884c020885c0d0886dbb088811408897f4088a393088a3ca088ad06088b05d088b72c088c548088cf5e088db1c088f9d108907170890e5308922e50893941089499208955bb0895bb4089734808984b80898be9089a2f1089aba2089bc2d089c65f089dc9d089de0c089efb508a0fbe08a104c08a1afe08a1afe08a2f8708a395c08a450a08a4e4908a7bfe08a807408a826008a826008aa3ee08aa94608aa94608acdb908ad8dc08af13c08afbd208aff4308b16ed08b176408b29f008b4c8208b67fd08b697e08b848608ba1c208bb55208bc63e08bc63e08be9b008bfc3908c072b08c143b08c2d4d08c48a608c4fe308c6fc608c7de808c90c708ca5ea08cbacc08cca4908cca4908cd62408ce49208ce49208cf33d08d0dd208d1d8a08d279208d394908d4d6408d6ece08d8d5408dabac08db3b808dbb5608dc81a08dda1908df16808e0b4808e1f3208e1f3208e1f3208e363608e45b608e666d08e697808e83b608e9db008eb16508ed3d408ed4bd08ed82408ee74308f0ea308f266008f379108f485d08f5be908f659308f851308f911608f9fdc08fa47508fb24808fc2ef08fe3a908ff03909009a90902cd80902cd809049be090652809083af09083af090a77f090b6fa090cd06090e2aa0910d4809110480912be309134fd0916d000916d000919304091acc1091badd091cc33091effb0921b1c0921fa909223870923e0609263d809279a40927f1c092a7c4092bc1c092dc0f09307d50931ad609320f1093265409354b3093614609368f90936bb3093942d093af6e093b8d8093c189093c519093fcfd09422f1094321809460360947be00949707094ad0b094bdd0094eea4095111a0952e61095380709558eb09558eb095687709573e0095a11b095bf10095f58e095f58e0960647096365409651680966173096806b0968ef7096aca2096d466097011709701de0970c870971bc80973ad9097487609787fe097aae9097efa2098060a0980a2a0981ec90985bf40985bf40986972098a509098e672098f04f09911e309932c00995f7b099789b099bdab099d56009a063009a3d0a09a3d0a09a66bd09a878509a932109ab8e709ab8e709aca8209ad86a09b087e09b37f209b37f209b709a09b9dbc09bac9d09bd80709c193709c2c8609c36f609c760409cacd209cacd209cd13209ce56909cf04409d3ace09d4b7c09d630f09dab9509dd1e909e084009e4f0e09e840409e951109ec80809efa1e09f3d5909f891809f891809f9d1909f9d1909fb37109fb72809ffc990a054ec0a071c60a0a10c0a0c5180a0f1e90a13c4d0a19acc0a19acc0a1c2a90a1c91c0a20e530a21c030a28b1d0a2cd8b0a2f86a0a2ff8a0a360a90a360a90a394440a394440a3b3cc0a3b3cc0a414260a47a0f0a47a0f0a485590a501960a53ca20a59dd00a5d64e0a60d310a60d310a64c5f0a67d880a6accb0a7051e0a76af40a76af40a79f990a7d4150a7f7450a8464d0a884400a8efd40a96aad0a9b4550a9b4550a9eee70aa64b20aa73030aa8f320ab11c70ab17140ab4eb40ab4eb40abb6160abbfec0ac5e8c0ac9c700ac9c700ad100d0ad100d0ad4ed50ae0f040aebaf50aed1170aed1170af48860af7f420afb2710afe1e40b06b4e0b0f3880b192b00b19d940b1d5000b23b1e0b23b1e0b2b0620b2bc910b2bc910b39f780b461040b461040b4c1810b55ff30b5a2af0b5ff1c0b6384d0b6384d0b679960b6c1930b725b80b80ded0b848c40b8e79a0b983db0ba1d480bad92b0bb469b0bb87d00bc11990bc45b10bc9b3a0bd14460bd87bd0bdf5300be01d30bebc200bf43bf0bfc55e0c0a31d0c17e520c188320c1b9f40c2eeaf0c3ecc90c43e9b0c4bf9f0c4fc320c6d7520c6d7520c6e2cd0c87b7a0c87b7a0c87b7a0c92f270c9ddbb0cb18ea0cc51790cc51790cd70070cdea1a0cf02200d0130c0d0bf5a0d21b3c0d310080d32d870d4d3d80d532ff0d579590d700810d700810d885e40daeb640dc4cd20de2c560de2c560de2c560dfffc00e2e1450e2e1450e342320e6091f0e693c80e881e40e98b630ed03500eebb0a0ef5f4c0f0c5150f0eda20f418970f73fb80f91f830fc1cfc0fd9cd11004ccb10139611051848108e59e10aa3ba10e02f2113616a1165200116520011d8fbc1220b091261a891298be01305497136d3c31421243142124314585561568b54160203c16846e817a512d17d784019e6fae1ad27481d31b151d31b15225510023c34602a62b1d2faf0802faf0800000000

-- 28-bit entries. Each bounds every subsequent rate up to index 1200.
private def cap (i : ℕ) := (suffixTable >>> (28*i)) % 268435456

private def goodRow (a u : ℕ) : Bool :=
  Nat.ble (cap (a+1)) (cap a) &&
  Nat.ble (100000000*u) (cap a * (a*a)) &&
  (if Nat.ble 2 a && Nat.ble a 800 then
    Nat.ble (81*(a*a)) (1000*u) && Nat.blt (cap (7*a/6+1) * (a*a)) (100000000*u)
   else true) &&
  (if Nat.beq a 512 then Nat.beq u 23000 else true)


private def Interval (a u b v : ℕ) : Prop :=
  (a*a).primeCounting = u → (b*b).primeCounting = v ∧
    ∀ j, a < j → j ≤ b → goodRow j (j*j).primeCounting

private def verify (b v : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],a,u => Nat.beq a b && Nat.beq u v
  | w::ts,a,u =>
    Nat.blt a 1200 && Nat.beq (count (2*a+1) (a*a) u) w &&
    goodRow (a+1) w && verify b v ts (a+1) w

private lemma verified {a u b v : ℕ} {ts : List ℕ} (h : verify b v ts a u) :
    Interval a u b v := by
  induction ts generalizing a u with
  | nil =>
    rw [verify,Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := And.intro (Nat.eq_of_beq_eq_true h.1) (Nat.eq_of_beq_eq_true h.2)
    exact fun he => ⟨he, fun j hj hj' => by omega⟩
  | cons w ts ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha,hw⟩,hg⟩,ht⟩ := h
    have hle : a+1 ≤ 1200 := Nat.ble_eq.mp ha
    have hm := Nat.mul_le_mul hle hle
    have he : (a+1)*(a+1) = a*a+(2*a+1) := by ring
    intro hu
    have hz : ((a+1)*(a+1)).primeCounting = w := by
      rw [he,counted _ _ (he ▸ hm),hu]
      exact Nat.eq_of_beq_eq_true hw
    obtain ⟨h₁,h₂⟩ := ih ht hz
    refine ⟨h₁,fun j hj ht => ?_⟩
    rcases (show a+1 ≤ j from hj).eq_or_lt with rfl|hl
    · rwa [hz]
    exact h₂ j hl ht

private lemma chain {a u b v c w : ℕ} (h₁ : Interval a u b v) (h₂ : Interval b v c w) :
    Interval a u c w := by
  intro h
  obtain ⟨hv,hv'⟩ := h₁ h
  obtain ⟨hw,hw'⟩ := h₂ hv
  exact ⟨hw,fun j hj hj' => if ht : j ≤ b then hv' j hj ht else hw' j (by omega) hj'⟩

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval0 : Interval 0 0 154 2637 :=
  verified (ts := [0,2,4,6,9,11,15,18,22,25,30,34,39,44,48,54,61,66,72,78,85,92,99,105,114,122,129,137,146,154,162,172,181,191,200,210,219,228,240,251,263,274,283,295,306,319,329,342,357,367,378,393,409,421,434,445,457,474,487,503,519,532,549,564,578,594,609,624,641,654,675,690,705,722,739,757,779,793,811,834,847,867,886,906,923,939,960,982,1000,1018,1038,1058,1077,1100,1121,1142,1163,1185,1208,1229,1252,1274,1294,1315,1336,1357,1381,1400,1423,1447,1471,1498,1523,1547,1572,1594,1617,1646,1667,1686,1715,1743,1766,1796,1821,1848,1877,1900,1924,1948,1976,2004,2032,2057,2088,2118,2141,2163,2190,2223,2248,2281,2310,2334,2366,2392,2426,2456,2489,2515,2547,2580,2607,2637]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval154 : Interval 154 2637 218 4899 :=
  verified (ts := [2672,2702,2729,2757,2788,2818,2851,2883,2915,2951,2980,3010,3043,3076,3107,3145,3178,3211,3241,3274,3302,3338,3377,3407,3436,3476,3512,3551,3585,3625,3656,3695,3731,3765,3795,3834,3868,3908,3945,3986,4018,4052,4089,4127,4164,4203,4236,4271,4313,4352,4396,4436,4480,4515,4551,4589,4627,4669,4707,4743,4781,4821,4857,4899]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval218 : Interval 218 4899 267 7057 :=
  verified (ts := [4942,4978,5022,5065,5106,5152,5191,5229,5274,5318,5356,5397,5442,5483,5522,5570,5611,5652,5698,5743,5792,5835,5882,5926,5968,6018,6059,6101,6147,6186,6232,6275,6320,6365,6414,6454,6495,6542,6595,6636,6684,6735,6783,6823,6869,6910,6960,7007,7057]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval267 : Interval 267 7057 308 9147 :=
  verified (ts := [7108,7161,7206,7252,7300,7351,7399,7450,7499,7544,7594,7650,7694,7743,7789,7842,7891,7950,7999,8053,8103,8152,8198,8251,8303,8354,8405,8452,8506,8555,8600,8657,8713,8769,8821,8870,8928,8985,9041,9089,9147]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval308 : Interval 308 9147 344 11159 :=
  verified (ts := [9205,9260,9309,9361,9416,9466,9525,9580,9631,9685,9745,9805,9855,9907,9964,10022,10077,10127,10191,10238,10298,10353,10415,10466,10523,10580,10639,10690,10756,10811,10867,10921,10987,11041,11098,11159]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval344 : Interval 344 11159 377 13196 :=
  verified (ts := [11214,11274,11335,11399,11460,11522,11578,11641,11701,11762,11823,11882,11936,11998,12064,12131,12187,12248,12307,12366,12433,12490,12553,12613,12677,12751,12813,12873,12934,12997,13062,13129,13196]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval377 : Interval 377 13196 407 15146 :=
  verified (ts := [13255,13314,13372,13435,13499,13566,13631,13692,13756,13829,13895,13960,14034,14100,14164,14228,14293,14360,14420,14490,14552,14615,14683,14752,14818,14877,14951,15018,15084,15146]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval407 : Interval 407 15146 435 17097 :=
  verified (ts := [15209,15283,15346,15406,15473,15548,15613,15687,15758,15823,15894,15953,16030,16104,16165,16242,16318,16393,16449,16522,16594,16667,16735,16813,16886,16964,17027,17097]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval435 : Interval 435 17097 461 19012 :=
  verified (ts := [17175,17243,17317,17388,17463,17531,17607,17678,17746,17823,17897,17969,18038,18108,18185,18259,18324,18399,18475,18549,18627,18707,18784,18866,18942,19012]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval461 : Interval 461 19012 486 20919 :=
  verified (ts := [19084,19157,19231,19304,19373,19451,19530,19614,19688,19765,19836,19918,19993,20074,20148,20224,20301,20385,20476,20548,20621,20694,20768,20851,20919]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval486 : Interval 486 20919 510 22845 :=
  verified (ts := [20997,21068,21150,21231,21310,21395,21470,21549,21634,21714,21799,21876,21964,22044,22115,22204,22282,22363,22441,22529,22599,22679,22765,22845]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval510 : Interval 510 22845 533 24760 :=
  verified (ts := [22925,23000,23079,23168,23247,23332,23415,23511,23594,23676,23760,23849,23925,24000,24091,24179,24258,24341,24421,24507,24601,24684,24760]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval533 : Interval 533 24760 555 26646 :=
  verified (ts := [24856,24933,25018,25089,25182,25267,25356,25438,25516,25602,25684,25775,25855,25936,26020,26112,26193,26290,26380,26476,26565,26646]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval555 : Interval 555 26646 576 28546 :=
  verified (ts := [26734,26820,26906,26992,27082,27177,27261,27356,27445,27543,27641,27729,27820,27903,27996,28092,28176,28274,28361,28453,28546]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval576 : Interval 576 28546 596 30397 :=
  verified (ts := [28632,28725,28818,28904,29001,29096,29178,29269,29361,29454,29544,29636,29731,29827,29914,30010,30103,30201,30294,30397]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval596 : Interval 596 30397 615 32157 :=
  verified (ts := [30482,30568,30667,30757,30835,30940,31033,31126,31221,31324,31417,31497,31587,31675,31774,31864,31973,32069,32157]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval615 : Interval 615 32157 634 33996 :=
  verified (ts := [32255,32349,32442,32538,32637,32736,32830,32917,33013,33118,33216,33326,33427,33525,33613,33713,33813,33910,33996]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval634 : Interval 634 33996 652 35787 :=
  verified (ts := [34094,34193,34286,34373,34478,34579,34681,34786,34875,34978,35083,35174,35278,35383,35483,35578,35684,35787]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval652 : Interval 652 35787 670 37619 :=
  verified (ts := [35880,35977,36075,36183,36287,36398,36503,36615,36714,36806,36903,37011,37115,37227,37339,37430,37525,37619]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval670 : Interval 670 37619 687 39387 :=
  verified (ts := [37728,37837,37933,38030,38136,38236,38337,38442,38538,38629,38734,38853,38950,39053,39164,39275,39387]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval687 : Interval 687 39387 704 41202 :=
  verified (ts := [39485,39596,39715,39809,39921,40026,40132,40243,40348,40433,40542,40654,40766,40874,40978,41084,41202]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval704 : Interval 704 41202 720 42938 :=
  verified (ts := [41306,41412,41527,41643,41737,41840,41957,42065,42169,42275,42385,42486,42602,42701,42820,42938]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval720 : Interval 720 42938 736 44699 :=
  verified (ts := [43048,43157,43274,43378,43491,43610,43715,43823,43934,44045,44155,44256,44381,44483,44588,44699]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval736 : Interval 736 44699 752 46487 :=
  verified (ts := [44813,44921,45030,45137,45251,45364,45481,45589,45704,45805,45922,46029,46158,46257,46369,46487]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval752 : Interval 752 46487 767 48233 :=
  verified (ts := [46596,46706,46821,46940,47064,47173,47287,47406,47520,47631,47753,47869,47982,48100,48233]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval767 : Interval 767 48233 782 49968 :=
  verified (ts := [48340,48446,48561,48680,48801,48916,49030,49145,49262,49377,49501,49613,49733,49857,49968]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval782 : Interval 782 49968 797 51730 :=
  verified (ts := [50086,50203,50327,50458,50568,50685,50799,50916,51035,51145,51256,51367,51489,51609,51730]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval797 : Interval 797 51730 811 53397 :=
  verified (ts := [51854,51967,52074,52192,52306,52431,52553,52676,52798,52913,53037,53156,53275,53397]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval811 : Interval 811 53397 825 55114 :=
  verified (ts := [53514,53645,53761,53886,54013,54129,54244,54367,54495,54614,54738,54858,54979,55114]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval825 : Interval 825 55114 839 56836 :=
  verified (ts := [55234,55356,55477,55602,55729,55851,55969,56100,56222,56350,56465,56585,56707,56836]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval839 : Interval 839 56836 853 58608 :=
  verified (ts := [56969,57097,57225,57356,57482,57605,57726,57848,57963,58090,58225,58355,58479,58608]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval853 : Interval 853 58608 866 60236 :=
  verified (ts := [58733,58858,58986,59113,59248,59372,59502,59622,59746,59862,59981,60105,60236]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval866 : Interval 866 60236 879 61929 :=
  verified (ts := [60364,60490,60629,60749,60872,61008,61145,61269,61408,61539,61670,61802,61929]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval879 : Interval 879 61929 892 63632 :=
  verified (ts := [62061,62182,62313,62444,62578,62705,62838,62968,63105,63229,63363,63498,63632]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval892 : Interval 892 63632 905 65335 :=
  verified (ts := [63768,63894,64040,64162,64288,64432,64547,64683,64820,64950,65077,65215,65335]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval905 : Interval 905 65335 918 67090 :=
  verified (ts := [65479,65616,65755,65895,66032,66156,66296,66436,66557,66692,66824,66950,67090]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval918 : Interval 918 67090 930 68707 :=
  verified (ts := [67230,67353,67488,67626,67761,67886,68018,68163,68294,68436,68578,68707]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval930 : Interval 930 68707 942 70361 :=
  verified (ts := [68848,68991,69134,69264,69389,69537,69669,69813,69957,70089,70221,70361]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval942 : Interval 942 70361 954 72035 :=
  verified (ts := [70503,70633,70774,70913,71052,71194,71319,71454,71583,71727,71879,72035]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval954 : Interval 954 72035 966 73696 :=
  verified (ts := [72170,72291,72426,72568,72709,72848,72992,73146,73284,73421,73558,73696]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval966 : Interval 966 73696 978 75374 :=
  verified (ts := [73843,73979,74114,74253,74399,74547,74676,74812,74953,75096,75236,75374]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval978 : Interval 978 75374 990 77072 :=
  verified (ts := [75506,75647,75795,75943,76082,76223,76366,76520,76656,76806,76938,77072]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval990 : Interval 990 77072 1002 78803 :=
  verified (ts := [77214,77354,77497,77637,77780,77928,78060,78208,78359,78498,78650,78803]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1002 : Interval 1002 78803 1013 80426 :=
  verified (ts := [78941,79099,79252,79390,79540,79689,79830,79981,80131,80273,80426]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1013 : Interval 1013 80426 1024 82025 :=
  verified (ts := [80573,80721,80848,81006,81154,81298,81433,81588,81737,81880,82025]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1024 : Interval 1024 82025 1035 83637 :=
  verified (ts := [82174,82314,82462,82606,82755,82896,83030,83190,83334,83483,83637]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1035 : Interval 1035 83637 1046 85295 :=
  verified (ts := [83782,83936,84084,84231,84391,84540,84683,84835,84972,85131,85295]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1046 : Interval 1046 85295 1057 86976 :=
  verified (ts := [85450,85597,85747,85897,86047,86208,86370,86514,86683,86831,86976]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1057 : Interval 1057 86976 1068 88644 :=
  verified (ts := [87128,87286,87419,87572,87724,87883,88038,88195,88349,88494,88644]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1068 : Interval 1068 88644 1079 90359 :=
  verified (ts := [88792,88943,89093,89241,89405,89559,89705,89873,90025,90187,90359]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1079 : Interval 1079 90359 1090 92089 :=
  verified (ts := [90508,90665,90823,90970,91124,91282,91446,91613,91767,91932,92089]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1090 : Interval 1090 92089 1100 93614 :=
  verified (ts := [92243,92404,92557,92707,92864,93022,93168,93313,93468,93614]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1100 : Interval 1100 93614 1110 95206 :=
  verified (ts := [93779,93944,94102,94264,94419,94573,94726,94883,95042,95206]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1110 : Interval 1110 95206 1120 96768 :=
  verified (ts := [95344,95490,95655,95812,95966,96126,96295,96466,96616,96768]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1120 : Interval 1120 96768 1130 98389 :=
  verified (ts := [96927,97104,97262,97424,97585,97750,97911,98085,98238,98389]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1130 : Interval 1130 98389 1140 99992 :=
  verified (ts := [98544,98703,98869,99033,99206,99366,99519,99670,99839,99992]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1140 : Interval 1140 99992 1150 101621 :=
  verified (ts := [100157,100325,100482,100640,100805,100964,101122,101288,101450,101621]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1150 : Interval 1150 101621 1160 103253 :=
  verified (ts := [101789,101953,102107,102268,102431,102588,102752,102926,103092,103253]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1160 : Interval 1160 103253 1170 104891 :=
  verified (ts := [103411,103561,103733,103893,104071,104226,104394,104563,104719,104891]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1170 : Interval 1170 104891 1180 106549 :=
  verified (ts := [105060,105218,105383,105562,105733,105893,106056,106224,106388,106549]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1180 : Interval 1180 106549 1190 108227 :=
  verified (ts := [106722,106903,107083,107249,107407,107564,107733,107904,108081,108227]) (by decide +kernel)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 6400 in
private lemma interval1190 : Interval 1190 108227 1200 109928 :=
  verified (ts := [108386,108547,108709,108887,109066,109228,109408,109588,109757,109928]) (by decide +kernel)

private lemma combined : Interval 0 0 1200 109928 := by
  apply chain interval0
  apply chain interval154
  apply chain interval218
  apply chain interval267
  apply chain interval308
  apply chain interval344
  apply chain interval377
  apply chain interval407
  apply chain interval435
  apply chain interval461
  apply chain interval486
  apply chain interval510
  apply chain interval533
  apply chain interval555
  apply chain interval576
  apply chain interval596
  apply chain interval615
  apply chain interval634
  apply chain interval652
  apply chain interval670
  apply chain interval687
  apply chain interval704
  apply chain interval720
  apply chain interval736
  apply chain interval752
  apply chain interval767
  apply chain interval782
  apply chain interval797
  apply chain interval811
  apply chain interval825
  apply chain interval839
  apply chain interval853
  apply chain interval866
  apply chain interval879
  apply chain interval892
  apply chain interval905
  apply chain interval918
  apply chain interval930
  apply chain interval942
  apply chain interval954
  apply chain interval966
  apply chain interval978
  apply chain interval990
  apply chain interval1002
  apply chain interval1013
  apply chain interval1024
  apply chain interval1035
  apply chain interval1046
  apply chain interval1057
  apply chain interval1068
  apply chain interval1079
  apply chain interval1090
  apply chain interval1100
  apply chain interval1110
  apply chain interval1120
  apply chain interval1130
  apply chain interval1140
  apply chain interval1150
  apply chain interval1160
  apply chain interval1170
  apply chain interval1180
  exact interval1190

private lemma row (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 1200) :
    cap (i+1) ≤ cap i ∧ 100000000 * (i*i).primeCounting ≤ cap i * (i*i) ∧
    (2 ≤ i → i ≤ 800 →
      81*(i*i) ≤ 1000*(i*i).primeCounting ∧
      cap (7*i/6+1) * (i*i) < 100000000*(i*i).primeCounting) ∧
    (i = 512 → (i*i).primeCounting = 23000) := by
  have hh := (combined (by simp)).2 i h h'
  simp only [goodRow, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hh
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hh
  refine ⟨ha,hb,?_,?_⟩
  · intro hl hu
    rw [if_pos ⟨hl,hu⟩, Bool.and_eq_true, Nat.ble_eq] at hc
    exact ⟨hc.1,Nat.ble_eq.mp hc.2⟩
  intro he
  rwa [if_pos he, Nat.beq_eq] at hd

private lemma smaller {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 1200) (hab : a ≤ b) :
    cap b ≤ cap a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (row b (by omega) (by omega)).1.trans (ih (by omega))

private lemma seed : Nat.primeCounting 262144 = 23000 :=
  (row 512 (by decide) (by decide)).2.2.2 rfl

private lemma tiny {a b : ℕ} (ha : 2 ≤ a) (hu : a ≤ 800) (hb : b ≤ 1200)
    (hd : 7*a < 6*b) :
    (b*b).primeCounting * (a*a) < (a*a).primeCounting * (b*b) := by
  have h₁ := ((row a (by omega) (by omega)).2.2.1 ha hu).2
  have h₂ := (row b (by omega) hb).2.1
  have h₃ : cap b ≤ cap (7*a/6+1) := smaller (by omega) hb (by omega)
  have h₄ := (Nat.mul_le_mul_right (a*a) h₃).trans_lt h₁
  have h₅ := Nat.mul_le_mul_right (a*a) h₂
  have h₆ := Nat.mul_lt_mul_of_pos_right h₄ (Nat.mul_pos (show 0 < b by omega) (show 0 < b by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=100000000)
  nlinarith only [h₅,h₆]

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

private lemma pi_upper (x : ℕ) (hx : 1440000 ≤ x) :
    (x.primeCounting:ℝ) * Real.log x < 1.145*x := by
  have ht : (1440000:ℝ) ≤ x := by exact_mod_cast hx
  linarith only [ht,sharpU x (by omega),diff x (by omega),weakening (x:=x) (by omega)]

private lemma large (x : ℕ) (hx : 1440000 ≤ x) :
    1000*x.primeCounting < 81*x := by
  have h₁ : (2:ℝ)^102 ≤ (x:ℝ)^5 := by
    exact_mod_cast (show 2^102 ≤ x^5 from le_trans (by decide)
      (Nat.pow_le_pow_left hx 5))
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_pow] at h₂
  norm_num at h₂
  have h₃ : 14.14 ≤ Real.log x := by linarith only [h₂,Real.log_two_gt_d9]
  have hp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hr : (1000:ℝ)*x.primeCounting < 81*x := by
    linarith only [hp, pi_upper x hx,
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg x.primeCounting)]
  exact_mod_cast hr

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
private lemma reserve (m : ℕ) (hm : 800 ≤ m) :
    ψ (↑(m*m : ℕ) : ℝ) +
      ((Nat.primeCounting (m*m/2):ℝ) + Nat.primeCounting (m*m/4))*Real.log 2 ≤
      ((m*m).primeCounting : ℝ) * Real.log (↑(m*m : ℕ) : ℝ) + 2*m*Real.log 2 := by
  let x := m*m
  let L := Real.log (x:ℝ)
  let e (k p : ℕ) := if p ≤ k then Real.log 2 else 0
  have h₀ : 0 < m := by omega
  have hx : 0 < x := Nat.mul_pos h₀ h₀
  have hm' : m ≤ x := Nat.le_mul_of_pos_left m h₀
  have sumE (k : ℕ) (hk : k ≤ x) : ∑ p ∈ x.primesLE, e k p = k.primeCounting*Real.log 2 := by
    have he : x.primesLE.filter (fun p => p ≤ k) = k.primesLE := by
      ext p
      simp only [mem_filter,Nat.mem_primesLE]
      exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨t.1.trans hk,t.2⟩,t.1⟩⟩
    unfold e
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting]
  have lt : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : ∑ p ∈ x.primesLE, ((p.log x : ℝ)*Real.log p + e (x/2) p + e (x/4) p)
      ≤ ∑ p ∈ x.primesLE, (L + 2*e m p) := by
    apply sum_le_sum
    intro p hp
    have hpx := Nat.le_of_mem_primesLE hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hg : (p.log x : ℝ)*Real.log p ≤ L := by
      have ht := Real.log_le_log (pow_pos hp₀ (p.log x))
        (show (p:ℝ)^(p.log x) ≤ x by exact_mod_cast Nat.pow_log_le_self p hx.ne')
      rwa [Real.log_pow] at ht
    unfold e
    by_cases hs : p ≤ m
    · rw [if_pos hs]
      split_ifs <;> linarith
    rw [if_neg hs]
    have hlog : p.log x = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hpx)
      (by rw [show 1+1=2 by decide, pow_two]; exact Nat.mul_self_lt_mul_self (by omega))
    rw [hlog,Nat.cast_one,one_mul]
    by_cases h4 : p ≤ x/4
    · rw [if_pos h4,if_pos (by omega : p ≤ x/2)]
      have he := Real.log_le_log (show (0:ℝ) < 2*(2*p) by positivity)
        (show (2:ℝ)*(2*p) ≤ x by exact_mod_cast (show 2*(2*p) ≤ x by omega))
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) hp₀.ne'] at he
      dsimp [L]
      linarith only [he]
    rw [if_neg h4]
    by_cases h2 : p ≤ x/2
    · rw [if_pos h2]
      have he := Real.log_le_log (show (0:ℝ) < 2*p by positivity)
        (show (2:ℝ)*p ≤ x by exact_mod_cast (show 2*p ≤ x by omega))
      rw [Real.log_mul (by norm_num) hp₀.ne'] at he
      dsimp [L]
      linarith only [he]
    rw [if_neg h2]
    dsimp [L]
    linarith only [Real.log_le_log hp₀ (show (p:ℝ) ≤ x by exact_mod_cast hpx)]
  rw [sum_add_distrib,sum_add_distrib,← psi_eq_sum_mul_log_prime,
    sumE (x/2) (by omega),sumE (x/4) (by omega),sum_add_distrib,← mul_sum,sumE m hm',
    sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at h
  change ψ (x:ℝ) + ((x/2).primeCounting + ((x/4).primeCounting:ℝ))*Real.log 2 ≤
    (x.primeCounting:ℝ)*L + 2*m*Real.log 2
  linarith only [h,mul_le_mul_of_nonneg_right
    (show (m.primeCounting:ℝ) ≤ m by exact_mod_cast pi_le m) lt.le]

private lemma baseL (x : ℕ) (hx : 160000 ≤ x) :
    0.95*x ≤ (x.primeCounting:ℝ) * Real.log x := by
  have ht : (160000:ℝ) ≤ x := by exact_mod_cast hx
  linarith only [ht,sharpL x (by omega),psi_le_primeCounting_mul_log x,
    weakening (x:=x) (by omega)]

private lemma pi_lower₂ (m : ℕ) (hm : 800 ≤ m) :
    let x := m*m
    0.956*x + 0.45*x / Real.log x ≤ (x.primeCounting:ℝ) * Real.log x := by
  intro x
  have hx : 640000 ≤ x := Nat.mul_le_mul hm hm
  have hx' : (640000:ℝ) ≤ x := by exact_mod_cast hx
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by linarith)
  have hψ : 0.956*x ≤ ψ x := by
    linarith only [sharpL x (by omega),weakening (x:=x) (by omega),hx']
  have lower (t : ℕ) (hw : 160000 ≤ t) (ht : t ≤ x) :
      0.95*t ≤ (t.primeCounting:ℝ) * Real.log x :=
    (baseL t hw).trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast ht)) (Nat.cast_nonneg _))
  have hb : Real.log (x:ℝ) ≤ (m:ℝ)/40 := by
    have h : (800:ℝ) ≤ m := by exact_mod_cast hm
    have h' : 0 < (m:ℝ) := by linarith
    have hh := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/2^8 by positivity)
    rw [Real.log_div h'.ne' (by positivity),Real.log_pow] at hh
    norm_num at hh
    change Real.log (↑(m*m:ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul,Real.log_mul h'.ne' h'.ne']
    linarith only [hh,h,Real.log_two_lt_d9]
  have hs : 2*(m:ℝ)*Real.log x ≤ 0.05*x := by
    have h := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)
    rw [show (x:ℝ) = (m:ℝ)*m by exact_mod_cast (rfl : x = m*m)] at h ⊢
    linarith only [h]
  have h₂ : (x:ℝ) ≤ 2*↑(x/2:ℕ)+1 := by exact_mod_cast (show x ≤ 2*(x/2)+1 by omega)
  have h₄ : (x:ℝ) ≤ 4*↑(x/4:ℕ)+3 := by exact_mod_cast (show x ≤ 4*(x/4)+3 by omega)
  let a : ℝ := ((x/2).primeCounting:ℝ) + (x/4).primeCounting - 2*m
  have ha : 0.65*x ≤ a * Real.log x := by
    dsimp [a]
    linarith only [lower (x/2) (by omega) (by omega),lower (x/4) (by omega) (by omega),
      hx',h₂,h₄,hs]
  have h : 0.45*x/Real.log x ≤ a*Real.log 2 := by
    rw [div_le_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_right (show (0.693:ℝ) ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0 ≤ a*Real.log x by linarith)
    linarith only [hx',ha,h₁]
  have hr : ψ (x:ℝ) + a*Real.log 2 ≤ (x.primeCounting:ℝ)*Real.log x := by
    dsimp [a,x]
    linarith only [reserve m hm]
  linarith only [hψ,h,hr]

private lemma wide {m y : ℕ} (hm : 800 ≤ m) (hy : 4000000 ≤ y)
    (he : (m*m)^8 ≤ y^7) :
    y.primeCounting * (m*m) < (m*m).primeCounting * y := by
  let x := m*m
  have hx : 640000 ≤ x := Nat.mul_le_mul hm hm
  have hx₀ : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hy₀ : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hl : 13 ≤ Real.log (x:ℝ) := by
    have hl := Real.log_le_log (show 0 < (2:ℝ)^19 by positivity)
      (show (2:ℝ)^19 ≤ x by exact_mod_cast (show 2^19 ≤ x by omega))
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith only [hl,Real.log_two_gt_d9]
  have h₁ : (x:ℝ)^8 ≤ (y:ℝ)^7 := by exact_mod_cast he
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_pow] at h₂
  norm_num at h₂
  have hp : 0 < Real.log (x:ℝ) := by linarith
  have hq : 0 < Real.log (y:ℝ) := by linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg y.primeCounting)
  have h₄ : 1.3*(y:ℝ)/Real.log y ≤ (1.3*7/8)*(y:ℝ)/Real.log x := by
    rw [div_le_div_iff₀ hq hp]
    linarith only [mul_le_mul_of_nonneg_right h₂ hy₀.le]
  have h₅ : (y.primeCounting:ℝ)*Real.log x ≤ 0.913*y + (y:ℝ)/Real.log x := by
    have hk : (1.3*7/8)*(y:ℝ)/Real.log x ≤ (8/7)*(y:ℝ)/Real.log x :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    rw [mul_div_assoc (8/7:ℝ)] at hk
    linarith only [hy₀,h₃,h₄,hk,pi_upper₂ y hy]
  have h₆ : 0.913*y + (y:ℝ)/Real.log x < 0.956*y + 0.45*y/Real.log x := by
    field_simp
    linarith only [hl]
  have ht := mul_lt_mul_of_pos_right (h₅.trans_lt h₆) hx₀
  have hu : (0.956*x + 0.45*x / Real.log x)*y ≤ ((x.primeCounting:ℝ)*Real.log x)*y :=
    mul_le_mul_of_nonneg_right (pi_lower₂ m hm) hy₀.le
  have h : (y.primeCounting:ℝ)*x < x.primeCounting*y := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [div_eq_mul_inv] at ht hu
    linarith only [ht,hu]
  exact_mod_cast h
-- The rate decreases on the full region m^8 ≤ n^7. For m up to 800
-- the same holds already with 7m < 6n (the pair 6,7 prevents ≤ here).
private theorem separation (m n : ℕ) (hm : 2 ≤ m)
    (hg : (m ≤ 800 ∧ 7*m < 6*n) ∨ m^8 ≤ n^7) :
    (n*n).primeCounting * (m*m) < (m*m).primeCounting * (n*n) := by
  by_cases h : m ≤ 800
  · have hn : 7*m < 6*n := by
      rcases hg with h|h
      · exact h.2
      by_contra! hf
      have h₁ := Nat.pow_le_pow_left hf 7
      by_cases he : m = 2
      · subst m
        have ht : n ≤ 2 := by omega
        exact (by decide : ¬ (2:ℕ)^8 ≤ 2^7) (h.trans (Nat.pow_le_pow_left ht 7))
      have h₂ := Nat.mul_le_mul_right (m^7) (show 3 ≤ m by omega)
      rw [mul_pow,mul_pow] at h₁
      have h₃ := Nat.mul_le_mul_left (6^7) h
      have h₄ : 0 < m^7 := by positivity
      linarith only [h₁,h₂,h₃,h₄]
    by_cases hl : n ≤ 1200
    · exact tiny hm h hl hn
    have h₁ := ((row m (by omega) (by omega)).2.2.1 hm h).1
    have h₂ := large (n*n) (Nat.mul_le_mul (show 1200 ≤ n by omega) (show 1200 ≤ n by omega))
    have h₃ := Nat.mul_le_mul_right (n*n) h₁
    have h₄ := Nat.mul_lt_mul_of_pos_right h₂ (show 0 < m*m by positivity)
    apply Nat.lt_of_mul_lt_mul_left (a:=1000)
    linarith only [h₃,h₄]
  have h₁ : m^8 ≤ n^7 := hg.resolve_left (fun t => h t.1)
  have hn : 2000 ≤ n := by
    by_contra! hf
    have h₂ := (Nat.pow_le_pow_left (show 800 ≤ m by omega) 8).trans
      (h₁.trans (Nat.pow_le_pow_left hf.le 7))
    exact (by decide : ¬ (800:ℕ)^8 ≤ 2000^7) h₂
  exact wide (by omega)
    (Nat.mul_le_mul hn hn) (by rw [mul_pow,mul_pow]; exact Nat.mul_le_mul h₁ h₁)

private lemma multiple {m n : ℕ} (hm : 2 ≤ m) (hu : m ≤ 800)
    (hl : m < n) (hd : m ∣ n) :
    (n*n).primeCounting * (m*m) < (m*m).primeCounting * (n*n) := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 2 ≤ a := by
    by_contra! hf
    have ht := Nat.mul_le_mul_left m (show a ≤ 1 by omega)
    omega
  have ht := Nat.mul_le_mul_left m ha
  exact separation _ _ hm (Or.inl ⟨hu,by omega⟩)

end PrimeRate

open PrimeRate in
theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R1_H1_R1_H1_R1.H1 := by
  intro m n hu hm hn hnc hd he
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp he
  simp only [pow_two] at h
  have eq : (m*m).primeCounting * (n*n) = (n*n).primeCounting * (m*m) := by exact_mod_cast h
  have hm₂ : 2 ≤ m := by
    by_contra! hf
    exact hnc (by rw [show m = 1 by omega]; simp)
  have hn₂ : 2 ≤ n := by
    by_contra! hf
    exact hnc (by rw [show n = 1 by omega]; simp)
  rcases hd with hd|hd
  · rcases (Nat.le_of_dvd hn hd).eq_or_lt with h|h
    · exact h
    exact False.elim ((multiple hm₂ (by omega) h hd).ne eq.symm)
  rcases (Nat.le_of_dvd hm hd).eq_or_lt with h|h
  · exact h.symm
  exact False.elim ((multiple hn₂ (by omega) h hd).ne eq)
