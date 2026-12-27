import OMAReductions.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Zhi-Wei Sun's conjecture of 17 Oct 2015 on https://oeis.org/A038098
-- and the Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/38098.lean
-- Reductions by @Andyi955 and @PetrouilFan
-- https://lefttosolve.com/p/OeisA38098.conjecture2.R1.H1.R1.H2.R1.H1
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA38098.conjecture2.R1.H1.R1.lean
-- The Chebyshev upper bound is from my weighted-factorial proofs
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H2.R2.H1
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H1.R2.H2
-- The log-factorial estimates adapt @meishijin10086's Nagura proof
-- https://github.com/lefttosolve2/open-math-agents/pull/344810
--
-- This proves injectivity against every positive second index when
-- 1 ≤ m ≤ 300. No divisibility or coprimality restriction is needed.
-- The first 300 ratios are distinct by exact enumeration. For 2 ≤ m ≤ 300
-- they are at least 121/1250. Every later ratio is strictly smaller.
-- Up to index 1200 we certify this by counts between successive squares.
-- Beyond that, log(π(x)!) ≤ ψ(x) together with a factorial estimate and
-- a weighted remainder certificate gives the strict bound for all x.
-- Python supplied the counts. Lean checks them and the inequalities.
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
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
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

private lemma pi_factorial (x : ℕ) : F x.primeCounting ≤ ψ x := by
  induction x with
  | zero => simp [F]
  | succ x ih =>
    have hψ (y : ℕ) : ψ y = ∑ d ∈ range (y+1), Λ d := by
      rw [psi_eq_sum_Icc, Nat.floor_natCast]
      congr 1
      ext d
      simp only [mem_range,mem_Icc]
      omega
    rw [hψ, sum_range_succ, ← hψ x, pi_next]
    split
    next h =>
      have ht : (↑x.primeCounting + 1 : ℝ) ≤ ↑(x+1 : ℕ) := by
        exact_mod_cast Nat.add_le_add_right (pi_le x) 1
      rw [vonMangoldt_apply_prime h]
      unfold F at ih ⊢
      rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
        add_comm,Nat.cast_add,Nat.cast_one]
      exact add_le_add ih (Real.log_le_log (by positivity) ht)
    exact le_add_of_le_of_nonneg ih vonMangoldt_nonneg

private lemma tail_bound (x : ℕ) (hx : 1440000 ≤ x) :
    1250 * x.primeCounting < 121 * x := by
  by_contra! h
  have hs : 2^17 ≤ x.primeCounting := by omega
  have hlog : (17 : ℝ) * 0.6931471803 ≤ Real.log x.primeCounting := by
    have hw : (2:ℝ)^17 ≤ x.primeCounting := by exact_mod_cast hs
    have hh := Real.log_le_log (by positivity) hw
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_two_gt_d9]
  have ha := (stirling_nat_bounds x.primeCounting (by omega)).1
  have hl := pi_factorial x
  unfold F at hl
  have ht := sharpU x (by omega)
  have hr : (1440000 : ℝ) ≤ x := by exact_mod_cast hx
  have hpp := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg x.primeCounting)
  have hex : (121 : ℝ) * x ≤ 1250 * x.primeCounting := by exact_mod_cast h
  have hu : Real.log x ≤ (x:ℝ)/65536 + 16 := by
    have hpos : (0:ℝ) < x := by linarith
    have he := Real.log_le_sub_one_of_pos (show 0 < (x:ℝ)/2^16 by positivity)
    rw [Real.log_div hpos.ne' (by positivity),Real.log_pow] at he
    norm_num at he
    linarith [Real.log_two_lt_d9]
  linarith only [hr,hpp,hex,hu,ha,hl,ht]
private def wheel : ℕ := 0x37473413c1c17415de4ff44e003927b341faedc70f721f6a18e742657aae683873870dbeb5027defaa5c8e204d386cfa61c55cc34443fcfd2c7360ced2c1254cd62ae192e222c88554ac84d6516c37c242d42fbeb7c1e631bfd066b6822c2dbc708a55c7db8ae12c5c3cf43bee95ae8424c5d4ff6179273618aa92cd066a805185739c7ced8adf037e6f2d4ffa2d533e45063483abeb8ad36ed5d99400a18b9eef4bc478f33f3ba9c101336e102714e389fbcad5721d286afde18903a67adba7367943a3b16a292ed5a226978ffd3b9f975f77492f6439076f9a6fc939f37c164097b98262088cf5f49358cd38a656f30a21c2d9258ee8057e48e9d3f8902eaada03f5ac9d3547f93c7cdd3844812af19e11ebcd59ccbad423c48bc4b554a8e6737370db8ddf4f9d1ad0ff1772ef96ff31c5b9b56a55b02887e3c11ba33dc33691e79c7ea70e58d950acb962eaed43082e5ea8812ba050cee0847d62a20375ae17b910c7b1e4897b371f58c1362d6068ac3eb065f33f42d000a94f4a12c614108f99284d186fb64f58b89d7999a419471c2d546535036c8c0cd5a6c453b73c3e97bc948f435892e59640d8a9bc21942d9a2dea727b9c90e4f0b2f743525c8b94083439272ff1ca7940ebe94673136a10acf91d1b288346a51580d5535201ab41ac82e05d6f46b611f7b35129b7a6411f7af23759559e7909eb488307fad2787e50892e0a8caa4fe2fd830891041992654e5d132ea51d553bc3f84e612d03e18d9678724a618e59de8e976f18c08e290af633e6afa79582d8ae05e1dcb81f2c49e7dd6e30d6ac17782e6fcc74aa39ab611cec15f9f4306fca281aa365ba7cf809c04223b7beae0474935203c61ccadf17cfabf0b8cb6f93f05d3b27b887b26900229b70446482c2be8465a055019f04735d79383e6006baa733855998d34c371eb79360eaf50a7e6a5ef7d2cd1d481747fe0fd214c368c16c0822ec3c348d48d5d760af4f0027156788c43872939cdf369d63fe02196e515b79823dbf9fa588d0b46ce0521c98b18fc573b73db4e57daac85dc6b40e43274d70934ba20bef5b586fd173e490f1dedf864cccc75c22a8600af57192d28d744e690df1ca66a134081f35a96f57e96a3415c06deb79aaaa60059c1d7aff62bceaf714c8815e0738b3f1419917eae461c4f6272fd095dec4bc4d88e8af12b07815ea459c9d3736e2da9312c93ef30aef71a9ab41db46acdd324e448d04f99723625ab8d338aca1b82c89e4e76cc392c65cc660ee18992f0e7f0289abd01aafde3c465b2321e8fa5a1fe900f91deb827d0abcb6876cbffd627044fa9768ec11521d6c0702f5b80040403302436eafaa78caa8310b17fbd603704638f32646b18df60f1f67a9868a732ee4210df9df4d9befd2b6240dbe316cc580c7e6cdb41008be2df99bc83ab2bf36effa05ff6d8d90a84c55be7f7e0eb2ad3a6701a8d6cdc598df6d50cfc222bba063bfb73a321f0f7334b5e822c269e23252b58c70ffb76eaa0a640681cc59a16abb54a61527fc2af3246534e3ded8ef4da78c3bedc77aba9d14dad193edcf0a51ac58d6b36d3a1a4b22bc33afcfa2004485742b014dd290f21013d7116a4a088d7e2443a869f17a2bbace16c83f63a86a05300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def book : List (ℕ × ℕ) := [
  (1,0),(2,2),(3,4),(4,6),(5,9),(6,11),(7,15),(8,18),(9,22),
  (10,25),(11,30),(12,34),(13,39),(14,44),(15,48),(16,54),(17,61),(18,66),
  (19,72),(20,78),(21,85),(22,92),(23,99),(24,105),(25,114),(26,122),(27,129),
  (28,137),(29,146),(30,154),(31,162),(32,172),(33,181),(34,191),(35,200),(36,210),
  (37,219),(38,228),(39,240),(40,251),(41,263),(42,274),(43,283),(44,295),(45,306),
  (46,319),(47,329),(48,342),(49,357),(50,367),(51,378),(52,393),(53,409),(54,421),
  (55,434),(56,445),(57,457),(58,474),(59,487),(60,503),(61,519),(62,532),(63,549),
  (64,564),(65,578),(66,594),(67,609),(68,624),(69,641),(70,654),(71,675),(72,690),
  (73,705),(74,722),(75,739),(76,757),(77,779),(78,793),(79,811),(80,834),(81,847),
  (82,867),(83,886),(84,906),(85,923),(86,939),(87,960),(88,982),(89,1000),(90,1018),
  (91,1038),(92,1058),(93,1077),(94,1100),(95,1121),(96,1142),(97,1163),(98,1185),(99,1208),
  (100,1229),(101,1252),(102,1274),(103,1294),(104,1315),(105,1336),(106,1357),(107,1381),(108,1400),
  (109,1423),(110,1447),(111,1471),(112,1498),(113,1523),(114,1547),(115,1572),(116,1594),(117,1617),
  (118,1646),(119,1667),(120,1686),(121,1715),(122,1743),(123,1766),(124,1796),(125,1821),(126,1848),
  (127,1877),(128,1900),(129,1924),(130,1948),(131,1976),(132,2004),(133,2032),(134,2057),(135,2088),
  (136,2118),(137,2141),(138,2163),(139,2190),(140,2223),(141,2248),(142,2281),(143,2310),(144,2334),
  (145,2366),(146,2392),(147,2426),(148,2456),(149,2489),(150,2515),(151,2547),(152,2580),(153,2607),
  (154,2637),(155,2672),(156,2702),(157,2729),(158,2757),(159,2788),(160,2818),(161,2851),(162,2883),
  (163,2915),(164,2951),(165,2980),(166,3010),(167,3043),(168,3076),(169,3107),(170,3145),(171,3178),
  (172,3211),(173,3241),(174,3274),(175,3302),(176,3338),(177,3377),(178,3407),(179,3436),(180,3476),
  (181,3512),(182,3551),(183,3585),(184,3625),(185,3656),(186,3695),(187,3731),(188,3765),(189,3795),
  (190,3834),(191,3868),(192,3908),(193,3945),(194,3986),(195,4018),(196,4052),(197,4089),(198,4127),
  (199,4164),(200,4203),(201,4236),(202,4271),(203,4313),(204,4352),(205,4396),(206,4436),(207,4480),
  (208,4515),(209,4551),(210,4589),(211,4627),(212,4669),(213,4707),(214,4743),(215,4781),(216,4821),
  (217,4857),(218,4899),(219,4942),(220,4978),(221,5022),(222,5065),(223,5106),(224,5152),(225,5191),
  (226,5229),(227,5274),(228,5318),(229,5356),(230,5397),(231,5442),(232,5483),(233,5522),(234,5570),
  (235,5611),(236,5652),(237,5698),(238,5743),(239,5792),(240,5835),(241,5882),(242,5926),(243,5968),
  (244,6018),(245,6059),(246,6101),(247,6147),(248,6186),(249,6232),(250,6275),(251,6320),(252,6365),
  (253,6414),(254,6454),(255,6495),(256,6542),(257,6595),(258,6636),(259,6684),(260,6735),(261,6783),
  (262,6823),(263,6869),(264,6910),(265,6960),(266,7007),(267,7057),(268,7108),(269,7161),(270,7206),
  (271,7252),(272,7300),(273,7351),(274,7399),(275,7450),(276,7499),(277,7544),(278,7594),(279,7650),
  (280,7694),(281,7743),(282,7789),(283,7842),(284,7891),(285,7950),(286,7999),(287,8053),(288,8103),
  (289,8152),(290,8198),(291,8251),(292,8303),(293,8354),(294,8405),(295,8452),(296,8506),(297,8555),
  (298,8600),(299,8657),(300,8713)]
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

private def goodRow (a u : ℕ) : Bool :=
  if Nat.ble a 300 then book.contains (a,u) else Nat.blt (1250*u) (121*(a*a))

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

private def agrees (x y : ℕ × ℕ) : Bool :=
  Nat.beq x.1 y.1 || !Nat.beq (x.2*(y.1*y.1)) (y.2*(x.1*x.1))

private lemma floor_book {a u : ℕ} (hl : 2 ≤ a) (ha : (a,u) ∈ book) :
    121*(a*a) ≤ 1250*u := by
  have he : book.all (fun t => decide (2 ≤ t.1 → 121*(t.1*t.1) ≤ 1250*t.2)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he _ ha) hl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
private lemma no_repeat {a u b v : ℕ} (ha : (a,u) ∈ book) (hb : (b,v) ∈ book)
    (he : u*(b*b) = v*(a*a)) : a = b := by
  have ht : book.all (fun x => book.all (agrees x)) := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp ht _ ha) _ hb
  change (Nat.beq a b || !Nat.beq (u*(b*b)) (v*(a*a))) = true at h
  rw [he, Nat.beq_refl, Bool.not_true, Bool.or_false] at h
  exact Nat.eq_of_beq_eq_true h

private lemma inside (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 300) :
    (n,(n*n).primeCounting) ∈ book := by
  have h := (combined (by simp)).2 n hn (by omega)
  rw [goodRow, if_pos (Nat.ble_eq.mpr hu)] at h
  exact List.contains_iff_mem.mp h

private lemma outside (n : ℕ) (hn : 300 < n) :
    1250 * (n*n).primeCounting < 121 * (n*n) := by
  by_cases hu : n ≤ 1200
  · have h := (combined (by simp)).2 n (by omega) hu
    rw [goodRow, if_neg (by rw [Nat.ble_eq]; omega)] at h
    exact Nat.ble_eq.mp h
  exact tail_bound _ (Nat.mul_le_mul (show 1200 ≤ n by omega) (show 1200 ≤ n by omega))

private lemma injective_small (m n : ℕ) (hb : m ≤ 300) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : ((m ^ 2).primeCounting : ℚ) / (m ^ 2 : ℚ) =
      ((n ^ 2).primeCounting : ℚ) / (n ^ 2 : ℚ)) : m = n := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp h
  simp only [pow_two] at he
  have eq : (m*m).primeCounting * (n*n) = (n*n).primeCounting * (m*m) := by exact_mod_cast he
  have ha := inside m hm hb
  by_cases hl : n ≤ 300
  · exact no_repeat ha (inside n hn hl) eq
  have hma : 2 ≤ m := by
    by_contra! hf
    have t : m = 1 := by omega
    subst m
    simp only [Nat.primeCounting_one,zero_mul,mul_one] at eq
    have hj := Nat.primeCounting_eq_zero_iff.mp eq.symm
    have ht := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
    omega
  have h₁ := Nat.mul_le_mul_right (n*n) (floor_book hma ha)
  have h₂ := Nat.mul_lt_mul_of_pos_right (outside n (by omega)) (show 0 < m*m by positivity)
  rw [mul_assoc (1250:ℕ),eq,← mul_assoc (1250:ℕ)] at h₁
  rw [mul_assoc (121:ℕ),mul_comm (m*m),← mul_assoc (121:ℕ)] at h₁
  omega

end PrimeRate

open PrimeRate in
theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R1_H1_R1_H2_R1.H1 := by
  intro m n hb hm hn _ _ _
  exact injective_small m n hb hm hn
