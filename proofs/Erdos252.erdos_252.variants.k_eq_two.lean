import FormalConjectures.ErdosProblems.«252»
import Mathlib.NumberTheory.LSeries.PrimesInAP

section
open ArithmeticFunction Finset
open scoped Nat ArithmeticFunction.sigma BigOperators

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_two := by
  have hσ (x L : ℕ) (hx : 0 < x) (hL : 0 < L) (hd : ∀ d, 2 ≤ d → d ≤ L → ¬ d ∣ x) : 1 ≤ (σ 2 x : ℝ) / x ^ 2 ∧ (σ 2 x : ℝ) / x ^ 2 ≤ 1 + 1 / L := by
    have hrat : (σ 2 x : ℝ) / x ^ 2 = ∑ d ∈ x.divisors, (1 : ℝ) / d ^ 2 := by
      rw [sigma_eq_sum_div, Nat.cast_sum, sum_div]; refine sum_congr rfl fun d h => ?_
      have hD := Nat.dvd_of_mem_divisors h
      have hd0 := Nat.pos_of_mem_divisors h
      rw [Nat.cast_pow, Nat.cast_div hD (by positivity)]
      field_simp
    have htel m (hLm : L ≤ m) : ∑ d ∈ Ico (L + 1) (m + 1), (1 : ℝ) / d ^ 2 ≤ 1 / L - 1 / m := by
      induction m, hLm using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        rw [show i + 1 + 1 = (i + 1).succ from rfl, sum_Ico_succ_top (by omega)]
        have hiR : (0 : ℝ) < i := mod_cast hL.trans_le hi
        have : (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 1 / i - 1 / ((i : ℝ) + 1) := by field_simp; linarith
        push_cast; linarith
    rw [hrat, ← sum_erase_add _ _ (Nat.one_mem_divisors.2 hx.ne')]; simp only [Nat.cast_one, one_pow, div_one]
    have hsub : x.divisors.erase 1 ⊆ Ico (L + 1) (max L x + 1) := fun d h => by
      obtain ⟨h1, h⟩ := mem_erase.1 h; have := Nat.pos_of_mem_divisors h; have := Nat.divisor_le h
      have : L < d := by by_contra! hle; exact hd d (by omega) hle (Nat.dvd_of_mem_divisors h)
      exact mem_Ico.2 ⟨by omega, by omega⟩
    have h0 : 0 ≤ ∑ d ∈ x.divisors.erase 1, (1 : ℝ) / d ^ 2 := sum_nonneg fun _ _ => by positivity
    have hs := sum_le_sum_of_subset_of_nonneg hsub (f := fun d : ℕ => (1 : ℝ) / d ^ 2) fun _ _ _ => by positivity
    exact ⟨by linarith, by linarith [htel (max L x) (le_max_left _ _), (by positivity : (0 : ℝ) ≤ 1 / (max L x : ℕ))]⟩
  have hσ2 x (hx : 0 < x) : (σ 2 x : ℝ) ≤ 2 * x ^ 2 := (div_le_iff₀ (by positivity)).1 (by have h := (hσ x 1 hx one_pos (by omega)).2; norm_num at h; exact h)
  have hg n (hn : 2 ≤ n) j : ((n - 1).factorial : ℝ) * σ 2 (n + j + 2) / (n + j + 2).factorial ≤ (4 / n) * (1 / 2 : ℝ) ^ j := by
    have hfac : (n : ℝ) * 2 ^ j * (n - 1).factorial ≤ (n + j).factorial := by
      have h1 := (Nat.mul_le_mul_left n.factorial (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) j)).trans Nat.factorial_mul_pow_le_factorial
      rw [← Nat.mul_factorial_pred (show n ≠ 0 by omega), mul_right_comm] at h1; exact_mod_cast h1
    have hr : ((n - 1).factorial : ℝ) / (n + j).factorial ≤ 1 / (n * 2 ^ j) := by rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]; exact hfac
    have hnum : (σ 2 (n + j + 2) : ℝ) ≤ 2 * ((n : ℝ) + j + 2) ^ 2 := mod_cast hσ2 (n + j + 2) (by omega)
    have hrat : ((n : ℝ) + j + 2) / ((n : ℝ) + j + 1) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j])
    calc _ ≤ ((n - 1).factorial : ℝ) * (2 * ((n : ℝ) + j + 2) ^ 2) / (n + j + 2).factorial := by gcongr
      _ = 2 * (((n : ℝ) + j + 2) / ((n : ℝ) + j + 1)) * (((n - 1).factorial : ℝ) / (n + j).factorial) := by rw [show n + j + 2 = (n + j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ (n + j)]; push_cast; field_simp; ring
      _ ≤ 2 * 2 * (1 / (n * 2 ^ j)) := by gcongr
      _ = _ := by rw [div_pow]; ring
  let f n : ℝ := (σ 2 n : ℝ) / n.factorial
  have hs : Summable f := (summable_nat_add_iff (k := 4)).1 <| Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => by simpa [f, show 2 + j + 2 = j + 4 by omega] using hg 2 le_rfl j) (summable_geometric_two.mul_left _)
  rintro ⟨q, hq⟩
  obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max (q.den + 1) 100) (q := 5040) (a := 1) (by decide) (by simp)
  have hmod' : p % 5040 = 1 := hmod; have hp100 : 100 ≤ p := by omega
  have hpR : (0 : ℝ) < p := mod_cast hp.pos
  have hp100R : (100 : ℝ) ≤ p := mod_cast hp100
  let x := (p + 1) / 2
  have hdiv d (h2 : 2 ≤ d) (h10 : d ≤ 10) (hd : d ∣ x) : False := by
    -- 2520 is the lcm of 1 through 10, and x is 1 modulo 2520.
    have h : d ∣ 2520 := by interval_cases d <;> decide
    rw [show x = 2520 * (p / 5040) + 1 by omega] at hd
    have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (h.mul_right _)).2 hd)
    omega
  have hSm : σ 2 (p + 1) = 5 * σ 2 x := by
    rw [show p + 1 = 2 * x by omega, isMultiplicative_sigma.map_mul_of_coprime (Nat.odd_iff.2 (by omega)).coprime_two_left, show σ 2 2 = 5 by rw [sigma_apply, Nat.prime_two.divisors]; norm_num]
  have hxR : (0 : ℝ) < x := mod_cast (by omega : 0 < x)
  have hpxR : (p : ℝ) + 1 = 2 * x := mod_cast (by omega : p + 1 = 2 * x)
  have hse : (σ 2 (p + 1) : ℝ) / (p * (p + 1)) = (5 / 4 : ℝ) * ((p + 1) / p) * ((σ 2 x : ℝ) / x ^ 2) := by rw [hSm]; push_cast; rw [hpxR]; field_simp; ring
  have hrg := hσ x 10 (by omega) (by decide) hdiv
  have hlo : (5 / 4 : ℝ) ≤ (σ 2 (p + 1) : ℝ) / (p * (p + 1)) := by rw [hse]; nlinarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hpR).2 (by linarith) : (1 : ℝ) ≤ (p + 1) / p) (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hhi : (σ 2 (p + 1) : ℝ) / (p * (p + 1)) ≤ 3 / 2 := by
    rw [hse]; exact (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ hpR).2 (by linarith) : ((p : ℝ) + 1) / p ≤ 12 / 11) (by norm_num)) hrg.2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  let F := (p - 1).factorial; have hF : (0 : ℝ) < F := mod_cast Nat.factorial_pos (p - 1)
  have hqD : q.den ∣ F := Nat.dvd_factorial q.pos (by omega)
  let z : ℤ := q.num * ((F / q.den : ℕ) : ℤ)
  have hz : (z : ℝ) = F * ∑' n, f n := by have hq' : (q : ℝ) = ∑' n, f n := hq; rw [← hq', Rat.cast_def]; dsimp only [z]; simp only [Int.cast_mul, Int.cast_natCast]; rw [Nat.cast_div hqD (Nat.cast_ne_zero.2 q.den_nz)]; ring
  let A : ℕ := ∑ j ∈ range p, σ 2 j * (F / j.factorial)
  have hA : (F : ℝ) * ∑ j ∈ range p, f j = A := by
    dsimp [A]; rw [mul_sum, Nat.cast_sum]; refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial (by have := mem_range.1 hj; omega)) (by positivity)]; dsimp [f]; ring
  have hpF : p.factorial = p * F := (Nat.mul_factorial_pred hp.ne_zero).symm
  have hpT : (F : ℝ) * f p = p + 1 / p := by dsimp [f]; rw [show σ 2 p = 1 + p ^ 2 by simpa [sum_range_succ] using sigma_apply_prime_pow (k := 2) (i := 1) hp, hpF]; push_cast; field_simp; ring
  have hp1T : (F : ℝ) * f (p + 1) = (σ 2 (p + 1) : ℝ) / (p * (p + 1)) := by dsimp [f]; rw [Nat.factorial_succ, hpF]; push_cast; field_simp
  let tl : ℝ := ∑' j : ℕ, (F : ℝ) * σ 2 (p + j + 2) / (p + j + 2).factorial
  have hsc : (F : ℝ) * ∑' j, f (j + (p + 2)) = tl := by rw [← tsum_mul_left]; refine tsum_congr fun j => ?_; rw [show j + (p + 2) = p + j + 2 by omega]; simp only [f, mul_div_assoc]
  have hsp : (z : ℝ) = A + p + 1 / p + (σ 2 (p + 1) : ℝ) / (p * (p + 1)) + tl := by rw [hz, ← hs.sum_add_tsum_nat_add (p + 2), sum_range_succ, sum_range_succ, mul_add, mul_add, mul_add, hA, hpT, hp1T, hsc]; ring
  have htl0 : 0 ≤ tl := tsum_nonneg fun _ => by positivity
  have htl : tl ≤ 8 / p := ((Summable.of_nonneg_of_le (fun _ => by positivity) (hg p (by omega)) (summable_geometric_two.mul_left _)).tsum_le_tsum (hg p (by omega)) (summable_geometric_two.mul_left _)).trans_eq (by rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]; ring)
  have hsm : 1 / (p : ℝ) + 8 / p ≤ 9 / 100 := by rw [← add_div]; exact (div_le_div_iff₀ hpR (by norm_num)).2 (by linarith)
  have : (0 : ℝ) < 1 / p := by positivity
  let b : ℤ := (A : ℤ) + p
  have : b + 1 < z := mod_cast (by dsimp [b]; push_cast; linarith : (b : ℝ) + 1 < z)
  have : z < b + 2 := mod_cast (by dsimp [b]; push_cast; linarith : (z : ℝ) < b + 2)
  omega

end
