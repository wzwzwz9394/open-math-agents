import FormalConjectures.ErdosProblems.«409»

/-!
在几何分布的随机时刻观察轨道。以 b 为底的指数矩记为 M(b)，
则 log₂(M(b²)/M(b)²) 消去了最终素数的贡献。
取 b = n + 2，下面证明绝对误差至多为 4/n。
-/

open Filter Asymptotics
open scoped ArithmeticFunction.sigma

namespace OMA

def step (x : ℕ) : ℕ := σ 1 x - 1

noncomputable def moment (b : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, b ^ (step^[k] n) / 2 / 2 ^ k

end OMA

noncomputable def OMA.answer (n : ℕ) : ℝ :=
  let b : ℝ := n + 2
  (Real.log (OMA.moment (b ^ 2) n) - 2 * Real.log (OMA.moment b n)) / Real.log 2

namespace OMA

private lemma fixed {n : ℕ} (hp : n.Prime) : step n = n := by
  rw [step, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
  omega

private lemma grows {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) : n < step n := by
  have h₁ : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  have h₂ := mt Nat.sum_properDivisors_eq_one_iff_prime.mp hp
  rw [step, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prime_moment {n : ℕ} (hp : n.Prime) (b : ℝ) : moment b n = b ^ n := by
  unfold moment
  simp only [Function.iterate_fixed (fixed hp)]
  exact (hasSum_geometric_two' _).tsum_eq

/-- 终点的贡献给出下界。上界保留首项作为余量，使误差不随步数累积。 -/
private lemma moment_bounds {a b : ℝ} (ha : 0 < a) (hb : a + 2 ≤ b)
    {t n : ℕ} (hn : 1 < n) (ht : IsLeast {i | (step^[i] n).Prime} t) :
    ∃ s : ℝ, HasSum (fun k : ℕ => b ^ (step^[k] n) / 2 / 2 ^ k) s ∧
      b ^ (step^[t] n) ≤ 2 ^ t * s ∧
      a * (2 ^ t * s) + 2 ^ t * b ^ n ≤ (a + 1) * b ^ (step^[t] n) := by
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  induction t generalizing n with
  | zero =>
      have hp : n.Prime := ht.1
      refine ⟨b ^ n, ?_, ?_, ?_⟩
      · simp only [Function.iterate_fixed (fixed hp)]
        exact hasSum_geometric_two' _
      · simp
      · simp [add_mul]
  | succ t ih =>
      have hnp : ¬ n.Prime := fun hp => Nat.not_succ_le_zero t (@ht.2 0 hp)
      have hg := grows hn hnp
      have ht' : IsLeast {i | (step^[i] (step n)).Prime} t := by
        refine ⟨ht.1, ?_⟩
        intro i hi
        exact Nat.le_of_succ_le_succ (@ht.2 (i + 1) hi)
      obtain ⟨s, hs, hl, hu⟩ := ih (hn.trans hg) ht'
      refine ⟨s / 2 + b ^ n / 2, ?_, ?_, ?_⟩
      · have htail : HasSum (fun k : ℕ => b ^ (step^[k + 1] n) / 2 / 2 ^ (k + 1)) (s / 2) := by
          simp only [Function.iterate_succ_apply, pow_succ, div_mul_eq_div_div]
          exact hs.div_const 2
        simpa only [Finset.sum_range_one, Function.iterate_zero_apply, pow_zero, div_one]
          using (hasSum_nat_add_iff (f := fun k : ℕ => b ^ (step^[k] n) / 2 / 2 ^ k) 1).mp htail
      · rw [Function.iterate_succ_apply, pow_succ]
        linarith only [hl, show 0 ≤ (2 : ℝ) ^ t * b ^ n by positivity]
      · have hgap : (a + 2) * b ^ n ≤ b ^ step n := by
          calc
            _ ≤ b * b ^ n := mul_le_mul_of_nonneg_right hb (by positivity)
            _ = b ^ (n + 1) := (pow_succ' b n).symm
            _ ≤ _ := pow_le_pow_right₀ hb₁ hg
        rw [Function.iterate_succ_apply, pow_succ]
        linarith only [hu, mul_le_mul_of_nonneg_left hgap (show 0 ≤ (2 : ℝ) ^ t by positivity)]

private lemma log_bounds {a b : ℝ} (ha : 0 < a) (hb : a + 2 ≤ b)
    {t n : ℕ} (hn : 1 < n) (ht : IsLeast {i | (step^[i] n).Prime} t) :
    let main := (step^[t] n : ℝ) * Real.log b - t * Real.log 2
    main ≤ Real.log (moment b n) ∧ Real.log (moment b n) ≤ main + 1 / a := by
  obtain ⟨s, hs, hl, hu⟩ := moment_bounds ha hb hn ht
  have hb₀ : 0 < b := by linarith
  have hp : 0 < b ^ (step^[t] n) := by positivity
  have hs₀ : 0 < s := pos_of_mul_pos_right (hp.trans_le hl) (by positivity)
  have hu' : 2 ^ t * s ≤ (1 + 1 / a) * b ^ (step^[t] n) := by
    apply le_of_mul_le_mul_left ?_ ha
    have he : a * (1 + 1 / a) = a + 1 := by field_simp
    rw [← mul_assoc a (1 + 1 / a), he]
    exact le_trans (le_add_of_nonneg_right (show 0 ≤ (2 : ℝ) ^ t * b ^ n by positivity)) hu
  have h₁ := Real.log_le_log hp hl
  have h₂ := Real.log_le_log (hp.trans_le hl) hu'
  have he₀ : 0 < 1 + 1 / a := by positivity
  rw [Real.log_mul (by positivity) hs₀.ne', Real.log_pow, Real.log_pow] at h₁
  rw [Real.log_mul (by positivity) hs₀.ne', Real.log_mul he₀.ne' hp.ne',
    Real.log_pow, Real.log_pow] at h₂
  dsimp only [moment]
  rw [hs.tsum_eq]
  constructor
  · linarith only [h₁]
  · linarith only [h₂, Real.log_le_sub_one_of_pos he₀]

/-- 只要求给定的起点能到达素数。两个对数矩的线性组合抵消了终点值。 -/
theorem answer_error {t n : ℕ} (hn : 1 < n)
    (ht : IsLeast {i | (step^[i] n).Prime} t) :
    |answer n - (t : ℝ)| ≤ 4 / (n : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hsq : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  obtain ⟨hl, hu⟩ := log_bounds hn₀ le_rfl hn ht
  obtain ⟨hl', hu'⟩ := log_bounds hn₀ hsq hn ht
  rw [Real.log_pow, Nat.cast_ofNat] at hl' hu'
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hpos : 0 < Real.log 2 := by linarith
  have hscale : 2 * (1 / (n : ℝ)) ≤ 4 / (n : ℝ) * Real.log 2 := by
    calc
      _ = 4 / (n : ℝ) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  dsimp only [answer]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · linarith only [hl', hu, hscale]
  · linarith only [hu', hl, hscale, show 0 ≤ 1 / (n : ℝ) by positivity]

private lemma comparison {t n : ℕ} (hn : 8 ≤ n)
    (ht : IsLeast {i | (step^[i] n).Prime} t) :
    ‖(t : ℝ)‖ ≤ 2 * ‖answer n‖ ∧ ‖answer n‖ ≤ 2 * ‖(t : ℝ)‖ := by
  by_cases hz : t = 0
  · subst t
    have hp : n.Prime := ht.1
    have he : answer n = 0 := by
      dsimp only [answer]
      rw [prime_moment hp, prime_moment hp, Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_ofNat]
      ring
    simp [he]
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : (4 : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp ((answer_error (by omega) ht).trans hsmall)
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ t),
    Real.norm_of_nonneg (by linarith : 0 ≤ answer n)]
  constructor <;> linarith

end OMA

theorem OMA.solution : Erdos409.erdos_409.variants.sigma_isTheta.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.variants.sigma_isTheta := by
  intro h
  rw [h]
  intro c hc
  have hbounds := (eventually_ge_atTop (8 : ℕ)).mono fun n hn =>
    OMA.comparison hn (hc n (by omega))
  exact ⟨IsBigO.of_bound 2 (hbounds.mono fun _ h' => h'.1),
    IsBigO.of_bound 2 (hbounds.mono fun _ h' => h'.2)⟩
