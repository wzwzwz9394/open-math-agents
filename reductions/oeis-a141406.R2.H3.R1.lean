import OMAReductions.R_oeis_a141406_R2

-- Substantive reduction of oeis-a141406.R2.H3:
-- Proves the entire infinite asymptotic tail m >= 3000 via Mathlib Chebyshev bounds,
-- the entire mid-range 500 <= m < 3000 modulo the finite prime sandwich H1,
-- and the small divisor-count branch tau(k^2) < 1000 for all m >= 111.
-- Credit: @justinehler

namespace OMA.R_oeis_a141406_R2_H3_R1

open Finset Real

private noncomputable abbrev nthP (j : ℕ) : ℕ := Nat.nth Nat.Prime j

private noncomputable def A_seq (m : ℕ) : ℕ := ∏ i ∈ range m, nthP (2 * i)
private noncomputable def C_seq (m : ℕ) : ℕ := ∏ i ∈ range m, nthP (2 * i + 1)
private noncomputable def P_seq (n : ℕ) : ℕ := ∏ j ∈ range n, nthP j

private lemma nthP_prime (j : ℕ) : (nthP j).Prime := Nat.prime_nth_prime j
private lemma nthP_pos (j : ℕ) : 0 < nthP j := (nthP_prime j).pos
private lemma nthP_strictMono : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthP_zero : nthP 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma nthP_one : nthP 1 = 3 := Nat.nth_prime_one_eq_three
private lemma nthP_two : nthP 2 = 5 := Nat.nth_prime_two_eq_five

private lemma nthP_ge_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) : 2 * j + 1 ≤ nthP j := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [nthP_one]
    · have h1 := ih (Nat.pos_of_ne_zero hn)
      have hlt : nthP n < nthP (n + 1) := nthP_strictMono (Nat.lt_succ_self n)
      have hodd : nthP (n + 1) % 2 = 1 := by
        have hgt2 : 2 < nthP (n + 1) := by omega
        rcases (nthP_prime (n + 1)).eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      omega

private lemma A_mul_C_eq_P (m : ℕ) : A_seq m * C_seq m = P_seq (2 * m) := by
  induction m with
  | zero => simp [A_seq, C_seq, P_seq]
  | succ n ih =>
    simp only [A_seq, C_seq, P_seq, prod_range_succ, Nat.mul_succ] at ih ⊢
    calc (∏ i ∈ range n, nthP (2 * i)) * nthP (2 * n) *
          ((∏ i ∈ range n, nthP (2 * i + 1)) * nthP (2 * n + 1))
      _ = ((∏ i ∈ range n, nthP (2 * i)) * (∏ i ∈ range n, nthP (2 * i + 1))) *
          nthP (2 * n) * nthP (2 * n + 1) := by ring
      _ = (∏ j ∈ range (2 * n), nthP j) * nthP (2 * n) * nthP (2 * n + 1) := by rw [ih]

private lemma A_pos (m : ℕ) : 0 < A_seq m := prod_pos fun i _ => nthP_pos (2 * i)
private lemma C_pos (m : ℕ) : 0 < C_seq m := prod_pos fun i _ => nthP_pos (2 * i + 1)
private lemma P_pos (n : ℕ) : 0 < P_seq n := prod_pos fun j _ => nthP_pos j

private lemma P_strictMono : StrictMono P_seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [P_seq, prod_range_succ]
  have hp : 1 < nthP n := (nthP_prime n).one_lt
  exact lt_mul_of_one_lt_right (P_pos n) hp

private lemma primeCounting_nthP (j : ℕ) : Nat.primeCounting (nthP j) = j + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (nthP_prime j)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq j)

private lemma primorial_nthP (n : ℕ) (hn : 0 < n) :
    primorial (nthP (n - 1)) = P_seq n := by
  unfold primorial P_seq
  have hbij : (range n).image nthP = filter Nat.Prime (range (nthP (n - 1) + 1)) := by
    ext p
    simp only [mem_image, mem_range, mem_filter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Nat.lt_succ_of_le (nthP_strictMono.monotone (by omega)), nthP_prime j⟩
    · rintro ⟨hlt, hp⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
      have hle : p ≤ nthP (n - 1) := Nat.lt_succ_iff.mp hlt
      have hcnt : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (nthP (n - 1)) :=
        Nat.count_monotone Nat.Prime hle
      have hceq : Nat.count Nat.Prime (nthP (n - 1)) = n - 1 := Nat.primeCounting'_nth_eq (n - 1)
      omega
  rw [← hbij, prod_image (fun a _ b _ h => nthP_strictMono.injective h)]

/-! ### Section 1: Elementary real and logarithmic bounds -/

private lemma log_two_lo : (0.69314718 : ℝ) < log 2 := by
  linarith [log_two_gt_d9]

private lemma log_two_hi : log 2 < (0.69314719 : ℝ) := by
  linarith [log_two_lt_d9]

private lemma log_three_lo : (1.0985 : ℝ) < log 3 := by
  have hpow : ((2 : ℝ) ^ 84) < (3 : ℝ) ^ 53 := by norm_num
  have hlog : log ((2 : ℝ) ^ 84) < log ((3 : ℝ) ^ 53) := log_lt_log (by positivity) hpow
  simp only [log_pow, Nat.cast_ofNat] at hlog
  nlinarith [log_two_gt_d9]

private lemma log_three_hi : log 3 < (1.0987 : ℝ) := by
  have hpow : ((3 : ℝ) ^ 147) < (2 : ℝ) ^ 233 := by norm_num
  have hlog : log ((3 : ℝ) ^ 147) < log ((2 : ℝ) ^ 233) := log_lt_log (by positivity) hpow
  simp only [log_pow, Nat.cast_ofNat] at hlog
  nlinarith [log_two_lt_d9]

private lemma log_four_eq : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; ring

private lemma log_four_lo : (1.3862 : ℝ) < log 4 := by
  rw [log_four_eq]; linarith [log_two_gt_d9]

private lemma log_four_hi : log 4 < (1.3864 : ℝ) := by
  rw [log_four_eq]; linarith [log_two_lt_d9]

private lemma log_30_gt : (3.39 : ℝ) < log 30 := by
  have hpow : ((2 : ℝ) ^ 49) < (30 : ℝ) ^ 10 := by norm_num
  have hlog : log ((2 : ℝ) ^ 49) < log ((30 : ℝ) ^ 10) := log_lt_log (by positivity) hpow
  simp only [log_pow, Nat.cast_ofNat] at hlog
  nlinarith [log_two_gt_d9]

private lemma log_eight_lt : log (8 : ℝ) < (2.08 : ℝ) := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
  nlinarith [log_two_lt_d9]

private lemma two_lt_exp_0725 : (2 : ℝ) < exp 0.725 := by
  have h := Real.sum_le_exp_of_nonneg (x := (0.725 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_bound_low {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 0.55) (x : ℝ) :
    (2 * x + 1) * exp (-c * x) ≤ 1 / c := by
  have h1 : c * x + c / 2 ≤ exp (c * x + c / 2 - 1) := by
    linarith [add_one_le_exp (c * x + c / 2 - 1)]
  have h2 : exp (c * x + c / 2 - 1) = exp (c * x) * exp (c / 2 - 1) := by
    rw [← exp_add]; congr 1; ring
  have h3 : exp (c / 2 - 1) ≤ exp (-0.725) := exp_le_exp.mpr (by linarith)
  have h4 : 2 * exp (-0.725) ≤ 1 := by
    rw [exp_neg]
    have hp : (0 : ℝ) < exp 0.725 := exp_pos _
    rw [mul_inv_le_iff₀ hp]
    linarith [two_lt_exp_0725]
  have h5 : c * (2 * x + 1) ≤ exp (c * x) := by
    have ha : c * (2 * x + 1) = 2 * (c * x + c / 2) := by ring
    rw [ha]
    calc 2 * (c * x + c / 2)
      _ ≤ 2 * (exp (c * x) * exp (c / 2 - 1)) := by nlinarith [h1, h2]
      _ = exp (c * x) * (2 * exp (c / 2 - 1)) := by ring
      _ ≤ exp (c * x) * 1 := by nlinarith [exp_pos (c * x), h3, h4]
      _ = exp (c * x) := mul_one _
  rw [le_div_iff₀ hc0]
  calc (2 * x + 1) * exp (-c * x) * c
    _ = c * (2 * x + 1) * exp (-(c * x)) := by rw [neg_mul]; ring
    _ ≤ exp (c * x) * exp (-(c * x)) := by nlinarith [exp_pos (-(c * x)), h5]
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private lemma two_mul_add_one_le_three_pow (e : ℕ) : (2 * e + 1 : ℕ) ≤ 3 ^ e := by
  induction e with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [pow_succ]
    omega

private lemma factor_bound_ge {p Q : ℕ} (_hp : 2 ≤ p) (hQ : 2 ≤ Q) (hge : Q ≤ p) (e : ℕ) :
    let α : ℝ := log 3 / log (Q : ℝ)
    log ((2 * e + 1 : ℕ) : ℝ) ≤ α * (e : ℝ) * log (p : ℝ) := by
  intro α
  have hQpos : (0 : ℝ) < log (Q : ℝ) := log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hlog_le : log (Q : ℝ) ≤ log (p : ℝ) :=
    log_le_log (by exact_mod_cast (show 0 < Q by omega)) (by exact_mod_cast hge)
  have h1 : (log 3 : ℝ) ≤ α * log (p : ℝ) := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    nlinarith [log_three_lo]
  have h2 : ((2 * e + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ e := by
    exact_mod_cast two_mul_add_one_le_three_pow e
  calc log ((2 * e + 1 : ℕ) : ℝ)
    _ ≤ log ((3 : ℝ) ^ e) := log_le_log (by positivity) h2
    _ = (e : ℝ) * log 3 := by rw [log_pow]
    _ ≤ (e : ℝ) * (α * log (p : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) e, h1]
    _ = α * (e : ℝ) * log (p : ℝ) := by ring

private lemma factor_bound_mid {p Q : ℕ} (hp : 2 ≤ p) (hQ : 2 ≤ Q)
    (hlo : (Q : ℝ).sqrt ≤ (p : ℝ)) (hhi : p < Q) (e : ℕ) :
    let α : ℝ := log 3 / log (Q : ℝ)
    log ((2 * e + 1 : ℕ) : ℝ) ≤ α * (e : ℝ) * log (p : ℝ) + (log 3 - α * log (p : ℝ)) := by
  intro α
  have hQpos : (0 : ℝ) < log (Q : ℝ) := log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hαpos : 0 < α := div_pos (by linarith [log_three_lo]) hQpos
  have hlogp_lt : log (p : ℝ) < log (Q : ℝ) := log_lt_log hppos (by exact_mod_cast hhi)
  have hlogp_ge : log (Q : ℝ) / 2 ≤ log (p : ℝ) := by
    have hsq : log ((Q : ℝ).sqrt) ≤ log (p : ℝ) :=
      log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q by omega))) hlo
    rwa [log_sqrt (by exact_mod_cast (Nat.zero_le Q))] at hsq
  have hαp_ge : log 3 / 2 ≤ α * log (p : ℝ) := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    have : log 3 / 2 * log (Q : ℝ) = log 3 * (log (Q : ℝ) / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogp_ge (by linarith [log_three_lo])
  have hαp_lt : α * log (p : ℝ) < log 3 := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hQpos]
    exact mul_lt_mul_of_pos_left hlogp_lt (by linarith [log_three_lo])
  rcases e with _ | e
  · simp only [zero_add, Nat.cast_one, log_one, Nat.cast_zero, mul_zero, zero_mul]
    linarith
  · -- For e + 1 ≥ 1: show 2*(e+1)+1 ≤ 3 * (5/3)^e ≤ 3 * exp(e * α * log p)
    have hexp_ge : (5 / 3 : ℝ) ≤ exp (α * log (p : ℝ)) := by
      have h3 : (5 / 3 : ℝ) ^ 2 ≤ 3 := by norm_num
      have hsq : (5 / 3 : ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr h3
      have hsqrt_eq : Real.sqrt 3 = exp (log 3 / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring_nf
      rw [hsqrt_eq] at hsq
      exact hsq.trans (exp_le_exp.mpr hαp_ge)
    have hnat : ∀ n : ℕ, ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * (5 / 3 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hstep : ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) ≤ (5 / 3 : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        rw [pow_succ']
        nlinarith [ih]
    have hle : ((2 * (e + 1) + 1 : ℕ) : ℝ) ≤ 3 * exp ((e : ℝ) * (α * log (p : ℝ))) := by
      calc ((2 * (e + 1) + 1 : ℕ) : ℝ)
        _ ≤ 3 * (5 / 3 : ℝ) ^ e := hnat e
        _ ≤ 3 * (exp (α * log (p : ℝ))) ^ e := by
            gcongr
        _ = 3 * exp ((e : ℝ) * (α * log (p : ℝ))) := by rw [← exp_nat_mul]
    have hlog := log_le_log (by positivity) hle
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hlog
    push_cast at hlog ⊢
    linarith

private lemma factor_bound_low {p Q : ℕ} (hp : 2 ≤ p) (hQ : 2 ≤ Q)
    (hlt : (p : ℝ) < (Q : ℝ).sqrt) (e : ℕ) :
    let α : ℝ := log 3 / log (Q : ℝ)
    log ((2 * e + 1 : ℕ) : ℝ) ≤ α * (e : ℝ) * log (p : ℝ) + log (1 / (α * log (p : ℝ))) := by
  intro α
  have hQpos : (0 : ℝ) < log (Q : ℝ) := log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : (0 : ℝ) < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
  have hαpos : 0 < α := div_pos (by linarith [log_three_lo]) hQpos
  have hcpos : 0 < α * log (p : ℝ) := mul_pos hαpos hlogp_pos
  have hlogp_lt : log (p : ℝ) < log (Q : ℝ) / 2 := by
    have hsq : log (p : ℝ) < log ((Q : ℝ).sqrt) := log_lt_log hppos hlt
    rwa [log_sqrt (by exact_mod_cast (Nat.zero_le Q))] at hsq
  have hc_le : α * log (p : ℝ) ≤ 0.55 := by
    have h1 : α * log (p : ℝ) < log 3 / 2 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hQpos]
      have : log 3 / 2 * log (Q : ℝ) = log 3 * (log (Q : ℝ) / 2) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hlogp_lt (by linarith [log_three_lo])
    linarith [log_three_hi]
  have hmain := exp_bound_low hcpos hc_le (e : ℝ)
  have hle : ((2 * e + 1 : ℕ) : ℝ) ≤ (1 / (α * log (p : ℝ))) * exp ((α * log (p : ℝ)) * (e : ℝ)) := by
    have hpos_exp := exp_pos ((α * log (p : ℝ)) * (e : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hmain hpos_exp.le
    have hsimp : (2 * (e : ℝ) + 1) * exp (-(α * log (p : ℝ)) * (e : ℝ)) *
        exp ((α * log (p : ℝ)) * (e : ℝ)) = 2 * (e : ℝ) + 1 := by
      rw [mul_assoc, ← exp_add]
      have : -(α * log (p : ℝ)) * (e : ℝ) + α * log (p : ℝ) * (e : ℝ) = 0 := by ring
      rw [this, exp_zero, mul_one]
    rw [hsimp] at hmul
    exact_mod_cast hmul
  have hlog := log_le_log (by positivity) hle
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
  linarith

/-! ### Section 2: Master divisor-count bound and telescoping C/A bound -/

theorem log_tau_sq_master (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (hle : k * k ≤ P_seq (2 * m + 2)) :
    let Q := nthP m
    let α : ℝ := log 3 / log (Q : ℝ)
    2 * log (((k * k).divisors.card : ℕ) : ℝ) ≤
      2 * (m : ℝ) * log 3 +
      α * ((∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) -
           (∑ j ∈ range m, log (nthP j : ℝ))) +
      ∑ j ∈ (range m).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt),
        (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) := by
  intro Q α
  have hQ2 : 2 ≤ Q := (nthP_prime m).two_le
  have hQpos : (0 : ℝ) < log (Q : ℝ) := log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hαpos : 0 < α := div_pos (by linarith [log_three_lo]) hQpos
  have hkk_ne : k * k ≠ 0 := Nat.mul_ne_zero hk.ne' hk.ne'
  have hcard : ((k * k).divisors.card : ℝ) =
      ∏ p ∈ k.primeFactors, ((2 * k.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hkk_ne]
    have hpf : (k * k).primeFactors = k.primeFactors := by
      rw [← sq, Nat.primeFactors_pow k (by decide)]
    rw [hpf, Nat.cast_prod]
    refine prod_congr rfl fun p _ => ?_
    rw [Nat.factorization_mul hk.ne' hk.ne', Finsupp.add_apply]
    push_cast; ring
  have hlog_tau : log (((k * k).divisors.card : ℕ) : ℝ) =
      ∑ p ∈ k.primeFactors, log ((2 * k.factorization p + 1 : ℕ) : ℝ) := by
    rw [hcard, log_prod (fun p _ => by positivity)]
  have hlog_k : log (k : ℝ) = ∑ p ∈ k.primeFactors, (k.factorization p : ℝ) * log (p : ℝ) := by
    have hfact := Nat.prod_primeFactors_pow_factorization hk.ne'
    have hcast : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) ^ (k.factorization p) := by
      conv_lhs => rw [hfact]
      rw [Nat.cast_prod]
      exact prod_congr rfl fun p _ => Nat.cast_pow p _
    rw [hcast, log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    exact sum_congr rfl fun p _ => log_pow (p : ℝ) (k.factorization p)
  -- Per-prime excess function
  let M (p : ℕ) : ℝ :=
    if p < Q then
      if (p : ℝ) < (Q : ℝ).sqrt then log (1 / (α * log (p : ℝ)))
      else log 3 - α * log (p : ℝ)
    else 0
  have hM_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ M p := by
    intro p hp
    dsimp only [M]
    split_ifs with h1 h2
    · -- p < sqrt(Q) => α * log p < log 3 / 2 < 1 => 1 / (α * log p) > 1
      have hlogp_pos : (0 : ℝ) < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
      have hlogp_lt : log (p : ℝ) < log (Q : ℝ) / 2 := by
        have hsq : log (p : ℝ) < log ((Q : ℝ).sqrt) := log_lt_log (by exact_mod_cast hp.pos) h2
        rwa [log_sqrt (by exact_mod_cast (Nat.zero_le Q))] at hsq
      have hc_lt : α * log (p : ℝ) < 1 := by
        have : α * log (p : ℝ) < log 3 / 2 := by
          dsimp only [α]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hQpos]
          have : log 3 / 2 * log (Q : ℝ) = log 3 * (log (Q : ℝ) / 2) := by ring
          rw [this]
          exact mul_lt_mul_of_pos_left hlogp_lt (by linarith [log_three_lo])
        linarith [log_three_hi]
      exact log_nonneg ((one_le_div (mul_pos hαpos hlogp_pos)).mpr hc_lt.le)
    · have hlogp_lt : log (p : ℝ) < log (Q : ℝ) :=
        log_lt_log (by exact_mod_cast hp.pos) (by exact_mod_cast h1)
      have : α * log (p : ℝ) < log 3 := by
        dsimp only [α]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hQpos]
        exact mul_lt_mul_of_pos_left hlogp_lt (by linarith [log_three_lo])
      linarith
    · exact le_rfl
  have hper_prime : ∀ p ∈ k.primeFactors,
      log ((2 * k.factorization p + 1 : ℕ) : ℝ) ≤
        α * (k.factorization p : ℝ) * log (p : ℝ) + M p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    dsimp only [M]
    split_ifs with h1 h2
    · exact factor_bound_low hpr.two_le hQ2 h2 (k.factorization p)
    · exact factor_bound_mid hpr.two_le hQ2 (not_lt.mp h2) h1 (k.factorization p)
    · rw [add_zero]
      exact factor_bound_ge hpr.two_le hQ2 (not_lt.mp h1) (k.factorization p)
  have hsum_pf : log (((k * k).divisors.card : ℕ) : ℝ) ≤
      α * log (k : ℝ) + ∑ p ∈ k.primeFactors, M p := by
    rw [hlog_tau, hlog_k, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have := hper_prime p hp
    linarith
  -- Extend sum of M p from k.primeFactors to {nthP j | j < m}
  have hsum_M : ∑ p ∈ k.primeFactors, M p ≤ ∑ j ∈ range m, M (nthP j) := by
    let S := (range m).image nthP
    have hsub : k.primeFactors.filter (· < Q) ⊆ S := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      rw [mem_image]
      refine ⟨Nat.count Nat.Prime p, mem_range.mpr ?_, Nat.nth_count hpr⟩
      have hcnt : Nat.count Nat.Prime p < Nat.count Nat.Prime Q :=
        Nat.count_strict_mono hpr hlt
      have hQcnt : Nat.count Nat.Prime Q = m := Nat.primeCounting'_nth_eq m
      omega
    have hsplit : ∑ p ∈ k.primeFactors, M p = ∑ p ∈ k.primeFactors.filter (· < Q), M p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [M]
      split_ifs <;> rfl
    rw [hsplit]
    calc ∑ p ∈ k.primeFactors.filter (· < Q), M p
      _ ≤ ∑ p ∈ S, M p := by
          refine sum_le_sum_of_subset_of_nonneg hsub fun p hpS _ => ?_
          obtain ⟨j, _, rfl⟩ := mem_image.mp hpS
          exact hM_nonneg _ (nthP_prime j)
      _ = ∑ j ∈ range m, M (nthP j) :=
          sum_image (fun a _ b _ h => nthP_strictMono.injective h)
  -- Bound 2 * log k = log (k*k) ≤ log P_{2m+2}
  have hlog_kk : 2 * log (k : ℝ) ≤ ∑ j ∈ range (2 * m + 2), log (nthP j : ℝ) := by
    have h1 : log ((k * k : ℕ) : ℝ) ≤ log ((P_seq (2 * m + 2) : ℕ) : ℝ) :=
      log_le_log (by exact_mod_cast Nat.mul_pos hk hk) (by exact_mod_cast hle)
    have h2 : log ((k * k : ℕ) : ℝ) = 2 * log (k : ℝ) := by
      push_cast; rw [log_mul (by positivity) (by positivity)]; ring
    have h3 : log ((P_seq (2 * m + 2) : ℕ) : ℝ) = ∑ j ∈ range (2 * m + 2), log (nthP j : ℝ) := by
      unfold P_seq
      rw [Nat.cast_prod, log_prod (fun j _ => by exact_mod_cast (nthP_pos j).ne')]
    linarith
  -- Split ∑_{j < 2m+2} = ∑_{j < m} + ∑_{j ∈ Ico m (2m+2)}
  have hP_split : ∑ j ∈ range (2 * m + 2), log (nthP j : ℝ) =
      (∑ j ∈ range m, log (nthP j : ℝ)) + (∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) := by
    rw [← sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 2)]
  -- Rewrite 2 * ∑_{j < m} M (nthP j)
  have hM_rewrite : 2 * ∑ j ∈ range m, M (nthP j) =
      2 * (m : ℝ) * log 3 - 2 * α * (∑ j ∈ range m, log (nthP j : ℝ)) +
      ∑ j ∈ (range m).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt),
        (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) := by
    have hlt_Q : ∀ j ∈ range m, nthP j < Q := fun j hj => nthP_strictMono (mem_range.mp hj)
    have hterm : ∀ j ∈ range m,
        2 * M (nthP j) = (2 * log 3 - 2 * α * log (nthP j : ℝ)) +
          if (nthP j : ℝ) < (Q : ℝ).sqrt then
            2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)
          else 0 := by
      intro j hj
      dsimp only [M]
      rw [if_pos (hlt_Q j hj)]
      split_ifs <;> ring
    rw [mul_sum, sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, ← mul_sum, ← sum_filter]
    ring
  calc 2 * log (((k * k).divisors.card : ℕ) : ℝ)
    _ ≤ α * (2 * log (k : ℝ)) + 2 * ∑ j ∈ range m, M (nthP j) := by linarith [hsum_pf, hsum_M]
    _ ≤ α * (∑ j ∈ range (2 * m + 2), log (nthP j : ℝ)) + 2 * ∑ j ∈ range m, M (nthP j) := by
        nlinarith [hαpos, hlog_kk]
    _ = _ := by rw [hP_split, hM_rewrite]; ring

theorem six_mul_C_le (m : ℕ) (hm : 4 ≤ m) :
    6 * C_seq m ≤ A_seq m * nthP (2 * m - 1) := by
  have h3 : nthP 3 = 7 := by
    have h := Nat.nth_count (by decide : Nat.Prime 7)
    have hc : Nat.count Nat.Prime 7 = 3 := by decide
    rwa [hc] at h
  have h4 : nthP 4 = 11 := by
    have h := Nat.nth_count (by decide : Nat.Prime 11)
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rwa [hc] at h
  have h5 : nthP 5 = 13 := by
    have h := Nat.nth_count (by decide : Nat.Prime 13)
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rwa [hc] at h
  have h6 : nthP 6 = 17 := by
    have h := Nat.nth_count (by decide : Nat.Prime 17)
    have hc : Nat.count Nat.Prime 17 = 6 := by decide
    rwa [hc] at h
  -- Split C_seq m = (p_1*p_3*p_5) * (∏_{i ∈ Ico 3 (m-1)} p_{2i+1}) * p_{2m-1}
  -- and A_seq m = (p_0*p_2*p_4*p_6) * (∏_{i ∈ Ico 3 (m-1)} p_{2i+2})
  have hC_eq : C_seq m =
      (nthP 1 * nthP 3 * nthP 5) * (∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 1)) * nthP (2 * m - 1) := by
    unfold C_seq
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, prod_range_succ]
    rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : 3 ≤ m - 1)]
    simp [prod_range_succ, mul_assoc]
  have hA_eq : A_seq m =
      (nthP 0 * nthP 2 * nthP 4 * nthP 6) * (∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 2)) := by
    unfold A_seq
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : 4 ≤ m)]
    have hshift : ∏ i ∈ Ico 4 m, nthP (2 * i) = ∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 2) := by
      refine prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico] at hi ⊢; omega
      · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
      · intro j hj; simp only [mem_Ico] at hj
        exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; simp only [mem_Ico] at hi
        congr 1; omega
    rw [hshift]
    simp [prod_range_succ, mul_assoc]
  have hmid : ∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 1) ≤ ∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 2) :=
    prod_le_prod' fun i _ => nthP_strictMono.monotone (by omega)
  have hconst : 6 * (nthP 1 * nthP 3 * nthP 5) ≤ nthP 0 * nthP 2 * nthP 4 * nthP 6 := by
    rw [nthP_zero, nthP_one, nthP_two, h3, h4, h5, h6]; decide
  rw [hC_eq, hA_eq]
  calc 6 * ((nthP 1 * nthP 3 * nthP 5) * (∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 1)) * nthP (2 * m - 1))
    _ = (6 * (nthP 1 * nthP 3 * nthP 5)) * (∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 1)) * nthP (2 * m - 1) := by ring
    _ ≤ (nthP 0 * nthP 2 * nthP 4 * nthP 6) * (∏ i ∈ Ico 3 (m - 1), nthP (2 * i + 2)) * nthP (2 * m - 1) := by
        gcongr

private lemma log_A_le_two_mul_top (m : ℕ) (hm : 1 ≤ m) :
    (Nat.log 2 (A_seq m) : ℝ) ≤ 2 * (nthP (2 * m + 1) : ℝ) := by
  have hA_le_P : A_seq m ≤ P_seq (2 * m + 2) := by
    calc A_seq m
      _ ≤ A_seq m * C_seq m := Nat.le_mul_of_pos_right _ (C_pos m)
      _ = P_seq (2 * m) := A_mul_C_eq_P m
      _ ≤ P_seq (2 * m + 2) := P_strictMono.monotone (by omega)
  have hP_eq : P_seq (2 * m + 2) = primorial (nthP (2 * m + 1)) :=
    (primorial_nthP (2 * m + 2) (by omega)).symm
  have hA_le_4 : A_seq m ≤ 4 ^ (nthP (2 * m + 1)) := by
    calc A_seq m ≤ P_seq (2 * m + 2) := hA_le_P
      _ = primorial (nthP (2 * m + 1)) := hP_eq
      _ ≤ 4 ^ (nthP (2 * m + 1)) := primorial_le_four_pow _
  have hpow : 2 ^ Nat.log 2 (A_seq m) ≤ 2 ^ (2 * nthP (2 * m + 1)) := by
    calc 2 ^ Nat.log 2 (A_seq m)
      _ ≤ A_seq m := Nat.pow_log_le_self 2 (A_pos m).ne'
      _ ≤ 4 ^ nthP (2 * m + 1) := hA_le_4
      _ = 2 ^ (2 * nthP (2 * m + 1)) := by rw [pow_mul]; rfl
  have hnat : Nat.log 2 (A_seq m) ≤ 2 * nthP (2 * m + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact_mod_cast hnat


private lemma nthP_10_eq : nthP 10 = 31 := by
  have h := Nat.nth_count (by decide : Nat.Prime 31)
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  rwa [hc] at h

private lemma nthP_40_ge : 179 ≤ nthP 40 := by
  let S : Finset ℕ :=
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
     73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173}
  have hScard : S.card = 40 := by decide
  have hsieve : ∀ i : Fin 18, ∀ j : Fin 10,
      let n := 10 * i.1 + j.1
      n < 179 → 2 ≤ n → n % 2 ≠ 0 → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 7 ≠ 0 →
      n % 11 ≠ 0 → n % 13 ≠ 0 → n ∈ S := by decide
  have hmemS : ∀ p : ℕ, p.Prime → p < 179 → p ∈ S := by
    intro p hp hlt
    by_cases h2 : p = 2; · subst h2; decide
    by_cases h3 : p = 3; · subst h3; decide
    by_cases h5 : p = 5; · subst h5; decide
    by_cases h7 : p = 7; · subst h7; decide
    by_cases h11 : p = 11; · subst h11; decide
    by_cases h13 : p = 13; · subst h13; decide
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne hd
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hd)).symm
    have h := hsieve ⟨p / 10, by omega⟩ ⟨p % 10, by omega⟩
    have hpeq : 10 * (p / 10) + p % 10 = p := by omega
    rw [hpeq] at h
    exact h hlt hp.two_le (hnd 2 (by decide) h2) (hnd 3 (by decide) h3)
      (hnd 5 (by decide) h5) (hnd 7 (by decide) h7) (hnd 11 (by decide) h11) (hnd 13 (by decide) h13)
  by_contra hlt
  push Not at hlt
  have hsub : (range 41).image nthP ⊆ S := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact hmemS (nthP j) (nthP_prime j) (lt_of_le_of_lt (nthP_strictMono.monotone (by have := mem_range.mp hj; omega)) hlt)
  have hcard : 41 ≤ S.card := by
    calc 41 = (range 41).card := (card_range 41).symm
      _ = ((range 41).image nthP).card := (card_image_of_injective _ nthP_strictMono.injective).symm
      _ ≤ S.card := card_le_card hsub
  omega

private abbrev PrimeSandwich : Prop := ∀ j : ℕ, 25 ≤ j → j ≤ 6001 →
  1.05 * ((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ) ≤ (nthP j : ℝ) ∧
  (nthP j : ℝ) ≤ 1.25 * ((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ)

/-! ### Section 4: Small tau fallback (valid for all m ≥ 111) -/

private lemma small_tau_case (k m : ℕ) (hm : 111 ≤ m)
    (htau : (k * k).divisors.card < 1000)
    (hy : (nthP (2 * m + 1) : ℝ) ≤ 7 * (m : ℝ) * log (3 * (m : ℝ))) :
    16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m := by
  have hC := six_mul_C_le m (by omega)
  have hLA := log_A_le_two_mul_top m (by omega)
  have htop_le : nthP (2 * m - 1) ≤ nthP (2 * m + 1) := nthP_strictMono.monotone (by omega)
  -- It suffices to show 16 * (2*y + 1)^2 * y * 1000^2 ≤ 6 * 16^m
  suffices hreal :
      (16 : ℝ) * ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ^ 2 * (nthP (2 * m - 1) : ℝ) *
        (((k * k).divisors.card + 1 : ℕ) : ℝ) ^ 2 ≤ 6 * (16 : ℝ) ^ m by
    have hnat : 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (6 * C_seq m) * ((k * k).divisors.card + 1) ^ 2 ≤
        A_seq m * (6 * 16 ^ m) := by
      have h1 : 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (6 * C_seq m) * ((k * k).divisors.card + 1) ^ 2 ≤
          16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (A_seq m * nthP (2 * m - 1)) * ((k * k).divisors.card + 1) ^ 2 := by
        gcongr
      have h2 : 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * nthP (2 * m - 1) * ((k * k).divisors.card + 1) ^ 2 ≤
          6 * 16 ^ m := by exact_mod_cast hreal
      calc 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (6 * C_seq m) * ((k * k).divisors.card + 1) ^ 2
        _ ≤ A_seq m * (16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * nthP (2 * m - 1) * ((k * k).divisors.card + 1) ^ 2) := by
            linarith [h1]
        _ ≤ A_seq m * (6 * 16 ^ m) := Nat.mul_le_mul_left _ h2
    have h6 : 6 * (16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2) ≤
        6 * (A_seq m * 16 ^ m) := by linarith [hnat]
    exact Nat.le_of_mul_le_mul_left h6 (by decide)
  have hm_r : (111 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hy_pos : (0 : ℝ) < (nthP (2 * m + 1) : ℝ) := by exact_mod_cast nthP_pos _
  -- Bound log(3*m) ≤ 3*m / 100 (crude) -> y ≤ m^2! Wait: even simpler, log(3*m) ≤ 3*m => y ≤ 21 * m^2!
  have hlog3m : log (3 * (m : ℝ)) ≤ 3 * (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * (m : ℝ) by linarith)]
  have hy_poly : (nthP (2 * m + 1) : ℝ) ≤ 21 * (m : ℝ) ^ 2 := by
    calc (nthP (2 * m + 1) : ℝ) ≤ 7 * (m : ℝ) * log (3 * (m : ℝ)) := hy
      _ ≤ 7 * (m : ℝ) * (3 * (m : ℝ)) := by nlinarith
      _ = 21 * (m : ℝ) ^ 2 := by ring
  have hLA_poly : ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ≤ 43 * (m : ℝ) ^ 2 := by
    push_cast; nlinarith [hLA, hy_poly]
  have htop_poly : (nthP (2 * m - 1) : ℝ) ≤ 21 * (m : ℝ) ^ 2 := by
    exact (by exact_mod_cast htop_le : (nthP (2 * m - 1) : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_poly
  have htau_r : (((k * k).divisors.card + 1 : ℕ) : ℝ) ≤ 1000 := by
    exact_mod_cast htau
  -- LHS ≤ 16 * (43 m^2)^2 * (21 m^2) * 1000^2 = 621264000000 * m^6
  -- Show 621264000000 * m^6 ≤ 6 * 16^m for m ≥ 111
  have hpow16 : (103544000000 : ℝ) * (m : ℝ) ^ 6 ≤ (16 : ℝ) ^ m := by
    have hnat : ∀ n : ℕ, 111 ≤ n → 103544000000 * n ^ 6 ≤ 16 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ r hr ih =>
        rw [pow_succ]
        have hstep : (r + 1) ^ 6 ≤ 16 * r ^ 6 := by
          have : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
          have h3 : (r + 1) ^ 6 ≤ 8 * r ^ 6 := by
            calc (r + 1) ^ 6 = ((r + 1) ^ 2) ^ 3 := by ring
              _ ≤ (2 * r ^ 2) ^ 3 := Nat.pow_le_pow_left this 3
              _ = 8 * r ^ 6 := by ring
          omega
        calc 103544000000 * (r + 1) ^ 6
          _ ≤ 103544000000 * (16 * r ^ 6) := Nat.mul_le_mul_left _ hstep
          _ = 16 * (103544000000 * r ^ 6) := by ring
          _ ≤ 16 * 16 ^ r := Nat.mul_le_mul_left 16 ih
          _ = 16 ^ r * 16 := by ring
    exact_mod_cast hnat m hm
  have h1 : (16 : ℝ) * ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ^ 2 * (nthP (2 * m - 1) : ℝ) *
      (((k * k).divisors.card + 1 : ℕ) : ℝ) ^ 2 ≤
      16 * (43 * (m : ℝ) ^ 2) ^ 2 * (21 * (m : ℝ) ^ 2) * 1000 ^ 2 := by
    gcongr
  nlinarith [h1, hpow16]

/-! ### Section 6: Shared combinatorial helpers for Cases B and A -/

private lemma sum_log_ratio_le (m : ℕ) :
    ∑ j ∈ range m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) * log 2 := by
  have hden_all : ∀ n : ℕ, ∏ j ∈ range n, (j + 1) = n.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ r ih => rw [prod_range_succ, ih, Nat.factorial_succ]; ring
  have hnum_mul : (∏ j ∈ range m, (j + m + 1)) * m.factorial = (2 * m).factorial := by
    have hsplit := Finset.prod_range_mul_prod_Ico (fun j => j + 1) (by omega : m ≤ 2 * m)
    have hshift : ∏ j ∈ Ico m (2 * m), (j + 1) = ∏ j ∈ range m, (j + m + 1) := by
      rw [Finset.prod_Ico_eq_prod_range, show 2 * m - m = m by omega]
      refine prod_congr rfl fun j _ => by omega
    rw [hden_all m, hden_all (2 * m), hshift, Nat.mul_comm] at hsplit
    exact hsplit
  have hnum : ∏ j ∈ range m, (j + m + 1) = Nat.choose (2 * m) m * m.factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hch
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (hnum_mul.trans hch.symm)
  have hprod : (∏ j ∈ range m, (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) =
      ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib]
    have hcast_num : (∏ j ∈ range m, ((j + m + 1 : ℕ) : ℝ)) =
        ((Nat.choose (2 * m) m : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [← Nat.cast_prod, hnum, Nat.cast_mul]
    have hcast_den : (∏ j ∈ range m, ((j + 1 : ℕ) : ℝ)) = (m.factorial : ℝ) := by
      rw [← Nat.cast_prod, hden_all m]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [hcast_num, hcast_den, mul_div_cancel_right₀ _ hfac_ne]
  have hsum : ∑ j ∈ range m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      log ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    rw [← hprod, log_prod (fun j _ => by positivity)]
  have hch_le : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
    calc Nat.choose (2 * m) m
      _ ≤ ∑ k ∈ range (2 * m + 1), Nat.choose (2 * m) k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
  rw [hsum]
  have h1 := log_le_log (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m))
    (by exact_mod_cast hch_le : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m))
  rw [log_pow] at h1
  push_cast at h1; linarith

private lemma log_div_le_of_mul_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : log (a / b) ≤ log (c / d) :=
  log_le_log (div_pos ha hb) ((div_le_div_iff₀ hb hd).mpr (by linarith))

-- Common reduction from log inequality (using 6*C ≤ A*p_{2m-1} and tau ≥ 1000) to H3 target
private lemma target_of_log_bound (k m : ℕ) (hm : 4 ≤ m) (htau : 1000 ≤ (k * k).divisors.card)
    (h : 1.0 + 2 * log (2 * (nthP (2 * m + 1) : ℝ) + 1) + log (nthP (2 * m + 1) : ℝ) + 0.01 +
         2 * log (((k * k).divisors.card : ℕ) : ℝ) ≤ 2 * (m : ℝ) * 1.3862) :
    16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m := by
  have hC := six_mul_C_le m hm
  have hLA := log_A_le_two_mul_top m (by omega)
  have htop_le : nthP (2 * m - 1) ≤ nthP (2 * m + 1) := nthP_strictMono.monotone (by omega)
  suffices hreal :
      (16 : ℝ) * ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ^ 2 * (nthP (2 * m - 1) : ℝ) *
        (((k * k).divisors.card + 1 : ℕ) : ℝ) ^ 2 ≤ 6 * (16 : ℝ) ^ m by
    have hnat : 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * nthP (2 * m - 1) * ((k * k).divisors.card + 1) ^ 2 ≤
        6 * 16 ^ m := by exact_mod_cast hreal
    have hmul : 6 * (16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2) ≤
        6 * (A_seq m * 16 ^ m) := by
      calc 6 * (16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2)
        _ = 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (6 * C_seq m) * ((k * k).divisors.card + 1) ^ 2 := by ring
        _ ≤ 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * (A_seq m * nthP (2 * m - 1)) * ((k * k).divisors.card + 1) ^ 2 := by gcongr
        _ = A_seq m * (16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * nthP (2 * m - 1) * ((k * k).divisors.card + 1) ^ 2) := by ring
        _ ≤ A_seq m * (6 * 16 ^ m) := Nat.mul_le_mul_left _ hnat
        _ = 6 * (A_seq m * 16 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have hlog16_6 : log (16 / 6 : ℝ) ≤ 1.0 := by
    have h1 : (16 / 6 : ℝ) < exp 1 := by
      have he := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at he
      norm_num at he; linarith
    have h2 := log_lt_log (by norm_num) h1
    rw [log_exp] at h2; linarith
  have htau_bump : 2 * log (((k * k).divisors.card + 1 : ℕ) : ℝ) ≤
      2 * log (((k * k).divisors.card : ℕ) : ℝ) + 0.01 := by
    have htpos : (0 : ℝ) < ((k * k).divisors.card : ℝ) := by exact_mod_cast (show 0 < (k * k).divisors.card by omega)
    have hratio : (((k * k).divisors.card + 1 : ℕ) : ℝ) / ((k * k).divisors.card : ℝ) ≤ 1001 / 1000 := by
      rw [div_le_div_iff₀ htpos (by norm_num)]
      have : (1000 : ℝ) ≤ ((k * k).divisors.card : ℝ) := by exact_mod_cast htau
      push_cast; linarith
    have hlog_r : log ((((k * k).divisors.card + 1 : ℕ) : ℝ) / ((k * k).divisors.card : ℝ)) ≤ 1 / 1000 := by
      calc log ((((k * k).divisors.card + 1 : ℕ) : ℝ) / ((k * k).divisors.card : ℝ))
        _ ≤ log (1001 / 1000) := log_le_log (by positivity) hratio
        _ ≤ 1001 / 1000 - 1 := log_le_sub_one_of_pos (by norm_num)
        _ = 1 / 1000 := by norm_num
    rw [log_div (by positivity) htpos.ne'] at hlog_r; linarith
  have hLA_log : log ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ≤ log (2 * (nthP (2 * m + 1) : ℝ) + 1) := by
    refine log_le_log (by positivity) ?_; push_cast; linarith
  have htop_log : log (nthP (2 * m - 1) : ℝ) ≤ log (nthP (2 * m + 1) : ℝ) :=
    log_le_log (by exact_mod_cast nthP_pos _) (by exact_mod_cast htop_le)
  have hm_log16 : 2 * (m : ℝ) * 1.3862 ≤ (m : ℝ) * log 16 := by
    have : log (16 : ℝ) = 2 * log 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, log_pow]; ring
    rw [this]; nlinarith [log_four_lo, Nat.cast_nonneg (α := ℝ) m]
  have hLHS_pos : (0 : ℝ) < (16 / 6 : ℝ) * ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ^ 2 *
      (nthP (2 * m - 1) : ℝ) * (((k * k).divisors.card + 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < (nthP (2 * m - 1) : ℝ) := by exact_mod_cast nthP_pos _
    positivity
  have hlog_full : log ((16 / 6 : ℝ) * ((Nat.log 2 (A_seq m) + 1 : ℕ) : ℝ) ^ 2 *
      (nthP (2 * m - 1) : ℝ) * (((k * k).divisors.card + 1 : ℕ) : ℝ) ^ 2) ≤ log ((16 : ℝ) ^ m) := by
    have h1 : (0 : ℝ) < (nthP (2 * m - 1) : ℝ) := by exact_mod_cast nthP_pos _
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    simp only [Nat.cast_ofNat]
    linarith
  have hdiv := (log_le_log_iff hLHS_pos (by positivity)).mp hlog_full
  linarith

-- Helper to bound low-prime excess sum in Cases A & B given Q_ub ≥ 3000 and K_sq ≥ 10
private lemma excess_low_bound (m K_sq : ℕ) (Q_ub : ℝ) (hQ_ge : 30 ≤ nthP m)
    (hQ_le : (nthP m : ℝ) ≤ Q_ub) (hQub_ge : 3000 ≤ Q_ub)
    (hK : ∀ j < m, (nthP j : ℝ) < (nthP m : ℝ).sqrt → j < K_sq)
    (_hK_ge : 10 ≤ K_sq) :
    let Q := nthP m
    let α : ℝ := log 3 / log (Q : ℝ)
    ∑ j ∈ (range m).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt),
      (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) ≤
    10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) +
    ((K_sq - 10 : ℕ) : ℝ) * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) := by
  intro Q α
  have hlogQ_pos : (0 : ℝ) < log (Q : ℝ) := log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hlogQ_le : log (Q : ℝ) ≤ log Q_ub := log_le_log (by exact_mod_cast nthP_pos m) hQ_le
  have hlogQub_gt : (7.9 : ℝ) < log Q_ub := by
    have hpow : ((2 : ℝ) ^ 23) < (3000 : ℝ) ^ 2 := by norm_num
    have hl := log_lt_log (by positivity) hpow
    rw [log_pow, log_pow] at hl
    simp only [Nat.cast_ofNat] at hl
    have h3000 : log (3000 : ℝ) ≤ log Q_ub := log_le_log (by norm_num) hQub_ge
    linarith [hl, log_two_lo, h3000]
  have hpt_base : ∀ j, (nthP j : ℝ) < (Q : ℝ).sqrt →
      2 * α * log (nthP j : ℝ) - 2 * log 3 ≤ -1.0985 := by
    intro j hj
    have hlogp_lt : log (nthP j : ℝ) < log (Q : ℝ) / 2 := by
      have hsq := log_lt_log (by exact_mod_cast nthP_pos j) hj
      rwa [log_sqrt (by exact_mod_cast (Nat.zero_le Q))] at hsq
    have hαp : α * log (nthP j : ℝ) < log 3 / 2 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hlogQ_pos]
      have : log 3 / 2 * log (Q : ℝ) = log 3 * (log (Q : ℝ) / 2) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hlogp_lt (by linarith [log_three_lo])
    linarith [log_three_lo]
  have hinv_eq : ∀ j, 1 / (α * log (nthP j : ℝ)) = log (Q : ℝ) / (log 3 * log (nthP j : ℝ)) := by
    intro j; dsimp only [α]; field_simp
  set S := (range m).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt)
  set S1 := S.filter (· < 10)
  set S2 := S.filter (fun j => ¬ j < 10)
  have hsplit : S = S1 ∪ S2 := (filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint S1 S2 := disjoint_filter_filter_not S S _
  rw [hsplit, sum_union hdisj]
  have h1 : ∑ j ∈ S1, (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) ≤
      10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) := by
    have hterm : ∀ j ∈ S1,
        2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ) ≤
          2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985 := by
      intro j hj
      have hjS := (mem_filter.mp hj).1
      have hlt := (mem_filter.mp hjS).2
      have hlogp_ge : (0.6931 : ℝ) < log (nthP j : ℝ) :=
        lt_of_lt_of_le (by linarith [log_two_lo] : (0.6931 : ℝ) < log 2)
          (log_le_log (by norm_num) (by exact_mod_cast (nthP_prime j).two_le))
      have hdiv : 1 / (α * log (nthP j : ℝ)) ≤ log Q_ub / (1.0985 * 0.6931) := by
        rw [hinv_eq]
        exact div_le_div₀ (by linarith) hlogQ_le (by positivity)
          (mul_le_mul (by linarith [log_three_lo]) hlogp_ge.le (by norm_num) (by linarith [log_three_lo]))
      have hlog := log_le_log (by rw [hinv_eq]; exact div_pos hlogQ_pos (mul_pos (by linarith [log_three_lo]) (by linarith))) hdiv
      linarith [hpt_base j hlt]
    have hcard : S1.card ≤ 10 := by
      have : S1 ⊆ range 10 := fun j hj => mem_range.mpr (mem_filter.mp hj).2
      exact (card_le_card this).trans (by simp)
    have hpos_val : 0 ≤ 2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985 := by
      have hgt : (2 : ℝ) < log Q_ub / (1.0985 * 0.6931) := by
        rw [lt_div_iff₀ (by norm_num)]; linarith
      have hl := log_lt_log (by norm_num) hgt
      linarith [log_two_lo]
    calc ∑ j ∈ S1, _ ≤ ∑ _j ∈ S1, (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) := sum_le_sum hterm
      _ = (S1.card : ℝ) * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 10 * _ := by gcongr; exact_mod_cast hcard
  have h2 : ∑ j ∈ S2, (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) ≤
      ((K_sq - 10 : ℕ) : ℝ) * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) := by
    have hterm : ∀ j ∈ S2,
        2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ) ≤
          2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985 := by
      intro j hj
      have hjS := (mem_filter.mp hj).1
      have hj10 : 10 ≤ j := not_lt.mp (mem_filter.mp hj).2
      have hlt := (mem_filter.mp hjS).2
      have hp30 : 30 ≤ nthP j := by
        have := nthP_strictMono.monotone hj10; rw [nthP_10_eq] at this; omega
      have hlogp_ge : (3.39 : ℝ) < log (nthP j : ℝ) :=
        lt_of_lt_of_le log_30_gt (log_le_log (by norm_num) (by exact_mod_cast hp30))
      have hdiv : 1 / (α * log (nthP j : ℝ)) ≤ log Q_ub / (1.0985 * 3.39) := by
        rw [hinv_eq]
        exact div_le_div₀ (by linarith) hlogQ_le (by positivity)
          (mul_le_mul (by linarith [log_three_lo]) hlogp_ge.le (by norm_num) (by linarith [log_three_lo]))
      have hlog := log_le_log (by rw [hinv_eq]; exact div_pos hlogQ_pos (mul_pos (by linarith [log_three_lo]) (by linarith))) hdiv
      linarith [hpt_base j hlt]
    have hcard : S2.card ≤ K_sq - 10 := by
      have : S2 ⊆ Ico 10 K_sq := by
        intro j hj
        have hjS := (mem_filter.mp hj).1
        have hlt_m := mem_range.mp (mem_filter.mp hjS).1
        exact mem_Ico.mpr ⟨not_lt.mp (mem_filter.mp hj).2, hK j hlt_m (mem_filter.mp hjS).2⟩
      exact (card_le_card this).trans (by simp)
    have hpos_val : 0 ≤ 2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985 := by
      have hgt : (2 : ℝ) < log Q_ub / (1.0985 * 3.39) := by
        rw [lt_div_iff₀ (by norm_num)]; linarith
      have hl := log_lt_log (by norm_num) hgt
      linarith [log_two_lo]
    calc ∑ j ∈ S2, _ ≤ ∑ _j ∈ S2, (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) := sum_le_sum hterm
      _ = (S2.card : ℝ) * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((K_sq - 10 : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos_val
  linarith

-- Utility: rational log bounds via powers of 2
private lemma log_lt_of_pow_lt {x : ℝ} {a b : ℕ} (hx : 0 < x) (hb : 0 < b) (h : x ^ b < 2 ^ a) :
    log x < ((a : ℝ) / (b : ℝ)) * log 2 := by
  have hl := log_lt_log (pow_pos hx b) h
  rw [log_pow, log_pow] at hl
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by exact_mod_cast hb)]
  linarith

private lemma log_gt_of_two_pow_lt {x : ℝ} {a b : ℕ} (_hx : 0 < x) (hb : 0 < b)
    (h : (2 : ℝ) ^ a < x ^ b) : ((a : ℝ) / (b : ℝ)) * log 2 < log x := by
  have hl := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at hl
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast hb)]
  linarith

/-! ### Section 7: Case B (500 ≤ m < 3000) -/

set_option maxHeartbeats 800000 in
private lemma caseB_interval (hsand : PrimeSandwich) (k m lo hi : ℕ) (hk : 0 < k) (hlo : lo ≤ m) (hhi : m < hi)
    (hlo500 : 500 ≤ lo) (hhi3000 : hi ≤ 3000)
    (hle : k * k ≤ P_seq (2 * m + 2)) (htau : 1000 ≤ (k * k).divisors.card)
    (Q_lb Q_ub y_ub c_hi c_lo α_ub : ℝ)
    (hQ_lb_pos : 1 < Q_lb) (hQ_ub_ge : 3000 ≤ Q_ub) (hy_ub_pos : 2 ≤ y_ub)
    (hQ_lb : Q_lb ≤ 1.05 * ((lo + 1 : ℕ) : ℝ) * log ((lo + 1 : ℕ) : ℝ))
    (hQ_ub : 1.25 * (hi : ℝ) * log (hi : ℝ) ≤ Q_ub)
    (hy_ub : 1.25 * ((2 * hi : ℕ) : ℝ) * log ((2 * hi : ℕ) : ℝ) ≤ y_ub)
    (hy_sq : Q_ub < 179 * 179)
    (hc_hi : log ((1.25 / 1.05) * (1 + log 9 / log ((lo / 4 : ℕ) : ℝ))) ≤ c_hi)
    (hc_lo : log ((1.25 / 1.05) * (log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ))) ≤ c_lo)
    (hc_ord : c_hi ≤ c_lo)
    (hα_ub : 1.0987 / log Q_lb ≤ α_ub)
    (hfinal :
      (2 * 1.0987 + α_ub * (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo)) * (lo : ℝ) +
      α_ub * (27 * log y_ub) +
      10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) +
      30 * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) +
      1.0 + 2 * log (2 * y_ub + 1) + log y_ub + 0.01 ≤ 2 * (lo : ℝ) * 1.3862)
    (hslope : 2 * 1.0987 + α_ub * (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) ≤ 2 * 1.3862) :
    16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m := by
  have hm_ge : 500 ≤ m := by omega
  have hm_lt : m < 3000 := by omega
  set Q := nthP m
  set α : ℝ := log 3 / log (Q : ℝ)
  have hQ_sand := hsand m (by omega) (by omega)
  have hy_sand := hsand (2 * m + 1) (by omega) (by omega)
  have hQ_ge_lb : Q_lb ≤ (Q : ℝ) := by
    have h1 : 1.05 * ((lo + 1 : ℕ) : ℝ) * log ((lo + 1 : ℕ) : ℝ) ≤
        1.05 * ((m + 1 : ℕ) : ℝ) * log ((m + 1 : ℕ) : ℝ) := by
      have hle_m : ((lo + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : lo + 1 ≤ m + 1)
      have hlog_le : log ((lo + 1 : ℕ) : ℝ) ≤ log ((m + 1 : ℕ) : ℝ) := log_le_log (by positivity) hle_m
      have hlog_nn : 0 ≤ log ((lo + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ lo + 1))
      nlinarith
    linarith [hQ_lb, h1, hQ_sand.1]
  have hQ_le_ub : (Q : ℝ) ≤ Q_ub := by
    have h1 : 1.25 * ((m + 1 : ℕ) : ℝ) * log ((m + 1 : ℕ) : ℝ) ≤
        1.25 * (hi : ℝ) * log (hi : ℝ) := by
      have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ hi)
      have hlog_le : log ((m + 1 : ℕ) : ℝ) ≤ log (hi : ℝ) := log_le_log (by positivity) hle_m
      have hlog_nn : 0 ≤ log ((m + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))
      nlinarith
    linarith [hQ_ub, h1, hQ_sand.2]
  have hy_le_ub : (nthP (2 * m + 1) : ℝ) ≤ y_ub := by
    have h1 : 1.25 * ((2 * m + 2 : ℕ) : ℝ) * log ((2 * m + 2 : ℕ) : ℝ) ≤
        1.25 * ((2 * hi : ℕ) : ℝ) * log ((2 * hi : ℕ) : ℝ) := by
      have hle_m : ((2 * m + 2 : ℕ) : ℝ) ≤ ((2 * hi : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * m + 2 ≤ 2 * hi)
      have hlog_le : log ((2 * m + 2 : ℕ) : ℝ) ≤ log ((2 * hi : ℕ) : ℝ) := log_le_log (by positivity) hle_m
      have hlog_nn : 0 ≤ log ((2 * m + 2 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m + 2))
      nlinarith
    have h2 : (nthP (2 * m + 1) : ℝ) ≤ 1.25 * ((2 * m + 2 : ℕ) : ℝ) * log ((2 * m + 2 : ℕ) : ℝ) := by
      simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using hy_sand.2
    linarith
  have hlogQ_pos : 0 < log Q_lb := log_pos hQ_lb_pos
  have hα_le : α ≤ α_ub := by
    have h1 : log Q_lb ≤ log (Q : ℝ) := log_le_log (by linarith) hQ_ge_lb
    have h2 : α ≤ 1.0987 / log Q_lb := by
      dsimp only [α]
      exact div_le_div₀ (by norm_num) (by linarith [log_three_hi]) hlogQ_pos h1
    linarith
  have hα_pos : 0 < α := div_pos (by linarith [log_three_lo]) (lt_of_lt_of_le hlogQ_pos (log_le_log (by linarith) hQ_ge_lb))
  -- Bound Delta = ∑_{j ∈ Ico m (2m+2)} log p_j - ∑_{j < m} log p_j
  have hDelta : (∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ)) ≤
      (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) + 27 * log y_ub := by
    have hsplit_hi : ∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ) =
        (∑ j ∈ range m, log (nthP (j + m) : ℝ)) + log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) := by
      have h1 : ∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ) =
          (∑ j ∈ Ico m (2 * m), log (nthP j : ℝ)) + (∑ j ∈ Ico (2 * m) (2 * m + 2), log (nthP j : ℝ)) := by
        rw [sum_Ico_consecutive _ (by omega : m ≤ 2 * m) (by omega : 2 * m ≤ 2 * m + 2)]
      have h2 : ∑ j ∈ Ico m (2 * m), log (nthP j : ℝ) = ∑ j ∈ range m, log (nthP (j + m) : ℝ) := by
        refine sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
        · intro t ht; simp only [mem_range] at ht
          exact ⟨t + m, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [mem_Ico] at hj; rw [Nat.sub_add_cancel hj.1]
      have h3 : ∑ j ∈ Ico (2 * m) (2 * m + 2), log (nthP j : ℝ) =
          log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, sum_Ico_succ_top (by omega : 2 * m ≤ 2 * m + 1),
          sum_Ico_succ_top (le_refl (2 * m)), Ico_self, sum_empty, zero_add]
      rw [h1, h2, h3]; ring
    rw [hsplit_hi]
    have hdiff : (∑ j ∈ range m, log (nthP (j + m) : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ)) =
        ∑ j ∈ range m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [log_div (by exact_mod_cast (nthP_pos _).ne') (by exact_mod_cast (nthP_pos _).ne')]
    -- Split range m into [0, 25), [25, m/4), [m/4, m)
    have h25 : 25 ≤ m / 4 := by omega
    have hm4 : m / 4 ≤ m := Nat.div_le_self m 4
    have hpart : ∑ j ∈ range m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) =
        (∑ j ∈ range 25, log ((nthP (j + m) : ℝ) / (nthP j : ℝ))) +
        (∑ j ∈ Ico 25 (m / 4), log ((nthP (j + m) : ℝ) / (nthP j : ℝ))) +
        (∑ j ∈ Ico (m / 4) m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ))) := by
      rw [← sum_range_add_sum_Ico _ hm4, ← sum_range_add_sum_Ico _ h25]
    -- Part 1: j < 25 -> each ≤ log y_ub
    have hp1 : ∑ j ∈ range 25, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤ 25 * log y_ub := by
      calc ∑ j ∈ range 25, log ((nthP (j + m) : ℝ) / (nthP j : ℝ))
        _ ≤ ∑ _j ∈ range 25, log y_ub := by
            refine sum_le_sum fun j hj => ?_
            have hle_y : (nthP (j + m) : ℝ) ≤ y_ub :=
              (by exact_mod_cast nthP_strictMono.monotone (by have := mem_range.mp hj; omega) :
                (nthP (j + m) : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_le_ub
            have hp_ge1 : (1 : ℝ) ≤ (nthP j : ℝ) := by exact_mod_cast (nthP_prime j).one_lt.le
            exact log_le_log (div_pos (by exact_mod_cast nthP_pos _) (by exact_mod_cast nthP_pos _))
              (div_le_of_le_mul₀ (by exact_mod_cast (nthP_pos _).le) (by linarith only [hy_ub_pos]) (by nlinarith only [hle_y, hp_ge1, hy_ub_pos]))
        _ = 25 * log y_ub := by simp
    -- Helper for j ≥ 25: log(p_{j+m} / p_j) ≤ log((j+m+1)/(j+1)) + log((1.25/1.05) * (log(j+m+1)/log(j+1)))
    have hratio_j : ∀ j, 25 ≤ j → j < m →
        log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
          log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          log ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) := by
      intro j hj1 hj2
      have hs1 := (hsand (j + m) (by omega) (by omega)).2
      have hs2 := (hsand j (by omega) (by omega)).1
      have hl1_pos : 0 < log ((j + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < j + 1))
      have hl2_pos : 0 < log ((j + m + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < j + m + 1))
      have hdiv : (nthP (j + m) : ℝ) / (nthP j : ℝ) ≤
          (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) := by
        rw [div_le_iff₀ (by exact_mod_cast nthP_pos j)]
        have hpos_rhs : 0 ≤ (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
            ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) := by positivity
        have heq : (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
            ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) *
            (1.05 * ((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ)) =
            1.25 * ((j + m + 1 : ℕ) : ℝ) * log ((j + m + 1 : ℕ) : ℝ) := by
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hl1_ne : log ((j + 1 : ℕ) : ℝ) ≠ 0 := hl1_pos.ne'
          have h105_ne : (1.05 : ℝ) ≠ 0 := by norm_num
          calc (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
                ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) *
                (1.05 * ((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ))
            _ = ((1.25 / 1.05) * 1.05) *
                ((((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ)) *
                ((log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ)) * log ((j + 1 : ℕ) : ℝ)) := by ring
            _ = 1.25 * ((j + m + 1 : ℕ) : ℝ) * log ((j + m + 1 : ℕ) : ℝ) := by
                rw [div_mul_cancel₀ _ h105_ne, div_mul_cancel₀ _ hj1_ne, div_mul_cancel₀ _ hl1_ne]
        calc (nthP (j + m) : ℝ)
          _ ≤ 1.25 * ((j + m + 1 : ℕ) : ℝ) * log ((j + m + 1 : ℕ) : ℝ) := hs1
          _ = (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
              ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) *
              (1.05 * ((j + 1 : ℕ) : ℝ) * log ((j + 1 : ℕ) : ℝ)) := heq.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hs2 hpos_rhs
      have hlog := log_le_log (div_pos (by exact_mod_cast nthP_pos _) (by exact_mod_cast nthP_pos _)) hdiv
      rwa [log_mul (by positivity) (by positivity)] at hlog
    -- Part 2: 25 ≤ j < m/4 -> second term ≤ c_lo
    have hp2 : ∑ j ∈ Ico 25 (m / 4), log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
        (∑ j ∈ Ico 25 (m / 4), log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        ((m / 4 - 25 : ℕ) : ℝ) * c_lo := by
      have hterm : ∀ j ∈ Ico 25 (m / 4),
          log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
            log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + c_lo := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
        have h1 := hratio_j j hj1 (by omega)
        have h2 : log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ) ≤
            log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ) := by
          exact div_le_div₀ (log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * hi)))
            (log_le_log (by positivity) (by exact_mod_cast (by omega : j + m + 1 ≤ 2 * hi)))
            (log_pos (by norm_num))
            (log_le_log (by norm_num) (by exact_mod_cast (by omega : 26 ≤ j + 1)))
        have h3 : log ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) ≤ c_lo :=
          (log_le_log (div_pos (log_pos (by exact_mod_cast (by omega : 1 < j + m + 1)))
            (log_pos (by exact_mod_cast (by omega : 1 < j + 1))) |> fun hp => mul_pos (by norm_num) hp)
            (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans hc_lo
        linarith
      calc ∑ j ∈ Ico 25 (m / 4), log ((nthP (j + m) : ℝ) / (nthP j : ℝ))
        _ ≤ ∑ j ∈ Ico 25 (m / 4), (log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + c_lo) :=
            sum_le_sum hterm
        _ = _ := by rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    -- Part 3: m/4 ≤ j < m -> second term ≤ c_hi
    -- Note: log(2m+2) / log(m/4) ≤ log(2*lo+2) / log(lo/4) because f(m) = log(2m+2)/log(m/4) decreases!
    -- Proof of monotonicity: (2m+2)/(m/4) ≤ (2*lo+2)/(lo/4) => log(2m+2) - log(m/4) ≤ log(2*lo+2) - log(lo/4),
    -- and log(m/4) ≥ log(lo/4), so 1 + (log(2m+2)-log(m/4))/log(m/4) ≤ 1 + (log(2*lo+2)-log(lo/4))/log(lo/4)!
    have hmon_ratio : log ((2 * m + 2 : ℕ) : ℝ) / log ((m / 4 : ℕ) : ℝ) ≤
        1 + log 9 / log ((lo / 4 : ℕ) : ℝ) := by
      have hlo4_pos : (0 : ℝ) < log ((lo / 4 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < lo / 4))
      have hm4_ge : log ((lo / 4 : ℕ) : ℝ) ≤ log ((m / 4 : ℕ) : ℝ) :=
        log_le_log (by exact_mod_cast (by omega : 0 < lo / 4)) (by exact_mod_cast Nat.div_le_div_right hlo)
      have hquot : ((2 * m + 2 : ℕ) : ℝ) ≤ 9 * ((m / 4 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * m + 2 ≤ 9 * (m / 4))
      have hlog_le : log ((2 * m + 2 : ℕ) : ℝ) ≤ log 9 + log ((m / 4 : ℕ) : ℝ) := by
        rw [← log_mul (by norm_num) (by exact_mod_cast (by omega : (m / 4 : ℕ) ≠ 0))]
        exact log_le_log (by positivity) hquot
      have h1 : log ((2 * m + 2 : ℕ) : ℝ) / log ((m / 4 : ℕ) : ℝ) ≤
          1 + log 9 / log ((m / 4 : ℕ) : ℝ) := by
        have hm4_pos : 0 < log ((m / 4 : ℕ) : ℝ) := lt_of_lt_of_le hlo4_pos hm4_ge
        rw [div_le_iff₀ hm4_pos]
        have hne : log ((m / 4 : ℕ) : ℝ) ≠ 0 := hm4_pos.ne'
        have : (1 + log 9 / log ((m / 4 : ℕ) : ℝ)) * log ((m / 4 : ℕ) : ℝ) =
            log ((m / 4 : ℕ) : ℝ) + log 9 := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hne]
        linarith
      have h2 : log 9 / log ((m / 4 : ℕ) : ℝ) ≤ log 9 / log ((lo / 4 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (log_nonneg (by norm_num)) hlo4_pos hm4_ge
      linarith
    have hp3 : ∑ j ∈ Ico (m / 4) m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
        (∑ j ∈ Ico (m / 4) m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        ((m - m / 4 : ℕ) : ℝ) * c_hi := by
      have hterm : ∀ j ∈ Ico (m / 4) m,
          log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
            log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + c_hi := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
        have h1 := hratio_j j (by omega) hj2
        have h2 : log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ) ≤
            log ((2 * m + 2 : ℕ) : ℝ) / log ((m / 4 : ℕ) : ℝ) :=
          div_le_div₀ (log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m + 2)))
            (log_le_log (by positivity) (by exact_mod_cast (by omega : j + m + 1 ≤ 2 * m + 2)))
            (log_pos (by exact_mod_cast (by omega : 1 < m / 4)))
            (log_le_log (by exact_mod_cast (by omega : 0 < m / 4)) (by exact_mod_cast (by omega : m / 4 ≤ j + 1)))
        have h3 : log ((1.25 / 1.05) * (log ((j + m + 1 : ℕ) : ℝ) / log ((j + 1 : ℕ) : ℝ))) ≤ c_hi :=
          (log_le_log (mul_pos (by norm_num) (div_pos (log_pos (by exact_mod_cast (by omega : 1 < j + m + 1)))
            (log_pos (by exact_mod_cast (by omega : 1 < j + 1)))))
            (mul_le_mul_of_nonneg_left (h2.trans hmon_ratio) (by norm_num))).trans hc_hi
        linarith
      calc ∑ j ∈ Ico (m / 4) m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ))
        _ ≤ ∑ j ∈ Ico (m / 4) m, (log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + c_hi) :=
            sum_le_sum hterm
        _ = _ := by rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    -- Combine the combinatorial ratio sums
    have hcomb : (∑ j ∈ Ico 25 (m / 4), log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Ico (m / 4) m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) ≤
        2 * (m : ℝ) * 0.6932 := by
      rw [sum_Ico_consecutive _ h25 hm4]
      have hsub : Ico 25 m ⊆ range m := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
      have hnn : ∀ j ∈ range m, 0 ≤ log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := fun j _ =>
        log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : j + 1 ≤ j + m + 1)))
      have h1 := (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)).trans (sum_log_ratio_le m)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [log_two_hi]) (by positivity))
    -- Combine the c_lo / c_hi linear terms
    have hlin : ((m / 4 - 25 : ℕ) : ℝ) * c_lo + ((m - m / 4 : ℕ) : ℝ) * c_hi ≤
        (0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) := by
      have hm4_le : ((m / 4 : ℕ) : ℝ) ≤ 0.25 * (m : ℝ) := by
        have : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
        have : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hsub1 : ((m / 4 - 25 : ℕ) : ℝ) ≤ ((m / 4 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (m / 4) 25
      have hsub2 : ((m - m / 4 : ℕ) : ℝ) = (m : ℝ) - ((m / 4 : ℕ) : ℝ) := Nat.cast_sub hm4
      have hclo_nn : 0 ≤ c_lo := by
        have : 1 ≤ (1.25 / 1.05 : ℝ) * (log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ)) := by
          have : log (26 : ℝ) ≤ log ((2 * hi : ℕ) : ℝ) := log_le_log (by norm_num) (by exact_mod_cast (by omega : 26 ≤ 2 * hi))
          have h1 : (1 : ℝ) ≤ log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ) := (one_le_div (log_pos (by norm_num))).mpr this
          linarith
        linarith [log_nonneg this, hc_lo]
      rw [hsub2]
      nlinarith only [hsub1, hm4_le, hc_ord, hclo_nn]
    have htop1 : log (nthP (2 * m) : ℝ) ≤ log y_ub :=
      log_le_log (by exact_mod_cast nthP_pos _) ((by exact_mod_cast nthP_strictMono.monotone (by omega) :
        (nthP (2 * m) : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_le_ub)
    have htop2 : log (nthP (2 * m + 1) : ℝ) ≤ log y_ub :=
      log_le_log (by exact_mod_cast nthP_pos _) hy_le_ub
    linarith [hdiff, hpart, hp1, hp2, hp3, hcomb, hlin, htop1, htop2]
  -- Apply target_of_log_bound + log_tau_sq_master + excess_low_bound
  apply target_of_log_bound k m (by omega) htau
  have hmaster := log_tau_sq_master k m hk (by omega) hle
  have hK40 : ∀ j < m, (nthP j : ℝ) < (Q : ℝ).sqrt → j < 40 := by
    intro j _ hj
    by_contra hge
    have hp : 179 ≤ nthP j := nthP_40_ge.trans (nthP_strictMono.monotone (not_lt.mp hge))
    have hsq : (Q : ℝ).sqrt < 179 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [hQ_le_ub, hy_sq]
    have : (179 : ℝ) ≤ (nthP j : ℝ) := by exact_mod_cast hp
    linarith
  have hex := excess_low_bound m 40 Q_ub
    (by have := nthP_strictMono.monotone (show 10 ≤ m by omega); rw [nthP_10_eq] at this; omega)
    hQ_le_ub hQ_ub_ge hK40 (by decide)
  have hlog2y : log (2 * (nthP (2 * m + 1) : ℝ) + 1) ≤ log (2 * y_ub + 1) :=
    log_le_log (by positivity) (by linarith)
  have hlogy : log (nthP (2 * m + 1) : ℝ) ≤ log y_ub :=
    log_le_log (by exact_mod_cast nthP_pos _) hy_le_ub
  have hαDelta : α * ((∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ))) ≤
      α_ub * ((2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) + 27 * log y_ub) := by
    have hD_nn : 0 ≤ (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) + 27 * log y_ub := by
      have hlog_y_nn : 0 ≤ log y_ub := log_nonneg (by linarith)
      have hclo_nn : 0 ≤ c_lo := by
        have : 1 ≤ (1.25 / 1.05 : ℝ) * (log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ)) := by
          have : log (26 : ℝ) ≤ log ((2 * hi : ℕ) : ℝ) := log_le_log (by norm_num) (by exact_mod_cast (by omega : 26 ≤ 2 * hi))
          have h1 : (1 : ℝ) ≤ log ((2 * hi : ℕ) : ℝ) / log (26 : ℝ) := (one_le_div (log_pos (by norm_num))).mpr this
          linarith
        linarith [log_nonneg this, hc_lo]
      have hchi_nn : 0 ≤ c_hi := by
        have : 1 ≤ (1.25 / 1.05 : ℝ) * (1 + log 9 / log ((lo / 4 : ℕ) : ℝ)) := by
          have h1 : 0 ≤ log 9 / log ((lo / 4 : ℕ) : ℝ) :=
            div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ lo / 4)))
          linarith
        linarith [log_nonneg this, hc_hi]
      positivity
    calc α * ((∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ)))
      _ ≤ α * ((2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) + 27 * log y_ub) :=
          mul_le_mul_of_nonneg_left hDelta hα_pos.le
      _ ≤ α_ub * _ := mul_le_mul_of_nonneg_right hα_le hD_nn
  have hm_ge_lo : (lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
  set S_lin : ℝ := 2 * 1.0987 + α_ub * (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo)
  set R_const : ℝ := α_ub * (27 * log y_ub) +
      10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) +
      30 * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) +
      1.0 + 2 * log (2 * y_ub + 1) + log y_ub + 0.01
  have hstep_m : (S_lin - 2 * 1.3862) * (m : ℝ) ≤ (S_lin - 2 * 1.3862) * (lo : ℝ) :=
    mul_le_mul_of_nonpos_left hm_ge_lo (sub_nonpos.mpr hslope)
  have h2m3 : 2 * (m : ℝ) * log 3 ≤ 2 * (m : ℝ) * 1.0987 :=
    mul_le_mul_of_nonneg_left log_three_hi.le (by positivity)
  have hex' : ∑ j ∈ (range m).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt),
      (2 * log (1 / (α * log (nthP j : ℝ))) - 2 * log 3 + 2 * α * log (nthP j : ℝ)) ≤
      10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) +
      30 * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) := by
    simpa only [show ((40 - 10 : ℕ) : ℝ) = 30 from Nat.cast_ofNat] using hex
  have hαD_exp : α_ub * ((2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo) * (m : ℝ) + 27 * log y_ub) =
      (α_ub * (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo)) * (m : ℝ) + α_ub * (27 * log y_ub) := by
    rw [mul_add, mul_assoc]
  have hS_exp : (S_lin - 2 * 1.3862) * (m : ℝ) =
      2 * (m : ℝ) * 1.0987 + (α_ub * (2 * 0.6932 + 0.75 * c_hi + 0.25 * c_lo)) * (m : ℝ) -
      2 * (m : ℝ) * 1.3862 := by
    dsimp only [S_lin]
    rw [sub_mul, add_mul]
    have h1a : 2 * 1.0987 * (m : ℝ) = 2 * (m : ℝ) * 1.0987 := mul_right_comm 2 1.0987 (m : ℝ)
    have h2a : 2 * 1.3862 * (m : ℝ) = 2 * (m : ℝ) * 1.3862 := mul_right_comm 2 1.3862 (m : ℝ)
    rw [h1a, h2a]
  have hS_lo : (S_lin - 2 * 1.3862) * (lo : ℝ) + R_const ≤ 0 := by
    rw [sub_mul]
    have h2a : 2 * 1.3862 * (lo : ℝ) = 2 * (lo : ℝ) * 1.3862 := mul_right_comm 2 1.3862 (lo : ℝ)
    rw [h2a]
    dsimp only [R_const]
    linarith only [hfinal]
  have h1 : 1.0 + 2 * log (2 * (nthP (2 * m + 1) : ℝ) + 1) + log (nthP (2 * m + 1) : ℝ) + 0.01 +
      2 * log (((k * k).divisors.card : ℕ) : ℝ) - 2 * (m : ℝ) * 1.3862 ≤
      (S_lin - 2 * 1.3862) * (m : ℝ) + R_const := by
    rw [hS_exp]
    dsimp only [R_const]
    linarith only [hmaster, h2m3, hαDelta, hαD_exp, hex', hlog2y, hlogy]
  have h2 : (S_lin - 2 * 1.3862) * (m : ℝ) + R_const ≤ 0 :=
    (add_le_add hstep_m (le_refl R_const)).trans hS_lo
  exact sub_nonpos.mp (h1.trans h2)

private lemma caseB_proof (hsand : PrimeSandwich) (k m : ℕ) (hk : 0 < k) (hm1 : 500 ≤ m) (hm2 : m < 3000)
    (hle : k * k ≤ P_seq (2 * m + 2)) (htau : 1000 ≤ (k * k).divisors.card) :
    16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m := by
  have hlog9 : log (9 : ℝ) < 2.20 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; nlinarith [log_three_hi]
  have hlog26 : (3.25 : ℝ) < log (26 : ℝ) := by
    have h := log_gt_of_two_pow_lt (x := (26 : ℝ)) (a := 47) (b := 10) (by norm_num) (by decide) (by norm_num)
    nlinarith [log_two_lo]
  by_cases hm800 : m < 800
  · -- Subcase [500, 800): Q_lb = 3260, Q_ub = 6800, y_ub = 14900, c_hi = 0.56, c_lo = 1.01, α_ub = 0.136
    exact caseB_interval hsand k m 500 800 hk hm1 hm800 le_rfl (by decide) hle htau
      3260 6800 14900 0.56 1.01 0.136
      (by norm_num) (by norm_num) (by norm_num)
      (by
        have h : (6.20 : ℝ) < log ((500 + 1 : ℕ) : ℝ) := by
          have := log_gt_of_two_pow_lt (x := ((500 + 1 : ℕ) : ℝ)) (a := 179) (b := 20) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        push_cast at h ⊢; nlinarith)
      (by
        have h : log (800 : ℝ) < 6.73 := by
          have := log_lt_of_pow_lt (x := (800 : ℝ)) (a := 97) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        nlinarith)
      (by
        have h : log ((2 * 800 : ℕ) : ℝ) < 7.42 := by
          have := log_lt_of_pow_lt (x := ((2 * 800 : ℕ) : ℝ)) (a := 107) (b := 10) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        push_cast at h ⊢; nlinarith)
      (by norm_num)
      (by
        have h125 : (4.82 : ℝ) < log ((500 / 4 : ℕ) : ℝ) := by
          have := log_gt_of_two_pow_lt (x := ((500 / 4 : ℕ) : ℝ)) (a := 153) (b := 22) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        have harg : (1.25 / 1.05 : ℝ) * (1 + log 9 / log ((500 / 4 : ℕ) : ℝ)) < 1.74 := by
          have hd : log 9 / log ((500 / 4 : ℕ) : ℝ) < 2.20 / 4.82 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [hlog9, h125]
          nlinarith
        have hlt : log ((1.25 / 1.05 : ℝ) * (1 + log 9 / log ((500 / 4 : ℕ) : ℝ))) < log (1.74 : ℝ) :=
          log_lt_log (by positivity) harg
        have h174 : log (1.74 : ℝ) < 0.56 := by
          have := log_lt_of_pow_lt (x := (1.74 : ℝ)) (a := 8) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        linarith)
      (by
        have h1600 : log ((2 * 800 : ℕ) : ℝ) < 7.42 := by
          have := log_lt_of_pow_lt (x := ((2 * 800 : ℕ) : ℝ)) (a := 107) (b := 10) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have harg : (1.25 / 1.05 : ℝ) * (log ((2 * 800 : ℕ) : ℝ) / log (26 : ℝ)) < 2.725 := by
          have hd : log ((2 * 800 : ℕ) : ℝ) / log (26 : ℝ) < 7.42 / 3.25 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [h1600, hlog26]
          nlinarith
        have hlt : log ((1.25 / 1.05 : ℝ) * (log ((2 * 800 : ℕ) : ℝ) / log (26 : ℝ))) < log (2.725 : ℝ) :=
          log_lt_log (by positivity) harg
        have h2725 : log (2.725 : ℝ) < 1.01 := by
          have := log_lt_of_pow_lt (x := (2.725 : ℝ)) (a := 29) (b := 20) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        linarith)
      (by norm_num)
      (by
        have h3260 : (8.08 : ℝ) < log (3260 : ℝ) := by
          have := log_gt_of_two_pow_lt (x := (3260 : ℝ)) (a := 35) (b := 3) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        rw [div_le_iff₀ (by linarith)]; nlinarith)
      (by
        have hy : log (14900 : ℝ) < 9.65 := by
          have := log_lt_of_pow_lt (x := (14900 : ℝ)) (a := 139) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have h2y : log (2 * (14900 : ℝ) + 1) < 10.35 := by
          have := log_lt_of_pow_lt (x := (2 * (14900 : ℝ) + 1)) (a := 149) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have hQ : log (6800 : ℝ) < 8.88 := by
          have := log_lt_of_pow_lt (x := (6800 : ℝ)) (a := 128) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have h1 : log (log (6800 : ℝ) / (1.0985 * 0.6931)) < 2.50 := by
          have hdiv : log (6800 : ℝ) / (1.0985 * 0.6931) < 12 := by
            rw [div_lt_iff₀ (by norm_num)]; linarith
          have hl := log_lt_log (div_pos (log_pos (by norm_num)) (by norm_num)) hdiv
          have h12 : log (12 : ℝ) < 2.50 := by
            have := log_lt_of_pow_lt (x := (12 : ℝ)) (a := 36) (b := 10) (by norm_num) (by decide) (by norm_num)
            nlinarith [log_two_hi]
          linarith
        have h2 : log (log (6800 : ℝ) / (1.0985 * 3.39)) < 0.91 := by
          have hdiv : log (6800 : ℝ) / (1.0985 * 3.39) < 2.45 := by
            rw [div_lt_iff₀ (by norm_num)]; linarith
          have hl := log_lt_log (div_pos (log_pos (by norm_num)) (by norm_num)) hdiv
          have h245 : log (2.45 : ℝ) < 0.91 := by
            have := log_lt_of_pow_lt (x := (2.45 : ℝ)) (a := 13) (b := 10) (by norm_num) (by decide) (by norm_num)
            nlinarith [log_two_hi]
          linarith
        linarith)
      (by norm_num)
  · -- Subcase [800, 3000): Q_lb = 5609, Q_ub = 30200, y_ub = 65600, c_hi = 0.54, c_lo = 1.18, α_ub = 0.128
    exact caseB_interval hsand k m 800 3000 hk (not_lt.mp hm800) hm2 (by decide) le_rfl hle htau
      5609 30200 65600 0.54 1.18 0.128
      (by norm_num) (by norm_num) (by norm_num)
      (by
        have h : (6.67 : ℝ) < log ((800 + 1 : ℕ) : ℝ) := by
          have := log_gt_of_two_pow_lt (x := ((800 + 1 : ℕ) : ℝ)) (a := 77) (b := 8) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        push_cast at h ⊢; nlinarith)
      (by
        have h : log (3000 : ℝ) < 8.05 := by
          have := log_lt_of_pow_lt (x := (3000 : ℝ)) (a := 116) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        nlinarith)
      (by
        have h : log ((2 * 3000 : ℕ) : ℝ) < 8.74 := by
          have := log_lt_of_pow_lt (x := ((2 * 3000 : ℕ) : ℝ)) (a := 126) (b := 10) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        push_cast at h ⊢; nlinarith)
      (by norm_num)
      (by
        have h200 : (5.29 : ℝ) < log ((800 / 4 : ℕ) : ℝ) := by
          have := log_gt_of_two_pow_lt (x := ((800 / 4 : ℕ) : ℝ)) (a := 84) (b := 11) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        have harg : (1.25 / 1.05 : ℝ) * (1 + log 9 / log ((800 / 4 : ℕ) : ℝ)) < 1.69 := by
          have hd : log 9 / log ((800 / 4 : ℕ) : ℝ) < 2.20 / 5.29 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [hlog9, h200]
          nlinarith
        have hlt : log ((1.25 / 1.05 : ℝ) * (1 + log 9 / log ((800 / 4 : ℕ) : ℝ))) < log (1.69 : ℝ) :=
          log_lt_log (by positivity) harg
        have h169 : log (1.69 : ℝ) < 0.54 := by
          have := log_lt_of_pow_lt (x := (1.69 : ℝ)) (a := 10) (b := 13) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        linarith)
      (by
        have h6000 : log ((2 * 3000 : ℕ) : ℝ) < 8.74 := by
          have := log_lt_of_pow_lt (x := ((2 * 3000 : ℕ) : ℝ)) (a := 126) (b := 10) (by positivity) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have harg : (1.25 / 1.05 : ℝ) * (log ((2 * 3000 : ℕ) : ℝ) / log (26 : ℝ)) < 3.21 := by
          have hd : log ((2 * 3000 : ℕ) : ℝ) / log (26 : ℝ) < 8.74 / 3.25 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [h6000, hlog26]
          nlinarith
        have hlt : log ((1.25 / 1.05 : ℝ) * (log ((2 * 3000 : ℕ) : ℝ) / log (26 : ℝ))) < log (3.21 : ℝ) :=
          log_lt_log (by positivity) harg
        have h321 : log (3.21 : ℝ) < 1.18 := by
          have := log_lt_of_pow_lt (x := (3.21 : ℝ)) (a := 17) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        linarith)
      (by norm_num)
      (by
        have h5609 : (8.62 : ℝ) < log (5609 : ℝ) := by
          have := log_gt_of_two_pow_lt (x := (5609 : ℝ)) (a := 249) (b := 20) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_lo]
        rw [div_le_iff₀ (by linarith)]; nlinarith)
      (by
        have hy : log (65600 : ℝ) < 11.16 := by
          have := log_lt_of_pow_lt (x := (65600 : ℝ)) (a := 161) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have h2y : log (2 * (65600 : ℝ) + 1) < 11.86 := by
          have := log_lt_of_pow_lt (x := (2 * (65600 : ℝ) + 1)) (a := 171) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have hQ : log (30200 : ℝ) < 10.35 := by
          have := log_lt_of_pow_lt (x := (30200 : ℝ)) (a := 149) (b := 10) (by norm_num) (by decide) (by norm_num)
          nlinarith [log_two_hi]
        have h1 : log (log (30200 : ℝ) / (1.0985 * 0.6931)) < 2.66 := by
          have hdiv : log (30200 : ℝ) / (1.0985 * 0.6931) < 14 := by
            rw [div_lt_iff₀ (by norm_num)]; linarith
          have hl := log_lt_log (div_pos (log_pos (by norm_num)) (by norm_num)) hdiv
          have h14 : log (14 : ℝ) < 2.66 := by
            have := log_lt_of_pow_lt (x := (14 : ℝ)) (a := 23) (b := 6) (by norm_num) (by decide) (by norm_num)
            nlinarith [log_two_hi]
          linarith
        have h2 : log (log (30200 : ℝ) / (1.0985 * 3.39)) < 1.05 := by
          have hdiv : log (30200 : ℝ) / (1.0985 * 3.39) < 2.82 := by
            rw [div_lt_iff₀ (by norm_num)]; linarith
          have hl := log_lt_log (div_pos (log_pos (by norm_num)) (by norm_num)) hdiv
          have h282 : log (2.82 : ℝ) < 1.05 := by
            have := log_lt_of_pow_lt (x := (2.82 : ℝ)) (a := 15) (b := 10) (by norm_num) (by decide) (by norm_num)
            nlinarith [log_two_hi]
          linarith
        linarith)
      (by norm_num)

/-! ### Section 8: Case A (m ≥ 3000) via Mathlib Chebyshev bounds -/

private lemma pi_ub_K8 {x : ℝ} (hx : 16 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (5 / 4 : ℝ) * log 4 * x / log (x / 8) + Real.sqrt (x / 8) := by
  have hx8 : 2 ≤ x / 8 := by linarith
  have hlog_x8 : 0 < log (x / 8) := log_pos (by linarith)
  have hpi_low : (Nat.primeCounting ⌊x / 8⌋₊ : ℝ) ≤
      log 4 * (x / 8) / log (Real.sqrt (x / 8)) + Real.sqrt (x / 8) :=
    Chebyshev.pi_le_log4_mul_div (by linarith)
  have hlog_sq : log (Real.sqrt (x / 8)) = log (x / 8) / 2 := log_sqrt (by linarith)
  rw [hlog_sq] at hpi_low
  -- Split primesLE ⌊x⌋₊ into p ≤ ⌊x/8⌋₊ and p > ⌊x/8⌋₊
  have hcard_split : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (Nat.primeCounting ⌊x / 8⌋₊ : ℝ) +
      ((Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p)).card := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊x / 8⌋₊ ∪ (Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p) := by
      intro p hp
      rw [mem_union, mem_filter]
      by_cases h : ⌊x / 8⌋₊ < p
      · exact Or.inr ⟨hp, h⟩
      · left
        have hpr := (Nat.mem_primesLE.mp hp).2
        exact Nat.mem_primesLE.mpr ⟨not_lt.mp h, hpr⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
    exact_mod_cast hc
  -- Bound the high primes by θ(x) / log(x/8) ≤ log 4 * x / log(x/8)
  have hhigh : (((Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p)).card : ℝ) * log (x / 8) ≤
      log 4 * x := by
    calc (((Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p)).card : ℝ) * log (x / 8)
      _ = ∑ _p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p), log (x / 8) := by simp
      _ ≤ ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p), log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hgt : x / 8 < (p : ℝ) := (Nat.floor_lt (by linarith)).mp (mem_filter.mp hp).2
          exact log_le_log (by linarith) hgt.le
      _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, log (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
            log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      _ = Chebyshev.theta x := by
          rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
      _ ≤ log 4 * x := Chebyshev.theta_le_log4_mul_x (by linarith)
  have hhigh' : (((Nat.primesLE ⌊x⌋₊).filter (fun p => ⌊x / 8⌋₊ < p)).card : ℝ) ≤
      log 4 * x / log (x / 8) := (le_div_iff₀ hlog_x8).mpr hhigh
  have hlow_simp : log 4 * (x / 8) / (log (x / 8) / 2) = (1 / 4 : ℝ) * log 4 * x / log (x / 8) := by
    field_simp; ring
  rw [hlow_simp] at hpi_low
  have hsum_eq : (1 / 4 : ℝ) * log 4 * x / log (x / 8) + log 4 * x / log (x / 8) =
      (5 / 4 : ℝ) * log 4 * x / log (x / 8) := by ring
  linarith

private lemma pi_ub_100 {x : ℝ} (hx : 100 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3.35 * x / log x := by
  have hbase := pi_ub_K8 (by linarith : 16 ≤ x)
  have hlog100 : (4.57 : ℝ) < log 100 := by
    have := log_gt_of_two_pow_lt (x := (100 : ℝ)) (a := 33) (b := 5) (by norm_num) (by decide) (by norm_num)
    nlinarith [log_two_lo]
  have hlog100_hi : log (100 : ℝ) < 4.61 := by
    have := log_lt_of_pow_lt (x := (100 : ℝ)) (a := 113) (b := 17) (by norm_num) (by decide) (by norm_num)
    nlinarith [log_two_hi]
  have hlogx : (4.57 : ℝ) < log x := lt_of_lt_of_le hlog100 (log_le_log (by norm_num) hx)
  have hlog_x8 : 0.544 * log x ≤ log (x / 8) := by
    rw [log_div (by linarith) (by norm_num)]
    nlinarith [log_eight_lt, hlogx]
  have hterm1 : (5 / 4 : ℝ) * log 4 * x / log (x / 8) ≤ 3.186 * x / log x := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hc : (5 / 4 : ℝ) * log 4 ≤ 3.186 * 0.544 := by linarith [log_four_hi]
    calc (5 / 4 : ℝ) * log 4 * x * log x
      _ = ((5 / 4 : ℝ) * log 4) * (x * log x) := by ring
      _ ≤ (3.186 * 0.544) * (x * log x) := mul_le_mul_of_nonneg_right hc (by nlinarith only [hx, hlogx])
      _ = 3.186 * x * (0.544 * log x) := by ring
      _ ≤ 3.186 * x * log (x / 8) := mul_le_mul_of_nonneg_left hlog_x8 (by linarith only [hx])
  -- Bound √(x/8) ≤ 0.164 * x / log x via t = √(x/100) ≥ 1
  set t := Real.sqrt (x / 100)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have hx_eq : x = 100 * t ^ 2 := by
    have : t ^ 2 = x / 100 := Real.sq_sqrt (by linarith)
    linarith
  have hlog_t : log x ≤ 4.61 * t := by
    have hl : log x = log 100 + 2 * log t := by
      rw [hx_eq, log_mul (by norm_num) (by positivity), log_pow]; ring
    have hlt : log t ≤ t - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hsq_eq : Real.sqrt (x / 8) = Real.sqrt (100 / 8) * t := by
    rw [hx_eq, show 100 * t ^ 2 / 8 = (100 / 8) * t ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have hsq100_8 : Real.sqrt (100 / 8) ≤ 3.54 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hterm2 : Real.sqrt (x / 8) ≤ 0.164 * x / log x := by
    rw [le_div_iff₀ (by linarith)]
    calc Real.sqrt (x / 8) * log x
      _ = (Real.sqrt (100 / 8) * t) * log x := by rw [hsq_eq]
      _ ≤ (3.54 * t) * (4.61 * t) := mul_le_mul (by nlinarith only [hsq100_8, ht1]) hlog_t (by linarith only [hlogx]) (by positivity)
      _ = 16.3194 * t ^ 2 := by ring
      _ ≤ 0.164 * (100 * t ^ 2) := by nlinarith only [ht1]
      _ = 0.164 * x := by rw [← hx_eq]
  have : 3.186 * x / log x + 0.164 * x / log x = 3.35 * x / log x := by ring
  linarith

private lemma pi_ub_1500 {x : ℝ} (hx : 1500 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2.50 * x / log x := by
  have hbase := pi_ub_K8 (by linarith : 16 ≤ x)
  have hlog1500 : (7.27 : ℝ) < log 1500 := by
    have := log_gt_of_two_pow_lt (x := (1500 : ℝ)) (a := 21) (b := 2) (by norm_num) (by decide) (by norm_num)
    nlinarith [log_two_lo]
  have hlog1500_hi : log (1500 : ℝ) < 7.35 := by
    have := log_lt_of_pow_lt (x := (1500 : ℝ)) (a := 53) (b := 5) (by norm_num) (by decide) (by norm_num)
    nlinarith [log_two_hi]
  have hlogx : (7.27 : ℝ) < log x := lt_of_lt_of_le hlog1500 (log_le_log (by norm_num) hx)
  have hlog_x8 : 0.713 * log x ≤ log (x / 8) := by
    rw [log_div (by linarith) (by norm_num)]
    nlinarith [log_eight_lt, hlogx]
  have hterm1 : (5 / 4 : ℝ) * log 4 * x / log (x / 8) ≤ 2.432 * x / log x := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hc : (5 / 4 : ℝ) * log 4 ≤ 2.432 * 0.713 := by linarith [log_four_hi]
    calc (5 / 4 : ℝ) * log 4 * x * log x
      _ = ((5 / 4 : ℝ) * log 4) * (x * log x) := by ring
      _ ≤ (2.432 * 0.713) * (x * log x) := mul_le_mul_of_nonneg_right hc (by nlinarith only [hx, hlogx])
      _ = 2.432 * x * (0.713 * log x) := by ring
      _ ≤ 2.432 * x * log (x / 8) := mul_le_mul_of_nonneg_left hlog_x8 (by linarith only [hx])
  set t := Real.sqrt (x / 1500)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have hx_eq : x = 1500 * t ^ 2 := by
    have : t ^ 2 = x / 1500 := Real.sq_sqrt (by linarith)
    linarith
  have hlog_t : log x ≤ 7.35 * t := by
    have hl : log x = log 1500 + 2 * log t := by
      rw [hx_eq, log_mul (by norm_num) (by positivity), log_pow]; ring
    have hlt : log t ≤ t - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hsq_eq : Real.sqrt (x / 8) = Real.sqrt (1500 / 8) * t := by
    rw [hx_eq, show 1500 * t ^ 2 / 8 = (1500 / 8) * t ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have hsq1500_8 : Real.sqrt (1500 / 8) ≤ 13.7 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hterm2 : Real.sqrt (x / 8) ≤ 0.068 * x / log x := by
    rw [le_div_iff₀ (by linarith)]
    calc Real.sqrt (x / 8) * log x
      _ = (Real.sqrt (1500 / 8) * t) * log x := by rw [hsq_eq]
      _ ≤ (13.7 * t) * (7.35 * t) := mul_le_mul (by nlinarith only [hsq1500_8, ht1]) hlog_t (by linarith only [hlogx]) (by positivity)
      _ = 100.695 * t ^ 2 := by ring
      _ ≤ 0.068 * (1500 * t ^ 2) := by nlinarith only [ht1]
      _ = 0.068 * x := by rw [← hx_eq]
  have : 2.432 * x / log x + 0.068 * x / log x = 2.50 * x / log x := by ring
  linarith

private lemma nthP_ge_1000 {n : ℕ} (hn : 750 ≤ n) :
    0.4 * ((n + 1 : ℕ) : ℝ) * log (nthP n : ℝ) ≤ (nthP n : ℝ) := by
  have hp_ge : 1500 ≤ nthP n := by
    have := nthP_ge_two_mul_add_one (by omega : 1 ≤ n); omega
  have hpi := pi_ub_1500 (x := (nthP n : ℝ)) (by exact_mod_cast hp_ge)
  rw [Nat.floor_natCast, primeCounting_nthP] at hpi
  have hlog_pos : 0 < log (nthP n : ℝ) := log_pos (by exact_mod_cast (show 1 < nthP n by omega))
  rw [le_div_iff₀ hlog_pos] at hpi
  linarith

private lemma nthP_le_3000 {n : ℕ} (hn : 3000 ≤ n) :
    (nthP n : ℝ) ≤ 3 * (n : ℝ) * log (n : ℝ) := by
  have hn_r : (3000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (7.9 : ℝ) < log (n : ℝ) := by
    have h3000 : (7.9 : ℝ) < log (3000 : ℝ) := by
      have := log_gt_of_two_pow_lt (x := (3000 : ℝ)) (a := 23) (b := 2) (by norm_num) (by decide) (by norm_num)
      nlinarith [log_two_lo]
    exact lt_of_lt_of_le h3000 (log_le_log (by norm_num) hn_r)
  set x : ℝ := 3 * (n : ℝ) * log (n : ℝ)
  set N : ℕ := ⌊x⌋₊
  have hx_ge : (70000 : ℝ) ≤ x := by nlinarith
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN_gt : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
  -- Show log x ≤ 1.5 * log n via 3 * log n ≤ √n
  have h3log_le_sq : 3 * log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    set t := Real.sqrt ((n : ℝ) / 3000)
    have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
    have hn_eq : (n : ℝ) = 3000 * t ^ 2 := by
      have : t ^ 2 = (n : ℝ) / 3000 := Real.sq_sqrt (by linarith)
      linarith
    have hlog3000 : log (3000 : ℝ) < 8.05 := by
      have := log_lt_of_pow_lt (x := (3000 : ℝ)) (a := 116) (b := 10) (by norm_num) (by decide) (by norm_num)
      nlinarith [log_two_hi]
    have hlog_n : log (n : ℝ) ≤ 8.05 + 2 * (t - 1) := by
      rw [hn_eq, log_mul (by norm_num) (by positivity), log_pow]
      have := log_le_sub_one_of_pos (show 0 < t by linarith)
      linarith
    have hsq_n : 54 * t ≤ Real.sqrt (n : ℝ) := by
      rw [hn_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
      have h54 : (54 : ℝ) ≤ Real.sqrt 3000 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    nlinarith
  have hlogx_le : log x ≤ 1.5 * log (n : ℝ) := by
    have hx_le : x ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by dsimp only [x]; nlinarith
    have h1 := log_le_log (by linarith) hx_le
    rw [log_mul (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne', log_sqrt (by linarith)] at h1
    linarith
  have hlogN_le : log (N : ℝ) ≤ 1.5 * log (n : ℝ) :=
    (log_le_log (by linarith) hN_le).trans hlogx_le
  have hlogN_pos : 0 < log (N : ℝ) := log_pos (by linarith)
  have hpi := Chebyshev.pi_ge N
  have hlogN1 : log ((N : ℝ) + 1) ≤ 2 * log (N : ℝ) := by
    have : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 := log_le_log (by linarith) this
    rwa [log_pow] at h1
  have hpi_ge : (n + 1 : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    have hnum : (n + 1 : ℝ) * log (N : ℝ) ≤ (N : ℝ) * log 2 - log ((N : ℝ) + 1) := by
      nlinarith [hN_gt, hlogN_le, hlogN1, log_two_lo, hlogn]
    have hdiv : (n + 1 : ℝ) ≤ ((N : ℝ) * log 2 - log ((N : ℝ) + 1)) / log (N : ℝ) :=
      (le_div_iff₀ hlogN_pos).mpr hnum
    linarith
  have hpi_nat : n + 1 ≤ Nat.primeCounting N := by exact_mod_cast hpi_ge
  have hnth_le : nthP n ≤ N := by
    by_contra hgt
    have hlt : N < nthP n := not_le.mp hgt
    have hc : Nat.primeCounting N ≤ (nthP n).primeCounting' := by
      rw [Nat.primeCounting]
      exact Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hlt)
    rw [Nat.primeCounting'_nth_eq] at hc
    omega
  exact (by exact_mod_cast hnth_le : (nthP n : ℝ) ≤ (N : ℝ)).trans hN_le

set_option maxHeartbeats 1600000 in
private lemma caseA_proof (k m : ℕ) (hk : 0 < k) (hm : 3000 ≤ m)
    (hle : k * k ≤ P_seq (2 * m + 2)) (htau : 1000 ≤ (k * k).divisors.card) :
    16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m := by
  set Q := nthP m
  set α : ℝ := log 3 / log (Q : ℝ)
  have hm_r : (3000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- Set s = ((m / 3000)^(1/8)) ≥ 1 via three square roots!
  set s2 := Real.sqrt ((m : ℝ) / 3000)
  set s4 := Real.sqrt s2
  set s := Real.sqrt s4
  have hs2_ge : 1 ≤ s2 := Real.one_le_sqrt.mpr (by linarith)
  have hs4_ge : 1 ≤ s4 := Real.one_le_sqrt.mpr hs2_ge
  have hs_ge : 1 ≤ s := Real.one_le_sqrt.mpr hs4_ge
  have hs_sq : s ^ 2 = s4 := Real.sq_sqrt (by linarith)
  have hs4_sq : s4 ^ 2 = s2 := Real.sq_sqrt (by linarith)
  have hs2_sq : s2 ^ 2 = (m : ℝ) / 3000 := Real.sq_sqrt (by linarith)
  have hm_eq : (m : ℝ) = 3000 * s ^ 8 := by
    have : s ^ 8 = (m : ℝ) / 3000 := by
      calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
        _ = (s4 ^ 2) ^ 2 := by rw [hs_sq]
        _ = s2 ^ 2 := by rw [hs4_sq]
        _ = (m : ℝ) / 3000 := hs2_sq
    linarith
  have hlog3000_hi : log (3000 : ℝ) < 8.01 := by
    have := log_lt_of_pow_lt (x := (3000 : ℝ)) (a := 104) (b := 9) (by norm_num) (by decide) (by norm_num)
    linarith only [this, log_two_hi]
  have hlogm_le : log (m : ℝ) ≤ 8.01 * s := by
    have hl : log (m : ℝ) = log 3000 + 8 * log s := by
      rw [hm_eq, log_mul (by norm_num) (by positivity), log_pow]; ring
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hlog3m_le : log (3 * (m : ℝ)) ≤ 9.11 * s := by
    have hl : log (3 * (m : ℝ)) = log 3 + log (m : ℝ) := log_mul (by norm_num) (by linarith)
    linarith only [hl, log_three_hi, hlogm_le, hs_ge]
  -- Bounds on Q = nthP m and y = nthP (2*m + 1)
  have hQ_ge_lb : 0.4 * (m : ℝ) * log (2 * (m : ℝ)) ≤ (Q : ℝ) := by
    have h1 := nthP_ge_1000 (n := m) (by omega)
    have h2 : log (2 * (m : ℝ)) ≤ log (Q : ℝ) :=
      log_le_log (by linarith) (by exact_mod_cast (by have := nthP_ge_two_mul_add_one (by omega : 1 ≤ m); omega : 2 * m ≤ Q))
    have h3 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hlog2m_nn : 0 ≤ log (2 * (m : ℝ)) := log_nonneg (by linarith)
    nlinarith only [h1, h2, h3, hlog2m_nn, hm_r]
  have hQ_ge_10439 : (10437 : ℝ) ≤ (Q : ℝ) := by
    have hlog6000 : (8.698 : ℝ) < log (6000 : ℝ) := by
      have := log_gt_of_two_pow_lt (x := (6000 : ℝ)) (a := 251) (b := 20) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_lo]
    have hlog2m : (8.698 : ℝ) ≤ log (2 * (m : ℝ)) :=
      hlog6000.le.trans (log_le_log (by norm_num) (by linarith))
    nlinarith only [hQ_ge_lb, hlog2m, hm_r]
  have hlogQ_ge : (9.24 : ℝ) ≤ log (Q : ℝ) := by
    have h1 : (9.24 : ℝ) < log (10437 : ℝ) := by
      have := log_gt_of_two_pow_lt (x := (10437 : ℝ)) (a := 40) (b := 3) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_lo]
    exact h1.le.trans (log_le_log (by norm_num) hQ_ge_10439)
  have hα_le : α ≤ 0.119 := by
    dsimp only [α]
    rw [div_le_iff₀ (by linarith)]
    linarith [log_three_hi, hlogQ_ge]
  have hα_pos : 0 < α := div_pos (by linarith [log_three_lo]) (by linarith)
  have hQ_ub : (Q : ℝ) ≤ 3 * (m : ℝ) * log (m : ℝ) := nthP_le_3000 hm
  have hy_ub : (nthP (2 * m + 1) : ℝ) ≤ 7 * (m : ℝ) * log (3 * (m : ℝ)) := by
    have h1 := nthP_le_3000 (n := 2 * m + 1) (by omega)
    have h2 : ((2 * m + 1 : ℕ) : ℝ) ≤ (7 / 3 : ℝ) * (m : ℝ) := by push_cast; linarith
    have h3 : log ((2 * m + 1 : ℕ) : ℝ) ≤ log (3 * (m : ℝ)) :=
      log_le_log (by positivity) (by push_cast; linarith)
    have h4 : 0 ≤ log ((2 * m + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1))
    nlinarith only [h1, h2, h3, h4, hm_r]
  set Q_ub := 3 * (m : ℝ) * log (m : ℝ)
  set y_ub := 7 * (m : ℝ) * log (3 * (m : ℝ))
  have hQub_poly : Q_ub ≤ 72090 * s ^ 9 := by
    calc Q_ub = 3 * (m : ℝ) * log (m : ℝ) := rfl
      _ ≤ 3 * (m : ℝ) * (8.01 * s) := by nlinarith only [hlogm_le, hm_r]
      _ = 3 * (3000 * s ^ 8) * (8.01 * s) := by rw [hm_eq]
      _ = 72090 * s ^ 9 := by ring
  have hyub_poly : y_ub ≤ 191310 * s ^ 9 := by
    calc y_ub = 7 * (m : ℝ) * log (3 * (m : ℝ)) := rfl
      _ ≤ 7 * (m : ℝ) * (9.11 * s) := by nlinarith only [hlog3m_le, hm_r]
      _ = 7 * (3000 * s ^ 8) * (9.11 * s) := by rw [hm_eq]
      _ = 191310 * s ^ 9 := by ring
  have hsqQub : Real.sqrt Q_ub ≤ 268.5 * s ^ 5 := by
    have h1 : Q_ub ≤ (268.5 * s ^ 5) ^ 2 := by
      have hs9_10 : s ^ 9 ≤ s ^ 10 := by
        have : s ^ 9 * 1 ≤ s ^ 9 * s := mul_le_mul_of_nonneg_left hs_ge (pow_nonneg (by linarith) 9)
        simpa [pow_succ] using this
      nlinarith only [hQub_poly, hs9_10]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have hlogQub_le : log Q_ub ≤ 11.19 * s := by
    have h1 : log Q_ub ≤ log (72090 * s ^ 9) := log_le_log (by linarith only [hQ_ge_10439, hQ_ub]) hQub_poly
    have h2 : log (72090 * s ^ 9) = log 72090 + 9 * log s := by
      rw [log_mul (by norm_num) (by positivity), log_pow]; ring
    have h72 : log (72090 : ℝ) < 11.19 := by
      have := log_lt_of_pow_lt (x := (72090 : ℝ)) (a := 113) (b := 7) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_hi]
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hlogyub_le : log y_ub ≤ 12.17 * s := by
    have hy_pos : 0 < y_ub := by
      have : (0 : ℝ) < (nthP (2 * m + 1) : ℝ) := by exact_mod_cast nthP_pos _
      linarith [hy_ub]
    have h1 : log y_ub ≤ log (191310 * s ^ 9) := log_le_log hy_pos hyub_poly
    have h2 : log (191310 * s ^ 9) = log 191310 + 9 * log s := by
      rw [log_mul (by norm_num) (by positivity), log_pow]; ring
    have h191 : log (191310 : ℝ) < 12.17 := by
      have := log_lt_of_pow_lt (x := (191310 : ℝ)) (a := 158) (b := 9) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_hi]
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  have hlog2yub_le : log (2 * y_ub + 1) ≤ 12.87 * s := by
    have h2y_poly : 2 * y_ub + 1 ≤ 382621 * s ^ 9 := by
      have : 1 ≤ s ^ 9 := one_le_pow₀ hs_ge
      linarith only [hyub_poly, this]
    have hy_pos : 0 < y_ub := by
      have : (0 : ℝ) < (nthP (2 * m + 1) : ℝ) := by exact_mod_cast nthP_pos _
      linarith [hy_ub]
    have h1 : log (2 * y_ub + 1) ≤ log (382621 * s ^ 9) := log_le_log (by linarith) h2y_poly
    have h2 : log (382621 * s ^ 9) = log 382621 + 9 * log s := by
      rw [log_mul (by norm_num) (by positivity), log_pow]; ring
    have h382 : log (382621 : ℝ) < 12.87 := by
      have := log_lt_of_pow_lt (x := (382621 : ℝ)) (a := 167) (b := 9) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_hi]
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
    linarith
  -- Count of primes < √Q: K_sq = π(⌊√Q_ub⌋₊) ≤ 0.562 * √Q_ub ≤ 151 * s^5
  set K_sq := Nat.primeCounting ⌊Real.sqrt Q_ub⌋₊
  have hQub_ge : (71000 : ℝ) ≤ Q_ub := by
    have hlog3000 : (7.97 : ℝ) < log (3000 : ℝ) := by
      have := log_gt_of_two_pow_lt (x := (3000 : ℝ)) (a := 230) (b := 20) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_lo]
    dsimp only [Q_ub]
    have : (7.97 : ℝ) ≤ log (m : ℝ) := hlog3000.le.trans (log_le_log (by norm_num) hm_r)
    nlinarith only [this, hm_r]
  have hsqQub_ge : (266 : ℝ) ≤ Real.sqrt Q_ub := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [hQub_ge])]; nlinarith only [hQub_ge]
  have hKsq_le : (K_sq : ℝ) ≤ 151 * s ^ 5 := by
    have hpi := Chebyshev.pi_le_log4_mul_div (x := Real.sqrt Q_ub) (by linarith)
    have hlog_sq : (2.79 : ℝ) < log (Real.sqrt (Real.sqrt Q_ub)) := by
      rw [log_sqrt (by linarith)]
      have h266 : (5.58 : ℝ) < log (266 : ℝ) := by
        have := log_gt_of_two_pow_lt (x := (266 : ℝ)) (a := 153) (b := 19) (by norm_num) (by decide) (by norm_num)
        linarith only [this, log_two_lo]
      linarith [log_le_log (by norm_num) hsqQub_ge]
    have h1 : log 4 * Real.sqrt Q_ub / log (Real.sqrt (Real.sqrt Q_ub)) ≤ 0.50 * Real.sqrt Q_ub := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [log_four_hi, hlog_sq, hsqQub_ge]
    have h2 : Real.sqrt (Real.sqrt Q_ub) ≤ 0.062 * Real.sqrt Q_ub := by
      have : Real.sqrt Q_ub ≤ (0.062 * Real.sqrt Q_ub) ^ 2 := by nlinarith only [hsqQub_ge]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, this⟩
    have h3 : (K_sq : ℝ) ≤ 0.562 * Real.sqrt Q_ub := by linarith
    have hs5_nn : 0 ≤ s ^ 5 := pow_nonneg (by linarith only [hs_ge]) 5
    linarith only [h3, hsqQub, hs5_nn]
  have hKsq_ge10 : 10 ≤ K_sq := by
    have h31 : 31 ≤ ⌊Real.sqrt Q_ub⌋₊ := Nat.le_floor (by push_cast; linarith only [hsqQub_ge])
    have := Nat.monotone_primeCounting h31
    have hpi31 : Nat.primeCounting 31 = 11 := by rw [← nthP_10_eq, primeCounting_nthP]
    omega
  have hK_pred : ∀ j < m, (nthP j : ℝ) < (Q : ℝ).sqrt → j < K_sq := by
    intro j _ hj
    have hlt : (nthP j : ℝ) < Real.sqrt Q_ub :=
      hj.trans_le (Real.sqrt_le_sqrt hQ_ub)
    have hle_fl : nthP j ≤ ⌊Real.sqrt Q_ub⌋₊ := Nat.le_floor hlt.le
    have hmono := Nat.monotone_primeCounting hle_fl
    rw [primeCounting_nthP] at hmono
    omega
  -- Now bound Delta = ∑_{j ∈ Ico m (2m+2)} log p_j - ∑_{j < m} log p_j ≤ 3.35 * m + (K_sq + 2) * log y_ub
  have hDelta : (∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ)) ≤
      3.35 * (m : ℝ) + ((K_sq : ℝ) + 2) * log y_ub := by
    have hsplit_hi : ∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ) =
        (∑ j ∈ range m, log (nthP (j + m) : ℝ)) + log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) := by
      have h1 := sum_Ico_consecutive (fun j => log (nthP j : ℝ)) (by omega : m ≤ 2 * m) (by omega : 2 * m ≤ 2 * m + 2)
      have h2 : ∑ j ∈ Ico m (2 * m), log (nthP j : ℝ) = ∑ j ∈ range m, log (nthP (j + m) : ℝ) := by
        refine sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
        · intro t ht; simp only [mem_range] at ht
          exact ⟨t + m, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [mem_Ico] at hj; rw [Nat.sub_add_cancel hj.1]
      have h3 : ∑ j ∈ Ico (2 * m) (2 * m + 2), log (nthP j : ℝ) =
          log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, sum_Ico_succ_top (by omega : 2 * m ≤ 2 * m + 1),
          sum_Ico_succ_top (le_refl (2 * m)), Ico_self, sum_empty, zero_add]
      linarith
    rw [hsplit_hi]
    have hdiff : (∑ j ∈ range m, log (nthP (j + m) : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ)) =
        ∑ j ∈ range m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [log_div (by exact_mod_cast (nthP_pos _).ne') (by exact_mod_cast (nthP_pos _).ne')]
    have hy_pos : 0 < y_ub := by
      have : (0 : ℝ) < (nthP (2 * m + 1) : ℝ) := by exact_mod_cast nthP_pos _
      linarith [hy_ub]
    have hp_hi : ∀ j < m, (nthP (j + m) : ℝ) ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) * log y_ub / 0.6931 := by
      intro j hj
      set p := nthP (j + m)
      have hpi := Chebyshev.pi_ge p
      rw [primeCounting_nthP] at hpi
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast nthP_pos _
      have hp_le_y : (p : ℝ) ≤ y_ub :=
        (by exact_mod_cast nthP_strictMono.monotone (by omega : j + m ≤ 2 * m + 1) :
          (p : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_ub
      have hlogp_pos : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (nthP_prime _).one_lt)
      have hlogp_le : log (p : ℝ) ≤ log y_ub := log_le_log hp_pos hp_le_y
      have hlogp1_le : log ((p : ℝ) + 1) ≤ 1.001 * log (p : ℝ) := by
        have hp_ge2 : (1000 : ℝ) ≤ (p : ℝ) := by
          have := nthP_ge_two_mul_add_one (by omega : 1 ≤ j + m); exact_mod_cast (by omega : 1000 ≤ p)
        have h1 : log ((p : ℝ) + 1) - log (p : ℝ) = log (1 + 1 / (p : ℝ)) := by
          rw [← log_div (by linarith) hp_pos.ne']; congr 1; field_simp
        have h2 : log (1 + 1 / (p : ℝ)) ≤ 1 / (p : ℝ) := by
          linarith [log_le_sub_one_of_pos (show 0 < 1 + 1 / (p : ℝ) by positivity)]
        have h3 : 1 / (p : ℝ) ≤ 0.001 * log (p : ℝ) := by
          have hl : (1 : ℝ) ≤ log (p : ℝ) := by
            have := log_le_log (by norm_num) (show (3 : ℝ) ≤ (p : ℝ) by linarith)
            linarith [log_three_lo]
          rw [div_le_iff₀ hp_pos]; nlinarith only [hp_ge2, hl]
        linarith
      rw [div_le_iff₀ hlogp_pos] at hpi
      have hmul : (p : ℝ) * 0.6931 ≤ ((j + m + 1 : ℕ) : ℝ) * log (p : ℝ) + 1.001 * log (p : ℝ) := by
        nlinarith only [hpi, log_two_lo, hlogp1_le, hp_pos, hlogp_pos]
      have hjm_ge : (3001 : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3001 ≤ j + m + 1)
      have h1 : ((j + m + 1 : ℕ) : ℝ) + 1.001 ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) := by linarith
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hmul, h1, hlogp_le, hlogp_pos, hjm_ge]
    have hlog_ratio_hi : ∀ j, m / 4 ≤ j → j < m →
        log y_ub / log (nthP j : ℝ) ≤ 1.59 := by
      intro j hj1 _
      have hj_ge : 750 ≤ j := by omega
      have hp1 := nthP_ge_1000 hj_ge
      have hp_ge_049 : 0.49 * (m : ℝ) ≤ (nthP j : ℝ) := by
        have := nthP_ge_two_mul_add_one (by omega : 1 ≤ j)
        have h2 : 49 * m ≤ 100 * nthP j := by omega
        have h3 : (49 : ℝ) * (m : ℝ) ≤ 100 * (nthP j : ℝ) := by exact_mod_cast h2
        linarith
      have hlog_p_ge : log (0.49 * (m : ℝ)) ≤ log (nthP j : ℝ) :=
        log_le_log (by linarith) hp_ge_049
      have hjj1 : 0.25 * (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        have : m ≤ 4 * (j + 1) := by omega
        have : (m : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hp_ge_xhi : 0.1 * (m : ℝ) * log (0.49 * (m : ℝ)) ≤ (nthP j : ℝ) := by
        have hlog_nn : 0 ≤ log (0.49 * (m : ℝ)) := log_nonneg (by linarith)
        nlinarith only [hp1, hlog_p_ge, hjj1, hlog_nn, hm_r]
      have hlog1470 : (7.25 : ℝ) < log (0.49 * (m : ℝ)) := by
        have h1 : (7.25 : ℝ) < log (1470 : ℝ) := by
          have := log_gt_of_two_pow_lt (x := (1470 : ℝ)) (a := 21) (b := 2) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_lo]
        exact lt_of_lt_of_le h1 (log_le_log (by norm_num) (by linarith))
      have hlog_ratio_inner : log (3 * (m : ℝ)) ≤ 1.27 * log (0.49 * (m : ℝ)) := by
        have h1 : 3 * (m : ℝ) ≤ 7 * (0.49 * (m : ℝ)) := by linarith
        have h2 := log_le_log (by linarith) h1
        have hmul : log (7 * (0.49 * (m : ℝ))) = log 7 + log (0.49 * (m : ℝ)) :=
          log_mul (by norm_num) (by linarith only [hm_r])
        have hlog7 : log (7 : ℝ) < 1.95 := by
          have := log_lt_of_pow_lt (x := (7 : ℝ)) (a := 45) (b := 16) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_hi]
        linarith only [h2, hmul, hlog7, hlog1470]
      have hy_le_90p : y_ub ≤ 90 * (nthP j : ℝ) := by
        dsimp only [y_ub]; nlinarith only [hp_ge_xhi, hlog_ratio_inner, hm_r]
      have hlog_p_2175 : (7.68 : ℝ) < log (nthP j : ℝ) := by
        have h1 : (2175 : ℝ) ≤ (nthP j : ℝ) := by nlinarith only [hp_ge_xhi, hlog1470, hm_r]
        have h2 : (7.68 : ℝ) < log (2175 : ℝ) := by
          have := log_gt_of_two_pow_lt (x := (2175 : ℝ)) (a := 133) (b := 12) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_lo]
        exact lt_of_lt_of_le h2 (log_le_log (by norm_num) h1)
      have hlog90 : log (90 : ℝ) < 4.51 := by
        have := log_lt_of_pow_lt (x := (90 : ℝ)) (a := 65) (b := 10) (by norm_num) (by decide) (by norm_num)
        linarith only [this, log_two_hi]
      have hly : log y_ub ≤ log 90 + log (nthP j : ℝ) := by
        rw [← log_mul (by norm_num) (by exact_mod_cast (nthP_pos j).ne')]
        exact log_le_log hy_pos hy_le_90p
      rw [div_le_iff₀ (by linarith)]
      linarith only [hly, hlog90, hlog_p_2175]
    have hlog_ratio_mid : ∀ j, (Q : ℝ).sqrt ≤ (nthP j : ℝ) →
        log y_ub / log (nthP j : ℝ) ≤ 2.64 := by
      intro j hj
      have hlogp_ge : log (Q : ℝ) / 2 ≤ log (nthP j : ℝ) := by
        have h1 := log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast nthP_pos m)) hj
        rwa [log_sqrt (by exact_mod_cast (Nat.zero_le Q))] at h1
      have hlog2m : (8.698 : ℝ) ≤ log (2 * (m : ℝ)) := by
        have h1 : (8.698 : ℝ) < log (6000 : ℝ) := by
          have := log_gt_of_two_pow_lt (x := (6000 : ℝ)) (a := 251) (b := 20) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_lo]
        exact h1.le.trans (log_le_log (by norm_num) (by linarith))
      have hlog3m_2m : log (3 * (m : ℝ)) ≤ 1.05 * log (2 * (m : ℝ)) := by
        have h1 : 3 * (m : ℝ) = 1.5 * (2 * (m : ℝ)) := by ring
        rw [h1, log_mul (by norm_num) (by linarith)]
        have h15 : log (1.5 : ℝ) < 0.42 := by
          have := log_lt_of_pow_lt (x := (1.5 : ℝ)) (a := 6) (b := 10) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_hi]
        linarith only [h15, hlog2m, h1]
      have hy_le_185Q : y_ub ≤ 18.5 * (Q : ℝ) := by
        dsimp only [y_ub]; nlinarith only [hQ_ge_lb, hlog3m_2m, hm_r]
      have hlog185 : log (18.5 : ℝ) < 2.93 := by
        have := log_lt_of_pow_lt (x := (18.5 : ℝ)) (a := 38) (b := 9) (by norm_num) (by decide) (by norm_num)
        linarith only [this, log_two_hi]
      have hly : log y_ub ≤ log 18.5 + log (Q : ℝ) := by
        rw [← log_mul (by norm_num) (by exact_mod_cast (nthP_pos m).ne')]
        exact log_le_log hy_pos hy_le_185Q
      rw [div_le_iff₀ (by linarith)]
      linarith only [hly, hlog185, hlogQ_ge, hlogp_ge]
    -- Split range m into S_low = {j < m | p_j < √Q}, S_mid = {j < m/4 | p_j ≥ √Q}, S_hi = {j ∈ [m/4, m)}
    -- Note for j ≥ m/4, p_j ≥ 0.49*m ≥ 1470 > 269 > √Q (actually we don't even need p_j ≥ √Q for j ≥ m/4,
    -- we just split range m into [0, m/4) and [m/4, m), and split [0, m/4) by p_j < √Q!)
    have hm4 : m / 4 ≤ m := Nat.div_le_self m 4
    have hrearr :
        (∑ j ∈ range m, log (nthP (j + m) : ℝ)) + log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) -
          (∑ j ∈ range m, log (nthP j : ℝ)) =
        ((∑ j ∈ range m, log (nthP (j + m) : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ))) +
          log (nthP (2 * m) : ℝ) + log (nthP (2 * m + 1) : ℝ) := by ring
    rw [hrearr, hdiff, ← sum_range_add_sum_Ico _ hm4]
    set S_low := (range (m / 4)).filter (fun j => (nthP j : ℝ) < (Q : ℝ).sqrt)
    set S_mid := (range (m / 4)).filter (fun j => ¬ (nthP j : ℝ) < (Q : ℝ).sqrt)
    have hsplit_lo : range (m / 4) = S_low ∪ S_mid := (filter_union_filter_not_eq _ _).symm
    have hdisj_lo : Disjoint S_low S_mid := disjoint_filter_filter_not _ _ _
    rw [hsplit_lo, sum_union hdisj_lo]
    -- S_low: card ≤ K_sq, each term ≤ log y_ub
    have hS_low : ∑ j ∈ S_low, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤ (K_sq : ℝ) * log y_ub := by
      have hcard : S_low.card ≤ K_sq := by
        have hsub : S_low ⊆ range K_sq := by
          intro j hj
          obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
          exact mem_range.mpr (hK_pred j (by have := mem_range.mp hj1; omega) hj2)
        exact (card_le_card hsub).trans (by simp)
      have hterm : ∀ j ∈ S_low, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤ log y_ub := by
        intro j hj
        have hlt_m : j < m := by have := mem_range.mp (mem_filter.mp hj).1; omega
        have hle_y : (nthP (j + m) : ℝ) ≤ y_ub :=
          (by exact_mod_cast nthP_strictMono.monotone (by omega : j + m ≤ 2 * m + 1) :
            (nthP (j + m) : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_ub
        have hp1 : (1 : ℝ) ≤ (nthP j : ℝ) := by exact_mod_cast (nthP_prime j).one_lt.le
        exact log_le_log (div_pos (by exact_mod_cast nthP_pos _) (by exact_mod_cast nthP_pos _))
          (div_le_of_le_mul₀ (by positivity) hy_pos.le (by nlinarith only [hle_y, hp1, hy_pos]))
      calc ∑ j ∈ S_low, _ ≤ ∑ _j ∈ S_low, log y_ub := sum_le_sum hterm
        _ = (S_low.card : ℝ) * log y_ub := by simp
        _ ≤ (K_sq : ℝ) * log y_ub := by
            have h1_le_y : (1 : ℝ) ≤ y_ub :=
              (by exact_mod_cast (nthP_prime (2 * m + 1)).one_lt.le : (1 : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_ub
            have hly_nn : 0 ≤ log y_ub := log_nonneg h1_le_y
            gcongr
    -- S_mid: for each j ∈ S_mid, p_j ≥ √Q ≥ √10439 > 100, so pi_ub_100 applies!
    have hS_mid : ∑ j ∈ S_mid, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
        (∑ j ∈ S_mid, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        (S_mid.card : ℝ) * 2.56 := by
      have hlog128 : log (1.001 * 3.35 / 0.6931 * 2.64 : ℝ) ≤ 2.56 := by
        have h1 : (1.001 * 3.35 / 0.6931 * 2.64 : ℝ) < 12.8 := by norm_num
        have h2 := log_lt_log (by norm_num) h1
        have h3 : log (12.8 : ℝ) < 2.56 := by
          have := log_lt_of_pow_lt (x := (12.8 : ℝ)) (a := 48) (b := 13) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_hi]
        linarith
      have hterm : ∀ j ∈ S_mid,
          log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
            log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + 2.56 := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_filter.mp hj
        have hlt_m : j < m := by have := mem_range.mp hj1; omega
        have hge_sq : (Q : ℝ).sqrt ≤ (nthP j : ℝ) := not_lt.mp hj2
        have hge100 : (100 : ℝ) ≤ (nthP j : ℝ) := by
          have h100 : (100 : ℝ) ≤ (Q : ℝ).sqrt := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [hQ_ge_10439]
          linarith
        have hpi := pi_ub_100 hge100
        rw [Nat.floor_natCast, primeCounting_nthP] at hpi
        have hlogp_pos : 0 < log (nthP j : ℝ) := log_pos (by linarith)
        rw [le_div_iff₀ hlogp_pos] at hpi
        have hp_lo : ((j + 1 : ℕ) : ℝ) * log (nthP j : ℝ) / 3.35 ≤ (nthP j : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        have hhi := hp_hi j hlt_m
        have hrat := hlog_ratio_mid j hge_sq
        have hdiv : (nthP (j + m) : ℝ) / (nthP j : ℝ) ≤
            (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 3.35 / 0.6931 * 2.64) := by
          rw [div_le_iff₀ (by exact_mod_cast nthP_pos j)]
          have hpos_r : 0 ≤ (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 3.35 / 0.6931 * 2.64) := by positivity
          have hly_le : log y_ub ≤ 2.64 * log (nthP j : ℝ) := (div_le_iff₀ hlogp_pos).mp hrat
          calc (nthP (j + m) : ℝ)
            _ ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) * log y_ub / 0.6931 := hhi
            _ ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) * (2.64 * log (nthP j : ℝ)) / 0.6931 := by
                gcongr
            _ = (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 3.35 / 0.6931 * 2.64) *
                (((j + 1 : ℕ) : ℝ) * log (nthP j : ℝ) / 3.35) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hp_lo hpos_r
        have hlog := log_le_log (div_pos (by exact_mod_cast nthP_pos _) (by exact_mod_cast nthP_pos _)) hdiv
        rw [log_mul (by positivity) (by norm_num)] at hlog
        linarith
      calc ∑ j ∈ S_mid, _ ≤ ∑ j ∈ S_mid, (log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + 2.56) := sum_le_sum hterm
        _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    -- Ico (m/4) m: for each j, nthP_ge_1000 gives p_j ≥ 0.4 * (j+1) * log p_j, and hlog_ratio_hi gives ≤ 1.59
    have hS_hi : ∑ j ∈ Ico (m / 4) m, log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
        (∑ j ∈ Ico (m / 4) m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        ((m - m / 4 : ℕ) : ℝ) * 1.76 := by
      have hlog575 : log (1.001 * 2.50 / 0.6931 * 1.59 : ℝ) ≤ 1.76 := by
        have h1 : (1.001 * 2.50 / 0.6931 * 1.59 : ℝ) < 5.75 := by norm_num
        have h2 := log_lt_log (by norm_num) h1
        have h3 : log (5.75 : ℝ) < 1.76 := by
          have := log_lt_of_pow_lt (x := (5.75 : ℝ)) (a := 43) (b := 17) (by norm_num) (by decide) (by norm_num)
          linarith only [this, log_two_hi]
        linarith
      have hterm : ∀ j ∈ Ico (m / 4) m,
          log ((nthP (j + m) : ℝ) / (nthP j : ℝ)) ≤
            log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + 1.76 := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
        have hp_lo := nthP_ge_1000 (n := j) (by omega)
        have hhi := hp_hi j hj2
        have hrat := hlog_ratio_hi j hj1 hj2
        have hlogp_pos : 0 < log (nthP j : ℝ) := log_pos (by exact_mod_cast (nthP_prime j).one_lt)
        have hly_le : log y_ub ≤ 1.59 * log (nthP j : ℝ) := (div_le_iff₀ hlogp_pos).mp hrat
        have hdiv : (nthP (j + m) : ℝ) / (nthP j : ℝ) ≤
            (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 2.50 / 0.6931 * 1.59) := by
          rw [div_le_iff₀ (by exact_mod_cast nthP_pos j)]
          have hpos_r : 0 ≤ (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 2.50 / 0.6931 * 1.59) := by positivity
          calc (nthP (j + m) : ℝ)
            _ ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) * log y_ub / 0.6931 := hhi
            _ ≤ 1.001 * ((j + m + 1 : ℕ) : ℝ) * (1.59 * log (nthP j : ℝ)) / 0.6931 := by gcongr
            _ = (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1.001 * 2.50 / 0.6931 * 1.59) *
                (0.4 * ((j + 1 : ℕ) : ℝ) * log (nthP j : ℝ)) := by field_simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hp_lo hpos_r
        have hlog := log_le_log (div_pos (by exact_mod_cast nthP_pos _) (by exact_mod_cast nthP_pos _)) hdiv
        rw [log_mul (by positivity) (by norm_num)] at hlog
        linarith
      calc ∑ j ∈ Ico (m / 4) m, _ ≤ ∑ j ∈ Ico (m / 4) m, (log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) + 1.76) := sum_le_sum hterm
        _ = _ := by rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    -- Combine combinatorial sums
    have hcomb : (∑ j ∈ S_mid, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Ico (m / 4) m, log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) ≤
        2 * (m : ℝ) * 0.6932 := by
      have hdisj2 : Disjoint S_mid (Ico (m / 4) m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := mem_range.mp (mem_filter.mp hj1).1
        have := (mem_Ico.mp hj2).1
        omega
      rw [← sum_union hdisj2]
      have hsub : S_mid ∪ Ico (m / 4) m ⊆ range m := by
        intro j hj
        rcases mem_union.mp hj with h | h
        · exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp h).1; omega)
        · exact mem_range.mpr (mem_Ico.mp h).2
      have hnn : ∀ j ∈ range m, 0 ≤ log (((j + m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := fun j _ =>
        log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : j + 1 ≤ j + m + 1)))
      have h1 := (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)).trans (sum_log_ratio_le m)
      nlinarith only [h1, log_two_hi, hm_r]
    -- Combine linear terms: S_mid.card * 2.56 + (m - m/4) * 1.76 ≤ (0.25 * 2.56 + 0.75 * 1.76) * m = 1.96 * m
    have hlin : (S_mid.card : ℝ) * 2.56 + ((m - m / 4 : ℕ) : ℝ) * 1.76 ≤ 1.96 * (m : ℝ) := by
      have hcard_le : S_mid.card ≤ m / 4 := (card_filter_le _ _).trans (by simp)
      have hcard_r : (S_mid.card : ℝ) ≤ ((m / 4 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have hm4_le : ((m / 4 : ℕ) : ℝ) ≤ 0.25 * (m : ℝ) := by
        have : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
        have : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hsub : ((m - m / 4 : ℕ) : ℝ) = (m : ℝ) - ((m / 4 : ℕ) : ℝ) := Nat.cast_sub hm4
      rw [hsub]
      linarith only [hcard_r, hm4_le]
    have htop1 : log (nthP (2 * m) : ℝ) ≤ log y_ub :=
      log_le_log (by exact_mod_cast nthP_pos _) ((by exact_mod_cast nthP_strictMono.monotone (by omega) :
        (nthP (2 * m) : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_ub)
    have htop2 : log (nthP (2 * m + 1) : ℝ) ≤ log y_ub :=
      log_le_log (by exact_mod_cast nthP_pos _) hy_ub
    linarith only [hS_low, hS_mid, hS_hi, hcomb, hlin, htop1, htop2, hm_r]
  -- Assemble all pieces via target_of_log_bound and polynomial in s ≥ 1!
  apply target_of_log_bound k m (by omega) htau
  have hmaster := log_tau_sq_master k m hk (by omega) hle
  have hex := excess_low_bound m K_sq Q_ub
    (by have := nthP_strictMono.monotone (show 10 ≤ m by omega); rw [nthP_10_eq] at this; omega)
    hQ_ub (by linarith [hQub_ge]) hK_pred hKsq_ge10
  -- Bound each lower-order piece in powers of s ≥ 1
  have hs_p : ∀ a b : ℕ, a ≤ b → s ^ a ≤ s ^ b := fun a b hab =>
    pow_le_pow_right₀ hs_ge hab
  have hlogQub_pos : 0 < log Q_ub := log_pos (by linarith [hQub_ge])
  have hy_pos : 0 < y_ub := by
    have : (0 : ℝ) < (nthP (2 * m + 1) : ℝ) := by exact_mod_cast nthP_pos _
    linarith [hy_ub]
  have h1_le_y : (1 : ℝ) ≤ y_ub :=
    (by exact_mod_cast (nthP_prime (2 * m + 1)).one_lt.le : (1 : ℝ) ≤ (nthP (2 * m + 1) : ℝ)).trans hy_ub
  have hlogyub_nn : 0 ≤ log y_ub := log_nonneg h1_le_y
  -- (a) α * ((K_sq + 2) * log y_ub) ≤ 0.119 * (151 * s^5 + 2) * (12.17 * s) ≤ 222 * s^7
  have hterm_a : α * (((K_sq : ℝ) + 2) * log y_ub) ≤ 222 * s ^ 7 := by
    have h1 : ((K_sq : ℝ) + 2) * log y_ub ≤ (151 * s ^ 5 + 2) * (12.17 * s) :=
      mul_le_mul (by linarith [hKsq_le]) hlogyub_le hlogyub_nn (by positivity)
    have h2 : α * (((K_sq : ℝ) + 2) * log y_ub) ≤ 0.119 * ((151 * s ^ 5 + 2) * (12.17 * s)) := by
      calc α * (((K_sq : ℝ) + 2) * log y_ub)
        _ ≤ α * ((151 * s ^ 5 + 2) * (12.17 * s)) := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ ≤ 0.119 * _ := mul_le_mul_of_nonneg_right hα_le (by positivity)
    have h2' : 0.119 * ((151 * s ^ 5 + 2) * (12.17 * s)) = 218.68273 * s ^ 6 + 2.89646 * s := by ring
    have hs1 : s ≤ s ^ 7 := by simpa using hs_p 1 7 (by decide)
    have hs6 : s ^ 6 ≤ s ^ 7 := hs_p 6 7 (by decide)
    have hs7_nn : 0 ≤ s ^ 7 := pow_nonneg (by linarith only [hs_ge]) 7
    linarith only [h2, h2', hs1, hs6, hs7_nn]
  -- (b) 10 * (2 * log(log Q_ub / (1.0985 * 0.6931)) - 1.0985) ≤ 44 * s^7
  have hterm_b : 10 * (2 * log (log Q_ub / (1.0985 * 0.6931)) - 1.0985) ≤ 44 * s ^ 7 := by
    have hdiv : log Q_ub / (1.0985 * 0.6931) ≤ 14.70 * s := by
      rw [div_le_iff₀ (by norm_num)]; linarith [hlogQub_le]
    have hl := log_le_log (div_pos hlogQub_pos (by norm_num)) hdiv
    have hmul : log (14.70 * s) = log 14.70 + log s := log_mul (by norm_num) (by linarith only [hs_ge])
    have h147 : log (14.70 : ℝ) < 2.71 := by
      have := log_lt_of_pow_lt (x := (14.70 : ℝ)) (a := 39) (b := 10) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_hi]
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith only [hs_ge])
    have hs1 : s ≤ s ^ 7 := by simpa using hs_p 1 7 (by decide)
    have hs0 : 1 ≤ s ^ 7 := one_le_pow₀ hs_ge
    linarith only [hl, hmul, h147, hls, hs1, hs0]
  -- (c) (K_sq - 10) * (2 * log(log Q_ub / (1.0985 * 3.39)) - 1.0985) ≤ 170 * s^7
  have hterm_c : ((K_sq - 10 : ℕ) : ℝ) * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985) ≤ 170 * s ^ 7 := by
    have hdiv : log Q_ub / (1.0985 * 3.39) ≤ 3.01 * s := by
      rw [div_le_iff₀ (by norm_num)]; linarith [hlogQub_le]
    have hl := log_le_log (div_pos hlogQub_pos (by norm_num)) hdiv
    have hmul : log (3.01 * s) = log 3.01 + log s := log_mul (by norm_num) (by linarith only [hs_ge])
    have h301 : log (3.01 : ℝ) < 1.11 := by
      have := log_lt_of_pow_lt (x := (3.01 : ℝ)) (a := 16) (b := 10) (by norm_num) (by decide) (by norm_num)
      linarith only [this, log_two_hi]
    have hls : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith only [hs_ge])
    have hquad : 2 * (1.11 + (s - 1)) - 1.0985 ≤ 1.125 * s ^ 2 := by
      nlinarith only [sq_nonneg (s - 1), hs_ge]
    have hK_sub : ((K_sq - 10 : ℕ) : ℝ) ≤ 151 * s ^ 5 := by
      have : ((K_sq - 10 : ℕ) : ℝ) ≤ (K_sq : ℝ) := by exact_mod_cast Nat.sub_le K_sq 10
      linarith [hKsq_le]
    have hval_nn : 0 ≤ 2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985 := by
      have hgt : (2 : ℝ) < log Q_ub / (1.0985 * 3.39) := by
        have h71 : (7.97 : ℝ) < log Q_ub := by
          have h1 : (7.97 : ℝ) < log (3000 : ℝ) := by
            have := log_gt_of_two_pow_lt (x := (3000 : ℝ)) (a := 230) (b := 20) (by norm_num) (by decide) (by norm_num)
            linarith only [this, log_two_lo]
          exact lt_of_lt_of_le h1 (log_le_log (by norm_num) (by linarith [hQub_ge]))
        rw [lt_div_iff₀ (by norm_num)]; linarith
      linarith [log_lt_log (by norm_num) hgt, log_two_lo]
    calc ((K_sq - 10 : ℕ) : ℝ) * (2 * log (log Q_ub / (1.0985 * 3.39)) - 1.0985)
      _ ≤ (151 * s ^ 5) * (1.125 * s ^ 2) := mul_le_mul hK_sub (by linarith only [hl, hmul, h301, hls, hquad]) hval_nn (by positivity)
      _ = 169.875 * s ^ 7 := by ring
      _ ≤ 170 * s ^ 7 := by linarith only [pow_nonneg (by linarith only [hs_ge] : 0 ≤ s) 7]
  -- (d) overhead: 1.0 + 2 * log(2*y_ub + 1) + log(y_ub) + 0.01 ≤ 40 * s^7
  have hterm_d : 1.0 + 2 * log (2 * (nthP (2 * m + 1) : ℝ) + 1) + log (nthP (2 * m + 1) : ℝ) + 0.01 ≤
      40 * s ^ 7 := by
    have h1 : log (2 * (nthP (2 * m + 1) : ℝ) + 1) ≤ log (2 * y_ub + 1) :=
      log_le_log (by positivity) (by linarith [hy_ub])
    have h2 : log (nthP (2 * m + 1) : ℝ) ≤ log y_ub :=
      log_le_log (by exact_mod_cast nthP_pos _) hy_ub
    have hs1 : s ≤ s ^ 7 := by simpa using hs_p 1 7 (by decide)
    have hs0 : 1 ≤ s ^ 7 := one_le_pow₀ hs_ge
    linarith only [h1, h2, hlog2yub_le, hlogyub_le, hs1, hs0]
  -- Combine: α * Delta ≤ 0.119 * 3.35 * m + 222 * s^7
  have hαDelta : α * ((∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ))) ≤
      0.119 * 3.35 * (m : ℝ) + 222 * s ^ 7 := by
    have h1 : α * ((∑ j ∈ Ico m (2 * m + 2), log (nthP j : ℝ)) - (∑ j ∈ range m, log (nthP j : ℝ))) ≤
        α * (3.35 * (m : ℝ)) + α * (((K_sq : ℝ) + 2) * log y_ub) := by
      have := mul_le_mul_of_nonneg_left hDelta hα_pos.le
      linarith
    have h2 : α * (3.35 * (m : ℝ)) ≤ 0.119 * 3.35 * (m : ℝ) := by
      nlinarith only [hα_le, hm_r]
    linarith
  have h2m3 : 2 * (m : ℝ) * log 3 ≤ 2 * (m : ℝ) * 1.0987 := by
    nlinarith only [log_three_hi, hm_r]
  have hs78 : s ^ 7 ≤ s ^ 8 := hs_p 7 8 (by decide)
  -- Final check: 476 * s^7 ≤ 529.05 * s^8 = (2*1.3862 - 2*1.0987 - 0.119*3.35) * 3000 * s^8!
  linarith only [hmaster, hαDelta, hex, hterm_b, hterm_c, hterm_d, h2m3, hm_eq, hs78, pow_nonneg (by linarith only [hs_ge] : 0 ≤ s) 7]


/-! ### Section 9: Main reduction theorem -/

private lemma exists_max_m (hP222 : P_seq 222 < 2 ^ 1944) (k : ℕ) (hk : 2 ^ 972 ≤ k) :
    ∃ m : ℕ, 111 ≤ m ∧ P_seq (2 * m) < k * k ∧ k * k ≤ P_seq (2 * m + 2) := by
  have h111 : P_seq (2 * 111) < k * k := by
    have hsq : 2 ^ 1944 ≤ k * k := by
      calc 2 ^ 1944 = 2 ^ 972 * 2 ^ 972 := by rw [← pow_add]
        _ ≤ k * k := Nat.mul_le_mul hk hk
    exact lt_of_lt_of_le hP222 hsq
  have hex : ∃ n : ℕ, k * k ≤ P_seq (2 * n) := by
    refine ⟨k * k, ?_⟩
    have h2pow : ∀ r : ℕ, 2 ^ r ≤ P_seq r := by
      intro r
      induction r with
      | zero => simp [P_seq]
      | succ t ih =>
        rw [pow_succ, P_seq, prod_range_succ]
        exact Nat.mul_le_mul ih (nthP_prime t).two_le
    calc k * k ≤ 2 ^ (k * k) := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (2 * (k * k)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ P_seq (2 * (k * k)) := h2pow _
  classical
  set n := Nat.find hex
  have hn_ge : k * k ≤ P_seq (2 * n) := Nat.find_spec hex
  have hn_gt : 111 < n := by
    by_contra hle
    have : P_seq (2 * n) ≤ P_seq (2 * 111) := P_strictMono.monotone (by omega)
    omega
  refine ⟨n - 1, by omega, ?_, ?_⟩
  · have hlt : n - 1 < n := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · rwa [show 2 * (n - 1) + 2 = 2 * n by omega]

/-- Finite prime-sandwich bounds for indices 25 <= j <= 6001 (p_6001 = 59377). -/
def H1 : Prop := ∀ j : ℕ, 25 ≤ j → j ≤ 6001 →
  1.05 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ∧
  (Nat.nth Nat.Prime j : ℝ) ≤ 1.25 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)

/-- Finite base-range certification: primorial P_222 < 2^1944 and the H3 inequality for 111 <= m < 500. -/
def H2 : Prop :=
  (∏ j ∈ Finset.range 222, Nat.nth Nat.Prime j) < 2 ^ 1944 ∧
  ∀ k m : ℕ, 0 < k → 111 ≤ m → m < 500 →
    k * k ≤ (∏ j ∈ Finset.range (2 * m + 2), Nat.nth Nat.Prime j) →
    1000 ≤ (k * k).divisors.card →
    let A := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i)
    let C := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime (2 * i + 1)
    16 * (Nat.log 2 A + 1) ^ 2 * C * ((k * k).divisors.card + 1) ^ 2 ≤ A * 16 ^ m

theorem main : H1 → H2 → OMA.R_oeis_a141406_R2.H3 := by
  intro hsand ⟨hP222, hcaseC⟩ k hk
  obtain ⟨m, hm111, hlt, hle⟩ := exists_max_m hP222 k hk
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  clear hk hP222
  refine ⟨m, by omega, ?_, ?_⟩
  · change A_seq m * C_seq m < k * k
    rw [A_mul_C_eq_P]
    exact hlt
  · change 16 * (Nat.log 2 (A_seq m) + 1) ^ 2 * C_seq m * ((k * k).divisors.card + 1) ^ 2 ≤
      A_seq m * 16 ^ m
    by_cases htau : (k * k).divisors.card < 1000
    · apply small_tau_case k m hm111 htau
      by_cases hm3000 : m < 3000
      · have hs := (hsand (2 * m + 1) (by omega) (by omega)).2
        have hm_r : (111 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm111
        have h1 : ((2 * m + 1 + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by push_cast; linarith
        have h2 : log ((2 * m + 1 + 1 : ℕ) : ℝ) ≤ log (3 * (m : ℝ)) := log_le_log (by positivity) h1
        have h3 : 0 ≤ log ((2 * m + 1 + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1 + 1))
        nlinarith
      · have h1 := nthP_le_3000 (n := 2 * m + 1) (by omega)
        have hm_r : (111 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm111
        have h2 : ((2 * m + 1 : ℕ) : ℝ) ≤ (7 / 3 : ℝ) * (m : ℝ) := by push_cast; linarith
        have h3 : log ((2 * m + 1 : ℕ) : ℝ) ≤ log (3 * (m : ℝ)) := log_le_log (by positivity) (by push_cast; linarith)
        have h4 : 0 ≤ log ((2 * m + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1))
        nlinarith
    · have htau' : 1000 ≤ (k * k).divisors.card := not_lt.mp htau
      by_cases hm500 : m < 500
      · exact hcaseC k m hk_pos hm111 hm500 hle htau'
      · by_cases hm3000 : m < 3000
        · exact caseB_proof hsand k m hk_pos (not_lt.mp hm500) hm3000 hle htau'
        · exact caseA_proof k m hk_pos (not_lt.mp hm3000) hle htau'

end OMA.R_oeis_a141406_R2_H3_R1
