import OMAStatements.S_oeis_a206722

-- Reduction oeis-a206722.R2 of A206722
-- Credit: @teamwong111

/-!
The prime-counting estimate is Axler, Integers 18 (2018), A52, Corollary 1,
third column, multiplied through by the denominator and by log x.
The record-gap strategy follows Kourbatov, JIS 18 (2015), 15.11.2, section 4.
Here we keep the exact x log(1 + g/x) in the record test. This allows larger
gaps than testing g against the same bound. The transfer to later primes
therefore needs a bound on how fast this logarithmic expression increases.
-/

namespace OMA.R_oeis_a206722_R2

open Real OMA.S_oeis_a206722

/-- An explicit upper estimate for the prime-counting function. -/
def H1 : Prop := ∀ x : ℕ, 89 ≤ x →
  (Nat.primeCounting x : ℝ) *
    (log x ^ 2 - log x - 1 - 3.15 / log x - 14.25 / log x ^ 2) < x * log x

/-- Only strict new record gaps, starting with the gap from 89 to 97. -/
def H2 : Prop := ∀ n : ℕ, 24 ≤ n →
  (∀ m : ℕ, 1 ≤ m → m < n → p (m + 1) - p m < p (n + 1) - p n) →
  (p n : ℝ) * (log (p (n + 1)) - log (p n)) ≤
    log (p n) ^ 2 - log (p n) - 1 - 3.15 / log (p n) - 14.25 / log (p n) ^ 2

lemma log_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ (a - b) / b := by
  rw [← log_div ha.ne' hb.ne', sub_div, div_self hb.ne']
  exact log_le_sub_one_of_pos (div_pos ha hb)

/-- Use a tangent line to exp to bound the maximum of t^4 / exp t. -/
lemma fourth_bound {x : ℝ} (hx : 0 < x) (hl : 4 ≤ log x) :
    log x ^ 4 ≤ 6 * x := by
  have h : log x / 4 * exp 1 ≤ exp (log x / 4) := by
    calc
      _ ≤ exp (log x / 4 - 1) * exp 1 := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith [add_one_le_exp (log x / 4 - 1)]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  have he : (8 / 3 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have ht : 0 ≤ log x := by linarith
  have hb : log x / 4 * (8 / 3) ≤ exp (log x / 4) :=
    le_trans (mul_le_mul_of_nonneg_left he (by positivity)) h
  have hp := pow_le_pow_left₀ (by positivity) hb 4
  rw [← exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (log x / 4) = log x by push_cast; ring,
      exp_log hx] at hp
  linarith

/-- A passing record has enough room to control the change of the log test. -/
lemma curvature {x g : ℝ} (hx : 0 < x) (hl : 4 ≤ log x) (hg : 0 ≤ g)
    (h : x * (log (x + g) - log x) ≤ log x ^ 2 - log x) :
    g ^ 2 / (x + g) ≤ 6 := by
  have hxg : 0 < x + g := by positivity
  have ht : x * g / (x + g) ≤ log x ^ 2 - log x := by
    have hk := log_step hx hxg
    rw [show x - (x + g) = -g by ring, neg_div] at hk
    rw [mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hx.le) h
  have ht0 : 0 ≤ x * g / (x + g) := by positivity
  have hb : (log x ^ 2 - log x) ^ 2 + 6 * (log x ^ 2 - log x) ≤ 6 * x := by
    nlinarith only [fourth_bound hx hl, hl, mul_nonneg (sq_nonneg (log x))
      (show 0 ≤ 2 * log x - 7 by linarith)]
  have hq : (x * g / (x + g)) ^ 2 + 6 * (x * g / (x + g)) ≤ 6 * x :=
    le_trans (add_le_add (pow_le_pow_left₀ ht0 ht 2) (by linarith)) hb
  have hs : (x * g / (x + g)) ^ 2 ≤ 6 * (x ^ 2 / (x + g)) := by
    rw [show x ^ 2 / (x + g) = x - x * g / (x + g) by field_simp; ring]
    linarith
  rw [div_pow, mul_pow] at hs
  field_simp at hs ⊢
  exact hs

/-- Transfer a log test at x to a later start y with the same gap g. -/
lemma shift {x y g : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hg : 0 ≤ g)
    (hc : g ^ 2 / (x + g) ≤ 6) :
    y * (log (y + g) - log y) - x * (log (x + g) - log x) ≤
      6 * (log y - log x) := by
  have hy : 0 < y := hx.trans_le hxy
  have hxg : 0 < x + g := by positivity
  have hyg : 0 < y + g := by positivity
  have hu := log_step (div_pos hyg hy) (div_pos hxg hx)
  rw [log_div hyg.ne' hy.ne', log_div hxg.ne' hx.ne'] at hu
  have hv := log_step hyg hy
  have hw := log_step hx hy
  calc
    _ = (y - x) * (log (y + g) - log y) +
        x * ((log (y + g) - log y) - (log (x + g) - log x)) := by ring
    _ ≤ (y - x) * ((y + g - y) / y) + x * (((y + g) / y - (x + g) / x) / ((x + g) / x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hxy))
        (mul_le_mul_of_nonneg_left hu hx.le)
    _ = (y - x) / y * (g ^ 2 / (x + g)) := by field_simp; ring
    _ ≤ (y - x) / y * 6 := mul_le_mul_of_nonneg_left hc (div_nonneg (sub_nonneg.mpr hxy) hy.le)
    _ ≤ _ := by rw [show y - x = -(x - y) by ring, neg_div]; linarith

lemma transfer {x y g : ℝ} (hx : 0 < x) (hl : 4 ≤ log x) (hxy : x ≤ y) (hg : 0 ≤ g)
    (h : x * (log (x + g) - log x) ≤
      log x ^ 2 - log x - 1 - 3.15 / log x - 14.25 / log x ^ 2) :
    y * (log (y + g) - log y) ≤
      log y ^ 2 - log y - 1 - 3.15 / log y - 14.25 / log y ^ 2 := by
  have hp : 0 < log x := by linarith
  have hm := log_le_log hx hxy
  have hb := curvature hx hl hg (by
    linarith [show 0 ≤ 3.15 / log x by positivity,
      show 0 ≤ 14.25 / log x ^ 2 by positivity])
  have h1 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3.15 by norm_num) hp hm
  have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 14.25 by norm_num)
    (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hm 2)
  nlinarith only [h, h1, h2, shift hx hxy hg hb, mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ log y + log x - 7 by linarith)]

-- The finite prime table method is adapted from @faddat, following @dogaozden.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d534e27b6aef3a9bdd21f5c090ce71aab7741b/proofs/oeis-a206722.R1.H1.lean (via LTS Wiki)
lemma initial : p 24 = 89 ∧ ∀ n : ℕ, 1 ≤ n → n < 24 →
    p (n + 1) ^ n < p n ^ (n + 1) ∧ p (n + 1) - p n < p 25 - p 24 := by
  let t (n : ℕ) : ℕ :=
    [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
      67, 71, 73, 79, 83, 89, 97].getD n 0
  have cert : ∀ i < 26, 1 ≤ i → Nat.Prime (t i) ∧ Nat.count Nat.Prime (t i) = i - 1 := by
    dsimp only [t]
    decide +kernel
  have eqn (i : ℕ) (hi : 1 ≤ i) (hi' : i < 26) : p i = t i := by
    obtain ⟨hp, hc⟩ := cert i hi' hi
    rw [p, ← hc, Nat.nth_count hp]
  have cmp : ∀ i < 24, 1 ≤ i → t (i + 1) ^ i < t i ^ (i + 1) ∧
      t (i + 1) - t i < t 25 - t 24 := by
    dsimp only [t]
    decide +kernel
  constructor
  · rw [eqn 24 (by decide) (by decide)]
    rfl
  intro n hn hn'
  rw [eqn (n + 1) (by omega) (by omega), eqn n hn (by omega),
      eqn 25 (by decide) (by decide), eqn 24 (by decide) (by decide)]
  exact cmp n hn' hn

/-- The first index achieving the larger of the two gaps is a global record. -/
lemma record_for (g : ℕ → ℕ) (h : ∀ i, 1 ≤ i → i < 24 → g i < g 24)
    (n : ℕ) (hn : 24 ≤ n) :
    ∃ m, 24 ≤ m ∧ m ≤ n ∧ g n ≤ g m ∧ ∀ i, 1 ≤ i → i < m → g i < g m := by
  have hex : ∃ m, 24 ≤ m ∧ m ≤ n ∧ max (g 24) (g n) ≤ g m := by
    rcases le_total (g 24) (g n) with hl | hl
    · exact ⟨n, hn, le_rfl, max_le hl le_rfl⟩
    · exact ⟨24, le_rfl, hn, max_le le_rfl hl⟩
  have hm := Nat.find_spec hex
  obtain ⟨h24, hgn⟩ := max_le_iff.mp hm.2.2
  refine ⟨Nat.find hex, hm.1, hm.2.1, hgn, ?_⟩
  intro i hi him
  by_cases hi' : i < 24
  · exact (h i hi hi').trans_le h24
  by_contra! hbad
  exact Nat.find_min hex him ⟨le_of_not_gt hi', him.le.trans hm.2.1, hm.2.2.trans hbad⟩

lemma p_mono : Monotone p :=
  (Nat.nth_monotone Nat.infinite_setOfPred_prime).comp
    (show Monotone (fun n : ℕ => n - 1) from fun _ _ h => Nat.sub_le_sub_right h 1)

lemma count_p {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting (p n) = n := by
  unfold Nat.primeCounting Nat.primeCounting' p
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime, Nat.sub_add_cancel hn]

lemma small_roots {n : ℕ} (hn : 1 ≤ n) (hl : n < 24) :
    (p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (p n : ℝ) ^ (1 / (n : ℝ)) := by
  have hx : 0 < (p n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos
  have hy : 0 < (p (n + 1) : ℝ) := hx.trans_le (by exact_mod_cast p_mono (Nat.le_succ n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (p (n + 1) : ℝ) ^ n < (p n : ℝ) ^ (n + 1) := by
    exact_mod_cast (initial.2 n hn hl).1
  have hk := log_lt_log (by positivity) hi
  rw [log_pow, log_pow] at hk
  apply (log_lt_log_iff (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)).mp
  rw [log_rpow hy, log_rpow hx, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div]
  exact (div_lt_div_iff₀ (by positivity) hn').mpr (by linarith)

/-- The logarithmic inequality at records controls every subsequent gap. -/
lemma gap_at (n : ℕ) (hn : 24 ≤ n)
    (hr : ∀ k : ℕ, 24 ≤ k → k ≤ n →
      (∀ i : ℕ, 1 ≤ i → i < k → p (i + 1) - p i < p (k + 1) - p k) →
      (p k : ℝ) * (log (p (k + 1)) - log (p k)) ≤
        log (p k) ^ 2 - log (p k) - 1 - 3.15 / log (p k) - 14.25 / log (p k) ^ 2) :
    (p n : ℝ) * (log (p (n + 1)) - log (p n)) ≤
      log (p n) ^ 2 - log (p n) - 1 - 3.15 / log (p n) - 14.25 / log (p n) ^ 2 := by
  obtain ⟨m, hm, hmn, hgap, hrec⟩ := record_for (fun i => p (i + 1) - p i)
    (fun i hi hi' => (initial.2 i hi hi').2) n hn
  have h89 : 89 ≤ (p m : ℝ) := by
    exact_mod_cast (initial.1.ge.trans (p_mono hm))
  have hx : 0 < (p m : ℝ) := by linarith
  have hl : 4 ≤ log (p m) := by
    apply le_of_lt ((lt_log_iff_exp_lt hx).mpr _)
    have h4 : exp 4 = exp 1 ^ 4 := by
      rw [← exp_nat_mul]
      norm_num
    rw [h4]
    linarith [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4]
  have hxy : (p m : ℝ) ≤ p n := by exact_mod_cast p_mono hmn
  have hy := hx.trans_le hxy
  let g : ℝ := (p (m + 1) : ℝ) - p m
  have hg : 0 ≤ g := sub_nonneg.mpr (by exact_mod_cast p_mono (Nat.le_succ m))
  have hnext : (p (n + 1) : ℝ) ≤ p n + g := by
    apply sub_le_iff_le_add'.mp
    have hcast : ((p (n + 1) - p n : ℕ) : ℝ) ≤ ((p (m + 1) - p m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_sub (p_mono (Nat.le_succ n)), Nat.cast_sub (p_mono (Nat.le_succ m))] at hcast
    exact hcast
  have hpos : (0 : ℝ) < p (n + 1) := hy.trans_le (by exact_mod_cast p_mono (Nat.le_succ n))
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (log_le_log hpos hnext) (le_refl (log (p n)))) hy.le) ?_
  apply transfer hx hl hxy hg
  rw [show (p m : ℝ) + g = p (m + 1) by unfold g; ring]
  exact hr m hm hmn hrec

/-- A finite list suffices up to any index through which it contains every record. -/
lemma roots_of_records (hc : H1) (n : ℕ) (hn : 1 ≤ n)
    (hr : ∀ k : ℕ, 24 ≤ k → k ≤ n →
      (∀ i : ℕ, 1 ≤ i → i < k → p (i + 1) - p i < p (k + 1) - p k) →
      (p k : ℝ) * (log (p (k + 1)) - log (p k)) ≤
        log (p k) ^ 2 - log (p k) - 1 - 3.15 / log (p k) - 14.25 / log (p k) ^ 2) :
    (p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (p n : ℝ) ^ (1 / (n : ℝ)) := by
  by_cases hl : n < 24
  · exact small_roots hn hl
  have h24 := le_of_not_gt hl
  have h89 := initial.1.ge.trans (p_mono h24)
  have hprime := hc (p n) h89
  rw [count_p hn] at hprime
  have hx : 0 < (p n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos
  have hy : 0 < (p (n + 1) : ℝ) := hx.trans_le (by exact_mod_cast p_mono (Nat.le_succ n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gap_at n h24 hr) hn'.le) hprime
  have ht : (n : ℝ) * (log (p (n + 1)) - log (p n)) < log (p n) := by
    apply (mul_lt_mul_iff_right₀ hx).mp
    linarith only [hm]
  apply (log_lt_log_iff (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)).mp
  rw [log_rpow hy, log_rpow hx, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div]
  apply (div_lt_div_iff₀ (by positivity) hn').mpr
  push_cast
  linarith only [ht]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206722.main := by
  intro hc hr n hn
  exact roots_of_records hc n hn (fun k hk _ => hr k hk)

end OMA.R_oeis_a206722_R2
