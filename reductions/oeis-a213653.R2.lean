import OMAStatements.S_oeis_a213653

-- Reduction oeis-a213653.R2 of A213653: Least semiprime whose digital sum is n, or 0 if no such integer exists.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a213653_R2

open ArithmeticFunction

/- Write n = 9*k + c - 3 with 2 ≤ c ≤ 10. Residue 8 uses c = 2 at
the next width, which keeps the deficit equal to two even across a carry.
The case c = 3 is impossible for a large semiprime.

The following are sufficient conditions. The first two assert a bound on
the least semiprime stronger than the claimed last digit alone. They
replace the unbounded search over widths by at most k(k+1)/2 pairs at
each (k,c). The last condition tests only the ordering against even
competitors. No hypothesis uses digit sums or a minimum. -/


-- Decimal and finite-range lemmas from the first reduction by @intellicoins1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L51-L117 (via LTS Wiki)
private lemma digitSum_div_mod (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.sum_cons]

/-- Complementing below a leading digit followed by nines complements the digit sum. -/
lemma decimal_complement_sum {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10) (k : ℕ)
    {s : ℕ} (hs : s < c * 10^k) :
    (Nat.digits 10 (c * 10^k - 1 - s)).sum + (Nat.digits 10 s).sum =
      c - 1 + 9 * k := by
  induction k generalizing s with
  | zero =>
      simp only [pow_zero, mul_one] at hs
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      have digit (n : ℕ) (hn : n < 10) : (Nat.digits 10 n).sum = n := by
        rw [digitSum_div_mod, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
        simp
      rw [digit _ (by omega), digit _ (by omega)]
      omega
  | succ k ih =>
      have hq : s / 10 < c * 10^k := by
        rw [pow_succ, ← mul_assoc] at hs
        omega
      have he : c * 10^(k+1) - 1 - s =
          (c * 10^k - 1 - s / 10) * 10 + (9 - s % 10) := by
        rw [pow_succ, ← mul_assoc]
        omega
      rw [digitSum_div_mod (c * 10^(k+1) - 1 - s), digitSum_div_mod s, he]
      have hr : (9 - s % 10) < 10 := by omega
      have hmod : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) % 10 =
          9 - s % 10 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hdiv : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) / 10 =
          c * 10^k - 1 - s / 10 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hr,
          Nat.zero_add]
      rw [hmod, hdiv]
      have hh := ih hq
      omega

private lemma digitSum_pos {n : ℕ} (hn : n ≠ 0) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  exact Nat.pos_of_ne_zero (fun hsum =>
    Nat.getLast_digit_ne_zero 10 hn
      ((List.sum_eq_zero_iff.mp hsum) _ (List.getLast_mem hne)))

private lemma decimal_sum_at_most_one {n : ℕ} (h : (Nat.digits 10 n).sum ≤ 1) :
    n = 0 ∨ ∃ j : ℕ, n = 10^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · exact Or.inl hn
      rw [digitSum_div_mod] at h
      have hn' : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rcases ih (n / 10) hn' (by omega) with hq | ⟨j, hq⟩
      · exact Or.inr ⟨0, by simp; omega⟩
      · have hp := digitSum_pos (n := n / 10) (by rw [hq]; positivity)
        have hz : n % 10 = 0 := by omega
        exact Or.inr ⟨j+1, by rw [pow_succ]; omega⟩

/-- A positive integer of decimal digit sum one is a power of ten. -/
lemma decimal_sum_one {n : ℕ} (h : (Nat.digits 10 n).sum = 1) :
    ∃ j : ℕ, n = 10^j := by
  rcases decimal_sum_at_most_one h.le with hz | hp
  · simp [hz] at h
  · exact hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L338-L351 (via LTS Wiki)
/-- Divisibility by 3 turns semiprimality into primality of the quotient. -/
lemma semiprime_iff_prime_third_of_digitSum {s : ℕ}
    (h : 3 ∣ (Nat.digits 10 s).sum) :
    ArithmeticFunction.cardFactors s = 2 ↔ (s / 3).Prime := by
  have hm : s % 3 = (Nat.digits 10 s).sum % 3 :=
    Nat.modEq_digits_sum 3 10 (by decide) s
  rw [Nat.mod_eq_zero_of_dvd h] at hm
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  by_cases hq : q = 0
  · simp [hq, Nat.not_prime_zero]
  rw [Nat.mul_div_right q (by decide), ArithmeticFunction.cardFactors_mul (by decide) hq,
    ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L380-L405 (via LTS Wiki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma six_semiprime {s : ℕ} (h : cardFactors s = 2) (hd : 6 ∣ s) : s = 6 := by
  obtain ⟨u,rfl⟩ := hd
  have hu : u ≠ 0 := by intro he; simp [he] at h
  have eq : cardFactors (6*u) = 2 + cardFactors u := by
    rw [cardFactors_mul (by decide) hu]
    have h6 : cardFactors 6 = 2 := by decide +kernel
    rw [h6]
  rw [eq] at h
  have hz : cardFactors u = 0 := by omega
  have he := (cardFactors_eq_zero_iff_eq_zero_or_one.mp hz).resolve_left hu
  simp [he]

/- Digit-sum multiple of three forces a sufficiently large semiprime to be odd. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma not_even_of_sum {s : ℕ} (hf : cardFactors s = 2)
    (hdiv : 3 ∣ (Nat.digits 10 s).sum) (hsum : 6 < (Nat.digits 10 s).sum) : ¬2 ∣ s := by
  intro he
  have hthree : 3 ∣ s := Nat.three_dvd_iff s |>.mpr hdiv
  have hsix : 6 ∣ s := by omega
  have eq := six_semiprime hf hsix
  subst s
  have dd : (Nat.digits 10 6).sum = 6 := by decide +kernel
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L476-L585 (via LTS Wiki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma witness_good (n : ℕ) (hn : 1 ≤ n) (upper : n ≤ 26) (hne : n ≠ 18) :
    cardFactors (([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0) = 2 ∧ (Nat.digits 10 (([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0)).sum = n := by
  interval_cases n <;> first | omega | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma witness_bound (n : ℕ) (hn : n ≤ 26) (hne : n ≠ 2) : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 < 900 := by
  interval_cases n <;> first | omega | decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma nine_semiprime {m : ℕ} (hm : cardFactors m = 2) (hd : 9 ∣ m) : m = 9 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := by intro h; simp [h] at hm
  have eq : cardFactors (9*k) = 2 + cardFactors k := by
    rw [cardFactors_mul (by decide) hk]
    have h9 : cardFactors 9 = 2 := by decide +kernel
    rw [h9]
  rw [eq] at hm
  have : cardFactors k = 0 := by omega
  have hk1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp this).resolve_left hk
  simp [hk1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma finite_small : ∀ m : Fin 900, 278 < m.val → cardFactors m.val = 2 →
    (Nat.digits 10 m.val).sum ≤ 26 → m.val % 10 ≠ 9 →
    ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD (Nat.digits 10 m.val).sum 0 < m.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma powers_of_digits (ds : List ℕ) :
    ∃ js : List ℕ, js.length = ds.sum ∧ (∀ j ∈ js, j < ds.length) ∧
      (js.map (10^·)).sum = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
      obtain ⟨js, hlen, hmax, hsum⟩ := ih
      refine ⟨List.replicate d 0 ++ js.map Nat.succ, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro j hj
        simp only [List.mem_append, List.mem_replicate, List.mem_map, List.length_cons] at hj ⊢
        rcases hj with ⟨_, rfl⟩ | ⟨i, hi, rfl⟩
        · omega
        · exact Nat.succ_lt_succ (hmax i hi)
      · simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append_nat,
          List.sum_replicate, smul_eq_mul, Nat.mul_one, List.map_map, Function.comp_def,
          pow_succ', List.sum_map_mul_left, hsum, Nat.ofDigits_cons]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma sum_two_check : ∀ m : Fin 10001, (Nat.digits 10 m.val).sum = 2 →
    cardFactors m.val ≠ 2 := by
  intro m digit
  obtain ⟨js, hlen, _, hsum⟩ := powers_of_digits (Nat.digits 10 m.val)
  rw [digit] at hlen
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hlen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.ofDigits_digits] at hsum
  have id : m.val = 10^i + 10^j := hsum.symm
  have onei : 1 ≤ 10^i := Nat.one_le_pow i 10 (by decide)
  have onej : 1 ≤ 10^j := Nat.one_le_pow j 10 (by decide)
  have hi : i < 4 := by
    by_contra bad
    have lb : 10^4 ≤ 10^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := m.isLt
    norm_num at lb
    omega
  have hj : j < 4 := by
    by_contra bad
    have lb : 10^4 ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := m.isLt
    norm_num at lb
    omega
  have chk : cardFactors (10^i + 10^j) ≠ 2 := by
    interval_cases i <;> interval_cases j <;> decide +kernel
  simpa only [id] using chk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma base {n m : ℕ} (hn : n ≤ 26)
    (h : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (hm : 278 < m) (h10001 : m ≠ 10001) : m % 10 = 9 := by
  have fact : cardFactors m = 2 := h.1.1
  have dig : (Nat.digits 10 m).sum = n := h.1.2
  have npos : 1 ≤ n := by
    have hne : m ≠ 0 := by omega
    have hne' : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
    have nz := Nat.getLast_digit_ne_zero 10 hne
    have nzsum : 0 < (Nat.digits 10 m).sum := Nat.pos_of_ne_zero (fun z => nz (List.sum_eq_zero_iff.mp z _ (List.getLast_mem hne')))
    omega
  have n18 : n ≠ 18 := by
    intro eq
    have : 9 ∣ m := Nat.nine_dvd_iff m |>.mpr (by rw [dig, eq]; decide)
    have := nine_semiprime fact this
    omega
  have good := witness_good n npos hn n18
  have bound : m ≤ ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 := h.2 good
  by_cases n2 : n = 2
  · have hw : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 = 10001 := by simp [n2]
    have mlt : m < 10001 := by omega
    have bad := sum_two_check ⟨m,mlt⟩ (by simpa [dig] using n2)
    exact (bad fact).elim
  · have lt : m < 900 := lt_of_le_of_lt bound (witness_bound n hn n2)
    by_contra hmod
    have bad := finite_small ⟨m,lt⟩ hm fact (by simpa [dig] using hn) hmod
    have : ([0,10,10001,21,4,14,6,25,26,9,46,38,39,49,77,69,169,278,0,289,299,489,589,689,699,799,899] : List ℕ).getD n 0 < m := by simpa [dig] using bad
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L6463-L6483 (via LTS Wiki)
private lemma pow_sum_one (j : ℕ) : (Nat.digits 10 (10^j)).sum = 1 := by
  rw [← mul_one (10^j), Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 1)]
  simp

private lemma one_add_pow_sum_two (j : ℕ) : (Nat.digits 10 (1+10^j)).sum = 2 := by
  cases j with
  | zero => decide
  | succ j =>
    rw [pow_succ', Nat.digits_add 10 (by decide) 1 (10^j) (by decide) (Or.inl (by decide)),
      List.sum_cons, pow_sum_one]

private lemma pair_sum_two (i j : ℕ) : (Nat.digits 10 (10^i+10^j)).sum = 2 := by
  induction i generalizing j with
  | zero => simpa only [pow_zero] using one_add_pow_sum_two j
  | succ i ih =>
    cases j with
    | zero => simpa only [pow_zero, Nat.add_comm (10^(i+1))] using one_add_pow_sum_two (i+1)
    | succ j =>
      rw [pow_succ', pow_succ', ← Nat.mul_add,
        Nat.digits_base_mul (by decide : 1 < 10) (by positivity)]
      simpa using ih j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a213653.R1.lean#L6510-L6516 (via LTS Wiki)
private lemma half (u : ℕ) (hu : 2 ≤ u) (even : u % 2 = 0) :
    cardFactors u = 2 ↔ (u/2).Prime := by
  have e : 2 * (u/2) = u := by omega
  have h := cardFactors_mul (m:=2) (n:=u/2) (by decide) (by omega)
  rw [e, cardFactors_eq_one_iff_prime.mpr Nat.prime_two] at h
  rw [← cardFactors_eq_one_iff_prime]
  omega

/-- An offending deficit strictly above two must have a single units digit
and exactly one nonzero digit to its left. -/
lemma bad_deficit {x : ℕ} (h : (Nat.digits 10 x).sum = 2)
    (h0 : x % 10 ≠ 0) (h2 : 2 < x) : ∃ t : ℕ, 1 ≤ t ∧ x = 10^t + 1 := by
  rw [digitSum_div_mod] at h
  have pos : x / 10 ≠ 0 := by
    intro hq
    simp [hq] at h
    omega
  have := digitSum_pos pos
  obtain ⟨t, ht⟩ := decimal_sum_one (n := x / 10) (by omega)
  exact ⟨t+1, by omega, by rw [pow_succ]; omega⟩

/-- Every semiprime with the specified two-position deficit bounds the
minimum, including in the carry case c = 2. Truncated subtraction giving
zero is impossible because the number has two prime factors. -/
lemma pair_bound {n m k c i j : ℕ}
    (least : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (hc : 2 ≤ c) (hu : c ≤ 10) (hn : n + 3 = 9*k + c)
    (hs : cardFactors (c * 10^k - 1 - (10^i + 10^j)) = 2) :
    m + 1 + (10^i + 10^j) ≤ c * 10^k := by
  have ne : c * 10^k - 1 - (10^i + 10^j) ≠ 0 := by
    intro h
    simp [h] at hs
  have hsum := decimal_complement_sum (by omega : 1 ≤ c) hu k
    (show 10^i + 10^j < c * 10^k by omega)
  rw [pair_sum_two] at hsum
  have hle := least.2 (show c * 10^k - 1 - (10^i + 10^j) ∈
      {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} from ⟨hs, by omega⟩)
  omega

/-- Once a positive pair is known, the only potential obstruction is a
prime half with exponent strictly larger than both positions. -/
lemma obstruction {n m k c i j : ℕ}
    (least : IsLeast {s : ℕ | cardFactors s = 2 ∧ (Nat.digits 10 s).sum = n} m)
    (large : 278 < m) (hk : 3 ≤ k) (hc : 2 ≤ c) (hu : c ≤ 10)
    (hn : n + 3 = 9*k + c) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hs : cardFactors (c * 10^k - 1 - (10^i + 10^j)) = 2)
    (bad : m % 10 ≠ 9) :
    ¬ 3 ∣ c ∧ ∃ t : ℕ, i < t ∧ j < t ∧ t ≤ k ∧ m = c * 10^k - 2 - 10^t ∧
      ((c * 10^k - 2 - 10^t) / 2).Prime := by
  have bound := pair_bound least hc hu hn hs
  have li : 10^1 ≤ 10^i := Nat.pow_le_pow_right (by decide) hi
  have lj : 10^1 ≤ 10^j := Nat.pow_le_pow_right (by decide) hj
  have dig : (Nat.digits 10 m).sum = n := least.1.2
  have hsum := decimal_complement_sum (by omega : 1 ≤ c) hu k
    (show m < c * 10^k by omega)
  have hbase : 10 ∣ c * 10^k := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) _
  obtain ⟨t, ht, he⟩ := bad_deficit (x := c * 10^k - 1 - m)
    (by omega) (by omega) (by omega)
  have heq : m = c * 10^k - 2 - 10^t := by omega
  have ht10 : 10 ∣ 10^t := dvd_pow_self 10 (by omega)
  have even : m % 2 = 0 := by omega
  refine ⟨?_, t, ?_, ?_, ?_, heq, ?_⟩
  · intro h3
    exact not_even_of_sum least.1.1 (by omega) (by omega) (by omega)
  · by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h
    omega
  · by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h
    omega
  · by_contra! h
    have hpow : 10^(k+1) ≤ 10^t := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hpow
    have := Nat.mul_le_mul_right (10^k) hu
    omega
  · rw [← heq]
    exact (half m (by omega) even).mp least.1.1

/-- For sums divisible by three, find a prime after division by three. -/
def H1 : Prop :=
  ∀ k c : ℕ, 3 ≤ k → (c = 6 ∨ c = 9) →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      ((c * 10^k - 1 - (10^i + 10^j)) / 3).Prime

/-- For the other six classes, find a product of two primes. -/
def H2 : Prop :=
  ∀ k c : ℕ, 3 ≤ k → 2 ≤ c → c ≤ 10 → ¬ 3 ∣ c →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors (c * 10^k - 1 - (10^i + 10^j)) = 2

/-- A prime half at position t requires a pair reaching at least t.
Position 1 is automatic from any positive pair. -/
def H3 : Prop :=
  ∀ k c t : ℕ, 3 ≤ k → 2 ≤ c → c ≤ 10 → ¬ 3 ∣ c → 2 ≤ t → t ≤ k →
    ((c * 10^k - 2 - 10^t) / 2).Prime →
    ∃ i j : ℕ, t ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors (c * 10^k - 1 - (10^i + 10^j)) = 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a213653.main := by
  intro third cover order n m least large except
  by_cases small : n ≤ 26
  · exact base small least large except
  have dig : (Nat.digits 10 m).sum = n := least.1.2
  have nonzero : ¬ 9 ∣ n := by
    intro hd
    have := nine_semiprime least.1.1 (Nat.nine_dvd_iff m |>.mpr (by rw [dig]; exact hd))
    omega
  obtain ⟨k, c, hk, hc, hu, hn⟩ :
      ∃ k c : ℕ, 3 ≤ k ∧ 2 ≤ c ∧ c ≤ 10 ∧ n + 3 = 9*k + c :=
    ⟨(n+1)/9, (n+1)%9 + 2, by omega, by omega, by omega, by omega⟩
  have witness : ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧
      cardFactors (c * 10^k - 1 - (10^i + 10^j)) = 2 := by
    by_cases h3 : 3 ∣ c
    · obtain ⟨i, j, hi, hik, hj, hjk, hp⟩ := third k c hk (by omega)
      refine ⟨i, j, hi, hj, ?_⟩
      have li : 10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) hik
      have lj : 10^j ≤ 10^k := Nat.pow_le_pow_right (by decide) hjk
      have := Nat.mul_le_mul_right (10^k) (show 6 ≤ c by omega)
      have pos : 0 < 10^k := by positivity
      have hs := decimal_complement_sum (by omega : 1 ≤ c) hu k
        (show 10^i + 10^j < c * 10^k by omega)
      rw [pair_sum_two] at hs
      exact (semiprime_iff_prime_third_of_digitSum (by omega)).mpr hp
    · obtain ⟨i, j, hi, _, hj, _, hs⟩ := cover k c hk hc hu h3
      exact ⟨i, j, hi, hj, hs⟩
  obtain ⟨i, j, hi, hj, hs⟩ := witness
  by_contra bad
  obtain ⟨h3, t, hit, _, htk, heq, hp⟩ := obstruction least large hk hc hu hn hi hj hs bad
  obtain ⟨u, v, htu, _, hv, _, hpq⟩ := order k c t hk hc hu h3 (by omega) htk hp
  have := pair_bound least hc hu hn hpq
  have hpow : 10^t ≤ 10^u := Nat.pow_le_pow_right (by decide) htu
  have hvp : 10^1 ≤ 10^v := Nat.pow_le_pow_right (by decide) hv
  omega

end OMA.R_oeis_a213653_R2
