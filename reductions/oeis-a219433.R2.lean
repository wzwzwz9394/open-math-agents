import OMAStatements.S_oeis_a219433

-- Reduction oeis-a219433.R2 of A219433.
-- Credit: @teamwong111
-- The two-exception argument builds on desk notes #777606 and #2414579.
-- The gcd certificate below was computed independently.

namespace OMA.R_oeis_a219433_R2

open Finset OMA.S_oeis_a219433

/-- The number of primes strictly below the exceptional prime. -/
def H1 : Prop := Nat.primeCounting' 7728803 = 522719

/-- At most one prime fails the totient divisibility test. The product has
one factor for each positive 3-smooth multiplier strictly below p. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ ¬ p ∣ Nat.totient
    (∏ m ∈ (Nat.divisors (6 ^ Nat.log 2 p)).filter (· < p), (p * m + 1))}.Subsingleton

/-- A factor congruent to one modulo p forces its cofactor to be one
modulo p too. Only one of them can exceed one. -/
lemma factor_eq {p m r : ℕ} (hp : p.Prime) (hm : m < p) (hr : r.Prime)
    (hd : r ∣ p * m + 1) (h : p ∣ r - 1) : r = p * m + 1 := by
  obtain ⟨k, hk⟩ := h
  have hr2 := hr.two_le
  have he : r = p * k + 1 := by omega
  have hpr : p + 1 ≤ r := by
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at he; omega)
    rw [he]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk0) 1
  obtain ⟨d, hd⟩ := hd
  have hdlt : d < p := by
    by_contra! hle
    have h1 := Nat.mul_le_mul hpr hle
    have h2 := Nat.mul_le_mul_left p hm.le
    nlinarith [hp.two_le]
  have hmod : p * m + 1 = p * (k * d) + d := by
    rw [hd, he, add_mul, one_mul, mul_assoc]
  have hone := congrArg (fun x => x % p) hmod
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hdlt] at hone
  simpa [← hone] using hd.symm

/-- For any subset of positive multipliers below p, the p-adic valuation
of the totient of the product counts exactly the prime values.
Repeated small factors have no effect on this valuation. -/
lemma count_prime_values {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 0 < m ∧ m < p) :
    (Nat.totient (∏ m ∈ s, (p * m + 1))).factorization p =
      (s.filter fun m => (p * m + 1).Prime).card := by
  let N := ∏ m ∈ s, (p * m + 1)
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hnd : ¬ p ∣ N := by
    intro hd
    obtain ⟨m, _, h⟩ := (hp.prime.dvd_finsetProd_iff (fun m => p * m + 1)).mp hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p m)).mpr h)
  have hf : N.primeFactors.filter (fun r => p ∣ r - 1) =
      (s.filter fun m => (p * m + 1).Prime).image (fun m => p * m + 1) := by
    ext r
    constructor
    · intro h
      obtain ⟨hr, hr1⟩ := mem_filter.mp h
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      obtain ⟨m, hm, hd⟩ := (hrp.prime.dvd_finsetProd_iff (fun m => p * m + 1)).mp hrd
      have he := factor_eq hp (hs m hm).2 hrp hd hr1
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, he ▸ hrp⟩, he.symm⟩
    · intro h
      obtain ⟨m, hm, rfl⟩ := mem_image.mp h
      obtain ⟨hms, hmp⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hmp, dvd_prod_of_mem (fun m => p * m + 1) hms, hn⟩, by simp⟩
  have ha := Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd N)
  have ha0 := ne_zero_of_dvd_ne_zero hn ha
  have hb0 : ∀ r ∈ N.primeFactors, r - 1 ≠ 0 := by
    intro r hr
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hr).one_lt)
  change (Nat.totient N).factorization p = _
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.factorization_mul ha0 (prod_ne_zero_iff.mpr hb0),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (h.trans ha)),
    zero_add, Nat.factorization_prod_apply hb0]
  rw [← sum_filter_of_ne (p := fun r => p ∣ r - 1)
    (fun r _ h => Nat.dvd_of_factorization_pos h), hf, sum_image]
  · calc
      _ = ∑ _m ∈ s.filter (fun m => (p * m + 1).Prime), (1 : ℕ) := by
        refine sum_congr rfl ?_
        intro m hm
        obtain ⟨hm0, hmp⟩ := hs m (mem_filter.mp hm).1
        rw [Nat.add_sub_cancel, Nat.factorization_mul hp.ne_zero hm0.ne',
          Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_lt hmp, add_zero]
      _ = _ := by simp
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel hab)

/-- The logarithmic exponent suffices for both prime powers. -/
lemma smooth_iff {p m : ℕ} (hm : m < p) :
    m ∣ 6 ^ Nat.log 2 p ↔ ∃ i j : ℕ, m = 2 ^ i * 3 ^ j := by
  rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp h
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hb
    exact ⟨i, j, hab.symm⟩
  · rintro ⟨i, j, rfl⟩
    have hi : 2 ^ i ≤ p := (Nat.le_mul_of_pos_right _ (by positivity)).trans hm.le
    have hj : 2 ^ j ≤ p := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hm.le)
    exact mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide) hi))
      (Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide) hj))

lemma totient_test {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.totient (∏ m ∈ (Nat.divisors (6 ^ Nat.log 2 p)).filter (· < p), (p * m + 1)) ↔
      ∃ i j : ℕ, 2 ^ i * 3 ^ j < p ∧ (p * (2 ^ i * 3 ^ j) + 1).Prime := by
  let s := (Nat.divisors (6 ^ Nat.log 2 p)).filter (· < p)
  have hs : ∀ m ∈ s, 0 < m ∧ m < p := by
    intro m hm
    obtain ⟨hd, lt⟩ := mem_filter.mp hm
    exact ⟨Nat.pos_of_mem_divisors hd, lt⟩
  have hn : Nat.totient (∏ m ∈ s, (p * m + 1)) ≠ 0 :=
    (Nat.totient_pos.mpr (prod_pos fun _ _ => Nat.succ_pos _)).ne'
  constructor
  · intro h
    have hpos := hp.factorization_pos_of_dvd hn h
    rw [count_prime_values hp s hs, card_pos] at hpos
    obtain ⟨m, hm⟩ := hpos
    obtain ⟨hms, hmp⟩ := mem_filter.mp hm
    have lt := (hs m hms).2
    obtain ⟨i, j, rfl⟩ := (smooth_iff lt).mp
      (Nat.mem_divisors.mp (mem_filter.mp hms).1).1
    exact ⟨i, j, lt, hmp⟩
  · rintro ⟨i, j, lt, hq⟩
    have hms : 2 ^ i * 3 ^ j ∈ s := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(smooth_iff lt).mpr ⟨i, j, rfl⟩, by positivity⟩, lt⟩
    apply Nat.dvd_of_factorization_pos
    rw [count_prime_values hp s hs]
    exact (card_pos.mpr ⟨_, mem_filter.mpr ⟨hms, hq⟩⟩).ne'



-- The certificate is the product of the distinct least prime factors of the
-- 184 candidates. Only the two bounds on each gcd need to be checked.
lemma exceptional (i j : ℕ) (h : 2 ^ i * 3 ^ j < 7728803) :
    ¬ Nat.Prime (7728803 * (2 ^ i * 3 ^ j) + 1) := by
  have hi : i < 23 := by
    by_contra! hi
    exact h.not_ge ((show 7728803 ≤ 2 ^ 23 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
        (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j < 15 := by
    by_contra! hj
    exact h.not_ge ((show 7728803 ≤ 3 ^ 15 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans
        (Nat.le_mul_of_pos_left _ (by positivity))))
  have cert : ∀ x : Fin 23, ∀ y : Fin 15,
      let m : ℕ := 2 ^ x.val * 3 ^ y.val
      let n := 7728803 * m + 1
      let d := Nat.gcd n
        296322889889593915559864216990083433312772472296808677123073723216602612102458167723053336884521129214163888336163255804891275690826981529135480686981481073905723032059974430
      m < 7728803 → 2 ≤ d ∧ d < n := by decide +kernel
  have hd := cert ⟨i, hi⟩ ⟨j, hj⟩ h
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left _ _) hd.1 hd.2
/-- Both conditions are necessary as well. In particular, a counterexample
to uniqueness refutes the original statement without computing any indices. -/
lemma necessary (h : type_of% @OMA.S_oeis_a219433.main) : H1 ∧ H2 := by
  have locate : ∀ p : ℕ, p.Prime →
      (¬ p ∣ Nat.totient (∏ m ∈ (Nat.divisors (6 ^ Nat.log 2 p)).filter (· < p),
        (p * m + 1))) → p = prime 522720 ∧ Nat.primeCounting' p = 522719 := by
    intro p hp hbad
    have hn : prime (Nat.primeCounting' p + 1) = p := by
      unfold prime
      rw [Nat.add_sub_cancel]
      exact Nat.nth_count hp
    have he : Nat.primeCounting' p + 1 = 522720 := by
      by_contra hne
      have hw := h _ (Nat.succ_pos _) hne
      rw [hn] at hw
      exact hbad ((totient_test hp).mpr hw)
    rw [he] at hn
    exact ⟨hn.symm, by omega⟩
  constructor
  · have hp : Nat.Prime 7728803 := by norm_num
    refine (locate _ hp ?_).2
    intro hd
    obtain ⟨i, j, lt, hq⟩ := (totient_test hp).mp hd
    exact exceptional i j lt hq
  · intro p hp q hq
    exact (locate p hp.1 hp.2).1.trans (locate q hq.1 hq.2).1.symm


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219433.main := by
  intro h1 h2 n hn hne
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  apply (totient_test hp).mp
  by_contra hbad
  have he : Nat.Prime 7728803 := by norm_num
  have eq : prime n = 7728803 := by
    apply h2 ⟨hp, hbad⟩
    refine ⟨he, fun h => ?_⟩
    obtain ⟨i, j, lt, hq⟩ := (totient_test he).mp h
    exact exceptional i j lt hq
  have hc : Nat.primeCounting' (prime n) = n - 1 := Nat.primeCounting'_nth_eq _
  rw [eq, h1] at hc
  omega

end OMA.R_oeis_a219433_R2

