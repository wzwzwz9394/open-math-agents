import OMAReductions.R_Erdos1107_erdos_1107_R1

/-!
# Erdős 1107, r ≥ 3: primitive targets, prime dilations and single seeds

Split off a maximal r-th power, n = b t^r. Representation is inherited
by dilation, with no increase in the number of summands. Thus only
finitely many r-free bases b need any further work for each fixed r.

For each such b, H2 concerns just the sparse sequence b p^r with p
prime. H3 asks for one successful exponent per prime. Only finitely
many primes for each exceptional base will need this test. Indeed, if
no good multiplier divides t, then both the prime support of t and
the exponents on that support are bounded.
-/

namespace OMA.R_Erdos1107_erdos_1107_R1_H2_R1

open Filter Erdos1107
open scoped BigOperators

private theorem dilate {r m : ℕ} (t : ℕ) (hm : SumOfRPowerful r m) :
    SumOfRPowerful r (m * t ^ r) := by
  obtain ⟨s, hs, good, rfl⟩ := hm
  refine ⟨s.map (fun x => x * t ^ r), by simpa using hs, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    intro p hp
    obtain ⟨prime, dvd, nz⟩ := Nat.mem_primeFactors.mp hp
    rcases prime.dvd_mul.mp dvd with h | h
    · exact dvd_mul_of_dvd_left
        (good x hx p (Nat.mem_primeFactors.mpr ⟨prime, h, fun e => nz (by rw [e, zero_mul])⟩)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow h) r) _
  · clear hs good
    induction s with
    | nil => simp
    | cons a s ih => simp [ih, Nat.add_mul]

private theorem peel {r : ℕ} (hr : 3 ≤ r) (n : ℕ) (hn : 0 < n) :
    ∃ b t : ℕ, 0 < b ∧ (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) ∧ n = b * t ^ r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases free : ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ n
    · exact ⟨n, 1, hn, free, by simp⟩
    push Not at free
    obtain ⟨p, hp, m, em⟩ := free
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [em, h] at hn)
    have lt : m < n := by
      rw [em]
      exact lt_mul_of_one_lt_left hm (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0))
    obtain ⟨b, t, hb, hf, e⟩ := ih m lt hm
    exact ⟨b, p * t, hb, hf, by rw [em, e, mul_pow]; ring⟩

private theorem uniform {P : ℕ → ℕ → Prop} (h : ∀ b, ∀ᶠ t in atTop, P b t)
    (B : ℕ) : ∀ᶠ t in atTop, ∀ b < B, P b t := by
  induction B with
  | zero => exact Eventually.of_forall (by intros; omega)
  | succ B ih =>
    filter_upwards [ih, h B] with t hlt heq b hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with l | rfl
    · exact hlt b l
    · exact heq

private theorem multiplier_tail (P : ℕ → Prop)
    (hmul : ∀ t u : ℕ, P t → P (t * u))
    (hlarge : ∀ᶠ p : ℕ in atTop, Nat.Prime p → P p)
    (hseed : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ, P (p ^ k)) :
    ∀ᶠ t : ℕ in atTop, P t := by
  classical
  have hseed' (p : ℕ) : ∃ k : ℕ, Nat.Prime p → P (p ^ k) := by
    by_cases hp : Nat.Prime p
    · obtain ⟨k, hk⟩ := hseed p hp
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose k hk using hseed'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  let S := Finset.Ico 2 N
  let B := ∏ p ∈ S, p ^ k p
  refine eventually_atTop.mpr ⟨B + 1, ?_⟩
  intro t ht
  have ht0 : t ≠ 0 := by omega
  by_contra hn
  have hdiv (a : ℕ) (ha : a ∣ t) : ¬ P a := by
    intro hpa
    obtain ⟨u, hu⟩ := ha
    apply hn
    rw [hu]
    exact hmul a u hpa
  have hsub : t.primeFactors ⊆ S := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_Ico.mpr ⟨hpp.two_le, lt_of_not_ge ?_⟩
    intro hpN
    exact hdiv p (Nat.dvd_of_mem_primeFactors hp) (hN p hpN hpp)
  have hexp (p : ℕ) (hp : p ∈ t.primeFactors) : t.factorization p ≤ k p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    apply le_of_lt
    apply lt_of_not_ge
    intro hpk
    exact hdiv (p ^ k p) ((hpp.pow_dvd_iff_le_factorization ht0).mpr hpk) (hk p hpp)
  have hbound : t ≤ B := calc
    t = ∏ p ∈ t.primeFactors, p ^ t.factorization p :=
      Nat.prod_primeFactors_pow_factorization ht0
    _ ≤ ∏ p ∈ t.primeFactors, p ^ k p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hexp p hp))
    _ ≤ B := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _) ?_
      intro p hp _
      have hp2 := (Finset.mem_Ico.mp hp).1
      exact Nat.succ_le_of_lt (pow_pos (show 0 < p by omega) _)
  omega

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ᶠ b : ℕ in atTop,
    (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) → SumOfRPowerful r b

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ b : ℕ, 0 < b → (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) →
    ¬ SumOfRPowerful r b → ∀ᶠ p : ℕ in atTop, p.Prime → SumOfRPowerful r (b * p ^ r)

def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ b : ℕ, 0 < b → (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) →
    ¬ SumOfRPowerful r b → ∀ p : ℕ, p.Prime → ¬ SumOfRPowerful r (b * p ^ r) →
    ∃ k : ℕ, SumOfRPowerful r (b * (p ^ k) ^ r)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1107_erdos_1107_R1.H2 := by
  intro primTail primes seeds r hr
  obtain ⟨B, hB⟩ := eventually_atTop.1 (primTail r hr)
  have tails : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, 0 < b →
      (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) → SumOfRPowerful r (b * t ^ r) := by
    intro b
    by_cases h : 0 < b ∧ (∀ p : ℕ, p.Prime → ¬ p ^ r ∣ b) ∧ ¬ SumOfRPowerful r b
    · obtain ⟨hb, free, bad⟩ := h
      have grow : ∀ t u : ℕ, SumOfRPowerful r (b * t ^ r) →
          SumOfRPowerful r (b * (t * u) ^ r) := by
        intro t u ht
        rw [mul_pow, ← mul_assoc]
        exact dilate u ht
      have hit : ∀ p : ℕ, p.Prime → ∃ k : ℕ, SumOfRPowerful r (b * (p ^ k) ^ r) := by
        intro p hp
        by_cases ok : SumOfRPowerful r (b * p ^ r)
        · exact ⟨1, by simpa using ok⟩
        · exact seeds r hr b hb free bad p hp ok
      filter_upwards [multiplier_tail (fun t => SumOfRPowerful r (b * t ^ r))
        grow (primes r hr b hb free bad) hit] with t ht
      exact fun _ _ => ht
    · refine Eventually.of_forall ?_
      intro t hb free
      exact dilate t (by by_contra bad; exact h ⟨hb, free, bad⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (uniform tails B)
  refine eventually_atTop.2 ⟨B * T ^ r + 1, ?_⟩
  intro n hn
  obtain ⟨b, t, hb, free, e⟩ := peel hr n (by omega)
  rw [e]
  by_cases big : B ≤ b
  · exact dilate t (hB b big free)
  have ht : T ≤ t := by
    by_contra small
    have le : n ≤ B * T ^ r := by
      rw [e]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) r)
    omega
  exact hT t ht b (by omega) hb free

end OMA.R_Erdos1107_erdos_1107_R1_H2_R1
