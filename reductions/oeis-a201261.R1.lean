import OMAStatements.S_oeis_a201261

-- Reduction oeis-a201261.R1 of A201261: Primes of the form n^3 + 7.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a201261_R1

open scoped Classical

/- On the interval [z⁴, 2z⁴) the local sieve prediction is M / D. Each prime up
to z contributes the fraction of residue classes avoiding the roots of X³ + 7.
All three estimates are cross-multiplied, so they involve only natural numbers.
The constants are sufficient bounds, and no asymptotics are assumed in the proof. -/

/-- Lower sieve bound on arbitrarily large blocks, at the fourth-root cutoff. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ z : ℕ, b < z ∧
    let P := (Finset.range (z + 1)).filter Nat.Prime
    let D := ∏ p ∈ P, p
    let M := z ^ 4 * ∏ p ∈ P, ((Finset.range p).filter (fun r => ¬ p ∣ r ^ 3 + 7)).card
    let I := Finset.Ico (z ^ 4) (2 * z ^ 4)
    19 * M < 20 * D * (I.filter (fun n => z < (n ^ 3 + 7).minFac)).card

/-- Upper bound for losses to least prime factors between the cutoff and n. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ z : ℕ, b < z →
    let P := (Finset.range (z + 1)).filter Nat.Prime
    let D := ∏ p ∈ P, p
    let M := z ^ 4 * ∏ p ∈ P, ((Finset.range p).filter (fun r => ¬ p ∣ r ^ 3 + 7)).card
    let I := Finset.Ico (z ^ 4) (2 * z ^ 4)
    20 * D * (I.filter (fun n =>
          z < (n ^ 3 + 7).minFac ∧ (n ^ 3 + 7).minFac ≤ n)).card ≤ 16 * M

/-- Upper bound for products of two distinct primes both above n. -/
def H3 : Prop :=
  ∃ b : ℕ, ∀ z : ℕ, b < z →
    let P := (Finset.range (z + 1)).filter Nat.Prime
    let D := ∏ p ∈ P, p
    let M := z ^ 4 * ∏ p ∈ P, ((Finset.range p).filter (fun r => ¬ p ∣ r ^ 3 + 7)).card
    let I := Finset.Ico (z ^ 4) (2 * z ^ 4)
    20 * D * (I.filter (fun n =>
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ n ^ 3 + 7 = p * q)).card ≤ 3 * M

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/mse-1838931.R1.H2.R3.H1.R1.lean#L68-L88 (via LTS Wiki)
theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- A survivor cannot be a square. Its input is even, so the value is 3 modulo 4. -/
lemma survivor_not_square (n p : ℕ) (hn : 2 ≤ n) (hs : n < (n ^ 3 + 7).minFac) :
    n ^ 3 + 7 ≠ p * p := by
  have he : n % 2 = 0 := by
    by_contra h
    have ho : n % 2 = 1 := by omega
    have hd : 2 ∣ n ^ 3 + 7 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, ho]
    have := Nat.minFac_le_of_dvd (le_refl 2) hd
    omega
  have hm : (n ^ 3 + 7) % 4 = 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
    rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with h | h <;> rw [h]
  intro h
  rw [h, Nat.mul_mod] at hm
  have hl := Nat.mod_lt p (by decide : 0 < 4)
  interval_cases p % 4 <;> norm_num at hm

lemma composite_survivor (n : ℕ) (hn : 2 ≤ n) (hs : n < (n ^ 3 + 7).minFac)
    (hc : ¬ (n ^ 3 + 7).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ n ^ 3 + 7 = p * q := by
  have gap : n ^ 3 + 7 < (n + 1) ^ 3 := by nlinarith
  obtain ⟨q, hq, hle, he⟩ := semiprime_of_rough_composite (by omega) hc
    (gap.trans_le (Nat.pow_le_pow_left hs 3))
  refine ⟨_, q, Nat.minFac_prime (by omega), hq, hs, lt_of_le_of_ne hle ?_, he⟩
  intro h
  exact survivor_not_square n q hn hs (he.trans (congrArg (· * q) h))

lemma large_factors {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n < p) (hlt : p < q) : n < (p * q).minFac := by
  have hr : (p * q).minFac.Prime :=
    Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])
  rcases hr.dvd_mul.mp (Nat.minFac_dvd _) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm ▸ hn
  · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm ▸ (hn.trans hlt)

/-- Exact count after sieving through z. The second term accounts only for products
of distinct primes above the input. This identity uses no distribution estimate. -/
lemma sieve_partition (z : ℕ) (I : Finset ℕ) (hs : ∀ n ∈ I, 2 ≤ n ∧ z ≤ n) :
    (I.filter (fun n => z < (n ^ 3 + 7).minFac)).card =
      (I.filter (fun n => z < (n ^ 3 + 7).minFac ∧ (n ^ 3 + 7).minFac ≤ n)).card +
      (I.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧
        n ^ 3 + 7 = p * q)).card +
      (I.filter (fun n => (n ^ 3 + 7).Prime)).card := by
  let A := I.filter (fun n => z < (n ^ 3 + 7).minFac)
  let R := I.filter (fun n => n < (n ^ 3 + 7).minFac)
  have split := Finset.card_filter_add_card_filter_not (s := A)
    (fun n => (n ^ 3 + 7).minFac ≤ n)
  have split' := Finset.card_filter_add_card_filter_not (s := R)
    (fun n => (n ^ 3 + 7).Prime)
  dsimp only [A, R] at split split'
  rw [Finset.filter_filter, Finset.filter_filter] at split split'
  have tail : (I.filter (fun n => z < (n ^ 3 + 7).minFac ∧ ¬ (n ^ 3 + 7).minFac ≤ n)) = R := by
    apply Finset.filter_congr
    intro n hn
    have := (hs n hn).2
    omega
  have primes : (I.filter (fun n => n < (n ^ 3 + 7).minFac ∧ (n ^ 3 + 7).Prime)) =
      I.filter (fun n => (n ^ 3 + 7).Prime) := by
    apply Finset.filter_congr
    intro n _
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    rw [hp.minFac_eq]
    have := Nat.le_self_pow (by decide : 3 ≠ 0) n
    omega
  have pairs : (I.filter (fun n => n < (n ^ 3 + 7).minFac ∧ ¬ (n ^ 3 + 7).Prime)) =
      I.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧
        n ^ 3 + 7 = p * q) := by
    apply Finset.filter_congr
    intro n hn
    constructor
    · exact fun h => composite_survivor n (hs n hn).1 h.1 h.2
    · rintro ⟨p, q, hp, hq, hnp, hpq, he⟩
      rw [he]
      exact ⟨large_factors hp hq hnp hpq, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  rw [tail] at split
  rw [primes, pairs] at split'
  rw [← split, show R.card = _ from split'.symm]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a201261.main := by
  rintro ha ⟨b, hb⟩ ⟨c, hc⟩
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨z, hz, hA⟩ := ha (k + b + c + 1)
  have hB := hb z (by omega)
  have hC := hc z (by omega)
  let I := Finset.Ico (z ^ 4) (2 * z ^ 4)
  have below (n : ℕ) (hn : n ∈ I) : 2 ≤ n ∧ z ≤ n := by
    have := (Finset.mem_Ico.mp hn).1
    have := Nat.le_self_pow (by decide : 4 ≠ 0) z
    omega
  have count := sieve_partition z I below
  have pos : 0 < (I.filter (fun n => (n ^ 3 + 7).Prime)).card := by
    dsimp only at hA hB hC
    rw [count, Nat.mul_add, Nat.mul_add] at hA
    by_contra! bad
    have zero : (I.filter (fun n => (n ^ 3 + 7).Prime)).card = 0 := by omega
    rw [zero, Nat.mul_zero] at hA
    dsimp only [I] at hA
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp pos
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
  refine ⟨n ^ 3 + 7, ⟨hp, n, rfl⟩, ?_⟩
  have := (below n hi).2
  have := Nat.le_self_pow (by decide : 3 ≠ 0) n
  omega

end OMA.R_oeis_a201261_R1
