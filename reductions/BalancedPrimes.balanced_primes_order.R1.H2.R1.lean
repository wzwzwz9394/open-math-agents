import OMAReductions.R_BalancedPrimes_balanced_primes_order_R1

/-!
# Simultaneous primality from a sieve and signed correlations

Keep the indices in a dyadic interval for which each form exceeds one and
has least prime factor strictly above its own cube root. Each value then
has one or two prime factors counted with multiplicity. The sign used below
is positive in the first case and negative in the second.

The empty subset contributes the size of the sifted set to the expansion
of the product of one plus each sign. There are only 2^(s+1)-1 other terms,
so a loss of at most a 2^(-(s+1)) fraction on each leaves a positive total.
Both the simultaneous sieve and the signed estimates are hypotheses.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_order_R1_H2_R1

open Finset

private theorem lower_prod (p : ℕ) (L : List ℕ) (h : ∀ a ∈ L, p ≤ a) :
    p ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem sign_of_composite {n : ℕ} (hn : 1 < n) (hc : n < n.minFac ^ 3)
    (h : ¬ n.Prime) : (-1 : ℤ) ^ (n.primeFactorsList.length + 1) = -1 := by
  have hn0 : n ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hn0
  have hlen : n.primeFactorsList.length < 3 := by
    by_contra! hlen
    apply (not_le.mpr hc)
    calc
      n.minFac ^ 3 ≤ n.minFac ^ n.primeFactorsList.length :=
        Nat.pow_le_pow_right (Nat.minFac_pos n) hlen
      _ ≤ n.primeFactorsList.prod := lower_prod _ _ fun a ha => by
        obtain ⟨hp, hd⟩ := (Nat.mem_primeFactorsList hn0).mp ha
        exact Nat.minFac_le_of_dvd hp.two_le hd
      _ = n := hprod
  have htwo : n.primeFactorsList.length = 2 := by
    match he : n.primeFactorsList with
    | [] => rw [he, List.prod_nil] at hprod; omega
    | [p] =>
      have hp := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [he])
      simp only [he, List.prod_singleton] at hprod
      exact (h (hprod ▸ hp)).elim
    | a :: b :: l =>
      simp only [he, List.length_cons] at hlen
      simp only [List.length_cons]
      omega
  rw [htwo]
  norm_num

private theorem positive_product (s : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℤ)
    (hne : S.Nonempty)
    (h : ∀ U ∈ (range (s + 1)).powerset, U ≠ ∅ →
      -(S.card : ℤ) ≤ (2 : ℤ) ^ (s + 1) * ∑ t ∈ S, ∏ j ∈ U, f t j) :
    0 < ∑ t ∈ S, ∏ j ∈ range (s + 1), (1 + f t j) := by
  let P := (range (s + 1)).powerset
  let C (U : Finset ℕ) := ∑ t ∈ S, ∏ j ∈ U, f t j
  have hem : ∅ ∈ P := by simp [P]
  have hcount : ((P.erase ∅).card : ℤ) + 1 = 2 ^ (s + 1) := by
    exact_mod_cast (card_erase_add_one hem).trans (by simp [P])
  have hsum : (∑ _U ∈ P.erase ∅, -(S.card : ℤ)) ≤
      ∑ U ∈ P.erase ∅, (2 : ℤ) ^ (s + 1) * C U :=
    sum_le_sum fun U hU => h U (mem_erase.mp hU).2 (mem_erase.mp hU).1
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hc : C ∅ = (S.card : ℤ) := by simp [C]
  have hs : (0 : ℤ) < S.card := by exact_mod_cast card_pos.mpr hne
  simp_rw [prod_one_add]
  rw [sum_comm]
  change 0 < ∑ U ∈ P, C U
  rw [← sum_erase_add P C hem, hc]
  apply pos_of_mul_pos_right _ (show (0 : ℤ) ≤ 2 ^ (s + 1) by positivity)
  linarith [congrArg (fun z : ℤ => z * S.card) hcount]

/-- Simultaneous avoidance of small factors at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ s d M r : ℕ, 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d) →
    ∀ B : ℕ, ∃ X ≥ B,
      ((Ioc X (2 * X)).filter fun t => ∀ j ∈ range (s + 1),
          let n := M * t + r + j * d
          1 < n ∧ n < n.minFac ^ 3).Nonempty

/-- A one-sided bound on each nonempty subset correlation on the sifted set. -/
def H2 : Prop :=
  ∀ s d M r : ℕ, 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d) →
    ∃ N : ℕ, ∀ X ≥ N,
      let S := (Ioc X (2 * X)).filter fun t => ∀ j ∈ range (s + 1),
        let n := M * t + r + j * d
        1 < n ∧ n < n.minFac ^ 3
      ∀ U ∈ (range (s + 1)).powerset, U ≠ ∅ →
        -(S.card : ℤ) ≤
          (2 : ℤ) ^ (s + 1) * ∑ t ∈ S,
            ∏ j ∈ U, (-1 : ℤ) ^ ((M*t+r+j*d).primeFactorsList.length + 1)

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_order_R1.H2 := by
  intro h1 h2 s d M r hd hM hadm B
  obtain ⟨N, hN⟩ := h2 s d M r hd hM hadm
  obtain ⟨X, hX, hne⟩ := h1 s d M r hd hM hadm (max B N)
  obtain ⟨hB, hNX⟩ := max_le_iff.mp hX
  have hpos := positive_product s _
    (fun t j => (-1 : ℤ) ^ ((M*t+r+j*d).primeFactorsList.length + 1)) hne (hN X hNX)
  by_contra hnone
  apply (ne_of_gt hpos)
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨hint, hsift⟩ := mem_filter.mp ht
  have htB := hB.trans (mem_Ioc.mp hint).1.le
  have hbad : ¬ ∀ j ≤ s, (M*t+r+j*d).Prime := fun hall => hnone ⟨t, htB, hall⟩
  push Not at hbad
  obtain ⟨j, hj, hcomp⟩ := hbad
  have hj' := mem_range.mpr (Nat.lt_succ_of_le hj)
  obtain ⟨hn, hc⟩ := hsift j hj'
  refine prod_eq_zero hj' ?_
  rw [sign_of_composite hn hc hcomp]
  norm_num

end OMA.R_BalancedPrimes_balanced_primes_order_R1_H2_R1
