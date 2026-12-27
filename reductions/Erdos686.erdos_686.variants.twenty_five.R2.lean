import FormalConjectures.ErdosProblems.«686»

-- Reduction Erdos686.erdos_686.variants.twenty_five.R2 of Erdős Problem 686 — twenty five
-- Credit: @PythonProgrammer77
/-! The first index where the upper binomial coefficient reaches the desired
multiple of the lower one is unique and bounded. In the disjoint range a
single Pascal step at most doubles the coefficient. Thus divisibility at
this index suffices, and Kummer's theorem computes it using digit carries.
The final passage to consecutive products follows @ehsanmok's binomial
conversion for the earlier reduction of this variant. -/

namespace OMA.R_Erdos686_erdos_686_variants_twenty_five_R2

private theorem block_product (n k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (n + i) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

def H1 : Prop :=
  ∀ q k a : ℕ, 0 < q → 0 < k → k ≤ a →
    let D := q * a.choose k
    let b := sInf {j : ℕ | D ≤ j.choose k}
    let carries := fun (n p : ℕ) => ((Finset.Ico 1 (Nat.log p n + 1)).filter
      (fun i => p^i ≤ k % p^i + (n-k) % p^i)).card
    b ≤ q*a ∧ ((∃ j, a+k ≤ j ∧ j.choose k = D) ↔ (a+k-1).choose k < D ∧
      ∀ p ∈ D.primeFactors, q.factorization p + carries a p ≤ carries b p)

def H2 : Prop :=
  ∃ k a : ℕ, 2 ≤ k ∧ k ≤ a ∧
    let D := 25 * a.choose k
    let b := sInf {j : ℕ | D ≤ j.choose k}
    let carries := fun (n p : ℕ) => ((Finset.Ico 1 (Nat.log p n + 1)).filter
      (fun i => p^i ≤ k % p^i + (n-k) % p^i)).card
    (a+k-1).choose k < D ∧ ∀ p ∈ D.primeFactors,
      (if p = 5 then 2 else 0) + carries a p ≤ carries b p

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.twenty_five := by
  rintro criterion ⟨k,a,hk,hka,disjointAt,carryAt⟩
  have val (p : ℕ) : (25 : ℕ).factorization p = (if p = 5 then 2 else 0) := by
    rw [show (25 : ℕ) = 5^2 by decide, (by decide : Nat.Prime 5).factorization_pow]
    simp only [Finsupp.single_apply, eq_comm]
  obtain ⟨b,hab,hc⟩ := (criterion 25 k a (by decide) (by omega) hka).2.mpr
    ⟨disjointAt, fun p hp => by simpa only [val] using carryAt p hp⟩
  refine ⟨k, hk, a - k, b - k, by omega, ?_⟩
  have e1 := block_product (a - k) k
  have e2 := block_product (b - k) k
  rw [show a - k + k = a by omega] at e1
  rw [show b - k + k = b by omega] at e2
  have hpos : 0 < a.choose k := Nat.choose_pos hka
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have q1 : (∏ i ∈ Finset.Icc 1 k, (((a - k : ℕ) : ℚ) + (i : ℚ))) = (k.factorial : ℚ) * (a.choose k : ℚ) := by
    exact_mod_cast e1
  have q2 : (∏ i ∈ Finset.Icc 1 k, (((b - k : ℕ) : ℚ) + (i : ℚ))) = (k.factorial : ℚ) * (b.choose k : ℚ) := by
    exact_mod_cast e2
  have hC : (a.choose k : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hF : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  push_cast [q1, q2, hc]
  rw [mul_div_mul_left _ _ hF, mul_div_assoc, div_self hC]
  ring

end OMA.R_Erdos686_erdos_686_variants_twenty_five_R2
