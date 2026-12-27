import OMAReductions.R_oeis_a232504_R1

/-!
# Removing higher powers from a diagonal Mangoldt sum

For each n, count indices, not distinct values. Assume total
von Mangoldt weight greater than n/4, a logarithmic height
bound of 3 sqrt(n), and at most sqrt(n)/6 indices giving
proper powers (even with composite bases). Each non-prime
term with nonzero weight contributes at most half the height.
Their combined weight cannot account for the strict lower bound.
All three uniform estimates remain separate obligations.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a232504_R1_H2_R2
open ArithmeticFunction Classical

private lemma higher {x : ℕ} (hnot : ¬ x.Prime) (hnz : vonMangoldt x ≠ 0) :
    (∃ p e : ℕ, 2 ≤ e ∧ p^e = x) ∧ 2 * vonMangoldt x ≤ Real.log (x : ℝ) := by
  obtain ⟨p,e,hp,he,hx⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_ne_zero_iff.mp hnz)
  subst x
  have he0 : e ≠ 0 := by omega
  have he2 : 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    exact hnot (by simpa only [he1, pow_one] using hp)
  refine ⟨⟨p,e,he2,rfl⟩, ?_⟩
  rw [vonMangoldt_apply_pow he0, vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he2) hlog

/-- Lower bound with all prime powers included. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
  let x (k : ℕ) := Fintype.card (Nat.Partition k) + (Nat.Partition.distincts (n-k)).card
  (n : ℝ) / 4 < ∑ k ∈ Finset.Ico 1 n, vonMangoldt (x k)

/-- Height bound on the additive diagonal. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  let x (k : ℕ) := Fintype.card (Nat.Partition k) + (Nat.Partition.distincts (n-k)).card
  ∀ k ∈ Finset.Ico 1 n, Real.log (x k : ℝ) ≤ 3 * Real.sqrt n

/-- Sparsity of perfect powers without testing primality of the base. -/
def H3 : Prop := ∀ n : ℕ, 1000 < n →
  let x (k : ℕ) := Fintype.card (Nat.Partition k) + (Nat.Partition.distincts (n-k)).card
  let B := (Finset.Ico 1 n).filter (fun k => ∃ p e : ℕ, 2 ≤ e ∧ p^e = x k)
  6 * (B.card : ℝ) ≤ Real.sqrt n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a232504_R1.H2 := by
  intro h1 h2 h3 n hn
  let x (k : ℕ) := Fintype.card (Nat.Partition k) + (Nat.Partition.distincts (n-k)).card
  let S := Finset.Ico 1 n
  let B := S.filter (fun k => ∃ p e : ℕ, 2 ≤ e ∧ p^e = x k)
  have sub : B ⊆ S := Finset.filter_subset _ _
  by_contra bad
  have np (k : ℕ) (hk : k ∈ S) : ¬ (x k).Prime := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    exact fun hp => bad ⟨k,n-k,by omega,by omega,by omega,hp⟩
  have eq : (∑ k ∈ B, vonMangoldt (x k)) = ∑ k ∈ S, vonMangoldt (x k) := by
    apply Finset.sum_subset sub
    intro k hk outside
    by_contra nz
    exact outside (Finset.mem_filter.mpr ⟨hk,(higher (np k hk) nz).1⟩)
  have upper : (∑ k ∈ B, vonMangoldt (x k)) ≤ ∑ _k ∈ B, 3 * Real.sqrt n / 2 := by
    apply Finset.sum_le_sum
    intro k hk
    by_cases nz : vonMangoldt (x k) = 0
    · rw [nz]; positivity
    have logBound : Real.log (x k : ℝ) ≤ 3 * Real.sqrt n := h2 n hn k (sub hk)
    linarith only [(higher (np k (sub hk)) nz).2, logBound]
  rw [eq, Finset.sum_const, nsmul_eq_mul] at upper
  have low : (n : ℝ) / 4 < ∑ k ∈ S, vonMangoldt (x k) := h1 n hn
  have count : 6 * (B.card : ℝ) ≤ Real.sqrt n := h3 n hn
  have total := mul_le_mul_of_nonneg_right count (Real.sqrt_nonneg (n : ℝ))
  nlinarith only [upper,low,total,Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end OMA.R_oeis_a232504_R1_H2_R2
