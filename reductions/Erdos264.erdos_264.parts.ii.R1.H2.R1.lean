import OMAReductions.R_Erdos264_erdos_264_parts_ii_R1

/-!
# Recovering perturbations by rational arithmetic

At index k, subtract the remaining sum from the unperturbed block through
2k+1 and multiply by (k!)². The first discrepancy contributes b k up to
an error of order B²/k!, later discrepancies contribute O(B/k²), and
the omitted factorial tail contributes O((k!)²/(2k+2)!).
Thus rounding should recover the next perturbation uniquely.
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R1_H2_R1

/-- Analytic estimate for the residual after any sufficiently long prefix.
The starting value x can be any real number equal to the series. -/
def H1 : Prop :=
  let term (k : ℕ) (z : ℤ) : ℚ :=
    1 / (((k.factorial : ℤ) + z : ℤ) : ℚ)
  ∀ (B N : ℕ) (b : ℕ → ℤ), 1 ≤ B → B < N.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    ∀ x : ℝ, x = ∑' n : ℕ, (1 : ℝ) / ((((n + N).factorial : ℤ) + b n : ℤ) : ℝ) →
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      |(((n+N).factorial : ℝ)^2 *
        (((∑ j ∈ Finset.range (n+N+2), term (n+N+j) 0 : ℚ) : ℝ) -
         (x - ((∑ j ∈ Finset.range n, term (j+N) (b j) : ℚ) : ℝ))) -
         (b n : ℝ))| < 1/2

/-- Finite escape problem. Given three rational/integer inputs, iterate
until a zero digit occurs or the prescribed bound is exceeded. -/
def H2 : Prop :=
  let term (k : ℕ) (z : ℤ) : ℚ :=
    1 / (((k.factorial : ℤ) + z : ℤ) : ℚ)
  let estimate (k : ℕ) (r : ℚ) : ℚ :=
    (k.factorial : ℚ)^2 * ((∑ j ∈ Finset.range (k+2), term (k+j) 0) - r)
  let digit (k : ℕ) (r : ℚ) : ℤ :=
    ⌊estimate k r + 1/2⌋
  ∀ (K B : ℕ) (a : ℕ → ℚ), 1 ≤ B → B < K.factorial →
    (∀ i : ℕ, a (i+1) = a i - term (K+i) (digit (K+i) (a i))) →
    ∃ i : ℕ, digit (K+i) (a i) = 0 ∨ (B : ℤ) < |digit (K+i) (a i)|

theorem main : H1 → H2 → OMA.R_Erdos264_erdos_264_parts_ii_R1.H2 := by
  intro h₁ h₂ B N b hB hN hb
  rintro ⟨q, hq⟩
  obtain ⟨M, hM⟩ := h₁ B N b hB hN hb q hq
  let term (k : ℕ) (z : ℤ) : ℚ :=
    1 / (((k.factorial : ℤ) + z : ℤ) : ℚ)
  let estimate (k : ℕ) (r : ℚ) : ℚ :=
    (k.factorial : ℚ)^2 * ((∑ j ∈ Finset.range (k+2), term (k+j) 0) - r)
  let digit (k : ℕ) (r : ℚ) : ℤ :=
    ⌊estimate k r + 1/2⌋
  let r : ℕ → ℚ := fun n => q - ∑ j ∈ Finset.range n, term (j+N) (b j)
  have recover (n : ℕ) (hn : M ≤ n) : digit (n+N) (r n) = b n := by
    have he : |(estimate (n+N) (r n) : ℝ) - (b n : ℝ)| < 1/2 := by
      unfold estimate r
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub, Rat.cast_sub]
      exact hM n hn
    have hr : |estimate (n+N) (r n) - (b n : ℚ)| < 1/2 := by
      apply (Rat.cast_lt (K := ℝ)).mp
      push_cast
      exact he
    rw [abs_lt] at hr
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have step (i : ℕ) : r (M+(i+1)) = r (M+i) -
      term (M+N+i) (digit (M+N+i) (r (M+i))) := by
    rw [show M+N+i = M+i+N by omega, recover (M+i) (by omega)]
    unfold r
    rw [← Nat.add_assoc, Finset.sum_range_succ]
    ring
  obtain ⟨i, hi⟩ := h₂ (M+N) B (fun i => r (M+i)) hB
    (lt_of_lt_of_le hN (Nat.factorial_le (by omega))) step
  change digit (M+N+i) (r (M+i)) = 0 ∨ (B : ℤ) < |digit (M+N+i) (r (M+i))| at hi
  rw [show M+N+i = M+i+N by omega, recover (M+i) (by omega)] at hi
  exact hi.elim (hb (M+i)).1 (not_lt.mpr (hb (M+i)).2)

end OMA.R_Erdos264_erdos_264_parts_ii_R1_H2_R1
