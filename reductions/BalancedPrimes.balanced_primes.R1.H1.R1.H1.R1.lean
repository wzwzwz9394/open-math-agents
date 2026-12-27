import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R1
import Mathlib

/-!
# A two-frequency decomposition for the shifts 0, 6 and 12

Use a common base interval for the three weighted sums, shifting the argument
of the weight before taking each transform. The two frequencies detect equality
of all three base points. The modulus is the upper endpoint of the half-open
interval, so neither congruence introduces a second diagonal.

The major region consists of pairs close to rationals of small denominator
in both coordinates. The remaining estimate concerns the signed contribution
of the entire complement, including the two mixed regions.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

private theorem orthogonal {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ t : ZMod N, ZMod.stdAddChar (a * t) = if a = 0 then (N : ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, AddChar.map_zero_eq_one, ZMod.card]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

private theorem recover {N : ℕ} [NeZero N] (s : Finset ℕ) (j p : ℕ)
    (bound : ∀ n ∈ s, n < N) (hp : p ∈ s) :
    ∑ t : ZMod N, ZMod.stdAddChar (-(p : ZMod N) * t) *
        (∑ n ∈ s, (vonMangoldt (n+j) : ℂ) * ZMod.stdAddChar ((n : ZMod N) * t)) =
      (N : ℂ) * vonMangoldt (p+j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single_of_mem p hp ?_).trans ?_
  · intro n hn hne
    have hdiff : -(p : ZMod N) + n ≠ 0 := by
      intro he
      have heq : (n : ZMod N) = p := by linear_combination he
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (bound n hn), ZMod.val_natCast_of_lt (bound p hp)] at this
      exact hne this
    simp only [mul_left_comm (ZMod.stdAddChar _ : ℂ) (vonMangoldt (n+j) : ℂ),
      ← AddChar.map_add_eq_mul, ← add_mul, ← Finset.mul_sum, orthogonal, if_neg hdiff, mul_zero]
  · simp only [mul_left_comm (ZMod.stdAddChar _ : ℂ) (vonMangoldt (p+j) : ℂ),
      ← AddChar.map_add_eq_mul, ← add_mul, ← Finset.mul_sum, orthogonal, neg_add_cancel,
      if_true, mul_comm (N : ℂ)]

private theorem diagonal {N : ℕ} [NeZero N] (a s : Finset ℕ) (ha : a ⊆ s)
    (bound : ∀ n ∈ s, n < N) :
    let wave := fun (a : Finset ℕ) (j : ℕ) (t : ZMod N) =>
      ∑ n ∈ a, (vonMangoldt (n+j) : ℂ) * ZMod.stdAddChar ((n : ZMod N) * t)
    let spectrum := fun w : ZMod N × ZMod N =>
      wave a 0 (-(w.1 + w.2)) * wave s 6 w.1 * wave s 12 w.2
    ∑ w : ZMod N × ZMod N, spectrum w =
      (N : ℂ) ^ 2 * ((∑ p ∈ a,
        vonMangoldt p * vonMangoldt (p+6) * vonMangoldt (p+12) : ℝ) : ℂ) := by
  intro wave spectrum
  have expand (w : ZMod N × ZMod N) :
      spectrum w = ∑ p ∈ a, (vonMangoldt p : ℂ) *
        ((ZMod.stdAddChar (-(p : ZMod N) * w.1) * wave s 6 w.1) *
         (ZMod.stdAddChar (-(p : ZMod N) * w.2) * wave s 12 w.2)) := by
    unfold spectrum
    simp only [wave, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.add_zero, mul_neg, ← neg_mul, mul_add, AddChar.map_add_eq_mul]
    ring
  simp only [expand, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold wave
  rw [recover s 6 p bound (ha hp),
    recover s 12 p bound (ha hp)]
  ring

/-- A positive lower bound on the normalized major contribution at all large scales. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
    let N : ℕ := 2 ^ (k+1)
    let s : Finset ℕ := Ico (2^k) N
    let a := s.filter fun p => p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17
    let wave := fun (a : Finset ℕ) (j : ℕ) (t : ZMod N) =>
      ∑ n ∈ a, (vonMangoldt (n+j) : ℂ) * ZMod.stdAddChar ((n : ZMod N) * t)
    let contribution := fun w : ZMod N × ZMod N =>
      (wave a 0 (-(w.1 + w.2)) * wave s 6 w.1 * wave s 12 w.2).re / (N : ℝ)^2
    let near := fun t : ZMod N => ∃ q : ℕ, 1 ≤ q ∧ q ≤ k^2 ∧
      (((q : ZMod N) * t).val ≤ k^2 ∨ (-((q : ZMod N) * t)).val ≤ k^2)
    let major := fun w : ZMod N × ZMod N => near w.1 ∧ near w.2
    c * 2^k ≤ ∑ w : ZMod N × ZMod N with major w, contribution w

/-- The negative part of the signed complementary sum is small on cofinal scales. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K,
    let N : ℕ := 2 ^ (k+1)
    let s : Finset ℕ := Ico (2^k) N
    let a := s.filter fun p => p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17
    let wave := fun (a : Finset ℕ) (j : ℕ) (t : ZMod N) =>
      ∑ n ∈ a, (vonMangoldt (n+j) : ℂ) * ZMod.stdAddChar ((n : ZMod N) * t)
    let contribution := fun w : ZMod N × ZMod N =>
      (wave a 0 (-(w.1 + w.2)) * wave s 6 w.1 * wave s 12 w.2).re / (N : ℝ)^2
    let near := fun t : ZMod N => ∃ q : ℕ, 1 ≤ q ∧ q ≤ k^2 ∧
      (((q : ZMod N) * t).val ≤ k^2 ∨ (-((q : ZMod N) * t)).val ≤ k^2)
    let major := fun w : ZMod N × ZMod N => near w.1 ∧ near w.2
    (-ε) * 2^k ≤ ∑ w : ZMod N × ZMod N with ¬ major w, contribution w

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H1 := by
  rintro ⟨c, hc, K₀, hmaj⟩ hmin B K
  have hpos : 0 < c / 2 := half_pos hc
  obtain ⟨L, hL⟩ := exists_nat_gt ((B : ℝ) / (c / 2))
  obtain ⟨k, hk, hsmall⟩ := hmin (c / 2) hpos (max K (max K₀ L))
  obtain ⟨hkK, hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk₀, hkL⟩ := max_le_iff.mp hk'
  refine ⟨k, hkK, ?_⟩
  let N : ℕ := 2 ^ (k+1)
  let s : Finset ℕ := Ico (2^k) N
  let a := s.filter fun p => p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17
  let wave := fun (a : Finset ℕ) (j : ℕ) (t : ZMod N) =>
    ∑ n ∈ a, (vonMangoldt (n+j) : ℂ) * ZMod.stdAddChar ((n : ZMod N) * t)
  let contribution := fun w : ZMod N × ZMod N =>
    (wave a 0 (-(w.1 + w.2)) * wave s 6 w.1 * wave s 12 w.2).re / (N : ℝ)^2
  let near := fun t : ZMod N => ∃ q : ℕ, 1 ≤ q ∧ q ≤ k^2 ∧
    (((q : ZMod N) * t).val ≤ k^2 ∨ (-((q : ZMod N) * t)).val ≤ k^2)
  let major := fun w : ZMod N × ZMod N => near w.1 ∧ near w.2
  have hlarge : c * 2^k ≤ ∑ w with major w, contribution w := hmaj k hk₀
  change -(c / 2) * 2^k ≤ ∑ w with ¬ major w, contribution w at hsmall
  have total := add_le_add hlarge hsmall
  rw [Finset.sum_filter_add_sum_filter_not] at total
  have corr : ∑ w, contribution w =
      ∑ p ∈ a, vonMangoldt p * vonMangoldt (p+6) * vonMangoldt (p+12) := by
    have h := diagonal (N := N) a s (filter_subset _ _) (fun _ hn => (mem_Ico.mp hn).2)
    dsimp only at h
    unfold contribution wave
    rw [← Finset.sum_div, ← Complex.re_sum, h]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hN : 0 < N := by unfold N; positivity
    field_simp
  rw [corr] at total
  have hB : (B : ℝ) ≤ k * (c / 2) :=
    (div_le_iff₀ hpos).mp (hL.le.trans (Nat.cast_le.mpr hkL))
  calc
    (B : ℝ) * 2^k ≤ (k * (c / 2)) * 2^k := by gcongr
    _ = (k : ℝ) * (c * 2^k + -(c / 2) * 2^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg k)

end
end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1_H1_R1
