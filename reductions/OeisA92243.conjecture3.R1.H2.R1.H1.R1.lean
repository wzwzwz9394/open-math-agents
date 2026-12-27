import OMAReductions.R_OeisA92243_conjecture3_R1_H2_R1
import Mathlib

/-!
# A moment criterion for returns of the prime-gap score

Use disjoint blocks (4^j, 4^(j+1)] of comparisons and divide their signed
sums by 2^(j+1). The normalized endpoint score then retains half its
previous value. A quartic potential controls that memory. If the endpoint
scores stay positive, the potential bounds every later partial sum of a
fixed polynomial in the block sums. Three moment estimates force these
partial sums to be unbounded above.
-/

namespace OMA.R_OeisA92243_conjecture3_R1_H2_R1_H1_R1

open Finset OeisA92243

private noncomputable def step (k : ℕ) : ℤ :=
  ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign

/-- Signed excess of rises in one block, in units of the square root of its endpoint. -/
private noncomputable def block (j : ℕ) : ℝ :=
  ((∑ k ∈ Ioc (4 ^ j) (4 ^ (j + 1)), step k : ℤ) : ℝ) / 2 ^ (j + 1)

private noncomputable def endpoint (j : ℕ) : ℝ := (a (4 ^ j) : ℝ) / 2 ^ j

private lemma score_eq_sum (n : ℕ) : a n = ∑ k ∈ Ioc 1 n, step k := by
  have h : Ioc 1 n = Icc 2 n := by ext k; simp; omega
  rw [h]
  by_cases hn : n ≤ 1
  · rw [a, if_pos hn, Icc_eq_empty_of_lt (by omega : n < 2), sum_empty]
  · rw [a, if_neg hn]
    rfl

private lemma recurrence (j : ℕ) :
    endpoint (j + 1) = block j + endpoint j / 2 := by
  have h := sum_Ioc_consecutive step (show 1 ≤ (4 : ℕ) ^ j from Nat.one_le_pow j 4 (by decide))
    (show (4 : ℕ) ^ j ≤ 4 ^ (j + 1) by rw [pow_succ]; omega)
  unfold endpoint block
  rw [score_eq_sum, score_eq_sum, ← h, Int.cast_add, pow_succ (2 : ℝ)]
  ring

private noncomputable def potential (R x : ℝ) : ℝ := R^2 * x^2 / 2 + 3 * x^4 + 3 * R^3 * x

private noncomputable def gain (R b : ℝ) : ℝ := R^2 * b^2 - 48 * b^4 - 6 * R^3 * b

private lemma fourth (u v : ℝ) : (u + v)^4 ≤ 8 * (u^4 + v^4) := by
  have h : (u + v)^2 ≤ 2 * (u^2 + v^2) := by nlinarith [sq_nonneg (u-v)]
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith only [hh, sq_nonneg (u^2-v^2)]

/-- The linear term absorbs small positive endpoints and the quartic absorbs large ones. -/
private lemma transfer (R x y b : ℝ) (hR : 0 < R) (hy : 0 ≤ y) (he : y = b + x/2) :
    gain R b + potential R y ≤ potential R x := by
  have hsmall : R^2 * y^2 ≤ R^3 * y + y^4 := by
    rcases le_total y R with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ R^2 * y by positivity),
        show 0 ≤ y^4 by positivity]
    · nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le h 2) (sq_nonneg y),
        show 0 ≤ R^3 * y by positivity]
  have htwo : b^2 ≤ 2*y^2 + x^2/2 := by
    rw [he]
    nlinarith only [sq_nonneg (b+x)]
  have hfour := fourth b (x/2)
  rw [← he] at hfour
  unfold gain potential
  have hl : R^3 * y = R^3 * (b + x/2) := by rw [he]
  linarith only [mul_le_mul_of_nonneg_left htwo (sq_nonneg R), hfour, hl,
    hsmall, mul_nonneg (sq_nonneg R) (sq_nonneg y)]
private noncomputable def total (R : ℝ) (m : ℕ) := ∑ j ∈ range m, gain R (block j)

private lemma bounded (R : ℝ) (hR : 0 < R) (N : ℕ)
    (hp : ∀ j : ℕ, N ≤ j → 0 ≤ endpoint j) :
    ∀ m : ℕ, N ≤ m → total R m ≤ total R N + potential R (endpoint N) := by
  intro m hm
  have h : total R m + potential R (endpoint m) ≤ total R N + potential R (endpoint N) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have ht := transfer R (endpoint j) (endpoint (j+1)) (block j) hR
        (hp _ (by omega)) (recurrence j)
      rw [total, sum_range_succ, ← total]
      linarith
  have hm' := hp m hm
  have hnonneg : 0 ≤ potential R (endpoint m) := by unfold potential; positivity
  exact (le_add_of_nonneg_right hnonneg).trans h

/-- The mean block excess is arbitrarily small from above along a subsequence. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    ∑ j ∈ range m, block j ≤ ε * m

/-- The block sums have positive lower mean square. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    c * m ≤ ∑ j ∈ range m, (block j) ^ 2

/-- The fourth moments stay bounded on average. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∑ j ∈ range m, (block j) ^ 4 ≤ C * m

theorem main : H1 → H2 → H3 → OMA.R_OeisA92243_conjecture3_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃
  have large_totals :
      ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (m : ℝ) ≤ total R m := by
    obtain ⟨c, hc, A, ha⟩ := h₂
    obtain ⟨C, hC, B, hb⟩ := h₃
    let R := max 1 ((48*C+2) / c)
    have hr : 1 ≤ R := le_max_left _ _
    have hr' : 0 < R := by linarith
    have hscale : 48*C+2 ≤ R^2*c := by
      have h : 48*C+2 ≤ R*c := (div_le_iff₀ hc).mp (le_max_right _ _)
      exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hc.le)
    refine ⟨R, hr', ?_⟩
    intro N
    obtain ⟨m, hm, hs⟩ := h₁ (1 / (6 * R^3)) (by positivity) (N + A + B)
    refine ⟨m, by omega, ?_⟩
    have hmean : 6 * R^3 * ∑ j ∈ range m, block j ≤ (m : ℝ) := by
      apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 6 * R^3)).trans
      exact le_of_eq (by field_simp)
    have henergy := mul_le_mul_of_nonneg_left (ha m (by omega)) (sq_nonneg R)
    have hlinear := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) m)
    unfold total gain
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    linarith only [hmean, henergy, hlinear, hb m (by omega)]
  obtain ⟨R, hR, hlarge⟩ := large_totals
  refine ⟨0, le_rfl, ?_⟩
  intro N
  by_contra! hpos
  have hp (j : ℕ) (hj : N ≤ j) : 0 ≤ endpoint j := by
    have ht : 0 < a (4 ^ j) := hpos _ (hj.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)
    unfold endpoint
    positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (total R N + potential R (endpoint N))
  obtain ⟨m, hm, htotal⟩ := hlarge (N + K)
  have hkm : (K : ℝ) ≤ m := by exact_mod_cast (show K ≤ m by omega)
  exact hK.not_ge (hkm.trans (htotal.trans (bounded R hR N hp m (by omega))))

end OMA.R_OeisA92243_conjecture3_R1_H2_R1_H1_R1
