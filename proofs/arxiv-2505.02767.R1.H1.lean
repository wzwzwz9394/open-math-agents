import OMAReductions.R_arxiv_2505_02767_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra
-- uses note #304621
-- Polynomial lemmas adapted from @poyih, PR #304621.

namespace OMA.Poly_arxiv_2505_02767

open Polynomial Finset

theorem vdm (i j : ℕ) : (i + j).choose i = ∑ k ∈ range (i + 1), i.choose k * j.choose k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => i.choose a * j.choose b)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm_of_eq_add]
  · congr 2; omega
  · omega

theorem vdm' (n i j : ℕ) (hi : i ≤ n) :
    (i + j).choose i = ∑ k ∈ range (n + 1), i.choose k * j.choose k := by
  rw [vdm]
  have : n + 1 = (i + 1) + (n - i) := by omega
  rw [this, Finset.sum_range_add _ (i + 1) (n - i)]
  have h0 : ∑ y ∈ range (n - i), i.choose (i + 1 + y) * j.choose (i + 1 + y) = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h0, add_zero]

theorem expand {R : Type*} [CommRing R] (a : ℕ → R) (x : R) (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), a i * a j * ((i + j).choose i : R) * x ^ (i + j)) =
      ∑ k ∈ range (n + 1), (∑ i ∈ range (n + 1), a i * (i.choose k : R) * x ^ i) ^ 2 := by
  have h1 : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1),
      a i * a j * ((i + j).choose i : R) * x ^ (i + j) =
        ∑ k ∈ range (n + 1), (a i * (i.choose k : R) * x ^ i) * (a j * (j.choose k : R) * x ^ j) := by
    intro i hi j _
    rw [vdm' n i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj]
  simp_rw [sq, Finset.sum_mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Reindex the inner sum. -/
theorem inner {R : Type*} [CommRing R] (b : ℕ → R) (x : R) (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range (n + 1), b i * (i.choose k : R) * x ^ i) =
      x ^ k * ∑ j ∈ range (n - k + 1), b (j + k) * ((j + k).choose k : R) * x ^ j := by
  have : n + 1 = k + (n - k + 1) := by omega
  rw [this, Finset.sum_range_add, Finset.mul_sum]
  have h0 : ∑ i ∈ range k, b i * (i.choose k : R) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]; simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm k j, pow_add]; ring

theorem part1 {R : Type*} [CommRing R] (x : R) (m n : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : R) ^ m * (n.choose j : R) ^ m * ((i + j).choose i : R) * x ^ (i + j))) =
        ∑ k ∈ range (n + 1), (n.choose k : R) ^ 2 * x ^ (2 * k) *
          (∑ j ∈ range (n - k + 1),
            (n.choose (j + k) : R) ^ (m - 1) * ((n - k).choose j : R) * x ^ j) ^ 2 := by
  rw [expand (fun i => (n.choose i : R) ^ m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [inner _ x n k hk']
  have : ∀ j ∈ range (n - k + 1), (n.choose (j + k) : R) ^ m * ((j + k).choose k : R) * x ^ j =
      (n.choose k : R) * ((n.choose (j + k) : R) ^ (m - 1) * ((n - k).choose j : R) * x ^ j) := by
    intro j _
    have key : (n.choose (j + k) : R) * ((j + k).choose k : R) = (n.choose k : R) * ((n - k).choose j : R) := by
      by_cases h : j + k ≤ n
      · have := Nat.choose_mul (n := n) (k := j + k) (s := k) (by omega)
        rw [show j + k - k = j by omega] at this
        rw [← Nat.cast_mul, ← Nat.cast_mul, this]
      · rw [Nat.choose_eq_zero_of_lt (show n < j + k by omega),
          Nat.choose_eq_zero_of_lt (show n - k < j by omega)]
        simp
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    linear_combination ((n.choose (j + k) : R) ^ m' * x ^ j) * key
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  ring


end OMA.Poly_arxiv_2505_02767

open Polynomial in
theorem OMA.solution : OMA.R_arxiv_2505_02767_R1.H1 := by
  unfold OMA.R_arxiv_2505_02767_R1.H1
  intro m n hm
  exact OMA.Poly_arxiv_2505_02767.part1 (Polynomial.X : ℤ[X]) m n hm
