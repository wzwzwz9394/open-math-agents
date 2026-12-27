import OMAReductions.R_wpc_omv_conjecture_R3

-- Credit: @ZenimXD
-- Source: https://en.wikipedia.org/wiki/Online_matrix-vector_multiplication_problem

/-!
Give each run weight 3 on success and 6 on failure.
A list with at least k failures has product at least 18^k.
Sum over all lists at once using Fintype.sum_pow.
-/

open Finset

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R3.H1 := by
  intro X R _ _ _ p k h q
  let w x r : ℕ := 3 * if p x r = false then 2 else 1
  let t (u : Fin (2 * k) → R) x := ∏ i, w x (u i)
  by_contra! bad
  -- A single bad input witnesses the lower bound for each list.
  have low u (_ : u ∈ univ) : (3 ^ 2 * 2) ^ k ≤ ∑ x, t u x := by
    obtain ⟨x, hx⟩ := bad u
    refine le_trans ?_ (single_le_sum (f := t u) (by intros; omega) (mem_univ x))
    simp only [t, w, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← prod_filter,
      pow_mul, mul_pow]
    gcongr
    omega
  -- For a fixed input, the sum of products is a power of one sum.
  have high x (_ : x ∈ univ) : ∑ u, t u x ≤ (4 * Fintype.card R) ^ (2 * k) := by
    unfold t
    rw [← Fintype.sum_pow]
    gcongr
    have := q x
    have e := univ.card_filter_add_card_filter_not (fun r => p x r = false)
    simp at e
    simp [w, sum_ite]
    omega
  -- Double-count, then cancel the positive factor common to both sides.
  have l := sum_le_sum low
  rw [sum_comm] at l
  have b := l.trans (sum_le_sum high)
  simp [mul_pow, pow_mul 4] at b
  change _ * (9 * 2) ^ k ≤ _ * ((8 * 2) ^ k * _) at b
  rw [mul_pow, mul_pow, mul_comm, ← mul_assoc, ← mul_assoc] at b
  exact b.not_gt (by gcongr)
