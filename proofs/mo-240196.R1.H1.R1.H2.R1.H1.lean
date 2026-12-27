import OMAReductions.R_mo_240196_R1_H1_R1_H2_R1

-- Credit: @thematthewdunlop-cpu

open Finset

-- Drop the exact level set f = 1 in Cauchy-Schwarz. An equality case is
-- any two-level distribution supported on 1 and a second constant.
theorem OMA.solution : OMA.R_mo_240196_R1_H1_R1_H2_R1.H1 := by
  intro W f
  dsimp only
  let A := W.filter fun z => f z = 1
  let B := W.filter fun z => ¬ f z = 1
  have hc : A.card + B.card = W.card :=
    card_filter_add_card_filter_not (fun z => f z = 1)
  have hx : A.card + ∑ i ∈ B, f i = ∑ i ∈ W, f i := by
    have ha : ∑ i ∈ A, f i = A.card := by
      calc
        _ = ∑ _i ∈ A, (1 : ℕ) := sum_congr rfl fun _ hi => (mem_filter.mp hi).2
        _ = _ := by simp
    rw [← ha]
    exact sum_filter_add_sum_filter_not W (fun z => f z = 1) _
  have hy : A.card + ∑ i ∈ B, f i ^ 2 = ∑ i ∈ W, f i ^ 2 := by
    have ha : ∑ i ∈ A, f i ^ 2 = A.card := by
      calc
        _ = ∑ _i ∈ A, (1 : ℕ) := sum_congr rfl fun _ hi => by
          rw [(mem_filter.mp hi).2, one_pow]
        _ = _ := by simp
    rw [← ha]
    exact sum_filter_add_sum_filter_not W (fun z => f z = 1) (fun i => f i ^ 2)
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) f
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  rw [← hx, ← hy, ← hc]
  change A.card * _ + _ ≤ _ + 2 * A.card * _
  nlinarith only [cs]
