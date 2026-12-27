import OMAReductions.R_mo_194118_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_mo_194118_R1_H2_R1.H1 := by
  intro k N hN2
  dsimp only
  set D : ℕ → ℤ := fun n => 2 * ((Nat.sqrt (N ^ 2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
  have hsqrt : Nat.sqrt (N ^ 2) = N := by
    simpa [sq] using Nat.sqrt_eq N
  have hD0 : D 0 = -(N : ℤ) := by
    simp [D, hsqrt]
  have hD1 : D 1 = -(N : ℤ) := by
    simp [D, hsqrt]
  have hsplit : ∀ f : ℕ → ℤ, (∑ n ∈ range N, f n) = f 0 + f 1 + ∑ n ∈ Ico 2 N, f n := by
    intro f
    have h1 : range 2 ∪ Ico 2 N = range N := by
      ext x
      simp only [mem_union, mem_range, mem_Ico]
      omega
    have hdisj : Disjoint (range 2) (Ico 2 N) := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [mem_range, mem_Ico] at hx1 hx2
      omega
    rw [← h1, sum_union hdisj]
    have hr2 : range 2 = {0, 1} := by decide
    rw [hr2, sum_pair (by decide), add_assoc]
  have hneg_even : (-(N : ℤ)) ^ (2 * k) = (N : ℤ) ^ (2 * k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hneg_odd : (-(N : ℤ)) ^ (2 * k + 1) = -((N : ℤ) ^ (2 * k + 1)) := by
    rw [pow_succ, hneg_even]
    ring
  refine ⟨hD0, hD1, ?_, ?_⟩
  · rw [hsplit (fun n => D n ^ (2 * k)), hD0, hD1, hneg_even]
    ring
  · rw [hsplit (fun n => D n ^ (2 * k + 1)), hD0, hD1, hneg_odd]
    ring
