import OMAReductions.R_Erdos322_erdos_322_R2

/-!
The d-th moment counts ordered systems of d representations with a common sum.
A quadratic excess forces a large fibre. To prevent a fixed exceptional fibre
from witnessing every scale, we bound its contribution using finiteness.
-/

namespace OMA.R_Erdos322_erdos_322_R2_H2_R1

/-- Finite averaging on an initial interval of length X. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (X : ℕ), X ^ 2 < ∑ n ∈ Finset.range X, f n →
    ∃ n < X, X < f n

/-- For some fixed number of rows, the number of equal-sum systems with
common sum below X exceeds X squared at arbitrarily large scales. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    X ^ 2 < ∑ n ∈ Finset.range X, Erdos322.representationCount k n ^ d

theorem averaging : H1 := by
  intro f X h
  by_contra! hn
  apply (not_le_of_gt h)
  calc
    _ ≤ ∑ _n ∈ Finset.range X, X :=
      Finset.sum_le_sum fun n hmem => hn n (Finset.mem_range.mp hmem)
    _ = X ^ 2 := by simp [pow_two]

theorem main : H1 → H2 → OMA.R_Erdos322_erdos_322_R2.H2 := by
  intro hav hm k hk
  obtain ⟨d, hd, hlarge⟩ := hm k hk
  refine ⟨d, hd, ?_⟩
  intro hfin
  let f : ℕ → ℕ := fun n => Erdos322.representationCount k n ^ d
  obtain ⟨B, hb⟩ := (hfin.image f).bddAbove
  obtain ⟨X, hX, hs⟩ := hlarge B
  obtain ⟨n, hn, hv⟩ := hav f X hs
  exact (not_le_of_gt (hX.trans hv)) (hb (Set.mem_image_of_mem f (show
    n ∈ {i : ℕ | i < Erdos322.representationCount k i ^ d} from hn.trans hv)))

end OMA.R_Erdos322_erdos_322_R2_H2_R1
