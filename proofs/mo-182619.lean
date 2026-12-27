import OMAStatements.S_mo_182619
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sigma

open OMA.S_mo_182619 Finset

private instance allocFinite {n} (d p : ℕ) (U : Finset (Fin n)) : Finite (Allocation d p U) := by
  induction p generalizing U with
  | zero => unfold Allocation; infer_instance
  | succ p ih =>
    simp only [Allocation]
    let (A : Finset (Fin n)) : Finite (Allocation d p A) := ih A
    infer_instance

private instance forestFinite {n} (d h p : ℕ) (U : Finset (Fin n)) : Finite (Forest d h p U) := by
  induction h generalizing p U with
  | zero => unfold Forest; infer_instance
  | succ h ih =>
    simp only [Forest]
    let (k : ℕ) (A : Finset (Fin n)) : Finite (Forest d h k A) := ih k A
    infer_instance

private theorem sumBySize {n} (U : Finset (Fin n)) (f : ℕ → ℕ) :
    (∑ A : U.powerset, f A.val.card) =
      ∑ j ∈ range (U.card+1), U.card.choose j * f j := by
  rw [Finset.sum_coe_sort U.powerset (fun A => f A.card), Finset.sum_powerset]
  simp only [Finset.sum_powersetCard, nsmul_eq_mul, Nat.cast_id]

private theorem allocationCount {n} (d p : ℕ) (U : Finset (Fin n)) :
    Nat.card (Allocation d p U) = distributions d p U.card := by
  induction p generalizing U with
  | zero => simp [Allocation, distributions]
  | succ p ih =>
    rw [Allocation, Nat.card_sigma, distributions]
    trans ∑ A : U.powerset, (if A.val.card ≤ d then 1 else 0) *
        distributions d p (U.card-A.val.card)
    · apply sum_congr rfl
      intro A _
      rw [Nat.card_prod, Nat.card_fin, ih, card_sdiff_of_subset (mem_powerset.mp A.property)]
    · exact sumBySize U (fun j => (if j ≤ d then 1 else 0) * distributions d p (U.card-j))

private theorem forestCount {n} (d h p : ℕ) (U : Finset (Fin n)) :
    Nat.card (Forest d h p U) = forests d h p U.card := by
  induction h generalizing p U with
  | zero => simp [Forest, forests]
  | succ h ih =>
    rw [Forest, Nat.card_sigma, forests]
    trans ∑ A : U.powerset, distributions d p A.val.card *
        forests d h A.val.card (U.card-A.val.card)
    · apply sum_congr rfl
      intro A _
      rw [Nat.card_prod, allocationCount, ih, card_sdiff_of_subset (mem_powerset.mp A.property)]
    · exact sumBySize U (fun j => distributions d p j * forests d h j (U.card-j))

theorem OMA.solution : type_of% @OMA.S_mo_182619.main := by
  intro d h v
  apply sum_congr rfl
  intro n _
  rw [Tree,Nat.card_sigma]
  simp [forestCount, card_erase_of_mem]



