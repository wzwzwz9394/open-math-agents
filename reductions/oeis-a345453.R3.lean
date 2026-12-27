import OMAStatements.S_oeis_a345453

-- Credit: @para1lel
namespace OMA.R_oeis_a345453_R3
open OMA.S_oeis_a345453 (count step)
open scoped BigOperators Classical

/-- Remove the labels fixed by both permutations, preserving both sorting times. -/
def H1 : Prop :=
  let pairs (m i j : ℕ) := (Finset.univ.filter fun pq : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.1 x) = id} i ∧
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.2 x) = id} j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x).card
  ∀ n i j : ℕ, count n i * count n j = ∑ m ∈ Finset.range (n+1), n.choose m * pairs m i j

/-- The first layer can receive the initial pivot of the deeper permutation. -/
def H2 : Prop :=
  let pairs (m i j : ℕ) := (Finset.univ.filter fun pq : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.1 x) = id} i ∧
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.2 x) = id} j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x).card
  ∀ m j : ℕ, pairs m 0 (j+1) ≤ pairs m 1 j

/-- A sufficient balancing inequality on pairs with full joint support and positive depths. -/
def H3 : Prop :=
  let pairs (m i j : ℕ) := (Finset.univ.filter fun pq : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) =>
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.1 x) = id} i ∧
    IsLeast {k : ℕ | (step^[k]) (fun x => pq.2 x) = id} j ∧ ∀ x, pq.1 x ≠ x ∨ pq.2 x ≠ x).card
  ∀ m i j : ℕ, 0 < i → i+2 ≤ j → pairs m i j ≤ pairs m (i+1) (j-1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a345453.main := by
  intro decompose first interior n hn
  have balance (i j : ℕ) (hij : i < j) : count n i * count n (j+1) ≤ count n (i+1) * count n j := by
    rw [decompose, decompose]
    apply Finset.sum_le_sum
    intro m _
    apply Nat.mul_le_mul_left
    cases i with
    | zero => exact first m j
    | succ i => exact interior m (i+1) (j+1) (by omega) (by omega)
  classical
  by_cases h : ∃ i, i+1 < n ∧ count n (i+1) < count n i
  · let p := Nat.find h
    have hp : p+1 < n ∧ count n (p+1) < count n p := Nat.find_spec h
    refine ⟨p, by omega, ?_, ?_⟩
    · intro i hi
      exact le_of_not_gt fun hh => Nat.find_min h hi ⟨by omega, hh⟩
    · intro j hj _
      rcases lt_or_eq_of_le hj with hij | rfl
      · by_contra! hu
        have hstrict : count n (p+1) * count n j < count n p * count n (j+1) :=
          (Nat.mul_le_mul_left _ hu.le).trans_lt
            (Nat.mul_lt_mul_of_pos_right hp.2 ((Nat.zero_le _).trans_lt hu))
        exact hstrict.not_ge (balance p j hij)
      · exact hp.2.le
  · refine ⟨n-1, by omega, ?_, ?_⟩
    · intro i hi
      exact le_of_not_gt fun hh => h ⟨i, by omega, hh⟩
    · intro i hi hi'; omega

end OMA.R_oeis_a345453_R3
