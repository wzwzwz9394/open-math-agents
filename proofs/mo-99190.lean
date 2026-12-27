import OMAStatements.S_mo_99190
import Mathlib
open OMA.S_mo_99190 OMA.S_mo_99190.Tree

private theorem posLeaves (t : Tree) : 0 < leaves t := by
  induction t <;> simp [leaves]
  omega

private theorem boundedShape (t : Tree) (d : ℕ) (hd : leaves t ≤ d) : t ∈ shapes d := by
  induction t generalizing d with
  | leaf => cases d <;> simp [shapes]
  | node l r il ir =>
    have := posLeaves l
    have := posLeaves r
    simp only [leaves] at hd
    cases d with
    | zero => omega
    | succ d => exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, il d (by omega), List.mem_map.2 ⟨r, ir d (by omega), rfl⟩⟩)

private theorem bestSpec (xs : List Cost) (n : ℕ) : cheapest xs ≤ (n : Cost) ↔ ∃ x ∈ xs, x ≤ (n : Cost) := by
  induction xs <;> simp [cheapest, *]

private theorem worstSpec (xs : List Cost) (n : ℕ) : worst xs ≤ (n : Cost) ↔ ∀ x ∈ xs, x ≤ (n : Cost) := by
  induction xs <;> simp [worst, *]

private theorem afford (c n : ℕ) (v : Cost) : (c : Cost) + v ≤ (n : Cost) ↔ c ≤ n ∧ v ≤ ((n-c : ℕ) : Cost) := by
  induction v using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    change (WithTop.some (c+b) ≤ WithTop.some n) ↔ c ≤ n ∧ WithTop.some b ≤ WithTop.some (n-c)
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

private theorem spec (k n : ℕ) (t : Tree) : Wins k n t ↔ budget k t ≤ (n : Cost) := by
  induction k generalizing n t with
  | zero => simp [Wins, budget]
  | succ k ih =>
    simp only [Wins, budget, worstSpec, List.forall_mem_map, bestSpec]
    constructor
    · intro win a ha
      obtain ⟨h, hh, u, hu, ho, hc, hw⟩ := win a ha
      refine ⟨_, List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨boundedShape u _ hu.le, by simp [hu, ho]⟩, rfl⟩⟩, ?_⟩
      exact (afford ..).2 ⟨hc, (ih ..).1 hw⟩
    · intro hcalc a ha
      obtain ⟨v, hv, hn⟩ := hcalc a ha
      obtain ⟨h, hh, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hp := (List.mem_filter.mp hu).2
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hc, hw⟩ := (afford ..).1 hn
      exact ⟨h, hh, u, hp.1, hp.2, hc, (ih ..).2 hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_99190.main := by
  intro K N
  exact spec ..
