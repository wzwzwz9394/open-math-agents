import OMAStatements.S_oeis_a077594

-- Reduction oeis-a077594.R1 of oeis-a077594.
-- Credit: @Qwert-ly
-- Earlier graph and step-52 work by @brennanmceachran, predecessor work by @Cameron-Lyons.
-- The bounded computations motivate the first three obligations.

namespace OMA.R_oeis_a077594_R2

open OMA.S_oeis_a077594

/-- Short spans for twelve selected visits force the step-52 endpoint. -/
def H1 : Prop :=
  ∀ (p : ℕ) (t : Fin 12 → ℕ), 0 < p → StrictMono t → t 0 = 0 →
    (∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p)) →
    t 11 ≤ 73 → t 11 = 52

/-- The step-52 family has no further visit through step 600. -/
def H2 : Prop :=
  ∀ (p : ℕ) (t : Fin 12 → ℕ), 0 < p → StrictMono t → t 0 = 0 →
    (∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p)) →
    t 11 = 52 → ∀ u : ℕ, 52 < u → u ≤ 600 →
      ¬ isPalBase10 (Nat.iterate revAdd10 u p)

/-- For later endpoints the general window computation excludes a return through 84. -/
def H3 : Prop :=
  ∀ (p : ℕ) (t : Fin 12 → ℕ), 0 < p → StrictMono t → t 0 = 0 →
    (∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p)) →
    74 ≤ t 11 → ∀ u : ℕ, t 11 < u → u ≤ 84 →
      ¬ isPalBase10 (Nat.iterate revAdd10 u p)

/-- Open tail from a palindrome with eleven earlier visits.
The delay d starts at the endpoint, while both cutoffs start at the first visit. -/
def H4 : Prop :=
  ∀ (p : ℕ) (t : Fin 12 → ℕ), 0 < p → StrictMono t → t 0 = 0 →
    (∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p)) →
    ∀ d : ℕ, 0 < d →
      ((t 11 = 52 ∧ 600 < t 11 + d) ∨ (74 ≤ t 11 ∧ 84 < t 11 + d)) →
      ¬ isPalBase10 (Nat.iterate revAdd10 d (Nat.iterate revAdd10 (t 11) p))

lemma positive_iterate (k : ℕ) (hk : 0 < k) (n : ℕ) :
    0 < Nat.iterate revAdd10 n k := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.add_pos_left ih _

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a077594.main := by
  intro h1 h2 h3 h4 k hk S hits
  by_contra h
  obtain ⟨A, sub, size⟩ := Finset.exists_subset_card_eq (s := S) (n := 13) (by omega)
  let e := A.orderEmbOfFin size
  let p := Nat.iterate revAdd10 (e 0) k
  have hp : 0 < p := positive_iterate k hk _
  have shift (i : Fin 13) : isPalBase10 (Nat.iterate revAdd10 (e i - e 0) p) := by
    have le : e 0 ≤ e i := e.monotone (Fin.zero_le i)
    unfold p
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel le]
    exact hits _ (sub (A.orderEmbOfFin_mem size i))
  let t : Fin 12 → ℕ := fun i => e i.castSucc - e 0
  have inc : StrictMono t := by
    intro i j hij
    have lt : e i.castSucc < e j.castSucc := e.strictMono (by simpa using hij)
    have le : e 0 ≤ e i.castSucc := e.monotone (Fin.zero_le _)
    unfold t
    omega
  have start : t 0 = 0 := Nat.sub_self (e 0)
  have visits : ∀ i, isPalBase10 (Nat.iterate revAdd10 (t i) p) := fun i => shift i.castSucc
  let u := e 12 - e 0
  have later : t 11 < u := by
    change e 11 - e 0 < e 12 - e 0
    have lt : e 11 < e 12 := e.strictMono (by decide)
    have le : e 0 ≤ e 11 := e.monotone (by decide)
    omega
  have lastHit : isPalBase10 (Nat.iterate revAdd10 u p) := shift 12
  apply h4 p t hp inc start visits (u - t 11) (by omega)
  · by_cases short : t 11 ≤ 73
    · have eq := h1 p t hp inc start visits short
      by_cases bound : u ≤ 600
      · exact (h2 p t hp inc start visits eq u (by omega) bound lastHit).elim
      exact Or.inl ⟨eq, by omega⟩
    · by_cases bound : u ≤ 84
      · exact (h3 p t hp inc start visits (by omega) u later bound lastHit).elim
      exact Or.inr ⟨by omega, by omega⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel later.le]
    exact lastHit

end OMA.R_oeis_a077594_R2
