import OMAStatements.S_oeis_a108764
import Mathlib

open OMA.S_oeis_a108764

theorem OMA.enc (r : ℕ × ℕ) (p : ℕ)
    (h : validNumerator r p ∧ (∀ q < p, ¬ validNumerator r q) ∧ p * partner r p ∈ semiprimes) :
    encode r ∈ semiprimes := by
  have : sInf {p | validNumerator r p} = p :=
    (Nat.sInf_le h.1).antisymm (not_lt.1 fun c => h.2.1 _ c (Nat.sInf_mem (s := {p | validNumerator r p}) ⟨p, h.1⟩))
  simp [encode, this, h.1.1.ne_zero, h.2.2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro m
  have hp : positivePairs = [(1,1),(2,1),(3,2),(3,1),(4,3),(5,2),(5,3),(4,1),(5,4),(7,3),(8,5),(7,2),(7,5),(8,3),(7,4),(5,1)] := by
    decide
  have : ∀ r ∈ positivePairs, encode r ∈ semiprimes := by
    simp only [hp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨OMA.enc _ 2 ?_, OMA.enc _ 5 ?_, OMA.enc _ 5 ?_, OMA.enc _ 11 ?_, OMA.enc _ 3 ?_, OMA.enc _ 19 ?_,
      OMA.enc _ 19 ?_, OMA.enc _ 11 ?_, OMA.enc _ 29 ?_, OMA.enc _ 13 ?_, OMA.enc _ 31 ?_, OMA.enc _ 13 ?_,
      OMA.enc _ 41 ?_, OMA.enc _ 7 ?_, OMA.enc _ 13 ?_, OMA.enc _ 19 ?_⟩ <;> decide +kernel
  rw [List.filter_eq_self.2 (by simpa using this), hp] at m
  simp at m
