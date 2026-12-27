import OMAReductions.R_mo_321687_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_321687_R1_H2_R1_H2_R1

open OMA.S_mo_321687 Filter Topology MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (U : Set (Coord n)), 3 ≤ n → IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
      (∀ (x : U) (j : Fin m), ∃ p : Symbols x.val, p ≠ 0 ∧
        Pi.single j p ∈ sInf (overRelations (stalkRows A x))) →
      ∀ x : U, Holonomic (stalkRows A x)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (U : Set (Coord n)), 3 ≤ n → IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
      (∀ (x : U) (j : Fin m), ∃ p : Symbols x.val, p ≠ 0 ∧
        Pi.single j p ∈ sInf (overRelations (stalkRows A x))) →
      ∀ x : U, Holonomic (stalkRows A x)

theorem main : H1 → H2 → OMA.R_mo_321687_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_321687_R1_H2_R1_H2_R1
