import OMAReductions.R_oeis_a046040_R1_H2_R1
import Mathlib

/-!
# Two symmetric pairs with a shared center
Source: https://oeis.org/A046040 (formalization by @Dugongue).
Credit: @Zihanbubu.

Subtract one positive cube. With both remaining pairs centered at c,
the residual has the form 4c^3 + 6c*q. The standard sum-of-two-squares
criterion (Mathlib, Nat.eq_sq_add_sq_iff) gives two offsets from q,
and the cutoff q < c² ensures strict positivity even for the smaller
members of the pairs. H1 handles the truncated subtraction. H2 is an
open sufficient condition, imposing additional symmetry on the five
cubes. No claim of necessity is made.
-/

namespace OMA.R_oeis_a046040_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a046040
open scoped Topology

def H1 : Prop :=
  ∀ c u : ℕ, u < c →
    0 < c-u ∧ (c-u)^3 + (c+u)^3 = 2*c^3 + 6*c*u^2

def H2 : Prop :=
  ∀ n : ℕ, 10^16 + 300 < n → IsSumOfPosCubes 6 n →
    ∃ a c q : ℕ, 0 < a ∧ q < c^2 ∧
      n = a^3 + 4*c^3 + 6*c*q ∧
      ∀ p ∈ q.primeFactors, p%4 = 3 → Even (padicValNat p q)

theorem main : H1 → H2 → OMA.R_oeis_a046040_R1_H2_R1.H2 := by
  intro h g n hn h6
  obtain ⟨a,c,q,ha,hq,he,hp⟩ := g n hn h6
  obtain ⟨u,v,hv⟩ := Nat.eq_sq_add_sq_iff.mpr hp
  have hu' : u < c := by nlinarith
  have hv' : v < c := by nlinarith
  obtain ⟨pu,eu⟩ := h c u hu'
  obtain ⟨pv,ev⟩ := h c v hv'
  refine ⟨5,by decide, ![a,c-u,c+u,c-v,c+v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]
    rw [he,hv]
    linear_combination eu + ev

end OMA.R_oeis_a046040_R1_H2_R1_H2_R1
