import OMAReductions.R_oeis_a350012_R1_H2_R1_H2_R1
import Mathlib

/-!
# Small binary norms from a grid collision
Credit: @Zihanbubu. Source: https://oeis.org/A350012 (Zhi-Wei Sun).
Compare the prime support method in R1.H2.R2. Here the arithmetic
input is a single divisibility test on the shifted residual after
removing a square. H1 is suggested by mapping a square grid to
residues via (i,j) -> i+r*j. The norm of a difference is a positive
multiple of m below 3m when m is not a square. Descent by sixteen
leaves a separate family of boundary inputs in H3.
-/

namespace OMA.R_oeis_a350012_R1_H2_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a350012
open scoped Topology

def H1 : Prop :=
  ∀ m r : ℕ, 0 < m → m ∣ r^2+2 →
    ∃ a b : ℕ, a^2 + 2*b^2 = m ∨ a^2 + 2*b^2 = 2*m

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → (n%4 = 0 ∨ n%4 = 3) → ¬16 ∣ n →
    ∃ x v d m r : ℕ, n = 4*x^4 + 2*4^v + d^2*m ∧ 0 < m ∧ m ∣ r^2+2

def H3 : Prop :=
  ∀ s : ℕ, 5000 < 16*s → (s ≤ 350 ∨ (5000 < s ∧ (s%4 = 1 ∨ s%4 = 2))) →
    ∃ x v d m r : ℕ, 16*s = 4*x^4 + 2*4^v + d^2*m ∧ 0 < m ∧ m ∣ r^2+2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a350012_R1_H2_R1_H2_R1.H2 := by
  intro grid base edge
  have lift (n : ℕ) (h : ∃ x v d m r : ℕ, n = 4*x^4 + 2*4^v + d^2*m ∧ 0 < m ∧ m ∣ r^2+2) :
      ∃ x y u v : ℕ, n = 4*x^4 + y^2 + 2*u^2 + 2*4^v := by
    obtain ⟨x,v,d,m,r,eq,hm,hr⟩ := h
    obtain ⟨a,b,ab|ab⟩ := grid m r hm hr
    · refine ⟨x,d*a,d*b,v,?_⟩
      rw [eq,← ab]
      ring
    · have ev : 2 ∣ a^2 := by omega
      obtain ⟨c,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow ev
      have t : m = b^2 + 2*c^2 := by nlinarith
      refine ⟨x,d*b,d*c,v,?_⟩
      rw [eq,t]
      ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn no res
    by_cases div : 16 ∣ n
    · obtain ⟨s,rfl⟩ := div
      by_cases good : 5000 < s ∧ (s%4 = 0 ∨ s%4 = 3)
      · have ns : ¬ ∃ t k : ℕ, 350 < t ∧ t ≤ 5000 ∧ s = t*16^k := by
          rintro ⟨t,k,ht,ub,rfl⟩
          apply no
          exact ⟨t,k+1,ht,ub,by rw [pow_succ]; ring⟩
        obtain ⟨x,y,u,v,eq⟩ := ih s (by omega) good.1 ns good.2
        exact ⟨2*x,4*y,4*u,v+2,by rw [eq,pow_add]; ring⟩
      · have out : s ≤ 350 ∨ 5000 < s := by
          by_contra! bad
          exact no ⟨s,1,bad.1,bad.2,by ring⟩
        exact lift _ (edge s hn (by omega))
    · exact lift _ (base n hn res div)

end OMA.R_oeis_a350012_R1_H2_R1_H2_R1_H2_R1
