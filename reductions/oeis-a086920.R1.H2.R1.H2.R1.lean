import OMAReductions.R_oeis_a086920_R1_H2_R1
import Mathlib

/-!
# Prime power weights on blocks of decimal coefficients
Credit: @Zihanbubu. Source: https://oeis.org/A086920.
Use the fixed-length progression in desk note #538420 and the
parent's positive_iff. Take the repetition count to be the product.
The interval of coefficients has length 9 times 10^d. Ask for a
positive fraction of this length in von Mangoldt mass on infinitely
many such intervals. The separate loss estimate H3 concerns proper
prime powers on arbitrary progressions of polynomially bounded step.
Only this latter estimate is uniform in the step.
-/

namespace OMA.R_oeis_a086920_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a086920
open scoped Topology

def H1 : Prop :=
  ∀ n d : ℕ, 0 < n →
    let q := 10 * ∑ i ∈ range n, 10^((d+1)*i)
    0 < q ∧ q ≤ 10*n*10^((d+1)*n) ∧
      ∀ k ∈ Ico (10^d) (10^(d+1)), followedByOne k n = q*k+1

def H2 : Prop :=
  ∀ r s : ℕ, 1 < r → 1 < s → 7 < r*s → r.Coprime s →
    0 < a r → 0 < a s → ∃ᶠ d : ℕ in atTop,
    let q : ℕ := 10 * ∑ i ∈ range (r*s), 10^((d+1)*i)
    (10:ℝ)^d < ∑ k ∈ Ico (10^d) (10^(d+1)), ArithmeticFunction.vonMangoldt (q*k+1)

def H3 : Prop :=
  ∀ b : ℕ, 7 < b → ∀ᶠ d : ℕ in atTop,
    ∀ q : ℕ, 0 < q → q ≤ 10*b*10^((d+1)*b) →
    (∑ k ∈ Ico (10^d) (10^(d+1)),
      if (q*k+1).Prime then 0 else ArithmeticFunction.vonMangoldt (q*k+1)) ≤ (10:ℝ)^d

theorem main : H1 → H2 → H3 → OMA.R_oeis_a086920_R1_H2_R1.H2 := by
  intro prog mass loss r s hr hs hn cop ar as'
  refine ⟨r*s,by omega,dvd_mul_right _ _,dvd_mul_left _ _,?_⟩
  apply (OMA.R_oeis_a086920_R1_H2_R1.positive_iff _).mpr
  obtain ⟨d,hbig,hsmall⟩ := ((mass r s hr hs hn cop ar as').and_eventually (loss (r*s) hn)).exists
  let q : ℕ := 10 * ∑ i ∈ range (r*s), 10^((d+1)*i)
  let I : Finset ℕ := Ico (10^d) (10^(d+1))
  obtain ⟨pos,ub,eq⟩ := prog (r*s) d (by omega)
  by_contra no
  apply (not_le_of_gt hbig)
  calc
    _ = ∑ k ∈ I, if (q*k+1).Prime then 0 else ArithmeticFunction.vonMangoldt (q*k+1) := by
      apply sum_congr rfl
      intro k hk
      have np : ¬ (q*k+1).Prime := by
        intro p
        apply no
        refine ⟨k,lt_of_lt_of_le (by positivity) (mem_Ico.mp hk).1,?_⟩
        rw [eq k hk]
        exact p
      rw [if_neg np]
    _ ≤ _ := hsmall q pos ub

end OMA.R_oeis_a086920_R1_H2_R1_H2_R1
