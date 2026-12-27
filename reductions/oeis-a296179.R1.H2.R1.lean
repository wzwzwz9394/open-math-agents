import OMAReductions.R_oeis_a296179_R1

/-!
The inner crossing occurs two or three indices before the outer
crossing. Hence the counts on a sheet can differ by at most one.
For the requested inequality it remains to exclude a transition
from offset two on the preceding sheet to offset three.
-/

namespace OMA.R_oeis_a296179_R1_H2_R1

open OMA.S_oeis_a296179

/-- Localize each offset and bound both differences of sheet counts. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → bp n = b n + 2 ∨ bp n = b n + 3) ∧
  (∀ n : ℕ, 2 ≤ n → a n ≤ aOuter n+1 ∧ aOuter n ≤ a n+1)

/-- Exclude an increase of the offset from two to three. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → bp (n-1) = b (n-1)+2 → bp n ≠ b n+3

theorem main : H1 → H2 → OMA.R_oeis_a296179_R1.H2 := by
  intro offsets transition n hn
  have hprev := offsets.1 (n-1) (by omega)
  have hnow := offsets.1 n (by omega)
  rcases hprev with hp | hp <;> rcases hnow with hc | hc
  · unfold a aOuter
    omega
  · exact (transition n hn hp hc).elim
  · unfold a aOuter
    omega
  · unfold a aOuter
    omega

end OMA.R_oeis_a296179_R1_H2_R1
