import OMAReductions.R_oeis_a270073_R1_H2_R1
import Mathlib

/-!
# Diagonal square tests and the obstruction at three
Source: https://oeis.org/A270073, Sun's positivity question.
Credit: @Zihanbubu. The paired formulation is due to @pankajarm.

Write B = k² - 2zw and A = n - z² - w². The two square tests
A + 2B, A - 2B independently recover the sum and difference of
the shared coordinates. Parity, ordering and the two infinite
families of forbidden values need no search in H2. H1 is the
separate local obstruction for one form, also applicable after
a sign change. The three-parameter search in H2 remains open.
-/

namespace OMA.R_oeis_a270073_R1_H2_R1_H4_R1
open Filter Finset OMA.S_oeis_a270073
open scoped Topology

def H1 : Prop :=
  ∀ x y z : ℤ, ∀ a b : ℕ, x^2 + x*y + y^2 + z^2 ≠ 9^a * (9*(b:ℤ)+6)

def H2 : Prop :=
  ∀ n : ℕ, 16384 < n → Squarefree n → ∃ z w k : ℤ,
    let A := (n:ℤ) - z^2 - w^2
    let B := k^2 - 2*z*w
    0 ≤ B ∧ IsSquare (A + 2*B) ∧ IsSquare (A - 2*B)

lemma sq_bit (u : ℤ) : u^2 % 2 = u % 2 := by
  rw [sq, Int.mul_emod]
  rcases show u % 2 = 0 ∨ u % 2 = 1 by omega with h | h <;> rw [h] <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a270073_R1_H2_R1.H4 := by
  intro h g n hn hs
  obtain ⟨z,w,k,hB,⟨r,hr⟩,⟨s,hsq⟩⟩ := g n hn hs
  let u := |r|
  let v := |s|
  have hu : u^2 = (n:ℤ) - z^2 - w^2 + 2*(k^2 - 2*z*w) := by
    unfold u
    rw [sq_abs, hr, sq]
  have hv : v^2 = (n:ℤ) - z^2 - w^2 - 2*(k^2 - 2*z*w) := by
    unfold v
    rw [sq_abs, hsq, sq]
  have hp : 0 ≤ u := abs_nonneg _
  have hq : 0 ≤ v := abs_nonneg _
  have le : v ≤ u := by nlinarith
  have even : u % 2 = v % 2 := by rw [← sq_bit u, ← sq_bit v]; omega
  let x := (u-v)/2
  let y := (u+v)/2
  have hx : x+y = u := by unfold x y; omega
  have hy : y-x = v := by unfold x y; omega
  rw [← hx] at hu
  rw [← hy] at hv
  have pos : (n:ℤ) + k^2 = x^2 + x*y + y^2 + |z+w|^2 := by
    rw [sq_abs]
    nlinarith only [hu,hv]
  have neg : (n:ℤ) - k^2 = x^2 - x*y + y^2 + |z-w|^2 := by
    rw [sq_abs]
    nlinarith only [hu,hv]
  refine ⟨x,y,|z+w|,|z-w|,k,by omega,by omega,abs_nonneg _,abs_nonneg _,pos,neg,?_⟩
  intro a b
  rw [pos,neg]
  refine ⟨h x y _ a b, ?_⟩
  rw [show x^2 - x*y + y^2 + |z-w|^2 = x^2+x*(-y)+(-y)^2+|z-w|^2 by ring]
  exact h x (-y) _ a b

end OMA.R_oeis_a270073_R1_H2_R1_H4_R1
