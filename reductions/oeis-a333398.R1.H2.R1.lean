import OMAReductions.R_oeis_a333398_R1
import Mathlib

/-!
# Bounding preemptions in a finite interval
Credit: @Zihanbubu. Sources: https://oeis.org/A333398 and https://oeis.org/A333400.
Compare the future-step exchange idea in PR #334320 by @para1lel.
Here only information before the proposed move is used.
If y is missed, offering it with all cheaper legal destinations
inside a finite set T can happen at most |T| times. H2 counts
opportunities using only same-direction inventory. H3 asks for a
square root lower bound along a subsequence after excluding
out-of-box interference by steps in the other direction.
-/

namespace OMA.R_oeis_a333398_R1_H2_R1
open Filter Finset OMA.S_oeis_a333398
open scoped Topology

open scoped Classical

def H1 : Prop :=
  ∀ (y : ℤ) (T : Finset ℤ) (S : Finset ℕ), y ∈ T →
    (∀ n : ℕ, a (n+1) ≠ y) →
    (∀ n ∈ S, ∃ j : ℕ, a n + e j = y ∧ e j ∉ terms n ∧
      ∀ r < j, e r ∉ terms n → a n + e r ∉ psums (terms n) → a n + e r ∈ T) →
    S.card ≤ T.card

def H2 : Prop :=
  ∀ y : ℤ,
    let T := Icc (-|y|-8) (|y|+8)
    let pool := fun N : ℕ => (range N).filter fun n =>
      ∃ j : ℕ, a n + e j = y ∧ e j ∉ terms n ∧
        ∀ r < j, e r ∉ terms n → 0 ≤ e r * e j → a n + e r ∈ T
    Tendsto (fun N => (pool N).card) atTop atTop

def H3 : Prop :=
  ∀ y : ℤ,
    let T := Icc (-|y|-8) (|y|+8)
    let pool := fun N : ℕ => (range N).filter fun n =>
      ∃ j : ℕ, a n + e j = y ∧ e j ∉ terms n ∧
        ∀ r < j, e r ∉ terms n → 0 ≤ e r * e j → a n + e r ∈ T
    ∃ᶠ N : ℕ in atTop, (pool N).card ≤
      ((pool N).filter fun n => ∀ j : ℕ, a n + e j = y → ∀ r < j, e r ∉ terms n →
        e r * e j < 0 → a n + e r ∉ psums (terms n) → a n + e r ∈ T).card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a333398_R1.H2 := by
  intro bound many rescue y
  change ∃ n : ℕ, a (n+1) = y
  by_contra! miss
  let T := Icc (-|y|-8) (|y|+8)
  let pool := fun N : ℕ => (range N).filter fun n =>
    ∃ j : ℕ, a n + e j = y ∧ e j ∉ terms n ∧
      ∀ r < j, e r ∉ terms n → 0 ≤ e r * e j → a n + e r ∈ T
  obtain ⟨N,save,lower⟩ := ((rescue y).and_eventually
    ((many y).eventually (eventually_gt_atTop (T.card^2)))).exists
  let S := (pool N).filter fun n => ∀ j : ℕ, a n + e j = y → ∀ r < j, e r ∉ terms n →
        e r * e j < 0 → a n + e r ∉ psums (terms n) → a n + e r ∈ T
  have le : S.card ≤ T.card := by
    apply bound y T S (mem_Icc.mpr ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩) miss
    intro n hn
    obtain ⟨p,out⟩ := mem_filter.mp hn
    obtain ⟨j,hit,fresh,inside⟩ := (mem_filter.mp p).2
    refine ⟨j,hit,fresh,?_⟩
    intro r hr free new
    rcases lt_or_ge (e r * e j) 0 with neg|pos
    · exact out j hit r hr free neg new
    · exact inside r hr free pos
  have bad : T.card^2 < S.card^2 := lt_of_lt_of_le lower save
  nlinarith

end OMA.R_oeis_a333398_R1_H2_R1
