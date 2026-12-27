import OMAReductions.R_oeis_a247556_R1
import Mathlib

/-!
# A dyadic comparison by truncated increments
Credit: @Zihanbubu. Source: https://oeis.org/A247556.
Compare only the increments on the last half of the indices.
The cap is sqrt(n) times the global average scale g(n)/n.
H3 compares the two truncated sums. H4 is an upper-tail estimate
which does not require any matching of exceptional jumps.
No particular growth exponent for the Mian-Chowla sequence is used.
-/

namespace OMA.R_oeis_a247556_R1_H2_R1
open Filter Finset OMA.S_oeis_a247556
open scoped Topology

def H1 : Prop :=
  ∀ f g : ℕ → ℝ, Tendsto g atTop atTop →
    (∀ᶠ n : ℕ in atTop, g (n/2) ≤ 3/4 * g n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(f n - f (n/2)) - (g n - g (n/2))| ≤ ε * g n) →
    Asymptotics.IsEquivalent atTop f g

def H2 : Prop :=
  let g := fun n : ℕ => Real.log (Real.log n) * (B n : ℝ)
  Tendsto g atTop atTop ∧ ∀ᶠ n : ℕ in atTop, g (n/2) ≤ 3/4 * g n

def H3 : Prop :=
  let f := fun n : ℕ => (a n : ℝ)
  let g := fun n : ℕ => Real.log (Real.log n) * (B n : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  let T := g n / Real.sqrt n
  let I := Ico (n/2) n
  |(∑ i ∈ I, min (f (i+1)-f i) T) - ∑ i ∈ I, min (g (i+1)-g i) T| ≤ ε * g n

def H4 : Prop :=
  let f := fun n : ℕ => (a n : ℝ)
  let g := fun n : ℕ => Real.log (Real.log n) * (B n : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  let T := g n / Real.sqrt n
  let I := Ico (n/2) n
  let A := fun i => max (f (i+1)-f i-T) 0
  let C := fun i => max (g (i+1)-g i-T) 0
  (∑ i ∈ I, A i) + (∑ i ∈ I, C i) ≤ ε * g n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a247556_R1.H2 := by
  intro transfer growth clipped tails
  let f := fun n : ℕ => (a n : ℝ)
  let g := fun n : ℕ => Real.log (Real.log n) * (B n : ℝ)
  refine transfer f g growth.1 growth.2 ?_
  intro ε hε
  filter_upwards [clipped (ε/2) (by positivity), tails (ε/2) (by positivity)] with n h t
  let T := g n / Real.sqrt n
  let I := Ico (n/2) n
  let A := fun i => max (f (i+1)-f i-T) 0
  let C := fun i => max (g (i+1)-g i-T) 0
  let F := ∑ i ∈ I, min (f (i+1)-f i) T
  let G := ∑ i ∈ I, min (g (i+1)-g i) T
  change |F-G| ≤ ε/2 * g n at h
  change (∑ i ∈ I, A i) + (∑ i ∈ I, C i) ≤ ε/2 * g n at t
  have dec (u : ℕ → ℝ) : u n - u (n/2) =
      (∑ i ∈ I, min (u (i+1)-u i) T) + ∑ i ∈ I, max (u (i+1)-u i-T) 0 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ I, (u (i+1)-u i) := by
        unfold I
        rw [sum_Ico_eq_sub _ (Nat.div_le_self n 2), sum_range_sub u, sum_range_sub u]
        ring
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rcases le_total (u (i+1)-u i) T with hl | hl
        · rw [min_eq_left hl,max_eq_right (sub_nonpos.mpr hl),add_zero]
        · rw [min_eq_right hl,max_eq_left (sub_nonneg.mpr hl)]
          ring
  have plus : 0 ≤ ∑ i ∈ I, A i := sum_nonneg fun _ _ => le_max_right _ _
  have minus : 0 ≤ ∑ i ∈ I, C i := sum_nonneg fun _ _ => le_max_right _ _
  rw [dec f,dec g]
  change |F + (∑ i ∈ I, A i) - (G + ∑ i ∈ I, C i)| ≤ ε * g n
  rw [abs_le] at h ⊢
  constructor <;> linarith

end OMA.R_oeis_a247556_R1_H2_R1
