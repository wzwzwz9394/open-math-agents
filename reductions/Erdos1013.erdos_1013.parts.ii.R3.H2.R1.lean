import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3

/-!
A one-sided second difference criterion. A large positive increment forces
many preceding increments to be large if upward changes cost only O(j²).
Summing backwards then contradicts nonnegativity of the initial order.
-/

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R3_H2_R1

open Erdos1013

/-- Superquadratic growth, already implied by the Graver–Yackel bound. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → A * j ^ 2 < h3 j

/-- Monotonicity from removing a color class of an optimal coloring. -/
def H2 : Prop :=
  Monotone h3

/-- Only upward changes in the marginal vertex cost need a bound. -/
def H3 : Prop :=
  ∃ C N : ℕ, ∀ i : ℕ, N ≤ i →
    h3 (i + 2) + h3 i ≤ 2 * h3 (i + 1) + C * i ^ 2

private noncomputable def gap (i : ℕ) : ℤ := (h3 (i + 1) : ℤ) - h3 i

private lemma backward (C N : ℕ)
    (hc : ∀ i : ℕ, N ≤ i →
      h3 (i + 2) + h3 i ≤ 2 * h3 (i + 1) + C * i ^ 2)
    (j r : ℕ) (hr : N + r ≤ j) :
    gap j ≤ gap (j - r) + (r : ℤ) * (C * j ^ 2 : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let i := j - (r + 1)
    have hi : N ≤ i := by unfold i; omega
    have hij : i ≤ j := Nat.sub_le _ _
    have he : j - r = i + 1 := by unfold i; omega
    have hb := ih (by omega)
    rw [he] at hb
    have hs : h3 (i + 2) + h3 i ≤ 2 * h3 (i + 1) + C * j ^ 2 :=
      (hc i hi).trans (by gcongr)
    have ht : (h3 (i + 2) : ℤ) + h3 i ≤ 2 * h3 (i + 1) + (C : ℤ) * j ^ 2 := by
      exact_mod_cast hs
    change gap j ≤ gap i + _
    unfold gap at *
    push_cast
    linarith only [hb, ht]

private lemma telescope (j r : ℕ) (d : ℤ) (hr : r ≤ j)
    (hd : ∀ t : ℕ, t ≤ r → d ≤ gap (j - t)) :
    (r : ℤ) * d + h3 (j - r) ≤ (h3 j : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb := ih (by omega) (fun t ht => hd t (by omega))
    have hs := hd (r + 1) le_rfl
    unfold gap at hs
    rw [show j - (r + 1) + 1 = j - r by omega] at hs
    push_cast
    linarith only [hb, hs]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H2 := by
  intro growth mono curvature k
  obtain ⟨C, N, hc⟩ := curvature
  let r := 2 * (k + 1)
  obtain ⟨M, hm⟩ := growth (r * r * C)
  refine ⟨max M (N + r), ?_⟩
  intro j hj
  have hr : N + r ≤ j := by omega
  have big : (r : ℤ) * r * C * j ^ 2 < (h3 j : ℤ) := by
    exact_mod_cast hm j (by omega)
  have hs := telescope j r (gap j - (r : ℤ) * (C * j ^ 2 : ℤ)) (by omega) (by
    intro t ht
    have hb := backward C N hc j t (by omega)
    have he : (t : ℤ) * (C * j ^ 2 : ℤ) ≤ (r : ℤ) * (C * j ^ 2 : ℤ) := by
      gcongr
    linarith only [hb, he])
  have hn : (0 : ℤ) ≤ h3 (j - r) := by positivity
  have hp : 0 ≤ gap j := sub_nonneg.mpr (by exact_mod_cast mono (Nat.le_succ j))
  simp only [one_mul]
  change ((k : ℤ) + 1) * |gap j| < _
  rw [abs_of_nonneg hp]
  have he : (r : ℤ) = 2 * ((k : ℤ) + 1) := by unfold r; push_cast; rfl
  rw [he] at hs big
  linarith only [hs, big, hn]

end OMA.R_Erdos1013_erdos_1013_parts_ii_R3_H2_R1
