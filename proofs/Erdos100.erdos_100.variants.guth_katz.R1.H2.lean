import OMAReductions.R_Erdos100_erdos_100_variants_guth_katz_R1
import Mathlib

open Finset Metric

-- Step Erdos100.erdos_100.variants.guth_katz.R1.H2: hypothesis H2 of reduction Erdos100.erdos_100.variants.guth_katz.R1
-- Credit: @ivillar (original proof).
-- Credit: @bobcy2015 (previous shortening).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330273
-- Distinct distances have distinct floors, all between zero and the floor of the diameter.

namespace OMA.Erdos100H2

/-- A finite set of reals in `[0, L]` with pairwise gaps at least one has at most `L + 1` elements. -/
lemma card_le_of_separated : ∀ S : Finset ℝ, ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, 0 ≤ x ∧ x ≤ L) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) → (S.card : ℝ) ≤ L + 1 := by
  intro S L hL hS hsep
  have hb : S.card ≤ (range (⌊L⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun x : ℝ => ⌊x⌋₊)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hS x hx).2))
    · intro x hx y hy e
      by_contra h
      apply (hsep x hx y hy h).not_gt
      apply Int.abs_sub_lt_one_of_floor_eq_floor
      rw [← Int.natCast_floor_eq_floor (hS x hx).1, ← Int.natCast_floor_eq_floor (hS y hy).1]
      exact congrArg (fun n : ℕ => (n : ℤ)) e
  rw [card_range] at hb
  have h : (S.card : ℝ) ≤ ⌊L⌋₊ + 1 := by exact_mod_cast hb
  linarith [Nat.floor_le hL]

end OMA.Erdos100H2

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_guth_katz_R1.H2 := by
  intro A hA
  have hbdd : Bornology.IsBounded (A : Set (EuclideanSpace ℝ (Fin 2))) := A.finite_toSet.isBounded
  have hmem : ∀ d ∈ distanceSet A, ∃ p ∈ A, ∃ q ∈ A, d = dist p q := by
    intro d hd
    rw [distanceSet, mem_image] at hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hd
    rw [mem_offDiag] at hpq
    exact ⟨p, hpq.1, q, hpq.2.1, rfl⟩
  exact OMA.Erdos100H2.card_le_of_separated (distanceSet A) _ diam_nonneg
    (fun d hd => by
      obtain ⟨p, hp, q, hq, rfl⟩ := hmem d hd
      exact ⟨dist_nonneg, dist_le_diam_of_mem hbdd hp hq⟩)
    (fun x hx y hy hxy => by
      obtain ⟨p, hp, q, hq, rfl⟩ := hmem x hx
      obtain ⟨p', hp', q', hq', rfl⟩ := hmem y hy
      exact hA p q p' q' hp hq hp' hq' hxy)
