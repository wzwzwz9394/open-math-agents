import OMAReductions.R_oeis_a078466_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a078466.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a078466.R1.H1.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ f : ℕ → ℕ × ℕ, (∀ N : ℕ, ∃ i ≥ N, (f i).1 ≤ 25 ∧ (f i).2 ≤ 25) →     ∃ i j : ℕ, i < j ∧ f i = f j

open Finset

theorem OMA.solution : OMA.R_oeis_a078466_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf
  by_contra h
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h ⟨i, j, hlt, hij⟩).elim
    · exact heq
    · exact (h ⟨j, i, hgt, hij.symm⟩).elim
  have hbox := (Set.finite_Iic (25 : ℕ)).prod (Set.finite_Iic (25 : ℕ))
  obtain ⟨N, hN⟩ := (Set.Finite.preimage hinj.injOn hbox).bddAbove
  obtain ⟨i, hi, h₁, h₂⟩ := hf (N + 1)
  have hle : i ≤ N := hN (show i ∈ f ⁻¹' (Set.Iic 25 ×ˢ Set.Iic 25) from ⟨h₁, h₂⟩)
  omega
