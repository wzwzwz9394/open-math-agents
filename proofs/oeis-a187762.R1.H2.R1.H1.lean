import OMAReductions.R_oeis_a187762_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a187762_R1_H2_R1.H1 := by
  dsimp only [OMA.R_oeis_a187762_R1_H2_R1.H1]
  intro A B hA hloc
  let F0 : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * 0 + 1)) ×ˢ (Finset.range (0 + 1))).image fun ij =>
      (2 * ij.2 + 1, ∑ k ∈ Finset.range (2 * ij.2 + 1),
        (((2 * 0 + 1) * (0 + 1) + 3).factorial * (ij.1 + k + 1) + 2 * ((ij.1 + k) % 2)))
  have hF0 : F0 = {(1, 24)} := by decide
  change (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F0, ¬ p ∣ f.1 * (A * t + B) + f.2) at hloc
  change ∃ t : ℕ, ∀ f ∈ F0, (f.1 * (A * t + B) + f.2).Prime
  rw [hF0] at hloc ⊢
  have hcop : Nat.Coprime (B + 24) A := by
    refine Nat.coprime_of_dvd' fun p hp hdB hdA => ?_
    obtain ⟨t, ht⟩ := hloc p hp
    have hnot := ht (1, 24) (Finset.mem_singleton_self _)
    exfalso
    apply hnot
    have heq : 1 * (A * t + B) + 24 = A * t + (B + 24) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hdA t) hdB
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B + 24) hA.ne' hcop
  have hdvd : A ∣ q - (B + 24) :=
    (Nat.modEq_iff_dvd' (le_of_lt hq_gt)).mp hq_mod.symm
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, fun f hf => ?_⟩
  rw [Finset.mem_singleton] at hf
  subst hf
  have heq : 1 * (A * t + B) + 24 = q := by omega
  rwa [heq]
