import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Clean 2-way split of H2.R1.H3 according to whether supp(psi) contains a second 5-point line
-- in a non-parallel direction:
--   H1: exists a second (non-parallel) 5-point line (4 affine orbits);
--   H2: no non-parallel 5-point line exists (unique 5-point line, 9 affine orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy

open Classical in
/-- H3 with a second (non-parallel) 5-point line (4 affine orbits). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
      (∀ r : ZMod 5, 1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 4 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 3 * r1 - 2 * r0).card = 2 ∧
      (∃ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) ∧ a * b' ≠ b * a' ∧
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a' * x 0 + b' * x 1 = r').card = 5)) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- H3 with no non-parallel 5-point line (unique 5-point line, 9 affine orbits). -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
      (∀ r : ZMod 5, 1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 4 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 3 * r1 - 2 * r0).card = 2 ∧
      (∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) → a * b' ≠ b * a' →
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a' * x 0 + b' * x 1 = r').card ≠ 5)) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main :
    H1 → H2 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc3⟩
  by_cases hex : ∃ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) ∧ a * b' ≠ b * a' ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a' * x 0 + b' * x 1 = r').card = 5
  · exact h1 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc3, hex⟩
  · push Not at hex
    exact h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc3, hex⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
