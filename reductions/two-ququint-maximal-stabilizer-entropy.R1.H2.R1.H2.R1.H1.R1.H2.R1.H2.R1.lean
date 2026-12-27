import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Clean 3-way split of H2.R1.H2 along its three affine-invariant parallel-line subcases:
--   H1: two parallel 5-lines (all 5 parallel lines nonempty, 2 affine orbits);
--   H2: 5-line r0, parallel 4-line r1, adjacent 2-point line 2*r1 - r0 (13 affine orbits);
--   H3: 5-line r0, parallel 4-line r1, adjacent 2-point line 4*r1 - 3*r0 (13 affine orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy

open Classical in
/-- Support 13 with two parallel 5-point lines and all 5 parallel lines nonempty. -/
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
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 with a 5-line r0, parallel 4-line r1 (all 5 parallel lines nonempty), and 2-point line 2*r1 - r0. -/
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
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 2 * r1 - r0).card = 2) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 with a 5-line r0, parallel 4-line r1 (all 5 parallel lines nonempty), and 2-point line 4*r1 - 3*r0. -/
def H3 : Prop :=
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
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 4 * r1 - 3 * r0).card = 2) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main :
    H1 → H2 → H3 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hdisj⟩
  rcases hdisj with hc1_5 | ⟨hc1_4, hc2 | hc4⟩
  · exact h1 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_5⟩
  · exact h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc2⟩
  · exact h3 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc4⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
