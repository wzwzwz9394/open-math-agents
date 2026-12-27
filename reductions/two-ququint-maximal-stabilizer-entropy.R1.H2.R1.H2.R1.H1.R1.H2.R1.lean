import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1

-- Credit: @derek1403, @justinehler
-- Clean 4-way geometric partition of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H1.R1.H2
-- (|supp psi| = 13 with a full 5-point affine line, full difference cover, and no two empty parallel lines)
-- according to the affine-invariant parallel-line multiplicity profile relative to a 5-point line:
--   H1: exists a 5-line with a parallel >= 4-line and an empty parallel line (39 affine orbits);
--   H2: exists two parallel 5-lines (all 5 nonempty), or a 5-line r0 with a parallel 4-line r1
--       (all 5 nonempty) whose unique 2-point parallel line is adjacent (2*r1 - r0 or 4*r1 - 3*r0)
--       (28 affine orbits);
--   H3: exists a 5-line r0 with a parallel 4-line r1 (all 5 nonempty) whose unique 2-point parallel
--       line is non-adjacent (3*r1 - 2*r0) (13 affine orbits);
--   H4: every 5-line has all four other parallel lines of cardinality <= 3 (213 affine orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private lemma zmod5_line_card_le_five (P : F2 → Prop) [DecidablePred P]
    (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = r).card ≤ 5 := by
  have hsub : (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = r) ⊆
      (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
  have hfive : ∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) →
      (Finset.univ.filter fun x : F2 => a' * x 0 + b' * x 1 = r').card = 5 := by decide
  exact (Finset.card_le_card hsub).trans_eq (hfive a b r hab)

private lemma zmod5_sum_five_lines (P : F2 → Prop) [DecidablePred P]
    (a b r0 r1 : ZMod 5) (hr : r1 ≠ r0) :
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = r0).card +
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = r1).card +
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = 2 * r1 - r0).card +
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = 3 * r1 - 2 * r0).card +
    (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = 4 * r1 - 3 * r0).card =
    (Finset.univ.filter P).card := by
  have hpart : ∀ u v : ZMod 5, v ≠ u →
      (Finset.univ : Finset (ZMod 5)) = {u, v, 2 * v - u, 3 * v - 2 * u, 4 * v - 3 * u} ∧
      u ≠ v ∧ u ≠ 2 * v - u ∧ u ≠ 3 * v - 2 * u ∧ u ≠ 4 * v - 3 * u ∧
      v ≠ 2 * v - u ∧ v ≠ 3 * v - 2 * u ∧ v ≠ 4 * v - 3 * u ∧
      2 * v - u ≠ 3 * v - 2 * u ∧ 2 * v - u ≠ 4 * v - 3 * u ∧
      3 * v - 2 * u ≠ 4 * v - 3 * u := by decide
  rcases hpart r0 r1 hr with ⟨huniv, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  have hsum : ∑ r : ZMod 5, (Finset.univ.filter fun x : F2 => P x ∧ a * x 0 + b * x 1 = r).card =
      (Finset.univ.filter P).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter P) (t := (Finset.univ : Finset (ZMod 5)))
      (f := fun x : F2 => a * x 0 + b * x 1) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ => congrArg Finset.card ?_
    ext x; simp [Finset.mem_filter]
  rw [← hsum, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
  omega

open Classical in
/-- Support 13 with a 5-point line, a parallel line of size >= 4, and an empty parallel line. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∃ a b r0 r1 r2 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
      4 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r2).card = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 with a 5-point line and a parallel line of size >= 4 (all 5 parallel lines nonempty),
either two parallel 5-lines or a 4-line with adjacent 2-point parallel line (2*r1 - r0 or 4*r1 - 3*r0). -/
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
      ((Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 5 ∨
       ((Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 4 ∧
        ((Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 2 * r1 - r0).card = 2 ∨
         (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 4 * r1 - 3 * r0).card = 2)))) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 with a 5-point line and a parallel 4-line (all 5 parallel lines nonempty) whose
unique 2-point parallel line is non-adjacent (3*r1 - 2*r0). -/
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
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 3 * r1 - 2 * r0).card = 2) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 containing a 5-point line where every line parallel to any 5-point line has <= 3 points. -/
def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 3) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 ψ hψ h13 _ _ hDiff _ _ hNo2 _ hline5
  by_cases hpar4 : ∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
      4 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card
  · rcases hpar4 with ⟨a, b, r0, r1, hab, hr10, hc0, hc1⟩
    by_cases hempty : ∃ r2 : ZMod 5,
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r2).card = 0
    · rcases hempty with ⟨r2, hc2⟩
      exact h1 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, r2, hab, hr10, hc0, hc1, hc2⟩
    · push Not at hempty
      have hne : ∀ r : ZMod 5,
          1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card := fun r => by
        have := hempty r; omega
      have hle5 := zmod5_line_card_le_five (fun x : F2 => ψ x ≠ 0) a b r1 hab
      have hsum := zmod5_sum_five_lines (fun x : F2 => ψ x ≠ 0) a b r0 r1 hr10
      rw [h13] at hsum
      by_cases hc1_5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 5
      · exact h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, Or.inl hc1_5⟩
      · have hc1_4 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 4 := by omega
        have hn2 := hne (2 * r1 - r0)
        have hn3 := hne (3 * r1 - 2 * r0)
        have hn4 := hne (4 * r1 - 3 * r0)
        have hcase :
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 2 * r1 - r0).card = 2 ∨
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 3 * r1 - 2 * r0).card = 2 ∨
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = 4 * r1 - 3 * r0).card = 2 := by
          omega
        rcases hcase with h2' | h3' | h4'
        · exact h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, Or.inr ⟨hc1_4, Or.inl h2'⟩⟩
        · exact h3 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, h3'⟩
        · exact h2 ψ hψ h13 hDiff hNo2 ⟨a, b, r0, r1, hab, hr10, hc0, hne, Or.inr ⟨hc1_4, Or.inr h4'⟩⟩
  · push Not at hpar4
    have hle3 : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 3 := fun a b r0 r1 hab hr10 hc0 => by
      have := hpar4 a b r0 r1 hab hr10 hc0; omega
    exact h4 ψ hψ h13 hDiff hNo2 hline5 hle3

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1
