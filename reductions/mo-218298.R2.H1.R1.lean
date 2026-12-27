import OMAReductions.R_mo_218298_R2

-- Reduction mo-218298.R2.H1.R1 of step mo-218298.R2.H1
-- Credit: @qixingyiguan

/-!
It suffices to improve an annihilator of x. Neither local problem requires x
in the field that is constructed. The distinction is whether the absolute
minimal polynomial is still irreducible over the present field. Each
successful move may change that answer, so the induction keeps x fixed and
generalizes the current generator.
-/

namespace OMA.R_mo_218298_R2_H1_R1

open Polynomial IntermediateField

/-- The absolute polynomial of x stays irreducible over the current field. -/
def H1 : Prop :=
  ∀ a x : AlgebraicClosure ℚ, x ∉ ℚ⟮a⟯ →
    Irreducible ((minpoly ℚ x).map (algebraMap ℚ ℚ⟮a⟯)) →
    ∃ (b : AlgebraicClosure ℚ) (P : ℚ[X]), a = aeval b P ∧
      Irreducible ((minpoly ℚ a).comp P) ∧
      ∃ Q : Polynomial ℚ⟮b⟯, Q ≠ 0 ∧ aeval x Q = 0 ∧
        Q.natDegree < (minpoly ℚ⟮a⟯ x).natDegree

/-- The absolute polynomial of x no longer stays irreducible. -/
def H2 : Prop :=
  ∀ a x : AlgebraicClosure ℚ, x ∉ ℚ⟮a⟯ →
    ¬ Irreducible ((minpoly ℚ x).map (algebraMap ℚ ℚ⟮a⟯)) →
    ∃ (b : AlgebraicClosure ℚ) (P : ℚ[X]), a = aeval b P ∧
      Irreducible ((minpoly ℚ a).comp P) ∧
      ∃ Q : Polynomial ℚ⟮b⟯, Q ≠ 0 ∧ aeval x Q = 0 ∧
        Q.natDegree < (minpoly ℚ⟮a⟯ x).natDegree

lemma composition_degree (a b : AlgebraicClosure ℚ) (P : ℚ[X])
    (h : a = aeval b P) (hi : Irreducible ((minpoly ℚ a).comp P)) :
    P.natDegree * (minpoly ℚ a).natDegree = (minpoly ℚ b).natDegree := by
  have root : aeval b ((minpoly ℚ a).comp P) = 0 := by
    rw [aeval_comp, ← h, minpoly.aeval]
  have nz := inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
  rw [← minpoly.eq_of_irreducible hi root, natDegree_mul hi.ne_zero (C_ne_zero.mpr nz),
    natDegree_C, add_zero, natDegree_comp, mul_comm]

theorem main : H1 → H2 → OMA.R_mo_218298_R2.H1 := by
  intro first later a x
  let height (u : AlgebraicClosure ℚ) := (minpoly ℚ⟮u⟯ x).natDegree
  suffices go : ∀ n : ℕ, ∀ u : AlgebraicClosure ℚ, height u ≤ n →
      ∃ (b : AlgebraicClosure ℚ) (P : ℚ[X]), u = aeval b P ∧
        P.natDegree * (minpoly ℚ u).natDegree = (minpoly ℚ b).natDegree ∧
        x ∈ ℚ⟮b⟯ from go (height a) a le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    by_cases mem : x ∈ ℚ⟮u⟯
    · exact ⟨u, X, by simp, by simp, mem⟩
    obtain ⟨b, P, hp, hirr, Q, hne, hzero, hlt⟩ :=
      (Classical.em (Irreducible ((minpoly ℚ x).map (algebraMap ℚ ℚ⟮u⟯)))).elim (first u x mem) (later u x mem)
    have smaller : height b < n :=
      lt_of_lt_of_le (lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd _ _ hzero) hne) hlt) hu
    obtain ⟨v, R, hr, deg, hv⟩ := ih (height b) smaller b le_rfl
    refine ⟨v, P.comp R, ?_, ?_, hv⟩
    · rw [aeval_comp, ← hr, ← hp]
    · rw [natDegree_comp, mul_comm P.natDegree, mul_assoc, composition_degree u b P hp hirr, deg]

end OMA.R_mo_218298_R2_H1_R1
