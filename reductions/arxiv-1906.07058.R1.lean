import OMAStatements.S_arxiv_1906_07058

-- Credit: @dynamicwebpaige
-- Reduction arxiv-1906.07058.R1 of Morris-Wright, Conjecture 5.6
-- (infinite diameter and four-point hyperbolicity of the parabolic graph of an irreducible FC Artin group).
--
-- Splits Conjecture 5.6 into:
--   H1: all free Artin groups (M i j = 0 for all i != j, over any finite nontrivial S) together
--       with all 2-generator irreducible FC Artin groups (Nat.card S = 2, covering all dihedral
--       Artin groups I_2(m) for every m >= 3 as well as F_2);
--   H2: all remaining irreducible FC Artin groups with at least 3 generators and at least one
--       finite off-diagonal Coxeter label.

namespace OMA.R_arxiv_1906_07058_R1

def H1 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    OMA.S_arxiv_1906_07058.Irreducible M →
    OMA.S_arxiv_1906_07058.IsFC M →
    ((∀ i j : S, i ≠ j → M i j = 0) ∨ Nat.card S = 2) →
    (∀ N : ℕ, ∃ p q : OMA.S_arxiv_1906_07058.Vertex M,
      (N : ℕ∞) < (OMA.S_arxiv_1906_07058.parabolicGraph M).edist p q) ∧
      OMA.S_arxiv_1906_07058.FourPointHyperbolic
        (OMA.S_arxiv_1906_07058.parabolicGraph M)

def H2 : Prop :=
  ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
    OMA.S_arxiv_1906_07058.Irreducible M →
    OMA.S_arxiv_1906_07058.IsFC M →
    ¬ ((∀ i j : S, i ≠ j → M i j = 0) ∨ Nat.card S = 2) →
    (∀ N : ℕ, ∃ p q : OMA.S_arxiv_1906_07058.Vertex M,
      (N : ℕ∞) < (OMA.S_arxiv_1906_07058.parabolicGraph M).edist p q) ∧
      OMA.S_arxiv_1906_07058.FourPointHyperbolic
        (OMA.S_arxiv_1906_07058.parabolicGraph M)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_07058.main := by
  intro h1 h2 S _ _ M hirr hfc
  by_cases h : (∀ i j : S, i ≠ j → M i j = 0) ∨ Nat.card S = 2
  · exact h1 S M hirr hfc h
  · exact h2 S M hirr hfc h

end OMA.R_arxiv_1906_07058_R1
