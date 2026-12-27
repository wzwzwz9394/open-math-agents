import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing, gap one, open core: split off the case of an iterated cut by
regular parameters

The step `H3` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1`
splits into two cases.

1. `H1`: one prime holds a list `xs` that extends to a regular system of parameters of `S`,
   and the quotient by the other prime has dimension at most `xs.length + 1`. This case holds
   for every complete regular local ring with dimensions that sum to less than `dim S`.
   Elementary route: induction on `xs.length`. Cut by the first element `x`. If `x` is in the
   other prime, the common regular parameter case applies. Otherwise Serre change of rings
   along `T = S ⧸ (x)` keeps the gap, drops the other dimension by one, and a prime filtration
   of the other module over `T` gives prime quotients to which the induction applies. The base
   case is vanishing with one module of dimension at most one (`SerreDimOne.cyclic`).
2. `H2`: no such list exists. This is the open Roberts / Gillet-Soule core.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open IsLocalRing
open scoped TensorProduct

/-- Vanishing when one prime holds part of a regular system of parameters of length at
least the dimension of the other quotient minus one. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
    ∀ xs ys : List S,
      Ideal.ofList (xs ++ ys) = maximalIdeal S →
      (((xs ++ ys).length : ℕ) : WithBot ℕ∞) = ringKrullDim S →
      ((∀ x ∈ xs, x ∈ P) ∧ ringKrullDim (S ⧸ Q) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)) ∨
      ((∀ x ∈ xs, x ∈ Q) ∧ ringKrullDim (S ⧸ P) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- The open core, with the extra hypothesis that no iterated cut by regular parameters
applies. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) + 1 = ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
      ¬ IsRegularLocalRing (S ⧸ P) → ¬ IsRegularLocalRing (S ⧸ Q) →
      ¬ (∃ zs : List S, Ideal.ofList zs = P ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ P) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (∃ zs : List S, Ideal.ofList zs = Q ∧ RingTheory.Sequence.IsWeaklyRegular S zs ∧
          ringKrullDim (S ⧸ Q) + (zs.length : WithBot ℕ∞) = ringKrullDim S) →
      ¬ (P ≤ Q ∨ Q ≤ P) →
      5 < ringKrullDim S →
      ¬ (∃ x : S, x ∉ maximalIdeal S ^ 2 ∧ x ∈ P ∧ x ∈ Q) →
      ¬ (∃ x : S, x ∉ maximalIdeal S ^ 2 ∧
          ((x ∈ P ∧ ringKrullDim (S ⧸ Q) ≤ 2) ∨ (x ∈ Q ∧ ringKrullDim (S ⧸ P) ≤ 2))) →
      ¬ (∃ xs ys : List S,
          Ideal.ofList (xs ++ ys) = maximalIdeal S ∧
          (((xs ++ ys).length : ℕ) : WithBot ℕ∞) = ringKrullDim S ∧
          (((∀ x ∈ xs, x ∈ P) ∧ ringKrullDim (S ⧸ Q) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)) ∨
           ((∀ x ∈ xs, x ∈ Q) ∧ ringKrullDim (S ⧸ P) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)))) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem lt_of_gap (a b s : WithBot ℕ∞) (n : ℕ) (hs : s = (n : WithBot ℕ∞))
    (h : a + b + 1 = s) : a + b < s := by
  subst hs
  obtain ⟨m, hm⟩ :=
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.toN
      (a + b) 1 n h
  rw [hm] at h ⊢
  have e : m + 1 = n := by exact_mod_cast h
  exact_mod_cast (by omega : m < n)

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx hy
  by_cases hz : ∃ xs ys : List S,
      Ideal.ofList (xs ++ ys) = maximalIdeal S ∧
      (((xs ++ ys).length : ℕ) : WithBot ℕ∞) = ringKrullDim S ∧
      (((∀ x ∈ xs, x ∈ P) ∧ ringKrullDim (S ⧸ Q) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)) ∨
       ((∀ x ∈ xs, x ∈ Q) ∧ ringKrullDim (S ⧸ P) ≤ ((xs.length + 1 : ℕ) : WithBot ℕ∞)))
  · obtain ⟨xs, ys, hgen, hlen, hcase⟩ := hz
    have hn : ringKrullDim S = (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) :=
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
    have hlt : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S :=
      lt_of_gap _ _ _ _ hn hsum
    exact h1 S P Q hfin hlt xs ys hgen hlen hcase
  · exact h2 S hchar P Q hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx hy hz

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
