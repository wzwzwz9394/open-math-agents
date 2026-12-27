import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing, gap one, dimension more than five, no common regular parameter:
split off the case of a regular parameter in one prime when the other quotient has dimension two

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1`
splits into two cases.

* Some regular parameter `x` (so `x ∉ (maximalIdeal S) ^ 2`) lies in one prime, and the
  quotient by the other prime has dimension at most two. There is no common regular
  parameter, so `x` is not in the other prime. Put `T = S ⧸ (x)`. Serre's change of rings
  (`H1`) gives `χ^S = χ^T (T ⧸ I, T ⧸ J)` with `dim T = dim S - 1`, one quotient of the same
  dimension and the other of dimension one less, so at most one. The dimensions still sum to
  less than `dim T`. Then vanishing with one module of dimension at most one (`H2`) applies.
* Otherwise: the open core (`H3`).

1. `H1`: the change of rings along a regular parameter that lies in exactly one prime, with the
   dimension of each quotient, for every complete regular local ring.
2. `H2`: vanishing over a complete regular local ring for two cyclic modules whose dimensions
   sum to less than the dimension of the ring, when one of the two has dimension at most one.
3. `H3`: the open core, with the extra hypothesis that no regular parameter lies in one prime
   while the other quotient has dimension at most two.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- Change of rings along a regular parameter that lies in exactly one of the two primes. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ∀ x : S, x ∉ maximalIdeal S ^ 2 →
    ((x ∈ P ∧ x ∉ Q) →
      ∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T)
        (_ : IsAdicComplete (maximalIdeal T) T) (I J : Ideal T),
        IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) ∧
        ringKrullDim T + 1 = ringKrullDim S ∧
        ringKrullDim (T ⧸ I) = ringKrullDim (S ⧸ P) ∧
        ringKrullDim (T ⧸ J) + 1 = ringKrullDim (S ⧸ Q) ∧
        Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
          Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J)) ∧
    ((x ∈ Q ∧ x ∉ P) →
      ∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T)
        (_ : IsAdicComplete (maximalIdeal T) T) (I J : Ideal T),
        IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) ∧
        ringKrullDim T + 1 = ringKrullDim S ∧
        ringKrullDim (T ⧸ I) + 1 = ringKrullDim (S ⧸ P) ∧
        ringKrullDim (T ⧸ J) = ringKrullDim (S ⧸ Q) ∧
        Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
          Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J))

/-- Vanishing for two cyclic modules when one of them has dimension at most one. -/
def H2 : Prop :=
  ∀ (T : Type) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (I J : Ideal T),
    IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) →
    ringKrullDim (T ⧸ I) + ringKrullDim (T ⧸ J) < ringKrullDim T →
    (ringKrullDim (T ⧸ I) ≤ 1 ∨ ringKrullDim (T ⧸ J) ≤ 1) →
    Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J) = 0

/-- The open core: no common regular parameter, and no regular parameter in one prime while
the other quotient has dimension at most two. -/
def H3 : Prop :=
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
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem toN (x y : WithBot ℕ∞) (n : ℕ) (h : x + y = (n : WithBot ℕ∞)) :
    ∃ m : ℕ, x = (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp at h
  | coe x =>
  induction y using WithBot.recBotCoe with
  | bot => simp at h
  | coe y =>
  have h' : x + y = (n : ℕ∞) := by exact_mod_cast h
  induction x using ENat.recTopCoe with
  | top => simp at h'
  | coe x => exact ⟨x, rfl⟩

theorem arith (s t a b a' b' : WithBot ℕ∞) (n : ℕ) (hs : s = (n : WithBot ℕ∞))
    (h1 : a + b + 1 = s) (h2 : t + 1 = s) (h3 : a' = a) (h4 : b' + 1 = b) (h5 : b ≤ 2) :
    a' + b' < t ∧ b' ≤ 1 := by
  subst hs h3 h4
  obtain ⟨t, rfl⟩ := toN t 1 n h2
  have h1' : a' + (b' + 1 + 1) = (n : WithBot ℕ∞) := by rw [← h1]; ring
  obtain ⟨a, rfl⟩ := toN _ _ n h1'
  have h1'' : b' + (a + 1 + 1) = (n : WithBot ℕ∞) := by rw [← h1]; ring
  obtain ⟨b, rfl⟩ := toN _ _ n h1''
  have e1 : a + b + 1 + 1 = n := by exact_mod_cast h1
  have e2 : t + 1 = n := by exact_mod_cast h2
  have e5 : b + 1 ≤ 2 := by exact_mod_cast h5
  constructor
  · exact_mod_cast (by omega : a + b < t)
  · exact_mod_cast (by omega : b ≤ 1)

theorem main : H1 → H2 → H3 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 S _ _ _ hchar P Q _ _ hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx
  by_cases hy : ∃ x : S, x ∉ maximalIdeal S ^ 2 ∧
      ((x ∈ P ∧ ringKrullDim (S ⧸ Q) ≤ 2) ∨ (x ∈ Q ∧ ringKrullDim (S ⧸ P) ≤ 2))
  · obtain ⟨x, hxm, hy⟩ := hy
    have hn : ringKrullDim S = (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) :=
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
    rcases hy with ⟨hxP, hq⟩ | ⟨hxQ, hp⟩
    · have hxQ : x ∉ Q := fun hxQ => hx ⟨x, hxm, hxP, hxQ⟩
      obtain ⟨T, _, _, _, I, J, hfinT, hT, hI, hJ, hchi⟩ := (h1 S P Q hfin x hxm).1 ⟨hxP, hxQ⟩
      rw [hchi]
      obtain ⟨hlt, hle⟩ := arith _ _ _ _ _ _ _ hn hsum hT hI hJ hq
      exact h2 T I J hfinT hlt (Or.inr hle)
    · have hxP : x ∉ P := fun hxP => hx ⟨x, hxm, hxP, hxQ⟩
      obtain ⟨T, _, _, _, I, J, hfinT, hT, hI, hJ, hchi⟩ := (h1 S P Q hfin x hxm).2 ⟨hxQ, hxP⟩
      rw [hchi]
      have hsum' : ringKrullDim (S ⧸ Q) + ringKrullDim (S ⧸ P) + 1 = ringKrullDim S := by
        rw [add_comm (ringKrullDim (S ⧸ Q))]; exact hsum
      obtain ⟨hlt, hle⟩ := arith _ _ _ _ _ _ _ hn hsum' hT hJ hI hp
      exact h2 T I J hfinT (by rwa [add_comm] at hlt) (Or.inl hle)
  · exact h3 S hchar P Q hfin hsum hPm hQm hP1 hQ1 hrP hrQ hcP hcQ hc hd hx hy

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
