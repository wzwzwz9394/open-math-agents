import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing in dimension five, regular parameter in exactly one prime:
change of rings to dimension four

The step `H1` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1`
has a regular parameter `x` (so `x ∉ (maximalIdeal S) ^ 2`) that lies in exactly one of the
two primes, say `x ∈ P` and `x ∉ Q`. Put `T = S ⧸ (x)`. Then `T` is a complete regular local
ring of dimension `dim S - 1`, `x` kills `S ⧸ P`, and `x` is a nonzerodivisor on the domain
`S ⧸ Q`. Serre's change of rings lemma (Local Algebra, V.B) gives
`Tor^S_i (S ⧸ P, S ⧸ Q) ≅ Tor^T_i (S ⧸ P, S ⧸ (Q + (x)))`, hence
`χ^S (S ⧸ P, S ⧸ Q) = χ^T (T ⧸ I, T ⧸ J)` with `I = P ⧸ (x)` and `J = (Q + (x)) ⧸ (x)`.
Here `dim (T ⧸ I) = dim (S ⧸ P)` and `dim (T ⧸ J) = dim (S ⧸ Q) - 1`. The symmetric case
`x ∈ Q`, `x ∉ P` is the same with the roles exchanged.

1. `H1`: the change of rings step, stated for every complete regular local ring.
2. `H2`: vanishing over a complete regular local ring of dimension four for two cyclic
   modules whose dimensions sum to three (a case of the theorem of Roberts and of
   Gillet and Soule).

With `dim S = 5` and `dim (S ⧸ P) = dim (S ⧸ Q) = 2`, the step `H1` gives `dim T = 4` and
`dim (T ⧸ I) + dim (T ⧸ J) = 3`, so `H2` applies.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open IsLocalRing
open scoped TensorProduct

/-- Change of rings along a regular parameter that lies in exactly one of the two primes. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ∀ x : S, x ∉ maximalIdeal S ^ 2 → ((x ∈ P ∧ x ∉ Q) ∨ (x ∈ Q ∧ x ∉ P)) →
    ∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T)
      (_ : IsAdicComplete (maximalIdeal T) T) (I J : Ideal T),
      IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) ∧
      ringKrullDim T + 1 = ringKrullDim S ∧
      ringKrullDim (T ⧸ I) + ringKrullDim (T ⧸ J) + 1 =
        ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ∧
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
        Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J)

/-- Vanishing in dimension four for two cyclic modules whose dimensions sum to three. -/
def H2 : Prop :=
  ∀ (T : Type) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (I J : Ideal T),
    IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) →
    ringKrullDim T = 4 →
    ringKrullDim (T ⧸ I) + ringKrullDim (T ⧸ J) = 3 →
    Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J) = 0

/-- Cancel `+ 1` in `WithBot ℕ∞` against a positive natural number. -/
theorem cancel_one (a : WithBot ℕ∞) (n : ℕ) (h : a + 1 = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    a = ((n : ℕ∞) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h WithBot.bot_ne_coe
  | coe a =>
  induction a using ENat.recTopCoe with
  | top =>
    exfalso
    have h' : (((⊤ + 1 : ℕ∞)) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]; exact h
    have h'' : (⊤ + 1 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h'
    rw [top_add] at h''
    exact ENat.top_ne_coe _ h''
  | coe m =>
  have h' : (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add]; exact h
  have h'' : m + 1 = n + 1 := by exact_mod_cast WithBot.coe_injective h'
  have hm : m = n := by omega
  rw [hm]

theorem dim_four (a : WithBot ℕ∞) (h : a + 1 = 5) : a = 4 :=
  cancel_one a 4 h

theorem dim_three (a : WithBot ℕ∞) (h : a + 1 = 2 + 2) : a = 3 :=
  cancel_one a 3 h

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 S _ _ _ _ P Q _ _ hfin hd ha hb _ _ _ _ _ x hxm hx
  obtain ⟨T, _, _, _, I, J, hfinT, hdT, hdIJ, heq⟩ := h1 S P Q hfin x hxm hx
  rw [heq]
  refine h2 T I J hfinT ?_ ?_
  · rw [hd] at hdT
    exact dim_four _ hdT
  · rw [ha, hb] at hdIJ
    exact dim_three _ hdIJ

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
