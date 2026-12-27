import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Iterated cut by regular parameters: induction on the number of parameters

The step `H1` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1`
follows by induction on the length of `xs` from three facts.

1. `H1`: one cut. Let `x :: l` be a regular system of parameters of `S` with `x` in `P`.
   Either `χ = 0` (this is the case `x ∈ Q`, a common regular parameter), or there is a
   surjection `f : S → T` onto a complete regular local ring with `dim T + 1 = dim S`, the
   images of `l` form a regular system of parameters of `T`, `P.map f` is prime, the
   dimensions change as stated and `χ^S (S ⧸ P, S ⧸ Q) = χ^T (T ⧸ P.map f, T ⧸ Q.map f)`.
   Take `T = S ⧸ (x)`. This is Serre's change of rings (kit `SerreQuotX.core`, with `T` made
   explicit) and the common parameter case (kit `SerreCommonParam.solve`).
2. `H2`: devissage in the second argument (kit `SerreDimOne.devissage`) and symmetry of `χ`
   for cyclic modules (kit `SerrePositivity.z72`).
3. `H3`: vanishing when one cyclic module has dimension at most one (kit `SerreDimOne.cyclic`).
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

open IsLocalRing
open scoped TensorProduct

/-- One cut by the first element of a regular system of parameters. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ∀ (x : S) (l : List S),
      Ideal.ofList (x :: l) = maximalIdeal S →
      ((((x :: l).length : ℕ)) : WithBot ℕ∞) = ringKrullDim S →
      x ∈ P →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 ∨
      ∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T)
        (_ : IsAdicComplete (maximalIdeal T) T) (f : S →+* T),
        Function.Surjective f ∧
        Ideal.ofList (l.map f) = maximalIdeal T ∧
        (((l.length : ℕ)) : WithBot ℕ∞) = ringKrullDim T ∧
        (P.map f).IsPrime ∧
        IsFiniteLength T ((T ⧸ P.map f) ⊗[T] (T ⧸ Q.map f)) ∧
        ringKrullDim T + 1 = ringKrullDim S ∧
        ringKrullDim (T ⧸ P.map f) = ringKrullDim (S ⧸ P) ∧
        ringKrullDim (T ⧸ Q.map f) + 1 = ringKrullDim (S ⧸ Q) ∧
        Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) =
          Module.intersectionMultiplicity T (T ⧸ P.map f) (T ⧸ Q.map f)

/-- Devissage in the second argument, and symmetry of `χ` for cyclic modules. -/
def H2 : Prop :=
  ∀ (T : Type) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (I J : Ideal T),
    Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J) =
      Module.intersectionMultiplicity T (T ⧸ J) (T ⧸ I) ∧
    (IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) →
      (∀ q : Ideal T, q.IsPrime → J ≤ q →
        IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ q)) →
        ringKrullDim (T ⧸ q) ≤ ringKrullDim (T ⧸ J) →
        Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ q) = 0) →
      Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J) = 0)

/-- Vanishing for two cyclic modules when one of them has dimension at most one. -/
def H3 : Prop :=
  ∀ (T : Type) [CommRing T] [IsRegularLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    (I J : Ideal T),
    IsFiniteLength T ((T ⧸ I) ⊗[T] (T ⧸ J)) →
    ringKrullDim (T ⧸ I) + ringKrullDim (T ⧸ J) < ringKrullDim T →
    (ringKrullDim (T ⧸ I) ≤ 1 ∨ ringKrullDim (T ⧸ J) ≤ 1) →
    Module.intersectionMultiplicity T (T ⧸ I) (T ⧸ J) = 0

theorem cases3 (x : WithBot ℕ∞) : x = ⊥ ∨ x = ((⊤ : ℕ∞) : WithBot ℕ∞) ∨ ∃ m : ℕ, x = (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe x =>
    induction x using ENat.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe m => exact Or.inr (Or.inr ⟨m, rfl⟩)

theorem arith (s t a a' b b' c : WithBot ℕ∞) (n k : ℕ) (hs : s = (n : WithBot ℕ∞))
    (hab : a + b < s) (ht : t + 1 = s) (ha : a' = a) (hb : b' + 1 = b)
    (hc : c ≤ b') (hk : b ≤ ((k + 1 + 1 : ℕ) : WithBot ℕ∞)) (hc0 : c ≠ ⊥) (ha0 : a ≠ ⊥) :
    a' + c < t ∧ c ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
  subst hs ha hb
  rcases cases3 t with rfl | rfl | ⟨t, rfl⟩
  · simp at ht
  · exfalso; have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
    rw [this] at ht
    have ht' : (⊤ : ℕ∞) = (n : ℕ∞) := by exact_mod_cast ht
    exact ENat.top_ne_natCast n ht'
  rcases cases3 b' with rfl | rfl | ⟨b, rfl⟩
  · exfalso; exact hc0 (le_bot_iff.mp hc)
  · exfalso
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
    rw [this] at hk
    have hk' : (⊤ : ℕ∞) ≤ ((k + 1 + 1 : ℕ) : ℕ∞) := by exact_mod_cast hk
    exact absurd hk' (by simp)
  rcases cases3 a' with rfl | rfl | ⟨a, rfl⟩
  · exact absurd rfl ha0
  · exfalso
    have h' : (⊤ : ℕ∞) + ((b : ℕ∞) + 1) < (n : ℕ∞) := by exact_mod_cast hab
    simp at h'
  rcases cases3 c with rfl | rfl | ⟨c, rfl⟩
  · exact absurd rfl hc0
  · exfalso
    have h' : (⊤ : ℕ∞) ≤ (b : ℕ∞) := by exact_mod_cast hc
    simp at h'
  have e1 : a + (b + 1) < n := by exact_mod_cast hab
  have e2 : t + 1 = n := by exact_mod_cast ht
  have e3 : c ≤ b := by exact_mod_cast hc
  have e4 : b + 1 ≤ k + 1 + 1 := by exact_mod_cast hk
  constructor
  · exact_mod_cast (by omega : a + c < t)
  · exact_mod_cast (by omega : c ≤ k + 1)

theorem dim_ne_bot (S : Type) [CommRing S] (P : Ideal S) [P.IsPrime] :
    ringKrullDim (S ⧸ P) ≠ ⊥ := fun h => by
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := S ⧸ P)
  rw [h] at h0
  exact absurd h0 (by simp)

theorem ind (h1 : H1) (h2 : H2) (h3 : H3) : ∀ k : ℕ,
    ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
      (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      ∀ xs ys : List S, xs.length = k →
        Ideal.ofList (xs ++ ys) = maximalIdeal S →
        (((xs ++ ys).length : ℕ) : WithBot ℕ∞) = ringKrullDim S →
        (∀ x ∈ xs, x ∈ P) → ringKrullDim (S ⧸ Q) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) →
        Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  intro k
  induction k with
  | zero =>
    intro S _ _ _ P Q _ _ hfin hlt xs ys _ _ _ _ hQ
    exact h3 S P Q hfin hlt (Or.inr (by simpa using hQ))
  | succ k ih =>
    intro S _ _ _ P Q _ _ hfin hlt xs ys hk hgen hlen hxP hQ
    match xs, hk, hgen, hlen, hxP with
    | x :: xs', hk, hgen, hlen, hxP =>
      have hk' : xs'.length = k := by simpa using hk
      rw [List.cons_append] at hgen hlen
      rcases h1 S P Q hfin x (xs' ++ ys) hgen hlen (hxP x (List.mem_cons_self)) with h0 | hT
      · exact h0
      obtain ⟨T, _, _, _, f, _, hgenT, hlenT, hIp, hfinT, hT, hI, hJ, hchi⟩ := hT
      have _ := hIp
      rw [hchi]
      refine (h2 T (P.map f) (Q.map f)).2 hfinT (fun q hq hJq hfinq hdimq => ?_)
      have _ := hq
      obtain ⟨hlt', hle'⟩ := arith _ _ _ _ _ _ _ _ k hlen.symm hlt hT hI hJ hdimq hQ
        (dim_ne_bot T q) (dim_ne_bot S P)
      refine ih T (P.map f) q hfinq hlt' (xs'.map f) (ys.map f) (by simpa using hk')
        (by rw [← List.map_append]; exact hgenT)
        (by rw [← List.map_append, List.length_map]; exact hlenT) ?_ hle'
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact Ideal.mem_map_of_mem f (hxP z (List.mem_cons_of_mem x hz))

theorem main : H1 → H2 → H3 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 S _ _ _ P Q _ _ hfin hlt xs ys hgen hlen hcase
  rcases hcase with ⟨hxP, hQ⟩ | ⟨hxQ, hP⟩
  · exact ind h1 h2 h3 xs.length S P Q hfin hlt xs ys rfl hgen hlen hxP hQ
  · rw [(h2 S P Q).1]
    exact ind h1 h2 h3 xs.length S Q P ((TensorProduct.comm S _ _).isFiniteLength hfin)
      (by rwa [add_comm]) xs ys rfl hgen hlen hxQ hP

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
