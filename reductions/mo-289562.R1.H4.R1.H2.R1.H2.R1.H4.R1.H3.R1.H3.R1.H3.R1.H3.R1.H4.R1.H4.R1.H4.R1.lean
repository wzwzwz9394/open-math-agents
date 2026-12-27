import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4`
(open core of Goodearl-Warfield Problem 2) into three classical theorem families and a further
sharpened open core:
1. `H1` (Small / McConnell-Robson general Jacobson-radical ideal change of rings): if `R` admits a
   nonzero two-sided ideal `I ≤ Ring.jacobson R` such that `R ⧸ I` has finite left projective
   dimension over `R` and `(R ⧸ I)ᵐᵒᵖ` has finite left global dimension, then every cyclic right
   `R`-module has finite projective dimension.
2. `H2` (Berstein 1958 / Lazard direct-limit subring descent): if `Rᵐᵒᵖ` is a directed union of a
   nonempty directed family of proper subrings whose left global dimensions are uniformly bounded,
   then every cyclic right `R`-module has finite projective dimension.
3. `H3` (Schofield / Van den Bergh / Rosenberg noncommutative Mayer-Vietoris flat gluing descent):
   if `Rᵐᵒᵖ` admits non-surjective flat ring homomorphisms `f 0, f 1, f 2` into rings of finite
   left global dimension (witnessed by exact left adjoints `E i ⊣ restrictScalars (f i)`) such that
   every left `Rᵐᵒᵖ`-module fits into a Mayer-Vietoris short exact sequence
   `0 → Y → (E 0 Y)|_T ⊞ (E 1 Y)|_T → (E 2 Y)|_T → 0`, then every cyclic right `R`-module has
   finite projective dimension.
4. `H4` (Further sharpened open core): non-semilocal, non-left-FBN, left Krull-dimension-greater-
   than-1, non-`ℕ`-graded left and right Noetherian rings outside `H1`, `H2`, and `H3`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1

open CategoryTheory CategoryTheory.Limits Function Set Ring ModuleCat OMA.S_mo_289562

/-- General Jacobson-radical ideal change of rings (Small / McConnell-Robson). -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (I : Ideal R) (_ : I.IsTwoSided),
      I ≠ ⊥ ∧
      I ≤ jacobson R ∧
      projDim R (of R (R ⧸ I)) < ⊤ ∧
      leftGlobalDim ((R ⧸ I)ᵐᵒᵖ) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Direct-limit subring descent (Berstein 1958 / Lazard). -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (d : ℕ) (𝒮 : Set (Subring Rᵐᵒᵖ)),
      𝒮.Nonempty ∧
      DirectedOn (· ≤ ·) 𝒮 ∧
      (∀ A ∈ 𝒮, A ≠ ⊤) ∧
      (∀ x : Rᵐᵒᵖ, ∃ A ∈ 𝒮, x ∈ A) ∧
      (∀ A ∈ 𝒮, leftGlobalDim A ≤ (d : ℕ∞))) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Noncommutative Mayer-Vietoris flat gluing cover descent. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (S : Fin 3 → Type) (_ : ∀ i, Ring (S i)) (f : ∀ i, Rᵐᵒᵖ →+* S i)
        (E : ∀ i, ModuleCat.{0} Rᵐᵒᵖ ⥤ ModuleCat.{0} (S i))
        (_ : ∀ i, (E i).PreservesZeroMorphisms),
      ¬ Surjective (f 0) ∧ ¬ Surjective (f 1) ∧
      (∀ i, Nonempty (E i ⊣ restrictScalars.{0} (f i))) ∧
      (∀ i (C : ShortComplex (ModuleCat.{0} Rᵐᵒᵖ)), C.ShortExact → (C.map (E i)).ShortExact) ∧
      (∀ Y : ModuleCat.{0} Rᵐᵒᵖ,
        ∃ (α : Y ⟶ ((restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
                    (restrictScalars.{0} (f 1)).obj ((E 1).obj Y)))
          (β : ((restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
                (restrictScalars.{0} (f 1)).obj ((E 1).obj Y)) ⟶
               (restrictScalars.{0} (f 2)).obj ((E 2).obj Y))
          (h : α ≫ β = 0),
          (ShortComplex.mk α β h).ShortExact) ∧
      ∀ i, leftGlobalDim (S i) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core outside `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ), 1 ≤ n →
  let T := Rᵐᵒᵖ
  let gld := @leftGlobalDim
  ¬ IsSemisimpleRing (R ⧸ jacobson R) →
  ¬ (∀ (P : Ideal R) [P.IsTwoSided], P ≠ ⊤ → (∀ a b, (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ E : Ideal (R ⧸ P), (∀ L, L ≠ ⊥ → E ⊓ L ≠ ⊥) → ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
  ¬ HasKrullDevLe 1 (univ : Set (Ideal R)) →
  ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A), IsSemisimpleRing (A 0 ⧸ jacobson (A 0))) →
  ¬ (∃ (I : Ideal R) (_ : I.IsTwoSided),
    I ≠ ⊥ ∧ I ≤ jacobson R ∧ projDim R (of R (R ⧸ I)) < ⊤ ∧ gld ((R ⧸ I)ᵐᵒᵖ) < ⊤) →
  ¬ (∃ (d : ℕ) (𝒮 : Set (Subring T)), 𝒮.Nonempty ∧ DirectedOn (· ≤ ·) 𝒮 ∧ (∀ A ∈ 𝒮, A ≠ ⊤) ∧
    (∀ x : T, ∃ A ∈ 𝒮, x ∈ A) ∧ (∀ A ∈ 𝒮, gld A ≤ (d : ℕ∞))) →
  ¬ (∃ (S : Fin 3 → Type) (_ : ∀ i, Ring (S i)) (f : ∀ i, T →+* S i)
      (E : ∀ i, ModuleCat.{0} T ⥤ ModuleCat.{0} (S i)) (_ : ∀ i, (E i).PreservesZeroMorphisms),
    ¬ Surjective (f 0) ∧ ¬ Surjective (f 1) ∧
    (∀ i, Nonempty (E i ⊣ restrictScalars.{0} (f i))) ∧
    (∀ i (C : ShortComplex (ModuleCat.{0} T)), C.ShortExact → (C.map (E i)).ShortExact) ∧
    (∀ Y, ∃ (α : Y ⟶ ((restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
      (restrictScalars.{0} (f 1)).obj ((E 1).obj Y)))
      (β : _ ⟶ (restrictScalars.{0} (f 2)).obj ((E 2).obj Y)) (h : α ≫ β = 0),
      (ShortComplex.mk α β h).ShortExact) ∧ ∀ i, gld (S i) < ⊤) →
  (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S], projDim R (of R S) ≤ (n : ℕ∞)) →
  ∀ J : Ideal T, projDim T (of T (T ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn
  dsimp only
  intro hsemi hfbn hkrull hgr _ _ _ hsimp
  by_cases hjac :
      ∃ (I : Ideal R) (_ : I.IsTwoSided),
        I ≠ ⊥ ∧
        I ≤ jacobson R ∧
        projDim R (of R (R ⧸ I)) < ⊤ ∧
        leftGlobalDim ((R ⧸ I)ᵐᵒᵖ) < ⊤
  · exact h1 R hjac
  · by_cases hdir :
        ∃ (d : ℕ) (𝒮 : Set (Subring Rᵐᵒᵖ)),
          𝒮.Nonempty ∧
          DirectedOn (· ≤ ·) 𝒮 ∧
          (∀ A ∈ 𝒮, A ≠ ⊤) ∧
          (∀ x : Rᵐᵒᵖ, ∃ A ∈ 𝒮, x ∈ A) ∧
          (∀ A ∈ 𝒮, leftGlobalDim A ≤ (d : ℕ∞))
    · exact h2 R hdir
    · by_cases hmv :
          ∃ (S : Fin 3 → Type) (_ : ∀ i, Ring (S i)) (f : ∀ i, Rᵐᵒᵖ →+* S i)
              (E : ∀ i, ModuleCat.{0} Rᵐᵒᵖ ⥤ ModuleCat.{0} (S i))
              (_ : ∀ i, (E i).PreservesZeroMorphisms),
            ¬ Surjective (f 0) ∧ ¬ Surjective (f 1) ∧
            (∀ i, Nonempty (E i ⊣ restrictScalars.{0} (f i))) ∧
            (∀ i (C : ShortComplex (ModuleCat.{0} Rᵐᵒᵖ)), C.ShortExact → (C.map (E i)).ShortExact) ∧
            (∀ Y : ModuleCat.{0} Rᵐᵒᵖ,
              ∃ (α : Y ⟶ ((restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
                          (restrictScalars.{0} (f 1)).obj ((E 1).obj Y)))
                (β : ((restrictScalars.{0} (f 0)).obj ((E 0).obj Y) ⊞
                      (restrictScalars.{0} (f 1)).obj ((E 1).obj Y)) ⟶
                     (restrictScalars.{0} (f 2)).obj ((E 2).obj Y))
                (h : α ≫ β = 0),
                (ShortComplex.mk α β h).ShortExact) ∧
            ∀ i, leftGlobalDim (S i) < ⊤
      · exact h3 R hmv
      · exact h4 R n hn hsemi hfbn hkrull hgr hjac hdir hmv hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
