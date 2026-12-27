import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1

/-!
Split H1 at A = 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1_H1_R1

open WeierstrassCurve
open IsDedekindDomain.HeightOneSpectrum
open NumberField IsDedekindDomain
open UpperHalfPlane Complex ArithmeticFunction IsDedekindDomain NumberField Filter
open scoped MatrixGroups
open Matrix SpecialLinearGroup GeneralLinearGroup CongruenceSubgroup UpperHalfPlane ModularForm Filter
open scoped MatrixGroups ModularForm

def H1 : Prop :=
  ∀ A B m : ℤ, A ≤ 0 → (A,B) ∈ [(-18075,-935350),(-435,4210),(-75,-2950),(3165,-31070)] →
    m ≠ 0 → Squarefree m → ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ)

def H2 : Prop :=
  ∀ A B m : ℤ, 0 < A → (A,B) ∈ [(-18075,-935350),(-435,4210),(-75,-2950),(3165,-31070)] →
    m ≠ 0 → Squarefree m → ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
    ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((WeierstrassCurve.mk 0 0 0 ((m : ℚ) ^ 2 * A) ((m : ℚ) ^ 3 * B)).LFunction n : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1.H1 := by
  intro h1 h2 A B m
  rcases le_or_gt A 0 with hle | hgt
  · exact h1 A B m hle
  · exact h2 A B m hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3_H4_R1_H1_R1
