import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

-- Credit: @Pampasgras
/- Reduction of OeisA236511.conjecture.R2.H3.R1.H2.R1.H1.R1.H2.R1.H1.
Classifies all non-principal Dirichlet characters mod 5 by their value at the
primitive root 2 in (ZMod 5)ˣ (which satisfies (χ 2)^4 = 1, hence χ 2 in
{-1, I, -I}), proves injectivity of χ ↦ χ 2 (so at most 3 non-principal
characters exist), and proves conjugation symmetry unconditionally via
MulChar.ringHomComp with starRingEnd ℂ (collapsing the two conjugate quartic
characters χ 2 = I and χ 2 = -I into a single bound). Splits the fixed mod-5
lower bound -(1/250) * N into two independent single-character bounds of
-(1/750) * N each (1/750 + 2 * 1/750 = 1/250):
  H1: real even quadratic character mod 5 (χ 2 = -1), Re(ψ(N, χ)) <= (1/750) * N
  H2: complex odd quartic character mod 5 (χ 2 = I), Im(ψ(N, χ)) <= (1/750) * N. -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open scoped Classical

private theorem zmod5_inv_three : (3 : ZMod 5)⁻¹ = (2 : ZMod 5) := by
  have h1 : (2 : ZMod 5) * (3 : ZMod 5) = 1 := by decide
  have hu : IsUnit (3 : ZMod 5) := by decide
  calc (3 : ZMod 5)⁻¹ = 1 * (3 : ZMod 5)⁻¹ := (one_mul _).symm
    _ = (2 * (3 : ZMod 5)) * (3 : ZMod 5)⁻¹ := by rw [h1]
    _ = 2 * ((3 : ZMod 5) * (3 : ZMod 5)⁻¹) := mul_assoc _ _ _
    _ = 2 * 1 := by rw [ZMod.mul_inv_of_unit _ hu]
    _ = 2 := mul_one _

private theorem dirichlet5_eq_of_apply_two {χ₁ χ₂ : DirichletCharacter ℂ 5}
    (h2 : χ₁ (2 : ZMod 5) = χ₂ (2 : ZMod 5)) : χ₁ = χ₂ := by
  ext x
  have hx : (x : ZMod 5) = 1 ∨ (x : ZMod 5) = 2 ∨
      (x : ZMod 5) = 2 ^ 2 ∨ (x : ZMod 5) = 2 ^ 3 := by decide +revert
  rcases hx with h | h | h | h
  · rw [h]; simp [map_one]
  · rw [h]; exact h2
  · rw [h]; simp [map_pow, h2]
  · rw [h]; simp [map_pow, h2]

private theorem dirichlet5_apply_two_cases (χ : DirichletCharacter ℂ 5) :
    χ (2 : ZMod 5) = 1 ∨ χ (2 : ZMod 5) = -1 ∨
      χ (2 : ZMod 5) = Complex.I ∨ χ (2 : ZMod 5) = -Complex.I := by
  have hpow : χ (2 : ZMod 5) ^ 4 = 1 := by
    rw [← map_pow]
    have h24 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [h24, map_one]
  have hfac : (χ (2 : ZMod 5) - 1) * (χ (2 : ZMod 5) + 1) *
      (χ (2 : ZMod 5) - Complex.I) * (χ (2 : ZMod 5) + Complex.I) = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hpow - (χ (2 : ZMod 5) ^ 2 - 1) * hI2
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact eq_neg_of_add_eq_zero_left h2
    · right; right; left; exact sub_eq_zero.mp h3
  · right; right; right; exact eq_neg_of_add_eq_zero_left h4

private theorem dirichlet5_eq_one_of_apply_two_eq_one {χ : DirichletCharacter ℂ 5}
    (h2 : χ (2 : ZMod 5) = 1) : χ = 1 := by
  apply dirichlet5_eq_of_apply_two
  rw [h2]
  have hu : IsUnit (2 : ZMod 5) := by decide
  exact (MulChar.one_apply hu).symm

private theorem dirichlet5_nonprincipal_card_le_three :
    (({1}ᶜ : Finset (DirichletCharacter ℂ 5))).card ≤ 3 := by
  let S : Finset ℂ := {-1, Complex.I, -Complex.I}
  have hcardS : S.card ≤ 3 := by
    calc S.card ≤ ({Complex.I, -Complex.I} : Finset ℂ).card + 1 :=
          Finset.card_insert_le (-1 : ℂ) ({Complex.I, -Complex.I} : Finset ℂ)
      _ ≤ (({-Complex.I} : Finset ℂ).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le Complex.I ({-Complex.I} : Finset ℂ)) 1
      _ = 3 := by simp
  have hle : (({1}ᶜ : Finset (DirichletCharacter ℂ 5))).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun χ => χ (2 : ZMod 5))
    · intro χ hχ
      have hne1 : χ ≠ 1 := by simpa using hχ
      rcases dirichlet5_apply_two_cases χ with h1 | h2 | h3 | h4
      · exact False.elim (hne1 (dirichlet5_eq_one_of_apply_two_eq_one h1))
      · simp [S, h2]
      · simp [S, h3]
      · simp [S, h4]
    · intro χ₁ _ χ₂ _ hEq
      exact dirichlet5_eq_of_apply_two hEq
  exact hle.trans hcardS

private theorem dirichlet5_conj_re_eq (χ : DirichletCharacter ℂ 5) (N : ℕ) :
    (χ (3 : ZMod 5)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re =
    ((χ.ringHomComp (starRingEnd ℂ)) (3 : ZMod 5)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, (χ.ringHomComp (starRingEnd ℂ)) n *
        (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
  set z : ℂ := χ (3 : ZMod 5)⁻¹ *
    ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hconj : starRingEnd ℂ z =
      (χ.ringHomComp (starRingEnd ℂ)) (3 : ZMod 5)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (χ.ringHomComp (starRingEnd ℂ)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ) := by
    dsimp only [z]
    rw [map_mul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, Complex.conj_ofReal]
    rfl
  rw [← hconj, Complex.conj_re]

/-- Real even quadratic Dirichlet character mod 5 (χ 2 = -1): upper bound on Re(ψ(N, χ)). -/
def H1 : Prop := ∀ χ : DirichletCharacter ℂ 5, χ (2 : ZMod 5) = -1 →
  ∀ N : ℕ, 2 ^ 25 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
      (1 / 750 : ℝ) * N

/-- Complex odd quartic Dirichlet character mod 5 (χ 2 = I): upper bound on Im(ψ(N, χ)). -/
def H2 : Prop := ∀ χ : DirichletCharacter ℂ 5, χ (2 : ZMod 5) = Complex.I →
  ∀ N : ℕ, 2 ^ 25 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).im ≤
      (1 / 750 : ℝ) * N

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 N hN
  rw [Complex.re_sum]
  have hterm : ∀ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
      -(1 / 750 : ℝ) * N ≤
        (χ (3 : ZMod 5)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
    intro χ hχ
    have hne1 : χ ≠ 1 := by simpa using hχ
    rcases dirichlet5_apply_two_cases χ with hEq1 | hEqm1 | hEqI | hEqmI
    · exact False.elim (hne1 (dirichlet5_eq_one_of_apply_two_eq_one hEq1))
    · rw [zmod5_inv_three, hEqm1]
      have hre : ((-1 : ℂ) *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re =
          -(∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
        simp
      rw [hre]
      linarith [h1 χ hEqm1 N hN]
    · rw [zmod5_inv_three, hEqI]
      have hre : (Complex.I *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re =
          -(∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).im := by
        simp [Complex.mul_re]
      rw [hre]
      linarith [h2 χ hEqI N hN]
    · rw [dirichlet5_conj_re_eq χ N]
      set χ' : DirichletCharacter ℂ 5 := χ.ringHomComp (starRingEnd ℂ)
      have hχ'2 : χ' (2 : ZMod 5) = Complex.I := by
        change starRingEnd ℂ (χ (2 : ZMod 5)) = Complex.I
        rw [hEqmI, map_neg, Complex.conj_I, neg_neg]
      rw [zmod5_inv_three, hχ'2]
      have hre : (Complex.I *
          ∑ n ∈ Finset.Icc 1 N, χ' n * (ArithmeticFunction.vonMangoldt n : ℂ)).re =
          -(∑ n ∈ Finset.Icc 1 N, χ' n * (ArithmeticFunction.vonMangoldt n : ℂ)).im := by
        simp [Complex.mul_re]
      rw [hre]
      linarith [h2 χ' hχ'2 N hN]
  have hsum : ∑ _χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)), (-(1 / 750 : ℝ) * N) ≤
      ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ 5)),
        (χ (3 : ZMod 5)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((({1}ᶜ : Finset (DirichletCharacter ℂ 5))).card : ℝ) ≤ 3 := by
    exact_mod_cast dirichlet5_nonprincipal_card_le_three
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
