import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the global integer nondegenerate-equilibrium polynomial bound into three components:
1. H1: Site-free ball localization: any finite nonempty set S disjoint from n >= 4 charge
   sites has a site-free open ball centered at some c in S capturing at least a 1/(K*n)
   fraction of S.
2. H2: Similarity and L1 charge normalization: translating by -c, rescaling by r^(-1), and
   dividing charges by their L1 norm sends any finite sample of nondegenerate equilibria
   inside a site-free ball around c to an equal-cardinality sample inside the open unit ball
   containing 0, with all charges strictly outside the closed unit ball.
3. H3: Pure real-analytic unit-ball polynomial bound: any normalized nonzero non-neutral
   configuration of n >= 4 charges strictly outside the closed unit ball has at most C * n^d
   nondegenerate equilibria inside the open unit ball.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Site-free ball localization via a finite angular cone cover of the sphere in R^3. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ), 4 ≤ n →
    ∀ (a : Fin n → EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3))),
      S.Nonempty → (∀ x ∈ S, x ∉ Set.range a) →
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (T : Finset (EuclideanSpace ℝ (Fin 3))),
        c ∈ T ∧ 0 < r ∧ (∀ j, r < dist c (a j)) ∧
        (∀ x ∈ T, x ∈ S ∧ dist x c < r) ∧
        S.card ≤ (K * n) * T.card

/-- Similarity and L1 charge normalization into the open unit ball with all charge sites
strictly outside the closed unit ball. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3))
      (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
      (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective b → (∀ j, p j ≠ 0) → (∑ j, p j) ≠ 0 →
      0 < r → (∀ j, r < dist c (b j)) →
      c ∈ T →
      (∀ x ∈ T, x ∈ nondegenerateEquilibria p b ∧ dist x c < r) →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
        (U : Finset (EuclideanSpace ℝ (Fin 3))),
        Function.Injective a ∧ (∀ j, 1 < ‖a j‖) ∧
        (∀ j, q j ≠ 0) ∧ (∑ j, |q j|) = 1 ∧ (∑ j, q j) ≠ 0 ∧
        (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
        (∀ y ∈ U, y ∈ nondegenerateEquilibria q a ∧ ‖y‖ < 1) ∧
        U.card = T.card

/-- Pure real-analytic unit-ball polynomial bound for normalized configurations of n >= 4
nonzero non-neutral charges strictly outside the closed unit ball. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
      (U : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a → (∀ j, 1 < ‖a j‖) →
      (∀ j, q j ≠ 0) → (∑ j, |q j|) = 1 → (∑ j, q j) ≠ 0 →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ U →
      (∀ y ∈ U, y ∈ nondegenerateEquilibria q a ∧ ‖y‖ < 1) →
      U.card ≤ C * n ^ d

section Proof

private lemma toLp_int_injective {n : ℕ} {b₀ : Fin n → Fin 3 → ℤ}
    (hb₀ : Function.Injective b₀) :
    Function.Injective (fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))) := by
  intro i j hij
  apply hb₀
  funext k
  have hk : (b₀ i k : ℝ) = (b₀ j k : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) hij
  exact Int.cast_injective hk

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨K, _, hLoc⟩ hNorm ⟨C, d, hUnit⟩
  refine ⟨K * C, d + 1, ?_⟩
  intro n hn p₀ b₀ S₀ hp₀ hsum₀ hb₀ hS₀
  dsimp only at hS₀
  let pR : Fin n → ℝ := fun j => (p₀ j : ℝ)
  let bR : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))
  rcases S₀.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hdisj : ∀ x ∈ S₀, x ∉ Set.range bR := fun x hx => (hS₀ x hx).1.1
    obtain ⟨c, r, T, hcT, hr, hrb, hT, hcardS⟩ := hLoc n hn bR S₀ hne hdisj
    have hbR_inj : Function.Injective bR := toLp_int_injective hb₀
    have hpR_ne : ∀ j, pR j ≠ 0 := fun j => Int.cast_ne_zero.mpr (hp₀ j)
    have hpR_sum : (∑ j, pR j) ≠ 0 := by
      have h : ((∑ j, p₀ j : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsum₀
      simpa [pR] using h
    have hTnd : ∀ x ∈ T, x ∈ nondegenerateEquilibria pR bR ∧ dist x c < r :=
      fun x hx => ⟨hS₀ x (hT x hx).1, (hT x hx).2⟩
    obtain ⟨q, a, U, ha_inj, ha_gt, hq_ne, hq_l1, hq_sum, h0U, hU, hUcard⟩ :=
      hNorm n hn pR bR c r T hbR_inj hpR_ne hpR_sum hr hrb hcT hTnd
    have hUbound : U.card ≤ C * n ^ d :=
      hUnit n hn q a U ha_inj ha_gt hq_ne hq_l1 hq_sum h0U hU
    calc S₀.card ≤ (K * n) * T.card := hcardS
      _ = (K * n) * U.card := by rw [hUcard]
      _ ≤ (K * n) * (C * n ^ d) := Nat.mul_le_mul_left (K * n) hUbound
      _ = K * C * n ^ (d + 1) := by rw [pow_succ]; ring

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
