import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_Compat_Mathlib430.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_WeierstrassCurve_EDSEngine.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_approximants_at_infty.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_branch_near_root.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Polynomial_exists_forall_not_isRoot_of_weighted.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_Psi3_eval_ne_zero_of_rsFamily.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_disc_coeff_ne_zero.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_exists_isKleinDatum.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_kleinCurve_Psi3_eval_ne_zero.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_kleinSection_independent.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_forall_not_isRoot_Psi3_specialization.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_separable_Psi3.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_threeFiveAuxiliaryCurveExists.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_exists_polynomial_eq_on_arithProg.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/15e41ded1433a8795c2ec07bd7ab3b30c9926d8c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/204631d27b2ab18dcb6d79bc03d21d7ab1632787/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/2f613851741e147231d57b9d4ecd42db347ea7c8/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/4f2c3da705153cf08a888e0a27fd86682ef9dd8b/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/714e103d2a6e0852b556d805b289eef64155982a/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/77ae80b4c8aa3382948947f883bf84322573993d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/86e3a09f0dde3f56ecd7cdc1b0f09efc986d43ab/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/92055e3db0763dd46af37e855c2606e8cf3dd0ce/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/9349e826376f081662887ca1fd95faff830d93a1/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/9dc23a42b0b87545b520079ffa9819b4a6ce0dac/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a3c5768476df6438051ba6c069c37e5e2ffa68de/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/b13f2c6d868e26159d2230a7f9c73fc18bf1d6e9/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/d83352e7a2e3bd74f6d1453e6c725b041fba3e10/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/e72b1d2cea24f1877368317608df8ee5da312b56/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/c5ea00351c28e24afc9f0f84379aa41082b1188f/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean
-- Portions adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A pair of five-torsion bases in one finite Galois field

An integral member of the Klein family gives the auxiliary curve.
The parameter lies on a progression with coprime invariants, and
specialisation excludes a rational root of the third division polynomial.
Descending both bases together retains equivariance under every element
of the finite Galois group.
-/


namespace WilesSwitchred

open Polynomial WeierstrassCurve
open scoped Classical

private lemma short_eval (E : WeierstrassCurve ℚ) (x : ℚ) :
    (⟨0, 0, 0, -27 * E.c₄, -54 * E.c₆⟩ : WeierstrassCurve ℚ).Ψ₃.eval
      (36 * x + 3 * E.b₂) = 36 ^ 4 * E.Ψ₃.eval x := by
  have hs (A B y : ℚ) :
      (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).Ψ₃.eval y =
        3 * y ^ 4 + 6 * A * y ^ 2 + 12 * B * y - A ^ 2 := by
    simp [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈]
    ring
  rw [hs]
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_ofNat, c₄, c₆]
  linear_combination -419904 * E.b_relation

/-- An integral Rubin–Silverberg family with a smooth leading short model and
an equivariant identification on geometric 5-torsion. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ (F : WeierstrassCurve ℤ[X]) (a b : ℚ[X]),
      F.map (evalRingHom 0) = W ∧ F.Δ.natDegree ≠ 0 ∧
      F.c₄.resultant F.Δ ≠ 0 ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0) ∧
      ∀ t : ℤ,
        let V := F.map (evalRingHom t)
        a.eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ ∧
        b.eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ ∧
        (V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val)

/-- A progression on which the discriminant stays nonzero and the two invariants
remain coprime. The assertion works for arbitrary integral polynomials. -/
def H2 : Prop :=
  ∀ f g : ℤ[X], g.natDegree ≠ 0 → f.resultant g ≠ 0 →
    g.eval 0 ≠ 0 → IsCoprime (f.eval 0) (g.eval 0) →
    ∃ M : ℕ, M ≠ 0 ∧ ∀ t : ℤ, (M : ℤ) ∣ t →
      g.eval t ≠ 0 ∧ IsCoprime (f.eval t) (g.eval t)

/-- Weighted Hilbert irreducibility for the quartic of a short model. -/
def H3 : Prop :=
  ∀ a b : ℚ[X], a.natDegree ≤ 20 → b.natDegree ≤ 30 →
    4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 →
    (∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0) →
    ∀ M : ℕ, M ≠ 0 → ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ,
      ¬ (⟨0, 0, 0, a.eval ((M : ℚ) * m), b.eval ((M : ℚ) * m)⟩ :
        WeierstrassCurve ℚ).Ψ₃.IsRoot x

end WilesSwitchred

-- Adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC.
-- Apache-2.0. Only a pullback over the function field is used here.

/-!
# Generic irreducibility by pullback to the Klein curve

The parameter can be changed over the algebraic closure. A polynomial root
would evaluate at the new parameter to a rational function. Scaling by the
factor relating the short coefficients would then give a rational root for
the universal Klein curve. The comparison only uses the square and cube of
one element. No choice of its square root is necessary.
-/

namespace WilesFamily

open Polynomial WeierstrassCurve
open scoped Classical

private lemma short_formula {R : Type} [CommRing R] (A B y : R) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve R).Ψ₃.eval y =
      3 * y ^ 4 + 6 * A * y ^ 2 + 12 * B * y - A ^ 2 := by
  simp [WeierstrassCurve.Ψ₃, b₂, b₄, b₆, b₈]
  ring

private lemma pullback {L : Type} [Field L] [Algebra ℚ L]
    (a b g : ℚ[X]) (r s A B : L) (hs : s ≠ 0)
    (ha : aeval r a = s ^ 2 * A) (hb : aeval r b = s ^ 3 * B)
    (hg : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g = 0) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve L).Ψ₃.eval (aeval r g / s) = 0 := by
  rw [short_formula] at hg ⊢
  have he := congrArg (aeval r) hg
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, ha, hb] at he
  field_simp
  linear_combination he

/-- A twisted 5-level family. The final equations identify its pullback
along a rational parameter with a twist of the Klein curve. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    ∃ (F : WeierstrassCurve ℤ[X]) (a b : ℚ[X]),
      F.map (evalRingHom 0) = W ∧ F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0 ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ t : ℤ,
        let V := F.map (evalRingHom t)
        a.eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ ∧
        b.eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ ∧
        (V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val)) ∧
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Exclusion of the exceptional invariants at the starting curve. -/
def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ → W.c₄ ≠ 0 ∧ W.c₆ ≠ 0

/-- The Klein model has no 3-division root in the rational function field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    let u : RatFunc K := RatFunc.X
    let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
    let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
    ∀ x : RatFunc K, (⟨0, 0, 0, -H / 48, T / 864⟩ : WeierstrassCurve (RatFunc K)).Ψ₃.eval x ≠ 0

theorem combine : H1 → H2 → H3 →
    WilesSwitchred.H1 := by
  intro family nonzero klein W hΔ hcop hroot
  obtain ⟨h4, h6⟩ := nonzero W hΔ hcop
  obtain ⟨F, a, b, hf, hd, hr, ha, hb, htop, hspec, r, s, hs, hA, hB⟩ :=
    family W hΔ hcop hroot h4 h6
  refine ⟨F, a, b, hf, hd, hr, ha, hb, htop, ?_, hspec⟩
  intro g hg
  exact klein (AlgebraicClosure ℚ) (aeval r g / s) (pullback a b g r s _ _ hs hA hB hg)

end WilesFamily

-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The parameter is rescaled over the rationals.

/-!
# Descending a short family to integral coefficients

It suffices to find a rational pencil with coprime coefficients.
A dilation t ↦ mt clears all denominators in the adjustments to a₄ and a₆.
At infinity this multiplies the discriminant coefficient by m⁶⁰.
In the Klein comparison it divides the parameter by m.
-/

namespace WilesRational

open Polynomial WeierstrassCurve
open scoped Classical

private lemma eval_bridge (f : ℤ[X]) (t : ℤ) :
    (f.map (Int.castRingHom ℚ)).eval (t : ℚ) = ((f.eval t : ℤ) : ℚ) := by
  rw [eval_map]
  exact eval₂_at_apply (p := f) (Int.castRingHom ℚ) t

private lemma dilate_degree (a : ℚ[X]) (m : ℚ) {n : ℕ} (h : a.natDegree ≤ n) :
    (a.comp (C m * X)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), zero_mul]

/-- Rational parametrisation with a 5-torsion comparison on nonsingular fibres. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    ∃ a b : ℚ[X],
      a.eval 0 = -27 * (W.c₄ : ℚ) ∧ b.eval 0 = -54 * (W.c₆ : ℚ) ∧
      IsCoprime a b ∧ a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      (∀ (t : ℚ) (V : WeierstrassCurve ℤ),
        a.eval t = -27 * (V.baseChange ℚ).c₄ →
        b.eval t = -54 * (V.baseChange ℚ).c₆ → V.Δ ≠ 0 →
          let K := AlgebraicClosure ℚ
          let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
          ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
            Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
            Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val) ∧
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Simultaneously lifting the two short coefficients in an integral family. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a b : ℚ[X]),
    a.eval 0 = -27 * (W.c₄ : ℚ) → b.eval 0 = -54 * (W.c₆ : ℚ) →
    ∃ (m : ℚ) (F : WeierstrassCurve ℤ[X]), m ≠ 0 ∧ F.map (evalRingHom 0) = W ∧
      a.comp (C m * X) = -27 * F.c₄.map (Int.castRingHom ℚ) ∧
      b.comp (C m * X) = -54 * F.c₆.map (Int.castRingHom ℚ)

/-- Coprimality and the leading form control the integral resultant and degree. -/
def H3 : Prop :=
  ∀ F : WeierstrassCurve ℤ[X],
    let a := -27 * F.c₄.map (Int.castRingHom ℚ)
    let b := -54 * F.c₆.map (Int.castRingHom ℚ)
    IsCoprime a b → a.natDegree ≤ 20 → b.natDegree ≤ 30 →
    4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 →
    F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0

theorem combine : H1 → H2 → H3 →
    WilesFamily.H1 := by
  intro family lift inv W hΔ hcop hroot h4 h6
  obtain ⟨a, b, ha, hb, hco, da, db, hinf, hV, r, s, hs, hA, hB⟩ :=
    family W hΔ hcop hroot h4 h6
  obtain ⟨m, F, hm, hF, ea, eb⟩ := lift W a b ha hb
  let q := C m * X
  have da' := dilate_degree a m da
  have db' := dilate_degree b m db
  have hi : 4 * (a.comp q).coeff 20 ^ 3 + 27 * (b.comp q).coeff 30 ^ 2 ≠ 0 := by
    unfold q
    rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
    convert mul_ne_zero hinf (pow_ne_zero 60 hm) using 1
    ring
  have hco' : IsCoprime (a.comp q) (b.comp q) := hco.map (compRingHom q)
  have good : F.Δ.natDegree ≠ 0 ∧ F.c₄.resultant F.Δ ≠ 0 := by
    apply inv F
    all_goals simp only [← ea, ← eb]
    · exact hco'
    · exact da'
    · exact db'
    · exact hi
  refine ⟨F, a.comp q, b.comp q, hF, good.1, good.2, da', db', hi, ?_, ?_⟩
  · intro t V
    have eA : (a.comp q).eval (t : ℚ) = -27 * (V.baseChange ℚ).c₄ := by
      change (a.comp (C m * X)).eval _ = _
      rw [ea, eval_mul, eval_neg, eval_ofNat, eval_bridge]
      simp [V, WeierstrassCurve.baseChange, map_c₄]
    have eB : (b.comp q).eval (t : ℚ) = -54 * (V.baseChange ℚ).c₆ := by
      change (b.comp (C m * X)).eval _ = _
      rw [eb, eval_mul, eval_neg, eval_ofNat, eval_bridge]
      simp [V, WeierstrassCurve.baseChange, map_c₆]
    refine ⟨eA, eB, hV (q.eval (t : ℚ)) V ?_ ?_⟩
    · rwa [← eval_comp]
    · rwa [← eval_comp]
  · let L := RatFunc (AlgebraicClosure ℚ)
    have hm' : algebraMap ℚ L m ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hm
    refine ⟨r / algebraMap ℚ L m, s, hs, ?_, ?_⟩
    · rw [aeval_comp, show q = C m * X from rfl, map_mul, aeval_C, aeval_X, mul_div_cancel₀ _ hm']
      exact hA
    · rw [aeval_comp, show q = C m * X from rfl, map_mul, aeval_C, aeval_X, mul_div_cancel₀ _ hm']
      exact hB

end WilesRational

-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The family is written in homogeneous coordinates.

/-!
# Rational pencils of Klein forms

Start with the short coefficients of the given curve. The determinant of
a linear pencil guarantees a nonconstant parameter and hence a pullback
to the universal model. The arithmetic input concerns the Galois action
at two rational parameters of the same pencil.
-/

namespace WilesPencil

open Polynomial WeierstrassCurve
open scoped Classical

/-- Descent of a linear pencil of binary forms with specified initial values. -/
def H1 : Prop :=
  ∀ A B : ℚ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ a b : ℚ[X], a.eval 0 = A ∧ b.eval 0 = B ∧ IsCoprime a b ∧
      a.natDegree ≤ 20 ∧ b.natDegree ≤ 30 ∧
      4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0 ∧
      let K := AlgebraicClosure ℚ
      ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
        let n := C α + C β * X
        let d := C γ + C δ * X
        let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
        let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
          10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
        a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T

/-- Inversion of the projective parameter in the rational function field. -/
def H2 : Prop :=
  ∀ a b : ℚ[X],
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
      let L := RatFunc (AlgebraicClosure ℚ)
      let u : L := RatFunc.X
      let H := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1
      let T := u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1
      ∃ r s : L, s ≠ 0 ∧ aeval r a = s ^ 2 * (-H / 48) ∧ aeval r b = s ^ 3 * (T / 864)

/-- Two smooth rational specialisations have isomorphic geometric 5-torsion
with its Galois action, expressed directly in the original integral models. -/
def H3 : Prop :=
  ∀ (a b : ℚ[X]) (W V : WeierstrassCurve ℤ) (t : ℚ), W.Δ ≠ 0 → V.Δ ≠ 0 →
    a.eval 0 = -27 * (W.c₄ : ℚ) → b.eval 0 = -54 * (W.c₆ : ℚ) →
    a.eval t = -27 * (V.baseChange ℚ).c₄ → b.eval t = -54 * (V.baseChange ℚ).c₆ →
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
    let K := AlgebraicClosure ℚ
    let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
    ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
      Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val

theorem combine : H1 → H2 → H3 →
    WilesRational.H1 := by
  intro pencils invert transport W hΔ _ _ h4 h6
  let A := -27 * (W.c₄ : ℚ)
  let B := -54 * (W.c₆ : ℚ)
  have ha : A ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h4)
  have hb : B ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h6)
  have hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hr : 1728 * (W.Δ : ℚ) = (W.c₄ : ℚ) ^ 3 - (W.c₆ : ℚ) ^ 2 := by
      exact_mod_cast W.c_relation
    have e : 4 * A ^ 3 + 27 * B ^ 2 = -78732 * 1728 * (W.Δ : ℚ) := by
      unfold A B
      linear_combination 78732 * hr
    rw [e]
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hΔ)
  obtain ⟨a, b, ea, eb, co, da, db, top, p⟩ := pencils A B ha hb hd
  refine ⟨a, b, ea, eb, co, da, db, top, ?_, invert a b p⟩
  intro t V hA hB hV
  exact transport a b W V t hΔ hV ea eb hA hB p

end WilesPencil

namespace WilesConstruction

/-!
# Differential identities for the homogeneous Klein forms

The three forms and their syzygy are adapted from Fermat's Last Theorem
in Lean 4, copyright 2026 Anthropic, PBC, licensed under Apache 2.0.

The identities for directional derivatives are polynomial identities over ℤ.
We prove them before substituting the linear forms. This also fixes the
orientation of the determinant as n e − b d.
-/

namespace KleinSwitch

open Polynomial

section Forms

variable {R : Type*} [CommRing R]

def kleinVHom (n d : R) : R := n * d * (n ^ 10 + 11 * n ^ 5 * d ^ 5 - d ^ 10)

def kleinHHom (n d : R) : R :=
  n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20

def kleinTHom (n d : R) : R :=
  n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 - 10005 * n ^ 10 * d ^ 20
    - 522 * n ^ 5 * d ^ 25 + d ^ 30

set_option maxHeartbeats 800000 in
theorem klein_syzygy (n d : R) :
    kleinHHom n d ^ 3 - kleinTHom n d ^ 2 = -1728 * kleinVHom n d ^ 5 := by
  unfold kleinHHom kleinTHom kleinVHom
  ring

theorem kleinH_remainder (n d : R) :
    kleinHHom n d =
      (n ^ 10 + 11 * n ^ 5 * d ^ 5 - d ^ 10) * (n ^ 10 - 239 * n ^ 5 * d ^ 5 - d ^ 10)
        + 3125 * n ^ 10 * d ^ 10 := by
  unfold kleinHHom
  ring

theorem kleinH_ne_zero_of_V_zero [IsDomain R] [CharZero R] {n d : R}
    (hnd : n ≠ 0 ∨ d ≠ 0) (hV : kleinVHom n d = 0) : kleinHHom n d ≠ 0 := by
  by_cases hn : n = 0
  · have hd := hnd.resolve_left (fun h => h hn)
    simpa [kleinHHom, hn] using pow_ne_zero 20 hd
  by_cases hd : d = 0
  · simpa [kleinHHom, hd] using pow_ne_zero 20 hn
  unfold kleinVHom at hV
  have hf := (mul_eq_zero.mp hV).resolve_left (mul_ne_zero hn hd)
  rw [kleinH_remainder, hf, zero_mul, zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (pow_ne_zero _ hd)

private def dirV (n d b e : R) : R :=
  b * (11 * n ^ 10 * d + 66 * n ^ 5 * d ^ 6 - d ^ 11)
    + e * (n ^ 11 + 66 * n ^ 6 * d ^ 5 - 11 * n * d ^ 10)

private def dirVV (n d b e : R) : R :=
  b ^ 2 * (110 * n ^ 9 * d + 330 * n ^ 4 * d ^ 6)
    + 2 * b * e * (11 * n ^ 10 + 396 * n ^ 5 * d ^ 5 - 11 * d ^ 10)
    + e ^ 2 * (330 * n ^ 6 * d ^ 4 - 110 * n * d ^ 9)

private def dirH (n d b e : R) : R :=
  20 * (b * (n ^ 19 - 171 * n ^ 14 * d ^ 5 + 247 * n ^ 9 * d ^ 10 + 57 * n ^ 4 * d ^ 15)
    + e * (-57 * n ^ 15 * d ^ 4 + 247 * n ^ 10 * d ^ 9 + 171 * n ^ 5 * d ^ 14 + d ^ 19))

private def dirT (n d b e : R) : R :=
  30 * (b * (n ^ 29 + 435 * n ^ 24 * d ^ 5 - 6670 * n ^ 19 * d ^ 10
      - 3335 * n ^ 9 * d ^ 20 - 87 * n ^ 4 * d ^ 25)
    + e * (87 * n ^ 25 * d ^ 4 - 3335 * n ^ 20 * d ^ 9
      - 6670 * n ^ 10 * d ^ 19 - 435 * n ^ 5 * d ^ 24 + d ^ 29))

set_option maxHeartbeats 800000 in
private lemma symbolic_V (n d b e : R) :
    12 * kleinVHom n d * dirVV n d b e - 11 * dirV n d b e ^ 2 =
      -11 * kleinHHom n d * (n * e - b * d) ^ 2 := by
  unfold kleinVHom kleinHHom dirV dirVV
  ring

set_option maxHeartbeats 800000 in
private lemma symbolic_H (n d b e : R) :
    12 * kleinVHom n d * dirH n d b e - 20 * kleinHHom n d * dirV n d b e =
      -20 * kleinTHom n d * (n * e - b * d) := by
  unfold kleinVHom kleinHHom kleinTHom dirH dirV
  ring

set_option maxHeartbeats 1000000 in
private lemma symbolic_T (n d b e : R) :
    12 * kleinVHom n d * dirT n d b e - 30 * kleinTHom n d * dirV n d b e =
      -30 * kleinHHom n d ^ 2 * (n * e - b * d) := by
  unfold kleinVHom kleinHHom kleinTHom dirT dirV
  ring

end Forms

section LinearForms

variable {R : Type*} [CommRing R]

private lemma derivative_V (n d : R[X]) :
    derivative (kleinVHom n d) = dirV n d (derivative n) (derivative d) := by
  unfold kleinVHom dirV
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

private lemma derivative_dirV (n d : R[X]) (b e : R)
    (hn : derivative n = C b) (hd : derivative d = C e) :
    derivative (dirV n d (C b) (C e)) = dirVV n d (C b) (C e) := by
  unfold dirV dirVV
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_C, Nat.reduceSub, Nat.cast_ofNat, C_ofNat,
    hn, hd, zero_mul, zero_add]
  ring

private lemma derivative_H (n d : R[X]) :
    derivative (kleinHHom n d) = dirH n d (derivative n) (derivative d) := by
  unfold kleinHHom dirH
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

private lemma derivative_T (n d : R[X]) :
    derivative (kleinTHom n d) = dirT n d (derivative n) (derivative d) := by
  unfold kleinTHom dirT
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

theorem klein_odes (a b c e : R) :
    let n := C a + C b * X
    let d := C c + C e * X
    let w := C (a * e - b * c)
    let V := kleinVHom n d
    let H := kleinHHom n d
    let T := kleinTHom n d
    12 * V * derivative (derivative V) - 11 * derivative V ^ 2 = -11 * H * w ^ 2 ∧
    12 * V * derivative H - 20 * H * derivative V = -20 * T * w ∧
    12 * V * derivative T - 30 * T * derivative V = -30 * H ^ 2 * w := by
  intro n d w V H T
  have hn : derivative n = C b := by
    dsimp only [n]
    rw [derivative_add, derivative_C, derivative_C_mul_X, zero_add]
  have hd : derivative d = C e := by
    dsimp only [d]
    rw [derivative_add, derivative_C, derivative_C_mul_X, zero_add]
  have hw : n * C e - C b * d = w := by
    dsimp only [n, d, w]
    rw [map_sub, map_mul, map_mul]
    ring
  have hV : derivative V = dirV n d (C b) (C e) := by
    rw [show V = kleinVHom n d from rfl, derivative_V, hn, hd]
  have hVV : derivative (derivative V) = dirVV n d (C b) (C e) := by
    rw [hV, derivative_dirV n d b e hn hd]
  have hH : derivative H = dirH n d (C b) (C e) := by
    rw [show H = kleinHHom n d from rfl, derivative_H, hn, hd]
  have hT : derivative T = dirT n d (C b) (C e) := by
    rw [show T = kleinTHom n d from rfl, derivative_T, hn, hd]
  rw [hVV, hV, hH, hT, ← hw]
  exact ⟨symbolic_V n d (C b) (C e), symbolic_H n d (C b) (C e),
    symbolic_T n d (C b) (C e)⟩

theorem kleinH_eval_ne_zero_of_V_eval_zero [IsDomain R] [CharZero R] {a b c e x : R}
    (hw : a * e - b * c ≠ 0)
    (hV : eval x (kleinVHom (C a + C b * X) (C c + C e * X)) = 0) :
    eval x (kleinHHom (C a + C b * X) (C c + C e * X)) ≠ 0 := by
  have hnd : a + b * x ≠ 0 ∨ c + e * x ≠ 0 := by
    by_contra! h
    apply hw
    linear_combination e * h.1 - b * h.2
  have hv : kleinVHom (a + b * x) (c + e * x) = 0 := by
    simpa only [kleinVHom, eval_mul, eval_add, eval_sub, eval_pow, eval_C,
      eval_X, eval_ofNat] using hV
  simpa only [kleinHHom, eval_mul, eval_add, eval_sub, eval_pow, eval_C,
    eval_X, eval_ofNat] using kleinH_ne_zero_of_V_zero hnd hv

end LinearForms

end KleinSwitch

namespace KleinSwitch

open Polynomial

section Forms

variable {R : Type*} [CommRing R]

def kleinH (u : R) : R := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1

def kleinT (u : R) : R :=
  u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1

private lemma coprime_forms (u : R) :
    (950431323 + 20237705983 * u ^ 5 - 103588896 * u ^ 10 + 20237108822 * u ^ 15
      - 1055557719 * u ^ 20 - 2022161 * u ^ 25) * kleinH u +
    (455818677 + 1001301767 * u ^ 5 - 461063031 * u ^ 10 + 2022161 * u ^ 15) * kleinT u =
      1406250000 := by
  unfold kleinH kleinT
  ring

end Forms

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private lemma ratio_root (H T : K) (hD : T ^ 2 - H ^ 3 ≠ 0) :
    ∃ u : K, T ^ 2 * kleinH u ^ 3 = H ^ 3 * kleinT u ^ 2 := by
  let P : K[X] := C (T ^ 2) * kleinH X ^ 3 - C (H ^ 3) * kleinT X ^ 2
  have h60 : P.coeff 60 = T ^ 2 - H ^ 3 := by
    have dh : (kleinH (X : K[X])).natDegree ≤ 20 := by unfold kleinH; compute_degree
    have dt : (kleinT (X : K[X])).natDegree ≤ 30 := by unfold kleinT; compute_degree
    have ch : (kleinH (X : K[X])).coeff 20 = 1 := by
      simp [kleinH, coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]
    have ct : (kleinT (X : K[X])).coeff 30 = 1 := by
      simp [kleinT, coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]
    have eh := coeff_pow_of_natDegree_le dh (m := 3)
    have et := coeff_pow_of_natDegree_le dt (m := 2)
    rw [show 3 * 20 = 60 from rfl, ch, one_pow] at eh
    rw [show 2 * 30 = 60 from rfl, ct, one_pow] at et
    unfold P
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, eh, et, mul_one, mul_one]
  have hdeg : P.degree ≠ 0 := by
    intro h
    have h₀ := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    have h₁ : 60 ≤ P.natDegree := le_natDegree_of_ne_zero (by rwa [h60])
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨u, sub_eq_zero.mp ?_⟩
  simpa only [IsRoot.def, P, kleinH, kleinT, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_ofNat, eval_X, eval_one] using hu

theorem exists_klein_seed (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ n d : K, kleinHHom n d = -48 * a ∧ kleinTHom n d = 864 * b ∧ kleinVHom n d ≠ 0 := by
  let H := -48 * a
  let T := 864 * b
  have hH : H ≠ 0 := mul_ne_zero (by norm_num) ha
  have hT : T ≠ 0 := mul_ne_zero (by norm_num) hb
  have hΔ : T ^ 2 - H ^ 3 ≠ 0 := by
    rw [show T ^ 2 - H ^ 3 = 27648 * (4 * a ^ 3 + 27 * b ^ 2) by unfold T H; ring]
    exact mul_ne_zero (by norm_num) hD
  obtain ⟨u, he⟩ := ratio_root H T hΔ
  have hh : kleinH u ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 3 ≠ 0), mul_zero] at he
    have et := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 hH))
    have hc := coprime_forms u
    rw [e, et, mul_zero, mul_zero, add_zero] at hc
    norm_num at hc
  have ht : kleinT u ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 3 hh)
    rw [he, e, zero_pow (by decide : 2 ≠ 0), mul_zero]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (T * kleinH u / (H * kleinT u)) (by decide : 0 < 10)
  have hn := mul_ne_zero hH ht
  have h20 : d ^ 20 * kleinH u = H := by
    rw [show d ^ 20 = (d ^ 10) ^ 2 by ring, hd, div_pow, div_mul_eq_mul_div₀,
      div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination he
  have h30 : d ^ 30 * kleinT u = T := by
    apply mul_right_cancel₀ hh
    calc
      _ = d ^ 10 * ((d ^ 20 * kleinH u) * kleinT u) := by ring
      _ = T * kleinH u := by rw [h20]; exact (eq_div_iff hn).mp hd
  have eH : kleinHHom (u * d) d = H := by
    rw [← h20]
    unfold kleinHHom kleinH
    ring
  have eT : kleinTHom (u * d) d = T := by
    rw [← h30]
    unfold kleinTHom kleinT
    ring
  refine ⟨u * d, d, eH, eT, fun e => hΔ ?_⟩
  rw [← eT, ← eH]
  have hs := klein_syzygy (u*d) d
  rw [e, zero_pow (by decide : 5 ≠ 0), mul_zero] at hs
  exact sub_eq_zero.mpr (sub_eq_zero.mp hs).symm

end KleinSwitch

/-!
# Rational descent for a polynomial differential system

Write D = C'. At order n the four equations determine the next coefficients
of C, D, H and T from their coefficients through order n. In particular,
C(0) = 1 makes the term involving the unknown coefficient of a polynomial
P in the product 12 C P' equal to 12 (n+1) times that coefficient.
-/

namespace KleinDescent

open Polynomial

section Coefficients

variable {K : Type*} [Field K]

private lemma product_coeff_mem (S : Subfield K) {n : ℕ} {P Q : K[X]}
    (hP : ∀ i ≤ n, P.coeff i ∈ S) (hQ : ∀ i ≤ n, Q.coeff i ∈ S) :
    (P * Q).coeff n ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem ?_
  rintro ⟨i, j⟩ hij
  have e : i + j = n := by simpa using hij
  exact S.mul_mem (hP i (by omega)) (hQ j (by omega))

variable [CharZero K]

private lemma succ_coeff_mem (S : Subfield K) {n : ℕ} {P : K[X]}
    (h : (derivative P).coeff n ∈ S) : P.coeff (n + 1) ∈ S := by
  rw [coeff_derivative] at h
  have hn : (n : K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hx := S.div_mem h (S.add_mem (natCast_mem S n) S.one_mem)
  rwa [mul_div_cancel_right₀ _ hn] at hx

private lemma succ_coeff_mem_ode (S : Subfield K) {n : ℕ} {C P : K[X]}
    (h0 : C.coeff 0 = 1) (hC : ∀ i ≤ n, C.coeff i ∈ S) (hP : ∀ i ≤ n, P.coeff i ∈ S)
    (h : (12 * (C * derivative P)).coeff n ∈ S) : P.coeff (n + 1) ∈ S := by
  apply succ_coeff_mem S
  rw [coeff_ofNat_mul] at h
  have hh := S.div_mem h (ofNat_mem S 12)
  rw [mul_div_cancel_left₀ _ (by norm_num : (12 : K) ≠ 0), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Finset.sum_range_succ'] at hh
  have hrest : (∑ i ∈ Finset.range n,
      C.coeff (i + 1) * (derivative P).coeff (n - (i + 1))) ∈ S := by
    refine S.sum_mem ?_
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [coeff_derivative]
    exact S.mul_mem (hC (i + 1) (by omega))
      (S.mul_mem (hP (n - (i + 1) + 1) (by omega))
        (S.add_mem (natCast_mem S _) S.one_mem))
  simpa only [Nat.sub_zero, h0, one_mul, add_sub_cancel_left] using S.sub_mem hh hrest

/-- The coefficient recurrence preserves any subfield containing the initial values. -/
theorem coefficients_in_subfield (S : Subfield K) (C H T : K[X])
    (hC : C.eval 0 = 1) (hD : (derivative C).eval 0 ∈ S)
    (hH : H.eval 0 ∈ S) (hT : T.eval 0 ∈ S)
    (eD : 12 * C * derivative (derivative C) - 11 * derivative C ^ 2 = -11 * H)
    (eH : 12 * C * derivative H - 20 * H * derivative C = 20 * T)
    (eT : 12 * C * derivative T - 30 * T * derivative C = 30 * H ^ 2) :
    ∀ n : ℕ, C.coeff n ∈ S ∧ (derivative C).coeff n ∈ S ∧ H.coeff n ∈ S ∧ T.coeff n ∈ S := by
  have c0 : C.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hC]
  have dEq : 12 * (C * derivative (derivative C)) =
      11 * (derivative C * derivative C - H) := by linear_combination eD
  have hEq : 12 * (C * derivative H) =
      20 * (H * derivative C + T) := by linear_combination eH
  have tEq : 12 * (C * derivative T) =
      30 * (T * derivative C + H * H) := by linear_combination eT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [coeff_zero_eq_eval_zero, hC]
      exact ⟨S.one_mem, hD, hH, hT⟩
    | succ n =>
      have c : ∀ i ≤ n, C.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).1
      have d : ∀ i ≤ n, (derivative C).coeff i ∈ S :=
        fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.1
      have h : ∀ i ≤ n, H.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.2.1
      have t : ∀ i ≤ n, T.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.2.2
      refine ⟨succ_coeff_mem S (d n le_rfl), succ_coeff_mem_ode S c0 c d ?_,
        succ_coeff_mem_ode S c0 c h ?_, succ_coeff_mem_ode S c0 c t ?_⟩
      · rw [dEq, coeff_ofNat_mul, coeff_sub]
        exact S.mul_mem (ofNat_mem S 11) (S.sub_mem (product_coeff_mem S d d) (h n le_rfl))
      · rw [hEq, coeff_ofNat_mul, coeff_add]
        exact S.mul_mem (ofNat_mem S 20) (S.add_mem (product_coeff_mem S h d) (t n le_rfl))
      · rw [tEq, coeff_ofNat_mul, coeff_add]
        exact S.mul_mem (ofNat_mem S 30)
          (S.add_mem (product_coeff_mem S t d) (product_coeff_mem S h h))

end Coefficients

theorem exists_rational_polynomials (C H T : Polynomial (AlgebraicClosure ℚ))
    (hC : C.eval 0 = 1)
    (hD : ∃ d : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) d = (derivative C).eval 0)
    (hH : ∃ a : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) a = H.eval 0)
    (hT : ∃ b : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) b = T.eval 0)
    (eD : 12 * C * derivative (derivative C) - 11 * derivative C ^ 2 = -11 * H)
    (eH : 12 * C * derivative H - 20 * H * derivative C = 20 * T)
    (eT : 12 * C * derivative T - 30 * T * derivative C = 30 * H ^ 2) :
    ∃ h t : ℚ[X], h.map (algebraMap ℚ (AlgebraicClosure ℚ)) = H ∧
      t.map (algebraMap ℚ (AlgebraicClosure ℚ)) = T := by
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  have hc := coefficients_in_subfield f.fieldRange C H T hC
    (RingHom.mem_fieldRange.mpr hD) (RingHom.mem_fieldRange.mpr hH)
    (RingHom.mem_fieldRange.mpr hT) eD eH eT
  have hL : H ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_coeff_lifts H).mpr fun n => RingHom.mem_fieldRange.mp (hc n).2.2.1
  have tL : T ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_coeff_lifts T).mpr fun n => RingHom.mem_fieldRange.mp (hc n).2.2.2
  obtain ⟨h, hh⟩ := (Polynomial.mem_lifts H).mp hL
  obtain ⟨t, ht⟩ := (Polynomial.mem_lifts T).mp tL
  exact ⟨h, t, hh, ht⟩

end KleinDescent

namespace KleinSwitch

open Polynomial

variable {K : Type} [Field K] [CharZero K]

private theorem topTerm (a b c d : K) (i j : ℕ) :
    ((C a + C b * X) ^ i * (C c + C d * X) ^ j).coeff (i + j) = b ^ i * d ^ j := by
  have hn : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  have hd : (C c + C d * X).natDegree ≤ 1 := by compute_degree
  rw [coeff_mul_add_eq_of_natDegree_le (df := i) (dg := j)]
  · have en := coeff_pow_of_natDegree_le (m := i) hn
    have ed := coeff_pow_of_natDegree_le (m := j) hd
    rw [mul_one] at en ed
    rw [en, ed]
    simp [coeff_one]
  · simpa using natDegree_pow_le_of_le i hn
  · simpa using natDegree_pow_le_of_le j hd

private theorem topV (a b c d : K) :
    (kleinVHom (C a + C b * X) (C c + C d * X)).coeff 12 = kleinVHom b d := by
  have e (x y : K[X]) : kleinVHom x y = x ^ 11 * y ^ 1 + 11 * (x ^ 6 * y ^ 6) - x ^ 1 * y ^ 11 := by
    unfold kleinVHom
    ring
  rw [e, coeff_sub, coeff_add, coeff_ofNat_mul, show _ = _ from topTerm a b c d 11 1,
    show _ = _ from topTerm a b c d 6 6, show _ = _ from topTerm a b c d 1 11]
  unfold kleinVHom
  ring

private lemma chooseDirection (a c : K) (hv : kleinVHom a c ≠ 0) :
    ∃ b d : K, a * d - b * c = -kleinVHom a c ∧ kleinVHom b d ≠ 0 ∧
      ∃ q : ℚ, dirV a c b d = algebraMap ℚ K q * kleinVHom a c := by
  let p := (a ^ 11 + 66 * a ^ 6 * c ^ 5 - 11 * a * c ^ 10) / 12
  let q := -(11 * a ^ 10 * c + 66 * a ^ 5 * c ^ 6 - c ^ 11) / 12
  let V := kleinVHom (C p + C a * X) (C q + C c * X)
  have hn : V ≠ 0 := by
    intro h
    apply hv
    rw [← topV p a q c]
    change V.coeff 12 = 0
    rw [h, coeff_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, V.eval (m : K) ≠ 0 := by
    by_contra! hh
    have hinf : Set.Infinite ((fun n : ℕ => (n : K)) ⁻¹' {x | V.IsRoot x}) := by
      convert Set.infinite_univ (α := ℕ) using 1
      ext i
      simp only [Set.mem_preimage, Set.mem_setOf_eq, IsRoot, hh, Set.mem_univ]
    exact hinf ((Polynomial.finite_setOfPred_isRoot hn).preimage (Nat.cast_injective.injOn))
  refine ⟨p + a * m, q + c * m, ?_, ?_, 12 * m, ?_⟩
  · unfold p q kleinVHom
    ring
  · simpa only [V, kleinVHom, eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat,
      eval_C, eval_X] using hm
  · rw [map_mul, map_natCast, map_ofNat]
    unfold dirV p q kleinVHom
    ring

private theorem normalised (a b c d : K)
    (hw : a * d - b * c = -kleinVHom a c) (hV : kleinVHom a c ≠ 0)
    (hq : ∃ q : ℚ, dirV a c b d = algebraMap ℚ K q * kleinVHom a c) :
    let n := C a + C b * X
    let z := C c + C d * X
    let v := C (kleinVHom a c)⁻¹ * kleinVHom n z
    let h := kleinHHom n z
    let t := kleinTHom n z
    v.eval 0 = 1 ∧ (∃ q : ℚ, algebraMap ℚ K q = (derivative v).eval 0) ∧
    12 * v * derivative (derivative v) - 11 * derivative v ^ 2 = -11 * h ∧
    12 * v * derivative h - 20 * h * derivative v = 20 * t ∧
    12 * v * derivative t - 30 * t * derivative v = 30 * h ^ 2 := by
  intro n z v h t
  obtain ⟨k, hk⟩ := hq
  have hc : C (kleinVHom a c)⁻¹ * C (kleinVHom a c) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hV, C_1]
  obtain ⟨ev, eh, et⟩ := klein_odes a b c d
  rw [hw, map_neg] at ev eh et
  have dn : derivative n = C b := by simp [n]
  have dz : derivative z = C d := by simp [z]
  refine ⟨?_, ⟨k, ?_⟩, ?_, ?_, ?_⟩
  · have hv0 : (kleinVHom n z).eval 0 = kleinVHom a c := by simp [n, z, kleinVHom]
    rw [show v = _ * kleinVHom n z from rfl, eval_mul, eval_C, hv0, inv_mul_cancel₀ hV]
  · have hv1 : (derivative (kleinVHom n z)).eval 0 = dirV a c b d := by
      rw [derivative_V, dn, dz]
      simp [n, z, dirV]
    unfold v
    rw [derivative_C_mul, eval_mul, eval_C, hv1, hk, mul_left_comm, inv_mul_cancel₀ hV, mul_one]
  · unfold v
    rw [derivative_C_mul, derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ ^ 2 * ev -
      11 * h * (C (kleinVHom a c)⁻¹ * C (kleinVHom a c) + 1) * hc
  · unfold v
    rw [derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ * eh + 20 * t * hc
  · unfold v
    rw [derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ * et + 30 * h ^ 2 * hc

end KleinSwitch

namespace KleinSwitch

open Polynomial

variable {K : Type} [Field K] [CharZero K]

private lemma smoothTop (a b c d : K) (hv : kleinVHom b d ≠ 0) :
    let n := C a + C b * X
    let z := C c + C d * X
    let H := kleinHHom n z
    let T := kleinTHom n z
    4 * ((-1 / 48 : K) * H.coeff 20) ^ 3 + 27 * ((1 / 864 : K) * T.coeff 30) ^ 2 ≠ 0 := by
  intro n z H T
  let V := kleinVHom n z
  have hdH : H.natDegree ≤ 20 := by unfold H kleinHHom n z; compute_degree
  have hdT : T.natDegree ≤ 30 := by unfold T kleinTHom n z; compute_degree
  have hdV : V.natDegree ≤ 12 := by unfold V kleinVHom n z; compute_degree
  have eH : (H ^ 3).coeff 60 = H.coeff 20 ^ 3 := coeff_pow_of_natDegree_le hdH
  have eT : (T ^ 2).coeff 60 = T.coeff 30 ^ 2 := coeff_pow_of_natDegree_le hdT
  have eV : (V ^ 5).coeff 60 = V.coeff 12 ^ 5 := coeff_pow_of_natDegree_le hdV
  have e : H ^ 3 - T ^ 2 = -(1728 * V ^ 5) := by rw [← neg_mul]; exact klein_syzygy n z
  have h : H.coeff 20 ^ 3 - T.coeff 30 ^ 2 = -(1728 * kleinVHom b d ^ 5) := by
    have hc : (H ^ 3 - T ^ 2).coeff 60 = (-(1728 * V ^ 5)).coeff 60 := by rw [e]
    rw [coeff_sub, coeff_neg, coeff_ofNat_mul, eH, eT, eV, show V.coeff 12 = _ from topV a b c d] at hc
    exact hc
  intro h0
  apply mul_ne_zero (by norm_num : (1728 : K) ≠ 0) (pow_ne_zero 5 hv)
  linear_combination h + 27648 * h0

private lemma coprime (a b c d : K) [IsAlgClosed K] (hw : a * d - b * c ≠ 0)
    (P Q : ℚ[X]) (hP : P.map (algebraMap ℚ K) =
      C (-1 / 48) * kleinHHom (C a + C b * X) (C c + C d * X))
    (hQ : Q.map (algebraMap ℚ K) =
      C (1 / 864) * kleinTHom (C a + C b * X) (C c + C d * X)) : IsCoprime P Q := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ K P Q).mpr
  intro x
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, hP, hQ, eval_mul, eval_C, eval_mul, eval_C]
  by_contra! h
  have he := (mul_eq_zero.mp h.1).resolve_left (by norm_num)
  have ht := (mul_eq_zero.mp h.2).resolve_left (by norm_num)
  have hs := congrArg (eval x) (klein_syzygy (C a + C b * X) (C c + C d * X))
  rw [eval_sub, eval_pow, eval_pow, eval_mul, eval_neg, eval_ofNat, eval_pow, he, ht] at hs
  apply kleinH_eval_ne_zero_of_V_eval_zero hw _ he
  rw [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))

end KleinSwitch

open KleinSwitch Polynomial

theorem prove : WilesPencil.H1 := by
  intro A B ha hb hd
  let K := AlgebraicClosure ℚ
  let ι := algebraMap ℚ K
  obtain ⟨a, c, ea, ec, hv⟩ := KleinSwitch.exists_klein_seed (ι A) (ι B)
    ((map_ne_zero_iff ι ι.injective).mpr ha) ((map_ne_zero_iff ι ι.injective).mpr hb)
    (by simpa only [map_add, map_mul, map_pow, map_ofNat] using (map_ne_zero_iff ι ι.injective).mpr hd)
  obtain ⟨b, d, hw, htop, hq⟩ := chooseDirection a c hv
  obtain ⟨hv0, hder, ev, eh, et⟩ := normalised a b c d hw hv hq
  let n := C a + C b * X
  let z := C c + C d * X
  let H := kleinHHom n z
  let T := kleinTHom n z
  have hH : H.eval 0 = -48 * ι A := by
    simpa [H, kleinHHom, n, z] using ea
  have hT : T.eval 0 = 864 * ι B := by
    simpa [T, kleinTHom, n, z] using ec
  obtain ⟨p, q, hp, hq'⟩ := KleinDescent.exists_rational_polynomials
    (C (kleinVHom a c)⁻¹ * kleinVHom n z) H T hv0 hder
    ⟨-48 * A, by rw [hH, map_mul, map_neg, map_ofNat]⟩
    ⟨864 * B, by rw [hT, map_mul, map_ofNat]⟩ ev eh et
  let P := C (-1 / 48 : ℚ) * p
  let Q := C (1 / 864 : ℚ) * q
  change p.map ι = H at hp
  change q.map ι = T at hq'
  have hP : P.map ι = C (-1 / 48) * H := by
    simp only [P, Polynomial.map_mul, map_C, map_div₀, map_neg, map_one, map_ofNat, hp]
  have hQ : Q.map ι = C (1 / 864) * T := by
    simp only [Q, Polynomial.map_mul, map_C, map_div₀, map_one, map_ofNat, hq']
  have hn : a * d - b * c ≠ 0 := by rw [hw]; exact neg_ne_zero.mpr hv
  refine ⟨P, Q, ?_, ?_, KleinSwitch.coprime a b c d hn P Q hP hQ, ?_, ?_, ?_, a, b, c, d, hn, hP, hQ⟩
  · apply ι.injective
    rw [← eval₂_at_apply, ← eval_map, hP, map_zero, eval_mul, eval_C, hH]
    ring
  · apply ι.injective
    rw [← eval₂_at_apply, ← eval_map, hQ, map_zero, eval_mul, eval_C, hT]
    ring
  · rw [← natDegree_map_eq_of_injective ι.injective (p := P), hP]
    unfold H kleinHHom n z
    compute_degree
  · rw [← natDegree_map_eq_of_injective ι.injective (p := Q), hQ]
    unfold T kleinTHom n z
    compute_degree
  · intro e
    have h := congrArg ι e
    rw [map_add, map_mul, map_ofNat, map_pow, map_mul, map_ofNat, map_pow, map_zero,
      ← coeff_map, ← coeff_map, hP, hQ, coeff_C_mul, coeff_C_mul] at h
    exact smoothTop a b c d htop h

end WilesConstruction

namespace WilesInvert

-- Klein forms adapted from Fermat's Last Theorem in Lean 4, copyright 2026
-- Anthropic, PBC. Apache-2.0. The family is written in homogeneous coordinates.

/-!
# Inverting the pencil

An invertible matrix gives two linear polynomials whose ratio can be
made the transcendental generator. Their common scale appears to powers
twenty and thirty in the two forms, so its tenth power is a twist factor.
-/

open Polynomial

private theorem parameter {K : Type} [Field K] (a b c d : K) (h : a * d - b * c ≠ 0) :
    let ι := algebraMap K (RatFunc K)
    ∃ r : RatFunc K, ι c + ι d * r ≠ 0 ∧ ι a + ι b * r = RatFunc.X * (ι c + ι d * r) := by
  intro ι
  let u := (RatFunc.X : RatFunc K)
  have hden : ι b - u * ι d ≠ 0 := by
    intro hz
    have he : C b - X * C d = (0 : K[X]) := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      rw [map_sub, map_mul, map_zero]
      exact hz
    have hb := congrArg (fun f : K[X] => f.coeff 0) he
    have hd := congrArg (fun f : K[X] => f.coeff 1) he
    simp at hb hd
    exact h (by rw [hb, hd]; ring)
  let r := (u * ι c - ι a) / (ι b - u * ι d)
  refine ⟨r, ?_, ?_⟩
  · intro hy
    apply h
    apply ι.injective
    rw [map_sub, map_mul, map_mul, map_zero]
    have hr : r * (ι b - u * ι d) = u * ι c - ι a := div_mul_cancel₀ _ hden
    linear_combination ι d * hr - (ι b - u * ι d) * hy
  · change ι a + ι b * r = u * (ι c + ι d * r)
    unfold r
    field_simp
    ring

private lemma h_scale {K : Type} [Field K] [CharZero K] (u y : K) :
    (-1 / 48 : K) * ((u * y) ^ 20 - 228 * (u * y) ^ 15 * y ^ 5 +
      494 * (u * y) ^ 10 * y ^ 10 + 228 * (u * y) ^ 5 * y ^ 15 + y ^ 20) =
      (y ^ 10) ^ 2 * (-(u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1) / 48) := by
  ring

private lemma t_scale {K : Type} [Field K] [CharZero K] (u y : K) :
    (1 / 864 : K) * ((u * y) ^ 30 + 522 * (u * y) ^ 25 * y ^ 5 -
      10005 * (u * y) ^ 20 * y ^ 10 - 10005 * (u * y) ^ 10 * y ^ 20 -
      522 * (u * y) ^ 5 * y ^ 25 + y ^ 30) =
      (y ^ 10) ^ 3 * ((u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 -
        10005 * u ^ 10 - 522 * u ^ 5 + 1) / 864) := by
  ring

theorem prove : WilesPencil.H2 := by
  intro a b hp
  obtain ⟨α, β, γ, δ, hd, ha, hb⟩ := hp
  let K := AlgebraicClosure ℚ
  let ι := algebraMap K (RatFunc K)
  obtain ⟨r, hy, hn⟩ := parameter α β γ δ hd
  refine ⟨r, (ι γ + ι δ * r) ^ 10, pow_ne_zero _ hy, ?_, ?_⟩
  · have h := congrArg (aeval r) ha
    simp only [aeval_map_algebraMap, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C,
      aeval_X, map_div₀, map_neg, map_one, hn] at h
    exact h.trans (h_scale RatFunc.X (ι γ + ι δ * r))
  · have h := congrArg (aeval r) hb
    simp only [aeval_map_algebraMap, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C,
      aeval_X, map_div₀, map_neg, map_one, hn] at h
    exact h.trans (t_scale RatFunc.X (ι γ + ι δ * r))

end WilesInvert

-- The two Klein forms follow Fermat's Last Theorem in Lean 4, copyright
-- 2026 Anthropic, PBC. Apache-2.0.

/-!
# Comparing the representations on a rational pencil

Use polynomial sections on the smooth locus. Having a basis on every
smooth fibre means that each Galois element acts by one of finitely many
matrices. The entries are constant by interpolation of the coordinates of
linear combinations of the two sections.
-/

namespace WilesTransport

open Polynomial WeierstrassCurve
open scoped Classical

/-- Equivariance of the change from an integral to a short model. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a b : ℚ), a = -27 * (W.c₄ : ℚ) → b = -54 * (W.c₆ : ℚ) →
    let K := AlgebraicClosure ℚ
    let V : WeierstrassCurve ℚ := ⟨0,0,0,a,b⟩
    let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
    let U := AddSubgroup.torsionBy (V.baseChange K).toAffine.Point 5
    ∃ e : T ≃+ U, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T),
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔
      Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val

/-- Independent polynomial sections from the Klein forms. -/
def H2 : Prop :=
  ∀ a b : ℚ[X],
    (let K := AlgebraicClosure ℚ
     ∃ α β γ δ : K, α * δ - β * γ ≠ 0 ∧
       let n := C α + C β * X
       let d := C γ + C δ * X
       let H := n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20
       let T := n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
         10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30
       a.map (algebraMap ℚ K) = C (-1 / 48) * H ∧ b.map (algebraMap ℚ K) = C (1 / 864) * T) →
    let K := AlgebraicClosure ℚ
    ∃ x y z w : K[X], ∀ t : ℚ, 4 * a.eval t ^ 3 + 27 * b.eval t ^ 2 ≠ 0 →
      let E : WeierstrassCurve ℚ := ⟨0,0,0,a.eval t,b.eval t⟩
      let V := (E.baseChange K).toAffine
      let u := algebraMap ℚ K t
      ∃ (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),
        (5 : ℕ) • Affine.Point.some _ _ h = 0 ∧ (5 : ℕ) • Affine.Point.some _ _ k = 0 ∧
          ∀ n : ℕ, n • Affine.Point.some _ _ h ≠ Affine.Point.some _ _ k

/-- A pair of independent points generates the entire five-torsion. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (E : WeierstrassCurve K)
    (P Q : E.toAffine.Point), P ≠ 0 → (5 : ℕ) • P = 0 → (5 : ℕ) • Q = 0 →
      (∀ n : ℕ, n • P ≠ Q) →
      let T := AddSubgroup.torsionBy E.toAffine.Point 5
      ∃ e : (ZMod 5 × ZMod 5) ≃+ T, (e (1,0)).val = P ∧ (e (0,1)).val = Q

/-- Constancy of Galois matrices for a polynomial frame over a rational base. -/
def H4 : Prop :=
  ∀ a b : ℚ[X],
    let K := AlgebraicClosure ℚ
    ∀ (x y z w : K[X]) (S : Set ℚ), S.Infinite →
      let E := fun t : ℚ => (⟨0,0,0,a.eval t,b.eval t⟩ : WeierstrassCurve ℚ)
      let T := fun t : ℚ => AddSubgroup.torsionBy ((E t).baseChange K).toAffine.Point 5
      (∀ t ∈ S, let V := ((E t).baseChange K).toAffine
                let u := algebraMap ℚ K t
                ∃ (e : (ZMod 5 × ZMod 5) ≃+ T t)
                  (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),
                  (e (1,0)).val = Affine.Point.some _ _ h ∧
                  (e (0,1)).val = Affine.Point.some _ _ k) →
      ∀ s ∈ S, ∀ t ∈ S, ∃ f : T s ≃+ T t, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T s),
        Affine.Point.map (W' := (E s).toAffine) σ.toAlgHom P.val = Q.val →
        Affine.Point.map (W' := (E t).toAffine) σ.toAlgHom (f P).val = (f Q).val

theorem combine : H1 → H2 → H3 → H4 →
    WilesPencil.H3 := by
  intro transfer sections basis rigid a b W V t hW hV ha hb ha' hb' pencil
  have haV : a.eval t = -27 * (V.c₄ : ℚ) := by
    rw [WeierstrassCurve.baseChange,map_c₄] at ha'
    exact ha'
  have hbV : b.eval t = -54 * (V.c₆ : ℚ) := by
    rw [WeierstrassCurve.baseChange,map_c₆] at hb'
    exact hb'
  let S : Set ℚ := {s | 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 ≠ 0}
  have smooth (U : WeierstrassCurve ℤ) (s : ℚ) (hU : U.Δ ≠ 0)
      (he : a.eval s = -27 * (U.c₄ : ℚ)) (hf : b.eval s = -54 * (U.c₆ : ℚ)) : s ∈ S := by
    have hr : 1728 * (U.Δ : ℚ) = (U.c₄ : ℚ) ^ 3 - (U.c₆ : ℚ) ^ 2 := by
      exact_mod_cast U.c_relation
    have e : 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 = -78732 * 1728 * (U.Δ : ℚ) := by
      rw [he,hf]
      linear_combination 78732 * hr
    change 4 * a.eval s ^ 3 + 27 * b.eval s ^ 2 ≠ 0
    rw [e]
    exact mul_ne_zero (by norm_num : (-78732 : ℚ) * 1728 ≠ 0) (Int.cast_ne_zero.mpr hU)
  have h0 := smooth W 0 hW ha hb
  have ht := smooth V t hV haV hbV
  have hinf : S.Infinite := by
    let d := 4 * a ^ 3 + 27 * b ^ 2
    have hd : d ≠ 0 := by
      intro e
      apply h0
      simpa only [d, eval_add, eval_mul, eval_pow, eval_ofNat, eval_zero]
        using congrArg (fun q : ℚ[X] => q.eval 0) e
    exact (finite_setOfPred_isRoot hd).infinite_compl.mono (by
      intro s hs
      change d.eval s ≠ 0 at hs
      simpa only [S, Set.mem_setOf_eq, d, eval_add, eval_mul, eval_pow, eval_ofNat] using hs)
  obtain ⟨x,y,z,w,hxy⟩ := sections a b pencil
  obtain ⟨g,hg⟩ := rigid a b x y z w S hinf (by
    intro s hs
    obtain ⟨h,k,hu,hv,hind⟩ := hxy s hs
    obtain ⟨e,he,he'⟩ := basis _ _ _ _ (Affine.Point.some_ne_zero h) hu hv hind
    exact ⟨e,h,k,he,he'⟩) 0 h0 t ht
  obtain ⟨f,hf⟩ := transfer W _ _ ha hb
  obtain ⟨e,he⟩ := transfer V _ _ haV hbV
  refine ⟨(f.trans g).trans e.symm, ?_⟩
  intro σ P Q h
  apply (he σ _ _).mpr
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact hg σ _ _ ((hf σ P Q).mp h)

end WilesTransport

namespace WilesShort

-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to the explicit change of coordinates below.

namespace ShortTransfer

open WeierstrassCurve
open scoped Classical

section
variable {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K)

private def shortModel : WeierstrassCurve K := ⟨0, 0, 0, -27 * W.c₄, -54 * W.c₆⟩
private def sx (x : K) := 36 * x + 3 * W.b₂
private def sy (x y : K) := 108 * (2 * y + W.a₁ * x + W.a₃)

private lemma sx_inj : Function.Injective (sx W) := by
  intro x y h
  apply mul_left_cancel₀ (by norm_num : (36 : K) ≠ 0)
  unfold sx at h
  linear_combination h

private lemma sy_inj (x : K) : Function.Injective (sy W x) := by
  intro y z h
  apply mul_left_cancel₀ (by norm_num : (216 : K) ≠ 0)
  unfold sy at h
  linear_combination h

private lemma eval_pt (x y : K) :
    (shortModel W).toAffine.polynomial.evalEval (sx W x) (sy W x y) =
      46656 * W.toAffine.polynomial.evalEval x y := by
  simp only [Affine.evalEval_polynomial, shortModel, toAffine, sx, sy, c₄, c₆, b₂, b₄, b₆]
  ring

private lemma eval_x (x y : K) :
    (shortModel W).toAffine.polynomialX.evalEval (sx W x) (sy W x y) =
      1296 * W.toAffine.polynomialX.evalEval x y -
        648 * W.a₁ * W.toAffine.polynomialY.evalEval x y := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, shortModel,
    toAffine, sx, sy, c₄, b₂, b₄]
  ring

private lemma eval_y (x y : K) :
    (shortModel W).toAffine.polynomialY.evalEval (sx W x) (sy W x y) =
      216 * W.toAffine.polynomialY.evalEval x y := by
  simp only [Affine.evalEval_polynomialY, shortModel, toAffine, sx, sy]
  ring

private lemma nonsingular (x y : K) :
    (shortModel W).toAffine.Nonsingular (sx W x) (sy W x y) ↔ W.toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, Affine.Nonsingular, Affine.Equation, Affine.Equation, eval_pt,
    eval_x, eval_y]
  by_cases hy : W.toAffine.polynomialY.evalEval x y = 0 <;> norm_num [hy, mul_eq_zero]

private lemma neg_y (x y : K) :
    (shortModel W).toAffine.negY (sx W x) (sy W x y) = sy W x (W.toAffine.negY x y) := by
  simp only [Affine.negY, shortModel, toAffine, sx, sy]
  ring

private lemma add_x (x₁ x₂ m : K) :
    (shortModel W).toAffine.addX (sx W x₁) (sx W x₂) (6 * m + 3 * W.a₁) =
      sx W (W.toAffine.addX x₁ x₂ m) := by
  simp only [Affine.addX, shortModel, toAffine, sx, b₂]
  ring

private lemma add_y (x₁ x₂ y₁ m : K) :
    (shortModel W).toAffine.addY (sx W x₁) (sx W x₂) (sy W x₁ y₁) (6 * m + 3 * W.a₁) =
      sy W (W.toAffine.addX x₁ x₂ m) (W.toAffine.addY x₁ x₂ y₁ m) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, shortModel, toAffine,
    sx, sy, b₂]
  ring

variable [DecidableEq K]

private lemma slope_pt {x₁ x₂ y₁ y₂ : K} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (shortModel W).toAffine.slope (sx W x₁) (sx W x₂) (sy W x₁ y₁) (sy W x₂ y₂) =
      6 * W.toAffine.slope x₁ x₂ y₁ y₂ + 3 * W.a₁ := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : sy W x₁ y₁ ≠ (shortModel W).toAffine.negY (sx W x₁) (sy W x₁ y₁) := by
      rw [neg_y]
      exact fun h => hy (sy_inj W x₁ h)
    have hB : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [Affine.evalEval_polynomialY]
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy,
      eval_x, eval_y]
    field_simp [hB] <;> ring
  · have hx' : sx W x₁ ≠ sx W x₂ := fun h => hx (sx_inj W h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hden : sx W x₁ - sx W x₂ = 36 * (x₁ - x₂) := by unfold sx; ring
    rw [hden]
    unfold sy
    field_simp [hd] <;> ring

private noncomputable def pointFun : W.toAffine.Point → (shortModel W).toAffine.Point
  | 0 => 0
  | .some x y h => .some (sx W x) (sy W x y) ((nonsingular W x y).mpr h)

private noncomputable def pointMap : W.toAffine.Point →+ (shortModel W).toAffine.Point where
  toFun := pointFun W
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, rfl⟩
        rw [Affine.Point.add_of_Y_eq rfl rfl]
        simp only [pointFun]
        exact (Affine.Point.add_of_Y_eq rfl (neg_y W x₁ y₂).symm).symm
      · have hxy' : ¬(sx W x₁ = sx W x₂ ∧ sy W x₁ y₁ =
            (shortModel W).toAffine.negY (sx W x₂) (sy W x₂ y₂)) := by
          rintro ⟨hx, hy⟩
          obtain rfl := sx_inj W hx
          rw [neg_y] at hy
          exact hxy ⟨rfl, sy_inj W x₁ hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq,
          slope_pt W h₁.1 h₂.1 hxy, add_x, add_y]
        exact ⟨rfl, rfl⟩

private lemma point_bijective : Function.Bijective (pointMap W) := by
  change Function.Bijective (pointFun W)
  constructor
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) he
    · rfl
    · cases he
    · cases he
    · simp only [pointFun, Affine.Point.some.injEq] at he
      have hx := sx_inj W he.1
      subst x'
      rw [Affine.Point.some.injEq]
      exact ⟨rfl, sy_inj W x he.2⟩
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨0, rfl⟩
    · let x := (X - 3 * W.b₂) / 36
      let y := (Y / 108 - W.a₁ * x - W.a₃) / 2
      have hx : sx W x = X := by unfold sx x; ring
      have hy : sy W x y = Y := by unfold sy y; ring
      have hxy := (nonsingular W x y).mp (by rw [hx, hy]; exact h)
      refine ⟨.some x y hxy, ?_⟩
      simp only [pointFun, Affine.Point.some.injEq]
      exact ⟨hx, hy⟩

private lemma point_description (V : WeierstrassCurve K) (hV : V = shortModel W) :
    ∃ e : W.toAffine.Point ≃+ V.toAffine.Point,
      ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
        ∃ h' : V.toAffine.Nonsingular (sx W x) (sy W x y),
          e (.some x y h) = .some (sx W x) (sy W x y) h' := by
  subst V
  exact ⟨AddEquiv.ofBijective (pointMap W) (point_bijective W),
    fun x y h => ⟨(nonsingular W x y).mpr h, rfl⟩⟩

end

private def fiveEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddSubgroup.torsionBy G 5 ≃+ AddSubgroup.torsionBy H 5 where
  toFun P := ⟨e P.val, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr (by
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp P.property, map_zero])⟩
  invFun Q := ⟨e.symm Q.val, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr (by
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp Q.property, map_zero])⟩
  left_inv P := Subtype.ext (e.symm_apply_apply P.val)
  right_inv Q := Subtype.ext (e.apply_symm_apply Q.val)
  map_add' P Q := Subtype.ext (map_add e P.val Q.val)

theorem short_iso (W : WeierstrassCurve ℤ) (a b : ℚ) (ha : a = -27 * (W.c₄ : ℚ))
    (hb : b = -54 * (W.c₆ : ℚ)) :
    let K := AlgebraicClosure ℚ
    let V : WeierstrassCurve ℚ := ⟨0, 0, 0, a, b⟩
    let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
    let U := AddSubgroup.torsionBy (V.baseChange K).toAffine.Point 5
    ∃ e : T ≃+ U, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T),
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔
        Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val := by
  let K := AlgebraicClosure ℚ
  let V : WeierstrassCurve ℚ := ⟨0, 0, 0, a, b⟩
  have hv : V.baseChange K = shortModel (W.baseChange K) := by
    ext <;> norm_num [V, shortModel, WeierstrassCurve.baseChange, ha, hb] <;> ring
  obtain ⟨e, he⟩ := point_description (W.baseChange K) (V.baseChange K) hv
  have commute (σ : K ≃ₐ[ℚ] K) (P : (W.baseChange K).toAffine.Point) :
      e (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P) =
        Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P) := by
    cases P with
    | zero => simp [← Affine.Point.zero_def]
    | some x y h =>
      have h' : (W.baseChange K).toAffine.Nonsingular (σ.toAlgHom x) (σ.toAlgHom y) :=
        (W.toAffine.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h
      obtain ⟨_, e₁⟩ := he x y h
      obtain ⟨_, e₂⟩ := he _ _ h'
      rw [Affine.Point.map_some, e₂, e₁, Affine.Point.map_some, Affine.Point.some.injEq]
      simp [sx, sy, WeierstrassCurve.baseChange, map_ofNat]
  refine ⟨fiveEquiv e, ?_⟩
  intro σ P Q
  change Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val ↔
    Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P.val) = e Q.val
  rw [← commute, e.injective.eq_iff]

end ShortTransfer

theorem prove : WilesTransport.H1 := by
  exact ShortTransfer.short_iso

end WilesShort

namespace WilesSections

/-!
# Separation of a Klein section and its rotation

The section formulas and the strategy of separating the first two multiples
are adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic,
PBC, licensed under Apache 2.0. We compute the tangent as a polynomial and
relate both differences of abscissae by one identity modulo ζ⁵ − 1.
-/

namespace KleinFive

open WeierstrassCurve WeierstrassCurve.Affine

section Forms

variable {R : Type*} [CommRing R]

def kleinV (u : R) : R := u * (u ^ 10 + 11 * u ^ 5 - 1)

def kleinH (u : R) : R := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1

def kleinT (u : R) : R :=
  u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1

end Forms

variable {K : Type*} [Field K]

def kleinX (u : K) : K :=
  (u ^ 10 + 12 * u ^ 8 - 12 * u ^ 7 + 24 * u ^ 6 + 30 * u ^ 5 + 60 * u ^ 4 + 36 * u ^ 3
    + 24 * u ^ 2 + 12 * u + 1) / 12

def kleinY (u : K) : K :=
  (u ^ 13 + u ^ 12 + 4 * u ^ 11 + 5 * u ^ 9 + 6 * u ^ 8 + 21 * u ^ 7 + 29 * u ^ 6 + 25 * u ^ 5
    + 15 * u ^ 4 + 9 * u ^ 3 + 4 * u ^ 2 + u) / 2

private def tangent5 (u : K) : K :=
  (u ^ 5 - 2 * u ^ 4 + 6 * u ^ 3 + 2 * u ^ 2 + 4 * u + 1) / 2

private def secondX (u : K) : K := tangent5 u ^ 2 - 2 * kleinX u

variable [CharZero K]

private lemma tangent_eq (u : K) :
    3 * kleinX u ^ 2 + (-kleinH u / 48) = tangent5 u * (2 * kleinY u) := by
  unfold kleinX kleinY kleinH tangent5
  ring

private lemma cusp {a z : K} (ha : a ^ 5 = 1) (hz : IsPrimitiveRoot z 5) :
    kleinV (a * (1 + z)) = 0 := by
  have hΦ := hz.geom_sum_eq_zero (by decide : 1 < 5)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hΦ
  have he : (1 + z) ^ 10 + 11 * (1 + z) ^ 5 - 1 = 0 := by
    linear_combination (z ^ 2 + 3 * z + 1) * (z ^ 4 + 6 * z ^ 3 + 16 * z ^ 2 + 21 * z + 11) * hΦ
  have h10 : a ^ 10 = 1 := by rw [show 10 = 5 * 2 by decide, pow_mul, ha, one_pow]
  unfold kleinV
  rw [mul_pow, h10, one_mul, mul_pow, ha, one_mul, he, mul_zero]

set_option maxHeartbeats 1800000 in
private lemma differences (ζ u : K) (hz : ζ ^ 5 = 1) :
    (kleinX (ζ * u) - kleinX u) * ((u - (1 + ζ)) * (u - (1 + ζ ^ 2))) =
      (kleinX (ζ * u) - secondX u) * ((ζ ^ 3 - 1) * (u - ζ * (1 + ζ ^ 2))) := by
  have p (i : ℕ) := pow_eq_pow_mod i hz
  unfold secondX tangent5 kleinX
  ring_nf
  simp only [p 16, p 14, p 13, p 12, p 11, p 10, p 9, p 8, p 7, p 6, p 5,
    Nat.reduceMod, pow_zero, pow_one]
  ring

private lemma separation (ζ u : K) (hz : IsPrimitiveRoot ζ 5) (hu : kleinV u ≠ 0) :
    kleinX u ≠ kleinX (ζ * u) ∧ secondX u ≠ kleinX (ζ * u) := by
  have hv : kleinV u = (u ^ 2 + u - 1) * (kleinX u - secondX u) := by
    unfold secondX tangent5 kleinV kleinX
    ring
  have hd : kleinX u ≠ secondX u := by
    intro he
    exact hu (by rw [hv, he, sub_self, mul_zero])
  have hf (a z : K) (ha : a ^ 5 = 1) (h : IsPrimitiveRoot z 5) : u - a * (1 + z) ≠ 0 := by
    intro he
    exact hu (by rw [sub_eq_zero.mp he, cusp ha h])
  have hz2 := hz.pow_of_coprime 2 (by decide)
  have hA : (u - (1 + ζ)) * (u - (1 + ζ ^ 2)) ≠ 0 := by
    simpa only [one_mul] using mul_ne_zero (hf 1 ζ (one_pow _) hz) (hf 1 _ (one_pow _) hz2)
  have hB := mul_ne_zero (sub_ne_zero.mpr (show ζ ^ 3 ≠ 1 from
    hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))) (hf ζ _ hz.pow_eq_one hz2)
  have eq := differences ζ u hz.pow_eq_one
  constructor
  · intro he
    rw [← he, sub_self, zero_mul] at eq
    exact mul_ne_zero (sub_ne_zero.mpr hd) hB eq.symm
  · intro he
    rw [← he, sub_self, zero_mul] at eq
    exact mul_ne_zero (sub_ne_zero.mpr hd.symm) hA eq

private lemma avoid_five {G : Type*} [AddCommGroup G] {P Q : G}
    (h5 : (5 : ℕ) • P = 0) (h0 : Q ≠ 0)
    (h1 : P ≠ Q) (hn1 : -P ≠ Q) (h2 : P + P ≠ Q) (hn2 : -(P + P) ≠ Q) :
    ∀ n : ℕ, n • P ≠ Q := by
  intro n
  rw [nsmul_eq_mod_nsmul n h5]
  have hlt := Nat.mod_lt n (by decide : 0 < 5)
  generalize n % 5 = m at hlt ⊢
  interval_cases m
  · rw [zero_smul]
    exact h0.symm
  · rwa [one_smul]
  · rwa [two_smul]
  · have ht : (3 : ℕ) • P = -(P + P) := by
      rw [eq_neg_iff_add_eq_zero, ← two_smul ℕ, ← add_smul]
      exact h5
    rwa [ht]
  · have ht : (4 : ℕ) • P = -P := by
      rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]
      exact h5
    rwa [ht]

variable [DecidableEq K]

theorem rotation (ζ u d : K) (hz : IsPrimitiveRoot ζ 5) (hu : kleinV u ≠ 0) (hd : d ≠ 0)
    (E : WeierstrassCurve K) (hE : E = ⟨0, 0, 0, d ^ 20 * (-kleinH u / 48), d ^ 30 * (kleinT u / 864)⟩)
    (h : E.toAffine.Nonsingular (d ^ 10 * kleinX u) (d ^ 15 * kleinY u))
    (h' : E.toAffine.Nonsingular (d ^ 10 * kleinX (ζ * u)) (d ^ 15 * kleinY (ζ * u)))
    (h5 : (5 : ℕ) • Point.some _ _ h = 0) :
    ∀ n : ℕ, n • Point.some _ _ h ≠ Point.some _ _ h' := by
  obtain ⟨h1, h2⟩ := separation ζ u hz hu
  have hy : d ^ 15 * kleinY u ≠ E.toAffine.negY (d ^ 10 * kleinX u) (d ^ 15 * kleinY u) := by
    intro he
    let P := Point.some _ _ h
    have ht : P + P = 0 := Point.add_self_of_Y_eq he
    change (5 : ℕ) • P = 0 at h5
    apply Point.some_ne_zero h
    calc
      P = (5 : ℕ) • P - (P + P) - (P + P) := by abel
      _ = 0 := by rw [h5, ht, sub_zero, sub_zero]
  have hs : E.toAffine.slope (d ^ 10 * kleinX u) (d ^ 10 * kleinX u)
      (d ^ 15 * kleinY u) (d ^ 15 * kleinY u) = d ^ 5 * tangent5 u := by
    rw [slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    simp only [negY, hE, WeierstrassCurve.toAffine]
    linear_combination d ^ 20 * tangent_eq u
  have hx : E.toAffine.addX (d ^ 10 * kleinX u) (d ^ 10 * kleinX u)
      (E.toAffine.slope (d ^ 10 * kleinX u) (d ^ 10 * kleinX u)
        (d ^ 15 * kleinY u) (d ^ 15 * kleinY u)) ≠ d ^ 10 * kleinX (ζ * u) := by
    rw [hs]
    have he : E.toAffine.addX (d ^ 10 * kleinX u) (d ^ 10 * kleinX u) (d ^ 5 * tangent5 u) =
        d ^ 10 * secondX u := by
      simp only [addX, hE, WeierstrassCurve.toAffine, secondX]
      ring
    rw [he]
    exact fun e => h2 (mul_left_cancel₀ (pow_ne_zero _ hd) e)
  refine avoid_five h5 (Point.some_ne_zero h') ?_ ?_ ?_ ?_
  · exact fun e => h1 (mul_left_cancel₀ (pow_ne_zero _ hd) (Point.some.inj e).1)
  · rw [Point.neg_some]
    exact fun e => h1 (mul_left_cancel₀ (pow_ne_zero _ hd) (Point.some.inj e).1)
  · rw [Point.add_self_of_Y_ne hy]
    exact fun e => hx (Point.some.inj e).1
  · rw [Point.add_self_of_Y_ne hy, Point.neg_some]
    exact fun e => hx (Point.some.inj e).1


/- The second tangent is polynomial as well. The two tangent identities
give a direct certificate for 4P = -P, even at exceptional parameters. -/

private def secondY (u : K) : K := -(tangent5 u * (secondX u - kleinX u) + kleinY u)

private def tangentNext (u : K) : K :=
  (-u ^ 5 + 4 * u ^ 4 - 2 * u ^ 3 + 6 * u ^ 2 + 2 * u + 1) / 2

private lemma on_curve (u : K) : kleinY u ^ 2 =
    kleinX u ^ 3 + (-kleinH u / 48) * kleinX u + kleinT u / 864 := by
  unfold kleinX kleinY kleinH kleinT
  ring

private lemma second_tangent (u : K) : 3 * secondX u ^ 2 + (-kleinH u / 48) =
    tangentNext u * (2 * secondY u) := by
  unfold secondY secondX kleinX kleinY kleinH tangentNext tangent5
  ring

private lemma second_double (u : K) :
    tangentNext u ^ 2 - 2 * secondX u = kleinX u ∧
    -(tangentNext u * (kleinX u - secondX u) + secondY u) = -kleinY u := by
  unfold secondY secondX kleinX kleinY tangentNext tangent5
  constructor <;> ring

private lemma doubling {A B x y : K} {E : WeierstrassCurve K}
    (he : E = ⟨0,0,0,A,B⟩) (h : E.toAffine.Nonsingular x y) (m z w : K)
    (hs : 3 * x ^ 2 + A = m * (2*y)) (hz : m ^ 2 - 2 * x = z)
    (hw : -(m * (z - x) + y) = w) :
    ∃ h' : E.toAffine.Nonsingular z w,
      Point.some _ _ h + Point.some _ _ h = Point.some _ _ h' := by
  subst E
  let V : Affine K := ⟨0,0,0,A,B⟩
  have hy : y ≠ V.negY x y := by
    intro e
    have nh := ((Affine.nonsingular_iff ..).mp h).2.resolve_right (not_not.mpr e)
    apply nh
    simp only [V,negY] at e
    simp only [WeierstrassCurve.toAffine]
    linear_combination -hs - m * e
  have hm : V.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy)]
    simp only [V,negY]
    linear_combination hs
  have hx : V.addX x x (V.slope x x y y) = z := by
    rw [hm]
    simp only [V,addX]
    linear_combination hz
  have hy' : V.addY x x y (V.slope x x y y) = w := by
    rw [addY,negAddY,hx,hm]
    simpa [negY,V] using hw
  have hk : ¬ (x = x ∧ y = V.negY x y) := fun k => hy k.2
  have h' : V.Nonsingular z w := by
    rw [← hx,← hy']
    exact nonsingular_add h h hk
  refine ⟨h',?_⟩
  rw [Point.add_self_of_Y_ne hy,Point.some.injEq]
  exact ⟨hx,hy'⟩

private lemma section_five {E : WeierstrassCurve K} (u d : K)
    (he : E = ⟨0,0,0,d^20 * (-kleinH u / 48),d^30 * (kleinT u / 864)⟩) (hd : E.Δ ≠ 0) :
    ∃ h : E.toAffine.Nonsingular (d^10 * kleinX u) (d^15 * kleinY u),
      (5 : ℕ) • Point.some _ _ h = 0 := by
  have h : E.toAffine.Nonsingular (d^10 * kleinX u) (d^15 * kleinY u) := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [he,equation_iff]
    simp only [WeierstrassCurve.toAffine]
    linear_combination d ^ 30 * on_curve u
  obtain ⟨h₂, e₂⟩ := doubling he h (d^5 * tangent5 u) (d^10 * secondX u) (d^15 * secondY u)
    (by linear_combination d^20 * tangent_eq u)
    (by unfold secondX; ring) (by unfold secondY; ring)
  obtain ⟨h₄, e₄⟩ := doubling he h₂ (d^5 * tangentNext u) (d^10 * kleinX u) (-(d^15 * kleinY u))
    (by linear_combination d^20 * second_tangent u)
    (by linear_combination d^10 * (second_double u).1)
    (by linear_combination d^15 * (second_double u).2)
  refine ⟨h,?_⟩
  let P := Point.some _ _ h
  have hv : -(d^15 * kleinY u) = E.toAffine.negY (d^10 * kleinX u) (d^15 * kleinY u) := by
    simp [he,negY]
  calc
    (5 : ℕ) • P = ((P + P) + (P + P)) + P := by abel
    _ = 0 := by
      unfold P
      rw [e₂,e₄]
      exact Point.add_of_Y_eq rfl hv

private lemma rotated_five (E : WeierstrassCurve K) (ζ u d : K)
    (hz : IsPrimitiveRoot ζ 5) (hu : kleinV u ≠ 0) (hd : d ≠ 0)
    (he : E = ⟨0,0,0,d^20 * (-kleinH u / 48),d^30 * (kleinT u / 864)⟩) (hΔ : E.Δ ≠ 0) :
    ∃ (h : E.toAffine.Nonsingular (d^10 * kleinX u) (d^15 * kleinY u))
      (k : E.toAffine.Nonsingular (d^10 * kleinX (ζ*u)) (d^15 * kleinY (ζ*u))),
        (5 : ℕ) • Point.some _ _ h = 0 ∧ (5 : ℕ) • Point.some _ _ k = 0 ∧
          ∀ n : ℕ, n • Point.some _ _ h ≠ Point.some _ _ k := by
  have hp (n : ℕ) (hn : 5 ∣ n) : (ζ * u) ^ n = u ^ n := by
    rw [mul_pow,(hz.pow_eq_one_iff_dvd n).mpr hn,one_mul]
  have hh : kleinH (ζ * u) = kleinH u := by
    unfold kleinH
    rw [hp 20 (by decide),hp 15 (by decide),hp 10 (by decide),hp 5 (by decide)]
  have ht : kleinT (ζ * u) = kleinT u := by
    unfold kleinT
    rw [hp 30 (by decide),hp 25 (by decide),hp 20 (by decide),hp 10 (by decide),hp 5 (by decide)]
  obtain ⟨h,hP⟩ := section_five u d he hΔ
  obtain ⟨k,hQ⟩ := section_five (ζ*u) d (E := E) (by rw [hh,ht,he]) hΔ
  exact ⟨h,k,hP,hQ,rotation ζ u d hz hu hd E he h k hP⟩

open Polynomial

private noncomputable def xForm (n d : K[X]) : K[X] :=
  C (1 / 12 : K) * (n ^ 10 + 12 * n ^ 8 * d ^ 2 - 12 * n ^ 7 * d ^ 3 + 24 * n ^ 6 * d ^ 4 +
    30 * n ^ 5 * d ^ 5 + 60 * n ^ 4 * d ^ 6 + 36 * n ^ 3 * d ^ 7 + 24 * n ^ 2 * d ^ 8 +
    12 * n * d ^ 9 + d ^ 10)

private noncomputable def yForm (n d : K[X]) : K[X] :=
  C (1 / 2 : K) * (n ^ 13 * d ^ 2 + n ^ 12 * d ^ 3 + 4 * n ^ 11 * d ^ 4 + 5 * n ^ 9 * d ^ 6 +
    6 * n ^ 8 * d ^ 7 + 21 * n ^ 7 * d ^ 8 + 29 * n ^ 6 * d ^ 9 + 25 * n ^ 5 * d ^ 10 +
    15 * n ^ 4 * d ^ 11 + 9 * n ^ 3 * d ^ 12 + 4 * n ^ 2 * d ^ 13 + n * d ^ 14)

private lemma eval_forms (n d : K[X]) (t u : K) (hu : n.eval t = u * d.eval t) :
    (xForm n d).eval t = d.eval t ^ 10 * kleinX u ∧
    (yForm n d).eval t = d.eval t ^ 15 * kleinY u := by
  simp only [xForm,yForm,kleinX,kleinY,eval_mul,eval_sub,eval_add,eval_pow,eval_C,eval_ofNat,hu]
  constructor <;> ring

private lemma smooth_parameter (n d A B : K)
    (hA : A = (-1 / 48) * (n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 +
      228 * n ^ 5 * d ^ 15 + d ^ 20))
    (hB : B = (1 / 864) * (n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 -
      10005 * n ^ 10 * d ^ 20 - 522 * n ^ 5 * d ^ 25 + d ^ 30))
    (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    d ≠ 0 ∧ ∃ u : K, n = u * d ∧ kleinV u ≠ 0 ∧
      A = d ^ 20 * (-kleinH u / 48) ∧ B = d ^ 30 * (kleinT u / 864) := by
  have hd : d ≠ 0 := by
    intro he
    apply h
    rw [hA,hB,he]
    ring
  let u := n / d
  have hu : n = u * d := (div_mul_cancel₀ _ hd).symm
  have ha : A = d ^ 20 * (-kleinH u / 48) := by rw [hA,hu,kleinH]; ring
  have hb : B = d ^ 30 * (kleinT u / 864) := by rw [hB,hu,kleinT]; ring
  refine ⟨hd,u,hu,?_,ha,hb⟩
  have hid : 4 * A ^ 3 + 27 * B ^ 2 = d ^ 60 * kleinV u ^ 5 / 16 := by
    rw [ha,hb,kleinV,kleinH,kleinT]
    ring
  intro he
  apply h
  rw [hid,he]
  ring

private lemma short_delta {E : WeierstrassCurve K} {A B : K} (he : E = ⟨0,0,0,A,B⟩)
    (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : E.Δ ≠ 0 := by
  have hd : E.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp only [he,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    ring
  rw [hd]
  exact mul_ne_zero (by norm_num) h

end KleinFive

open KleinFive Polynomial WeierstrassCurve
open scoped Classical

set_option maxHeartbeats 800000 in
theorem prove : WilesTransport.H2 := by
  intro a b datum K
  obtain ⟨α,β,γ,δ,_,hA,hB⟩ := datum
  let n := C α + C β * X
  let d := C γ + C δ * X
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 5
  refine ⟨xForm n d,yForm n d,xForm (C ζ * n) d,yForm (C ζ * n) d,?_⟩
  intro t ht E V r
  let ι : ℚ →+* K := algebraMap ℚ K
  have hc : 4 * ι (a.eval t) ^ 3 + 27 * ι (b.eval t) ^ 2 ≠ 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat] using (map_ne_zero_iff ι ι.injective).mpr ht
  have h₁ := congrArg (fun q => Polynomial.eval (algebraMap ℚ (AlgebraicClosure ℚ) t) q) hA
  have h₂ := congrArg (fun q => Polynomial.eval (algebraMap ℚ (AlgebraicClosure ℚ) t) q) hB
  simp only [eval_map_apply, eval_C, eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat,
    eval_X] at h₁ h₂
  obtain ⟨hd,u,hu,hv,ha,hb⟩ := smooth_parameter (n.eval r) (d.eval r) _ _
    (by simpa only [n,d,r,ι,eval_add,eval_mul,eval_C,eval_X] using h₁)
    (by simpa only [n,d,r,ι,eval_add,eval_mul,eval_C,eval_X] using h₂) hc
  have he : E.baseChange K = ⟨0,0,0,ι (a.eval t),ι (b.eval t)⟩ := by
    simp only [E,ι,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_zero]
  have hΔ := short_delta he hc
  rw [ha,hb] at he
  obtain ⟨hx,hy⟩ := eval_forms n d r u hu
  obtain ⟨hz,hw⟩ := eval_forms (C ζ * n) d r (ζ * u) (by rw [eval_mul,eval_C,hu,mul_assoc])
  rw [hx,hy,hz,hw]
  exact rotated_five (E.baseChange K) ζ u (d.eval r) hζ hv hd he hΔ

end WilesSections

namespace WilesBasis

-- The division-polynomial approach draws on Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

namespace BasisFive

open Polynomial WeierstrassCurve
open scoped Classical

noncomputable section

section Doubling

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y)
    (hn : Affine.Point.some x y h + Affine.Point.some x y h ≠ 0) :
    E.Ψ₂Sq.eval x ≠ 0 ∧
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he =>
    hn (Affine.Point.add_self_of_Y_eq (h₁ := h) he)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hd : E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
    have he := (Affine.equation_iff ..).mp h.1
    simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
    linear_combination -4 * he
  refine ⟨by rw [hd]; exact pow_ne_zero 2 hg, ?_⟩
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, hd]
    have hr := relation E x
    rw [hd] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma clear_shift {u d r l : K} (hu : u ≠ 0) (hr : u = -(r * d))
    (hs : u + 2 * d * r + l * r ^ 2 - r ^ 4 = 0) :
    d ^ 4 - l * u * d ^ 2 + u ^ 3 = 0 := by
  apply mul_left_cancel₀ hu
  subst u
  linear_combination -d ^ 4 * hs

-- For an affine point killed by five, x(2P) differs from x(P),
-- whereas x(4P) = x(P). Clear the two duplication denominators.
private lemma period_zero {x y : K} (h : E.toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) :
    E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero h
  have hfour : P + P + (P + P) = -P := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (5 : ℕ) • P := by abel
      _ = 0 := ht
  have hn4 : P + P + (P + P) ≠ 0 := by rw [hfour]; exact neg_ne_zero.mpr hp
  have hn2 : P + P ≠ 0 := by
    intro he
    exact hn4 (by rw [he, add_zero])
  obtain ⟨hd, z, hz, htwo⟩ := double_x E h hn2
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro he
    have hx : x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x = x := by rw [he, zero_div, sub_zero]
    rcases (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mp hx with hpos | hneg
    · have hh : P + P = P := htwo.trans hpos
      exact hp (add_left_cancel (hh.trans (add_zero P).symm))
    · have hh : P + P + (P + P) = P + P := hfour.trans (htwo.trans hneg).symm
      exact hn2 (add_left_cancel (hh.trans (add_zero (P + P)).symm))
  have hn : Affine.Point.some _ z hz + Affine.Point.some _ z hz ≠ 0 := by
    rw [← htwo]
    exact hn4
  obtain ⟨hd', w, hw, htwice⟩ := double_x E hz hn
  let r := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have he : x + r - E.Ψ₃.eval (x + r) / E.Ψ₂Sq.eval (x + r) = x := by
    have hx := (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mpr (Or.inr (by
      rw [← htwice, ← htwo]
      exact hfour))
    simpa only [r, sub_eq_add_neg] using hx
  have hr : E.Ψ₃.eval x = -(r * E.Ψ₂Sq.eval x) := by
    unfold r
    rw [neg_mul, div_mul_cancel₀ _ hd, neg_neg]
  have hd2 : E.Ψ₂Sq.eval (x + r) ≠ 0 := by simpa only [r, sub_eq_add_neg] using hd'
  have hh : E.Ψ₃.eval (x + r) = r * E.Ψ₂Sq.eval (x + r) := by
    apply (div_eq_iff hd2).mp
    linear_combination -he
  apply clear_shift hu hr
  have hshift : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  rw [← hshift, hh, sub_self]

end Doubling

section Bound

variable {K : Type} [Field K] [CharZero K] [DecidableEq K] (E : WeierstrassCurve K)

private lemma possible_x :
    ∃ s : Finset K, s.card ≤ 12 ∧ ∀ (x y : K) (h : E.toAffine.Nonsingular x y),
      (5 : ℕ) • Affine.Point.some x y h = 0 → x ∈ s := by
  let l : K[X] := 6 * X ^ 2 + C E.b₂ * X + C E.b₄
  let g := E.Ψ₂Sq ^ 4 - l * E.Ψ₃ * E.Ψ₂Sq ^ 2 + E.Ψ₃ ^ 3
  have hd : g.natDegree = 12 := by
    unfold g l
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  have hg : g ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    contradiction
  refine ⟨g.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hd.le)
  · intro x y h ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg]
    simpa only [IsRoot, g, l, tangent, eval_add, eval_sub, eval_mul, eval_pow,
      eval_X, eval_C, eval_ofNat] using period_zero E h ht

-- On each nonempty fibre of the abscissa choose a representative.
-- A sign then distinguishes the two possibilities. Reserve none for infinity.
private lemma card_bound :
    let T := AddSubgroup.torsionBy E.toAffine.Point 5
    Finite T ∧ Nat.card T ≤ 25 := by
  intro T
  obtain ⟨s, hs, hroot⟩ := possible_x E
  let rep (x : K) : E.toAffine.Point :=
    if h : ∃ y : K, E.toAffine.Nonsingular x y then
      Affine.Point.some x h.choose h.choose_spec
    else 0
  have horbit (x y : K) (h : E.toAffine.Nonsingular x y) :
      Affine.Point.some x y h = rep x ∨ Affine.Point.some x y h = -rep x := by
    have he : ∃ z : K, E.toAffine.Nonsingular x z := ⟨y, h⟩
    unfold rep
    rw [dif_pos he]
    exact (Affine.Point.X_eq_iff (h₁ := h) (h₂ := he.choose_spec)).mp rfl
  let decode : Option (↥s × Bool) → E.toAffine.Point
    | none => 0
    | some (x, true) => rep x.val
    | some (x, false) => -rep x.val
  have covered : ∀ t : T, ∃ a : Option (↥s × Bool), decode a = t.val := by
    intro t
    have ht : (5 : ℕ) • t.val = 0 :=
      (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp t.property
    generalize t.val = P at ht ⊢
    cases P with
    | zero => exact ⟨none, rfl⟩
    | some x y h =>
      have hx := hroot x y h ht
      rcases horbit x y h with he | he
      · exact ⟨some (⟨x, hx⟩, true), he.symm⟩
      · exact ⟨some (⟨x, hx⟩, false), he.symm⟩
  choose enc henc using covered
  have hinj : Function.Injective enc := by
    intro a b he
    apply Subtype.ext
    rw [← henc a, ← henc b, he]
  refine ⟨Finite.of_injective enc hinj, (Nat.card_le_card_of_injective enc hinj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_bool]
  omega

end Bound

private lemma independent_pair {M : Type} [AddCommGroup M] [Module (ZMod 5) M] [Finite M]
    (p q : M) (hp : p ≠ 0) (hind : ∀ a : ZMod 5, a • p ≠ q) (hc : Nat.card M ≤ 25) :
    ∃ e : (ZMod 5 × ZMod 5) ≃+ M, e (1, 0) = p ∧ e (0, 1) = q := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let f : (ZMod 5 × ZMod 5) →+ M :=
    { toFun := fun z => z.1 • p + z.2 • q
      map_zero' := by simp
      map_add' := by
        intro x y
        change (x.1 + y.1) • p + (x.2 + y.2) • q =
          x.1 • p + x.2 • q + (y.1 • p + y.2 • q)
        rw [add_smul, add_smul]
        abel }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨a, b⟩ h
    change a • p + b • q = 0 at h
    have hb : b = 0 := by
      by_contra hn
      apply hind (b⁻¹ * -a)
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right h, inv_smul_smul₀ hn]
    subst b
    rw [zero_smul, add_zero] at h
    have ha : a = 0 := by
      by_contra hn
      apply hp
      rw [← inv_smul_smul₀ hn p, h, smul_zero]
    subst a
    rfl
  have hsize : Nat.card (ZMod 5 × ZMod 5) = 25 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  have hbij : Function.Bijective f := hinj.bijective_of_nat_card_le (hc.trans hsize.ge)
  refine ⟨AddEquiv.ofBijective f hbij, ?_, ?_⟩
  · change (1 : ZMod 5) • p + (0 : ZMod 5) • q = p
    rw [one_smul, zero_smul, add_zero]
  · change (0 : ZMod 5) • p + (1 : ZMod 5) • q = q
    rw [one_smul, zero_smul, zero_add]

theorem basis5 {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) (P Q : E.toAffine.Point)
    (hP : P ≠ 0) (h5P : (5 : ℕ) • P = 0) (h5Q : (5 : ℕ) • Q = 0)
    (hind : ∀ n : ℕ, n • P ≠ Q) :
    let T := AddSubgroup.torsionBy E.toAffine.Point 5
    ∃ e : (ZMod 5 × ZMod 5) ≃+ T, (e (1, 0)).val = P ∧ (e (0, 1)).val = Q := by
  intro T
  letI : Module (ZMod 5) T :=
    AddSubgroup.torsionBy.zmodModule (A := E.toAffine.Point) (n := 5)
  let p : T := ⟨P, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr h5P⟩
  let q : T := ⟨Q, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr h5Q⟩
  have hp : p ≠ 0 := fun he => hP (congrArg T.subtype he)
  have hq : ∀ a : ZMod 5, a • p ≠ q := by
    intro a ha
    apply hind a.val
    have he : a.val • p = q := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 5), ZMod.natCast_zmod_val, ha]
    have hv := congrArg T.subtype he
    rw [map_nsmul] at hv
    exact hv
  obtain ⟨hf, hc⟩ := card_bound E
  letI : Finite T := hf
  obtain ⟨e, he, he'⟩ := independent_pair p q hp hq hc
  exact ⟨e, congrArg T.subtype he, congrArg T.subtype he'⟩

end
end BasisFive

theorem prove : WilesTransport.H3 := by
  intro K _ _ _ E P Q hP h5P h5Q hind
  exact BasisFive.basis5 E P Q hP h5P h5Q hind

end WilesBasis

namespace WilesConstant

/-!
# Constancy of Galois matrices in a polynomial frame

The secant and tangent formulas show that the coordinates of any nonzero
linear combination of the frame are regular on the parameter set. They
have no poles there because the two basis vectors remain independent at
every parameter. For a fixed Galois element the image of a section has
one of just 25 labels. One label occurs infinitely often, and hence at
every parameter by the polynomial identity principle.
-/

namespace PolynomialFrame

open Polynomial WeierstrassCurve
open scoped Classical

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev D := ZMod 5 × ZMod 5
private abbrev incl {S : Set ℚ} (t : S) : K := algebraMap ℚ K t.val

variable {S : Set ℚ}

private def Reg (f : S → K) : Prop :=
  ∃ p q : K[X], ∀ t : S, q.eval (incl t) ≠ 0 ∧ f t = p.eval (incl t) / q.eval (incl t)

private lemma reg_poly (p : K[X]) : Reg fun t : S => p.eval (incl t) :=
  ⟨p, 1, fun t => by simp⟩

private lemma reg_const (c : K) : Reg fun _ : S => c :=
  ⟨C c, 1, fun t => by simp⟩

variable {f g : S → K}

private lemma Reg.add (hf : Reg f) (hg : Reg g) : Reg fun t => f t + g t := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s+q*r,q*s,fun t => ?_⟩
  simp only [eval_mul, eval_add, (h t).2, (k t).2]
  exact ⟨mul_ne_zero (h t).1 (k t).1, div_add_div _ _ (h t).1 (k t).1⟩

private lemma Reg.sub (hf : Reg f) (hg : Reg g) : Reg fun t => f t - g t := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s-q*r,q*s,fun t => ?_⟩
  simp only [eval_mul, eval_sub, (h t).2, (k t).2]
  exact ⟨mul_ne_zero (h t).1 (k t).1, div_sub_div _ _ (h t).1 (k t).1⟩

private lemma Reg.mul (hf : Reg f) (hg : Reg g) : Reg fun t => f t * g t := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*r,q*s,fun t => ?_⟩
  simp only [eval_mul, (h t).2, (k t).2]
  exact ⟨mul_ne_zero (h t).1 (k t).1, div_mul_div_comm ..⟩

private lemma Reg.sq (hf : Reg f) : Reg fun t => f t ^ 2 := by
  simpa only [pow_two] using hf.mul hf

private lemma Reg.neg (hf : Reg f) : Reg fun t => -f t := by
  simpa only [zero_sub] using (reg_const 0).sub hf

private lemma Reg.div (hf : Reg f) (hg : Reg g) (hne : ∀ t, g t ≠ 0) :
    Reg fun t => f t / g t := by
  obtain ⟨p,q,h⟩ := hg
  have hi : Reg fun t => (g t)⁻¹ := by
    refine ⟨q,p,fun t => ?_⟩
    have ht := hne t
    rw [(h t).2] at ht
    exact ⟨fun e => ht (by rw [e, zero_div]), by dsimp only; rw [(h t).2, inv_div]⟩
  simpa only [div_eq_mul_inv] using hf.mul hi

private lemma Reg.galois (hf : Reg f) (σ : K ≃ₐ[ℚ] K) : Reg fun t => σ (f t) := by
  obtain ⟨p,q,h⟩ := hf
  have ev (p : K[X]) (t : S) : (p.map σ.toRingEquiv.toRingHom).eval (incl t) = σ (p.eval (incl t)) := by
    have e := eval_map_apply (p := p) (f := σ.toRingEquiv.toRingHom) (incl t)
    have et : σ.toRingEquiv.toRingHom (incl t) = incl t := σ.commutes _
    rw [et] at e
    exact e
  refine ⟨p.map σ.toRingEquiv.toRingHom,q.map σ.toRingEquiv.toRingHom,fun t => ?_⟩
  dsimp only
  rw [ev,ev,(h t).2,map_div₀]
  exact ⟨(map_ne_zero_iff σ σ.injective).mpr (h t).1,rfl⟩

private lemma Reg.ext (hf : Reg f) (hg : Reg g) {A : Set S} (hA : A.Infinite)
    (he : ∀ t ∈ A, f t = g t) : ∀ t, f t = g t := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  have hmul : p * s = r * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hj : Function.Injective (incl (S := S)) :=
      (algebraMap ℚ K).injective.comp Subtype.val_injective
    apply (hA.image hj.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    have e := he t ht
    rw [(h t).2,(k t).2,div_eq_div_iff (h t).1 (k t).1] at e
    simpa only [Set.mem_setOf_eq,eval_mul] using e
  intro t
  rw [(h t).2,(k t).2,div_eq_div_iff (h t).1 (k t).1,← eval_mul,← eval_mul,hmul]

private abbrev model (a b : ℚ[X]) (t : ℚ) : WeierstrassCurve ℚ :=
  ⟨0,0,0,a.eval t,b.eval t⟩

private abbrev fibre (a b : ℚ[X]) (t : ℚ) : Affine K :=
  ((model a b t).baseChange K).toAffine

private abbrev tors (a b : ℚ[X]) (t : ℚ) := AddSubgroup.torsionBy (fibre a b t).Point 5

variable {a b : ℚ[X]} (e : ∀ t : S, D ≃+ tors a b t)

private def label (u : D) (t : S) : (fibre a b t).Point := (e t u).val

private lemma label_inj (t : S) : Function.Injective (fun u => label e u t) :=
  fun _ _ h => (e t).injective (Subtype.ext h)

private lemma label_zero (t : S) : label e 0 t = 0 := by
  rw [label,map_zero]
  rfl

private lemma label_add (u v : D) (t : S) :
    label e (u+v) t = label e u t + label e v t := by
  rw [label,map_add]
  rfl

private def Framed (u : D) : Prop :=
  ∃ x y : S → K, Reg x ∧ Reg y ∧ ∀ t : S, ∃ h : (fibre a b t).Nonsingular (x t) (y t),
    label e u t = Affine.Point.some _ _ h

private lemma reg_a (a b : ℚ[X]) : Reg (fun t : S => (fibre a b t).a₄) := by
  change Reg (fun t : S => algebraMap ℚ K (a.eval t.val))
  simpa only [incl,eval_map_apply] using reg_poly (S := S) (a.map (algebraMap ℚ K))

set_option maxHeartbeats 750000 in
private lemma framed_add {u v : D} (hu : Framed e u) (hv : Framed e v) (hn : u+v ≠ 0) :
    Framed e (u+v) := by
  obtain ⟨x,y,hx,hy,hp⟩ := hu
  obtain ⟨z,w,hz,hw,hq⟩ := hv
  choose hP ep using hp
  choose hQ eq using hq
  have hnv (t : S) : ¬ (x t = z t ∧ y t = (fibre a b t).negY (z t) (w t)) := by
    rintro ⟨ex,ey⟩
    apply hn
    apply label_inj e t
    dsimp only
    rw [label_zero,label_add,ep,eq,Affine.Point.add_of_Y_eq ex ey]
  let m := fun t : S => (fibre a b t).slope (x t) (z t) (y t) (w t)
  have hm : Reg m := by
    by_cases he : u = v
    · have hxy (t : S) : x t = z t ∧ y t = w t := by
        have ht := (ep t).symm.trans ((congrArg (fun d => label e d t) he).trans (eq t))
        rwa [Affine.Point.some.injEq] at ht
      have hne (t : S) : y t ≠ (fibre a b t).negY (z t) (w t) :=
        fun h => hnv t ⟨(hxy t).1,h⟩
      have hm' : m = fun t : S => (3 * x t ^ 2 + (fibre a b t).a₄) / (y t - -y t) := by
        funext t
        unfold m
        rw [Affine.slope_of_Y_ne (hxy t).1 (hne t)]
        simp [Affine.negY,fibre,model,WeierstrassCurve.baseChange]
      rw [hm']
      apply (((reg_const 3).mul hx.sq).add (reg_a a b)).div (hy.sub hy.neg)
      intro t
      apply sub_ne_zero.mpr
      have h := hne t
      rw [← (hxy t).1,← (hxy t).2] at h
      simpa [Affine.negY,fibre,model,WeierstrassCurve.baseChange] using h
    · have hne (t : S) : x t ≠ z t := by
        intro ex
        have ey := Affine.Y_eq_of_Y_ne (hP t).1 (hQ t).1 ex (fun k => hnv t ⟨ex,k⟩)
        apply he
        apply label_inj e t
        dsimp only
        rw [ep,eq,Affine.Point.some.injEq]
        exact ⟨ex,ey⟩
      have hm' : m = fun t => (y t - w t) / (x t - z t) :=
        funext fun t => Affine.slope_of_X_ne (hne t)
      rw [hm']
      exact (hy.sub hw).div (hx.sub hz) (fun t => sub_ne_zero.mpr (hne t))
  let X := fun t : S => (fibre a b t).addX (x t) (z t) (m t)
  let Y := fun t : S => (fibre a b t).addY (x t) (z t) (y t) (m t)
  have hX : Reg X := by
    simpa [X,Affine.addX,fibre,model,WeierstrassCurve.baseChange] using (hm.sq.sub hx).sub hz
  have hY : Reg Y := by
    simpa [Y,X,Affine.addY,Affine.negY,Affine.negAddY,fibre,model,WeierstrassCurve.baseChange]
      using ((hm.mul (hX.sub hx)).add hy).neg
  refine ⟨X,Y,hX,hY,fun t => ⟨Affine.nonsingular_add (hP t) (hQ t) (hnv t),?_⟩⟩
  rw [label_add,ep,eq]
  exact Affine.Point.add_some (hnv t)

private lemma framed_all (h₁ : Framed e (1,0)) (h₂ : Framed e (0,1)) :
    ∀ u : D, u ≠ 0 → Framed e u := by
  let C := fun u : D => u = 0 ∨ Framed e u
  have hsum {u v : D} (hu : C u) (hv : C v) : C (u+v) := by
    rcases hu with rfl|hu
    · rwa [zero_add]
    rcases hv with rfl|hv
    · rw [add_zero]; exact Or.inr hu
    by_cases h : u+v = 0
    · exact Or.inl h
    · exact Or.inr (framed_add e hu hv h)
  have hmul (u : D) (hu : Framed e u) (n : ℕ) : C (n • u) := by
    induction n with
    | zero => rw [zero_smul]; exact Or.inl rfl
    | succ n ih => rw [succ_nsmul]; exact hsum ih (Or.inr hu)
  rintro ⟨i,j⟩ hn
  have h := hsum (hmul _ h₁ i.val) (hmul _ h₂ j.val)
  have hi : i.val • ((1,0) : D) + j.val • ((0,1) : D) = (i,j) := by
    ext <;> simp [nsmul_eq_mul]
  rw [hi] at h
  exact h.resolve_left hn

private abbrev act (σ : K ≃ₐ[ℚ] K) (a b : ℚ[X]) (t : ℚ) :
    (fibre a b t).Point →+ (fibre a b t).Point :=
  Affine.Point.map (W' := (model a b t).toAffine) σ.toAlgHom

private lemma interpolate (σ : K ≃ₐ[ℚ] K) {u v : D} (hu : Framed e u) (hv : Framed e v)
    {A : Set S} (hA : A.Infinite)
    (he : ∀ t ∈ A, act σ a b t (label e u t) = label e v t) :
    ∀ t : S, act σ a b t (label e u t) = label e v t := by
  obtain ⟨x,y,hx,hy,hp⟩ := hu
  obtain ⟨z,w,hz,hw,hq⟩ := hv
  choose hP ep using hp
  choose hQ eq using hq
  have hc (t : S) : act σ a b t (label e u t) = label e v t ↔
      σ (x t) = z t ∧ σ (y t) = w t := by
    rw [ep,eq,act,Affine.Point.map_some,Affine.Point.some.injEq]
    rfl
  have he' (t : S) (ht : t ∈ A) := (hc t).mp (he t ht)
  exact fun t => (hc t).mpr ⟨(hx.galois σ).ext hz hA (fun i hi => (he' i hi).1) t,
    (hy.galois σ).ext hw hA (fun i hi => (he' i hi).2) t⟩

private lemma fixed_label [Infinite S] (h : ∀ u : D, u ≠ 0 → Framed e u)
    (σ : K ≃ₐ[ℚ] K) (u : D) :
    ∃ v : D, ∀ t : S, act σ a b t (label e u t) = label e v t := by
  by_cases hu : u = 0
  · exact ⟨0,fun t => by rw [hu,label_zero,map_zero]⟩
  have hi (t : S) : ∃ v : D, act σ a b t (label e u t) = label e v t := by
    have h₅ : (5 : ℕ) • label e u t = 0 :=
      (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp (e t u).property
    have hm : act σ a b t (label e u t) ∈ tors a b t := by
      apply (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr
      rw [← map_nsmul,h₅,map_zero]
    obtain ⟨v,hv⟩ := (e t).surjective ⟨_,hm⟩
    exact ⟨v,congrArg Subtype.val hv.symm⟩
  choose f hf using hi
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber f
  have hA : (f ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv
  have he (t) (ht : t ∈ f ⁻¹' {v}) : act σ a b t (label e u t) = label e v t := by
    change f t = v at ht
    rw [← ht]
    exact hf t
  have hv' : v ≠ 0 := by
    intro ev
    obtain ⟨t,ht⟩ := hA.nonempty
    have h0 := he t ht
    rw [ev,label_zero,← map_zero (act σ a b t)] at h0
    apply hu
    apply label_inj e t
    dsimp only
    rw [label_zero]
    exact Affine.Point.map_injective σ.toAlgHom h0
  exact ⟨v, interpolate e σ (h u hu) (h v hv') hA he⟩

private lemma compare_fibres [Infinite S] (h₁ : Framed e (1,0)) (h₂ : Framed e (0,1))
    (s t : S) :
    ∃ f : tors a b s ≃+ tors a b t, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : tors a b s),
      act σ a b s P.val = Q.val → act σ a b t (f P).val = (f Q).val := by
  refine ⟨(e s).symm.trans (e t), ?_⟩
  intro σ P Q he
  obtain ⟨u,rfl⟩ := (e s).surjective P
  obtain ⟨v,rfl⟩ := (e s).surjective Q
  obtain ⟨w,hw⟩ := fixed_label e (framed_all e h₁ h₂) σ u
  have hwv : w = v := label_inj e s ((hw s).symm.trans he)
  subst w
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact hw t

end

end PolynomialFrame

open PolynomialFrame WeierstrassCurve

theorem prove : WilesTransport.H4 := by
  intro a b K x y z w S hS E T frame s hs t ht
  haveI : Infinite S := hS.to_subtype
  have h (i : S) := frame i.val i.property
  choose e hp hq he using h
  refine compare_fibres (a := a) (b := b) e ?_ ?_ ⟨s,hs⟩ ⟨t,ht⟩
  · exact ⟨_,_, reg_poly x, reg_poly y, fun i => ⟨hp i,(he i).1⟩⟩
  · exact ⟨_,_, reg_poly z, reg_poly w, fun i => ⟨hq i,(he i).2⟩⟩

end WilesConstant

namespace WilesIntegral

/-!
# Integral lifting by changing only a₄ and a₆

An increment u of a₄ changes −27 c₄ by 1296 u. An increment v of a₆
then changes −54 c₆ by 46656 v in addition to the term −3888 b₂ u.
Both required adjustments vanish at zero. Factoring out X and clearing
the remaining denominators gives a common dilation for the family.
-/

open Polynomial WeierstrassCurve

private lemma dilate (f : ℚ[X]) (h : f.eval 0 = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ m : ℤ, d ∣ m →
      ∃ g : ℤ[X], g.eval 0 = 0 ∧ g.map (Int.castRingHom ℚ) = f.comp (C (m : ℚ) * X) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero f).trans h)
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  have hp : p.map (Int.castRingHom ℚ) = C (d : ℚ) * u := by
    rw [map_intCast]
    rw [zsmul_eq_mul] at he
    exact he
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rintro m ⟨k, rfl⟩
  refine ⟨C k * X * p.comp (C (d * k) * X), by simp, ?_⟩
  rw [hu, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hp, mul_comp,
    C_comp, mul_comp, X_comp]
  simp only [Int.coe_castRingHom, Int.cast_mul, C_mul]
  ring

theorem prove : WilesRational.H2 := by
  intro W a b ha hb
  let u := C (1 / 1296 : ℚ) * (a - C (a.eval 0))
  let v := C (1 / 46656 : ℚ) * (b - C (b.eval 0) + 3888 * C (W.b₂ : ℚ) * u)
  have h0 : u.eval 0 = 0 := by simp [u]
  have h1 : v.eval 0 = 0 := by simp [v, h0]
  obtain ⟨j, hj, hu⟩ := dilate u h0
  obtain ⟨k, hk, hv⟩ := dilate v h1
  let n := j * k
  let m := (n : ℚ)
  let q := C m * X
  obtain ⟨r, hr, hrm⟩ := hu n (dvd_mul_right _ _)
  obtain ⟨s, hs, hsm⟩ := hv n (dvd_mul_left _ _)
  let F : WeierstrassCurve ℤ[X] :=
    ⟨C W.a₁, C W.a₂, C W.a₃, C W.a₄ + r, C W.a₆ + s⟩
  have hm : m ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hj hk)
  refine ⟨m, F, hm, ?_, ?_, ?_⟩
  · ext <;> simp [F, hr, hs, WeierstrassCurve.map]
  · have hc : F.c₄ = C W.c₄ - 48 * r := by
      simp only [F, c₄, b₂, b₄, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have he : 1296 * u = a + 27 * C (W.c₄ : ℚ) := by
      have e : (1296 : ℚ[X]) * C (1 / 1296 : ℚ) = 1 := by
        rw [← C_ofNat, ← C_mul]; norm_num
      unfold u
      rw [← mul_assoc, e, one_mul, ha, map_mul, map_neg, map_ofNat]
      ring
    have he' := congrArg (fun g : ℚ[X] => g.comp q) he
    simp only [mul_comp, ofNat_comp, add_comp, C_comp] at he'
    rw [hc, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_ofNat, hrm]
    change a.comp q = -27 * (C (W.c₄ : ℚ) - 48 * u.comp q)
    linear_combination -he'
  · have hc : F.c₆ = C W.c₆ + 72 * C W.b₂ * r - 864 * s := by
      simp only [F, c₆, b₂, b₄, b₆, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    have he : 46656 * v = b + 54 * C (W.c₆ : ℚ) + 3888 * C (W.b₂ : ℚ) * u := by
      have e : (46656 : ℚ[X]) * C (1 / 46656 : ℚ) = 1 := by
        rw [← C_ofNat, ← C_mul]; norm_num
      unfold v
      rw [← mul_assoc, e, one_mul, hb, map_mul, map_neg, map_ofNat]
      ring
    have he' := congrArg (fun g : ℚ[X] => g.comp q) he
    simp only [mul_comp, ofNat_comp, add_comp, C_comp] at he'
    simp only [hc, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_ofNat, hrm, hsm]
    change b.comp q =
      -54 * (C (W.c₆ : ℚ) + 72 * C (W.b₂ : ℚ) * u.comp q - 864 * v.comp q)
    linear_combination -he'

end WilesIntegral

namespace WilesInvariants

/-!
# The two invariant polynomials

Coprimality of the short coefficients over the rationals implies coprimality
of c₄ and c₆ there. Squaring the second invariant and using the discriminant
identity gives a nonzero integral resultant. The term of degree sixty in the
short discriminant prevents the original discriminant from being constant.
-/

open Polynomial WeierstrassCurve

theorem prove : WilesRational.H3 := by
  intro F a b hcop ha hb hinf
  let ι := Int.castRingHom ℚ
  let f := F.c₄.map ι
  let g := F.c₆.map ι
  let d := F.Δ.map ι
  have he : 1728 * d = f ^ 3 - g ^ 2 := by
    have e := (F.map (Polynomial.mapRingHom ι)).c_relation
    rw [map_Δ, map_c₄, map_c₆] at e
    exact e
  constructor
  · intro hzero
    have hd : d.coeff 60 = 0 := by
      unfold d
      rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega : F.Δ.natDegree < 60), map_zero]
    have hpoly : 4 * a ^ 3 + 27 * b ^ 2 = -(78732 * 1728 * d) := by
      change 4 * (-27 * f) ^ 3 + 27 * (-54 * g) ^ 2 = _
      linear_combination 78732 * he
    have htop := congrArg (fun q : ℚ[X] => q.coeff 60) hpoly
    have h3 : (a ^ 3).coeff 60 = a.coeff 20 ^ 3 := coeff_pow_of_natDegree_le ha
    have h2 : (b ^ 2).coeff 60 = b.coeff 30 ^ 2 := coeff_pow_of_natDegree_le hb
    apply hinf
    simpa only [coeff_add, coeff_ofNat_mul, h3, h2, coeff_neg, mul_assoc, hd, mul_zero,
      neg_zero] using htop
  · have hfg : IsCoprime f g := by
      change IsCoprime (-27 * f) (-54 * g) at hcop
      exact hcop.of_mul_left_right.of_mul_right_right
    have hfg2 := hfg.mul_right hfg
    obtain ⟨u, v, huv⟩ := hfg2
    have hfd : IsCoprime f d := by
      refine ⟨u + v * f ^ 2, -1728 * v, ?_⟩
      linear_combination huv - v * he
    have hn := resultant_ne_zero f d hfd
    unfold f d at hn
    have hι : Function.Injective ι := Int.cast_injective
    rw [natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι,
      resultant_map_map] at hn
    exact fun hz => hn (by rw [hz, map_zero])

end WilesInvariants

namespace WilesExceptional

/-!
# Excluding the two exceptional invariants

If c₄ vanishes then the discriminant is a unit, contradicting the square
classes modulo five. For c₆ the obstruction is at two. The fourth power of
a₁ determines c₄ modulo eight, so an even c₄ contributes at least nine
factors of two to c₄³. Only six of these can be cancelled by 1728.
-/

open WeierstrassCurve

theorem prove : WilesFamily.H2 := by
  intro W _ hcop
  have rel := W.c_relation
  constructor
  · intro h
    rw [h, isCoprime_zero_left] at hcop
    rw [h, zero_pow (by decide : 3 ≠ 0), zero_sub] at rel
    have hz := congrArg (Int.castRingHom (ZMod 5)) rel
    have bad : ∀ z : ZMod 5, (1728 : ZMod 5) ≠ -z ^ 2 ∧
        (1728 : ZMod 5) * (-1) ≠ -z ^ 2 := by decide
    rcases Int.isUnit_iff.mp hcop with hΔ | hΔ
    · rw [hΔ, mul_one] at hz
      exact (bad W.c₆).1 (by simpa only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_neg, Int.cast_pow] using hz)
    · rw [hΔ] at hz
      exact (bad W.c₆).2 (by
        simpa only [Int.coe_castRingHom, Int.cast_ofNat, Int.cast_one, Int.cast_mul, Int.cast_neg, Int.cast_pow] using hz)
  · intro h
    rw [h, zero_pow two_ne_zero, sub_zero] at rel
    have hc : (W.c₄ : ZMod 8) = (W.a₁ : ZMod 8) ^ 4 := by
      simp only [c₄, b₂, Int.cast_sub, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have e : (8 : ZMod 8) = 0 := by decide
      linear_combination ((W.a₁ : ZMod 8) ^ 2 * W.a₂ + 2 * (W.a₂ : ZMod 8) ^ 2 -
        3 * (W.b₄ : ZMod 8)) * e
    have hc3 : (W.c₄ : ZMod 8) ^ 3 = 0 := by
      rw [← Int.cast_pow, ← rel, Int.cast_mul, Int.cast_ofNat, show (1728 : ZMod 8) = 0 by decide,
        zero_mul]
    have h8 : (8 : ℤ) ∣ W.c₄ := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      rw [hc] at hc3 ⊢
      exact (show ∀ z : ZMod 8, (z ^ 4) ^ 3 = 0 → z ^ 4 = 0 by decide) _ hc3
    obtain ⟨k, hk⟩ := h8
    rw [hk] at rel
    obtain ⟨u, v, hu⟩ := hcop
    rw [hk] at hu
    have he : 27 * W.Δ = 8 * k ^ 3 := by linarith only [rel]
    have hd : (2 : ℤ) ∣ W.Δ := ⟨4 * k ^ 3 - 13 * W.Δ, by linarith only [he]⟩
    have h1 : (2 : ℤ) ∣ 1 := by
      rw [← hu]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 8) _) _)
        (dvd_mul_of_dvd_right hd _)
    norm_num at h1

end WilesExceptional

namespace WilesKleinproof

/-!
# The Klein family has no rational 3-division root

The Klein forms and the short model are adapted from Fermat's Last Theorem
in Lean 4, copyright 2026 Anthropic, PBC, licensed under Apache 2.0 (see LICENSE).
The following proof uses only the two cusps at zero and infinity. It works
over every field of characteristic zero without assuming a fifth root of unity.

Writing y = 12x makes the 3-division equation monic. A rational function
solution would therefore be a polynomial, of degree at most ten. At zero
the triple root cannot lift, because its multiplicity does not divide five.
The simple root forces the fifth coefficient to be −18. At infinity the
same calculation forces the very same coefficient to be 18.
-/

namespace KleinSwitch

open Polynomial

def kleinH {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1

def kleinT {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1

def kleinCurve {K : Type*} [Field K] (u : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -kleinH u / 48, kleinT u / 864⟩

def quartic {R : Type*} [CommRing R] (H T y : R) : R :=
  y ^ 4 - (6 * (H * y ^ 2) - 8 * (T * y) + 3 * H ^ 2)

variable {K : Type*} [Field K]

/-- A bound uniform in the weights of the two coefficients. -/
theorem quartic_natDegree_le {d : ℕ} {H T y : K[X]}
    (hH : H.natDegree ≤ 2 * d) (hT : T.natDegree ≤ 3 * d)
    (hy : quartic H T y = 0) : y.natDegree ≤ d := by
  have h6 : (6 * (H * y ^ 2)).natDegree ≤ 2 * d + 2 * y.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_mul_le_of_le hH natDegree_pow_le
  have h8 : (8 * (T * y)).natDegree ≤ 3 * d + y.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_mul_le_of_le hT le_rfl
  have h3 : (3 * H ^ 2).natDegree ≤ 2 * (2 * d) := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_pow_le_of_le 2 hH
  have hb := natDegree_add_le_of_le (natDegree_sub_le_of_le h6 h8) h3
  unfold quartic at hy
  rw [← sub_eq_zero.mp hy, natDegree_pow] at hb
  rcases le_max_iff.mp hb with hab | hc
  · rcases le_max_iff.mp hab with ha | hb' <;> omega
  · omega

private theorem no_triple_lift (u v r : K[X]) (hv : v.coeff 0 ≠ 0) (hr : r.coeff 0 ≠ 0)
    (he : u ^ 3 * v = X ^ 5 * r) : False := by
  have hv' : v ≠ 0 := fun e => hv (by rw [e, coeff_zero])
  have hr' : r ≠ 0 := fun e => hr (by rw [e, coeff_zero])
  have hu : u ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 5 (X_ne_zero : (X : K[X]) ≠ 0)) hr'
    rw [← he, e, zero_pow (by decide : 3 ≠ 0), zero_mul]
  have hd := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (pow_ne_zero 3 hu) hv',
    natTrailingDegree_mul (pow_ne_zero 5 X_ne_zero) hr', natTrailingDegree_X_pow,
    natTrailingDegree_eq_zero.mpr (Or.inr hv), natTrailingDegree_eq_zero.mpr (Or.inr hr),
    show u ^ 3 = u ^ 2 * u by ring, natTrailingDegree_mul (pow_ne_zero 2 hu) hu,
    pow_two, natTrailingDegree_mul hu hu] at hd
  omega

private theorem reflect_num_mul (n : ℕ) [n.AtLeastTwo] (f : K[X]) (N : ℕ) :
    reflect N (ofNat(n) * f) = ofNat(n) * reflect N f := by
  simpa only [C_ofNat] using reflect_C_mul f (ofNat(n) : K) N

private theorem reflect_sq {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    reflect (n + n) (p ^ 2) = reflect n p ^ 2 := by
  simpa only [pow_two] using reflect_mul p p hp hp

private theorem reflect_fourth {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    reflect ((n + n) + (n + n)) (p ^ 4) = reflect n p ^ 4 := by
  have hp₂ : (p ^ 2).natDegree ≤ n + n := by rw [pow_two]; exact natDegree_mul_le_of_le hp hp
  have h4 (Q : K[X]) : Q ^ 4 = (Q ^ 2) ^ 2 := by ring
  rw [h4 p, reflect_sq hp₂, reflect_sq hp, ← h4]

private theorem reflect_quartic_aux (a b c d : K[X]) (N : ℕ)
    (hy : a - (6 * b - 8 * c + 3 * d) = 0) :
    reflect N a - (6 * reflect N b - 8 * reflect N c + 3 * reflect N d) = 0 := by
  rw [← reflect_num_mul, ← reflect_num_mul, ← reflect_num_mul,
    ← reflect_sub, ← reflect_add, ← reflect_sub, hy, reflect_zero]

private theorem reflect_quartic_core {H T y : K[X]} {n : ℕ}
    (hH : H.natDegree ≤ n+n) (hT : T.natDegree ≤ (n+n)+n) (hd : y.natDegree ≤ n)
    (hy : quartic H T y = 0) :
    quartic (reflect (n+n) H) (reflect ((n+n)+n) T) (reflect n y) = 0 := by
  have hd₂ : (y ^ 2).natDegree ≤ n+n := by rw [pow_two]; exact natDegree_mul_le_of_le hd hd
  have he := reflect_quartic_aux (y^4) (H*y^2) (T*y) (H^2) ((n+n)+(n+n)) hy
  have ht := reflect_mul T y hT hd
  rw [Nat.add_assoc (n+n) n n] at ht
  rw [reflect_fourth hd, reflect_sq hH, reflect_mul H (y ^ 2) hH hd₂, ht, reflect_sq hd] at he
  exact he

private theorem reflect_quartic {H T y : K[X]} (hH : H.natDegree ≤ 20)
    (hT : T.natDegree ≤ 30) (hy : quartic H T y = 0) :
    quartic (reflect 20 H) (reflect 30 T) (reflect 10 y) = 0 := by
  have hd : y.natDegree ≤ 10 := quartic_natDegree_le (d := 10) hH hT hy
  exact reflect_quartic_core (n := 10) hH hT hd hy

variable [CharZero K]

set_option maxHeartbeats 800000 in
/-- The sign of the first perturbation distinguishes the two cusps. -/
theorem cusp_fifth_coeff (y h t : K[X]) (s : K) (hs : s ≠ 0)
    (hh : h.eval 0 = 228 * s) (ht : t.eval 0 = -522 * s)
    (he : quartic (1 + X ^ 5 * h) (1 + X ^ 5 * t) y = 0) :
    y.coeff 5 = -18 * s := by
  let r : K[X] := 6 * h * y ^ 2 - 8 * t * y + 3 * h * (2 + X ^ 5 * h)
  have hfac : (y - 1) ^ 3 * (y + 3) = X ^ 5 * r := by
    unfold quartic at he
    dsimp only [r]
    linear_combination he
  have hne : y.eval 0 ≠ 1 := by
    intro h1
    have hv : (y + 3).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_add, eval_ofNat, h1]
      norm_num
    have hr : r.eval 0 = 6912 * s := by
      simp only [r, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, hh, ht, h1]
      ring
    exact no_triple_lift (y - 1) (y + 3) r hv (by
      rw [coeff_zero_eq_eval_zero, hr]
      exact mul_ne_zero (by norm_num) hs) hfac
  have hnd : ¬ (X : K[X]) ∣ y - 1 := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, sub_eq_zero]
    exact hne
  have hc : IsCoprime ((X : K[X]) ^ 5) ((y - 1) ^ 3) :=
    (irreducible_X.coprime_iff_not_dvd.mpr hnd).pow
  obtain ⟨q, hq⟩ : X ^ 5 ∣ y + 3 := hc.dvd_of_dvd_mul_left ⟨r, hfac⟩
  have hy : y.eval 0 = -3 := by
    have hzero := congrArg (eval (0 : K)) hq
    simp only [eval_add, eval_ofNat, eval_mul, eval_pow, eval_X,
      zero_pow (by decide : 5 ≠ 0), zero_mul] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hq' : (y - 1) ^ 3 * q = r := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (X_ne_zero : (X : K[X]) ≠ 0))
    rw [← hfac, hq, mul_left_comm (X ^ 5)]
  have hz := congrArg (eval (0 : K)) hq'
  simp only [r, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one,
    hh, ht, hy] at hz
  have hq0 : q.eval 0 = -18 * s := by
    apply mul_left_cancel₀ (show (-64 : K) ≠ 0 by norm_num)
    linear_combination hz
  calc
    y.coeff 5 = (y + 3).coeff 5 := by
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := (3 : K[X])) (n := 5) (by simp), add_zero]
    _ = q.coeff 0 := by rw [hq]; exact coeff_X_pow_mul q 5 0
    _ = _ := by rw [coeff_zero_eq_eval_zero, hq0]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem klein_quartic_poly_ne_zero (y : K[X]) :
    quartic (kleinH X) (kleinT X) y ≠ 0 := by
  intro hy
  have hH : (kleinH (X : K[X])).natDegree ≤ 20 := by unfold kleinH; compute_degree
  have hT : (kleinT (X : K[X])).natDegree ≤ 30 := by unfold kleinT; compute_degree
  have hinf := reflect_quartic hH hT hy
  have h0 : y.coeff 5 = -18 * 1 := by
    refine cusp_fifth_coeff y (228 + 494 * X ^ 5 - 228 * X ^ 10 + X ^ 15)
      (-522 - 10005 * X ^ 5 - 10005 * X ^ 15 + 522 * X ^ 20 + X ^ 25)
      1 one_ne_zero (by norm_num) (by norm_num) ?_
    have hh : kleinH (X : K[X]) =
        1 + X ^ 5 * (228 + 494 * X ^ 5 - 228 * X ^ 10 + X ^ 15) := by
      unfold kleinH
      ring
    have ht : kleinT (X : K[X]) =
        1 + X ^ 5 * (-522 - 10005 * X ^ 5 - 10005 * X ^ 15 + 522 * X ^ 20 + X ^ 25) := by
      unfold kleinT
      ring
    rw [hh, ht] at hy
    exact hy
  have hHr : reflect 20 (kleinH (X : K[X])) =
      1 + X ^ 5 * (-228 + 494 * X ^ 5 + 228 * X ^ 10 + X ^ 15) := by
    simp only [kleinH, reflect_add, reflect_sub, reflect_num_mul, reflect_monomial,
      reflect_one, show revAt 20 20 = 0 from rfl, show revAt 20 15 = 5 from rfl,
      show revAt 20 10 = 10 from rfl, show revAt 20 5 = 15 from rfl]
    ring
  have hTr : reflect 30 (kleinT (X : K[X])) =
      1 + X ^ 5 * (522 - 10005 * X ^ 5 - 10005 * X ^ 15 - 522 * X ^ 20 + X ^ 25) := by
    simp only [kleinT, reflect_add, reflect_sub, reflect_num_mul, reflect_monomial,
      reflect_one, show revAt 30 30 = 0 from rfl, show revAt 30 25 = 5 from rfl,
      show revAt 30 20 = 10 from rfl, show revAt 30 10 = 20 from rfl, show revAt 30 5 = 25 from rfl]
    ring
  rw [hHr, hTr] at hinf
  have hinf5 := cusp_fifth_coeff (reflect 10 y)
    (-228 + 494 * X ^ 5 + 228 * X ^ 10 + X ^ 15)
    (522 - 10005 * X ^ 5 - 10005 * X ^ 15 - 522 * X ^ 20 + X ^ 25)
    (-1) (by norm_num) (by norm_num) (by norm_num) hinf
  rw [coeff_reflect, show revAt 10 5 = 5 from rfl, h0] at hinf5
  norm_num at hinf5

/-- Monicity rules out extra roots with polynomial denominators. -/
theorem klein_quartic_ratFunc_ne_zero (y : RatFunc K) :
    quartic (kleinH RatFunc.X) (kleinT RatFunc.X) y ≠ 0 := by
  intro hy
  let P : K[X][X] := quartic (C (kleinH X)) (C (kleinT X)) X
  have hm : P.Monic := by
    unfold P quartic
    apply monic_X_pow_sub
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 2) ?_) ?_
    · compute_degree
    · norm_num
  have ha : aeval y P = 0 := by
    simpa only [P, quartic, kleinH, kleinT, aeval_X, aeval_C, map_sub, map_add,
      map_mul, map_pow, map_ofNat, map_one, RatFunc.algebraMap_X] using hy
  obtain ⟨q, hq, _⟩ := exists_integer_of_is_root_of_monic hm ha
  apply klein_quartic_poly_ne_zero q
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [hq] at hy
  simpa only [quartic, kleinH, kleinT, map_sub, map_add, map_mul, map_pow,
    map_ofNat, map_one, map_zero, RatFunc.algebraMap_X] using hy

set_option maxHeartbeats 800000 in
theorem kleinCurve_Psi3_eval_ne_zero (x : RatFunc K) :
    (kleinCurve (RatFunc.X : RatFunc K)).Ψ₃.eval x ≠ 0 := by
  intro hx
  apply klein_quartic_ratFunc_ne_zero (12 * x)
  have he : quartic (kleinH RatFunc.X) (kleinT RatFunc.X) (12 * x) =
      6912 * (kleinCurve (RatFunc.X : RatFunc K)).Ψ₃.eval x := by
    simp only [kleinCurve, quartic, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_C]
    field_simp <;> ring
  rw [he, hx, mul_zero]

end KleinSwitch

theorem prove : WilesFamily.H3 := by
  intro K h c u H T x
  exact KleinSwitch.kleinCurve_Psi3_eval_ne_zero x

end WilesKleinproof

namespace WilesProgression

/-!
# Semistability along a progression

The resultant is an integral polynomial combination of the two invariants.
On its multiples the Bézout relation at zero therefore lifts to one at the
specialised point. A second factor, larger than the absolute discriminant
at zero, excludes singular fibres on the entire progression.
-/

open Polynomial

theorem prove : WilesSwitchred.H2 := by
  intro f g hg hr hzero hcop
  let d := f.resultant g
  let N := (g.eval 0).natAbs + 1
  have hd : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  refine ⟨d.natAbs * N, mul_ne_zero hd (Nat.succ_ne_zero _), ?_⟩
  intro t ht
  rw [Nat.cast_mul, Int.natCast_natAbs] at ht
  have hdt : d ∣ t := ((dvd_abs d d).mpr (dvd_refl d)).trans ((dvd_mul_right _ _).trans ht)
  have hmod (p : ℤ[X]) : t ∣ p.eval t - p.eval 0 := by
    simpa only [sub_zero] using sub_dvd_eval_sub t 0 p
  constructor
  · intro hz
    have hn : (N : ℤ) ∣ g.eval t - g.eval 0 :=
      ((dvd_mul_left _ _).trans ht).trans (hmod g)
    rw [hz, zero_sub, dvd_neg] at hn
    have hle := Int.natAbs_le_of_dvd_ne_zero hn hzero
    rw [Int.natAbs_natCast] at hle
    exact Nat.not_succ_le_self _ hle
  · obtain ⟨p, q, _, _, he⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inr hg)
    have hev : f.eval t * p.eval t + g.eval t * q.eval t = d := by
      simpa only [eval_add, eval_mul, eval_C] using congrArg (eval t) he
    obtain ⟨u, v, hbez⟩ := hcop
    have hlin : d ∣ u * f.eval t + v * g.eval t - 1 := by
      rw [← hbez, add_sub_add_comm, ← mul_sub, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right (hdt.trans (hmod f)) _)
        (dvd_mul_of_dvd_right (hdt.trans (hmod g)) _)
    obtain ⟨k, hk⟩ := hlin
    refine ⟨u - k * p.eval t, v - k * q.eval t, ?_⟩
    linear_combination hk - k * hev

end WilesProgression

namespace WilesHilbert

/-!
# Avoiding rational 3-isogenies by specialisation

Adapted from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC,
licensed under Apache 2.0 (see LICENSE). The proofs are consolidated here with
the external dependencies, duplicated lemmas and intermediate wrappers removed.

Each simple root of the leading form gives a polynomial approximation to a
branch at infinity. The error at a large integer parameter is bounded by a
constant divided by that parameter. If all sufficiently large multiples of M
had rational roots, their bounded denominators would force a vanishing finite
difference on a long monochromatic progression. Interpolation there would
produce a polynomial root of the original family. For the short Weierstrass
model, the leading form is itself a 3-division polynomial of a smooth curve.
-/

namespace HasseWeilSpecialisation

/-! ## Weighted homogeneous parts and polynomial expansions at infinity -/

section

open Polynomial Finset

variable {K : Type*} [Field K]

def WtLe (w D : ℕ) (H : K[X][X]) : Prop := ∀ k j : ℕ, D < j + w * k → (H.coeff k).coeff j = 0

theorem WtLe.coeff_eval_eq_zero {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) {P : K[X]}
    (hP : P.natDegree ≤ w) {e : ℕ} (he : D < e) : (H.eval P).coeff e = 0 := by
  rw [eval_eq_sum_range, finsetSum_coeff]
  refine sum_eq_zero fun k _ => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun cd hcd => ?_
  have hcd' := mem_antidiagonal.mp hcd
  by_cases hc : D < cd.1 + w * k
  · rw [h k cd.1 hc, zero_mul]
  · push Not at hc
    have hd : (P ^ k).natDegree < cd.2 :=
      lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)) (by lia)
    rw [coeff_eq_zero_of_natDegree_lt hd, mul_zero]

noncomputable def topPart (w D : ℕ) (H : K[X][X]) : K[X] :=
  ∑ k ∈ range (H.natDegree + 1), C ((H.coeff k).coeff (D - w * k)) * X ^ k

theorem coeff_topPart (w D : ℕ) (H : K[X][X]) (k : ℕ) :
    (topPart w D H).coeff k = (H.coeff k).coeff (D - w * k) := by
  rw [topPart, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (p := H)]
    · simp
    · simpa [Nat.lt_succ_iff] using hk

theorem eval_topPart (w D : ℕ) (H : K[X][X]) (y : K) :
    (topPart w D H).eval y = ∑ k ∈ range (H.natDegree + 1), (H.coeff k).coeff (D - w * k) * y ^ k := by
  simp only [topPart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

set_option maxHeartbeats 4000000 in
theorem WtLe.coeff_eval_top {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) {P : K[X]}
    (hP : P.natDegree ≤ w) : (H.eval P).coeff D = (topPart w D H).eval (P.coeff w) := by
  rw [eval_eq_sum_range, finsetSum_coeff, eval_topPart]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_mul]
  by_cases hwk : w * k ≤ D
  · rw [sum_eq_single (D - w * k, w * k)]
    · rw [mul_comm w k, coeff_pow_of_natDegree_le hP]
    · intro cd hcd hne
      have hcd' := mem_antidiagonal.mp hcd
      rcases lt_trichotomy cd.1 (D - w * k) with hlt | heq | hgt
      · have hd : (P ^ k).natDegree < cd.2 :=
          lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left k hP)) (by lia)
        rw [coeff_eq_zero_of_natDegree_lt hd, mul_zero]
      · exfalso; apply hne; ext <;> simp <;> lia
      · rw [h k cd.1 (by lia), zero_mul]
    · intro hmem
      exfalso; exact hmem (mem_antidiagonal.mpr (by simp; lia))
  · push Not at hwk
    have h0 : (H.coeff k).coeff (D - w * k) = 0 := by
      rw [Nat.sub_eq_zero_of_le hwk.le]; exact h k 0 (by lia)
    rw [h0, zero_mul]
    refine sum_eq_zero fun cd hcd => ?_
    rw [h k cd.1 (by lia), zero_mul]

set_option maxHeartbeats 4000000 in
theorem WtLe.hasseDeriv {w D : ℕ} {H : K[X][X]} (h : WtLe w D H) (m : ℕ) :
    WtLe w (D - m * w) (hasseDeriv m H) := by
  intro k j hj
  rw [hasseDeriv_coeff, ← C_eq_natCast, coeff_C_mul, h (k + m) j (by
    rcases le_or_gt (m * w) D with hm | hm
    · have : D - m * w + m * w = D := Nat.sub_add_cancel hm
      nlinarith
    · nlinarith), mul_zero]

theorem topPart_derivative {w D : ℕ} (H : K[X][X]) :
    topPart w (D - w) (derivative H) = derivative (topPart w D H) := by
  ext k
  rw [coeff_derivative, coeff_topPart, coeff_topPart, coeff_derivative, ← Nat.cast_succ,
    coeff_mul_natCast, Nat.cast_succ]
  congr 2
  rw [Nat.mul_succ]
  lia

theorem eval_add_eq_sum_hasseDeriv (F : K[X][X]) (P Q : K[X]) :
    F.eval (P + Q) = ∑ m ∈ range (F.natDegree + 1), (hasseDeriv m F).eval P * Q ^ m := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

theorem coeff_mul_C_mul_X_pow' (A : K[X]) (a : K) (i e : ℕ) :
    (A * (C a * X ^ i)).coeff e = if i ≤ e then a * A.coeff (e - i) else 0 := by
  split_ifs with hi
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, add_comm i d, coeff_mul_X_pow,
      Nat.add_sub_cancel]
  · push Not at hi
    rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, coeff_mul_X_pow', if_neg hi.not_ge,
      mul_zero]

theorem sum_range_eq_of_vanish {M : Type*} [AddCommMonoid M] {f : ℕ → M} {A B : ℕ}
    (hA : ∀ k, A ≤ k → f k = 0) (hB : ∀ k, B ≤ k → f k = 0) :
    ∑ k ∈ range A, f k = ∑ k ∈ range B, f k := by
  have key : ∀ {X Y : ℕ}, (∀ k, X ≤ k → f k = 0) → X ≤ Y → ∑ k ∈ range X, f k = ∑ k ∈ range Y, f k :=
    fun hX hXY => sum_subset (range_subset_range.mpr hXY) fun k _ hk =>
      hX k (not_lt.mp fun h => hk (mem_range.mpr h))
  rcases le_total A B with h | h
  · exact key hA h
  · exact (key hB h).symm

set_option maxHeartbeats 4000000 in
theorem coeff_eval_add_monomial {n w : ℕ} {F : K[X][X]} (hF : F.natDegree ≤ n)
    (hwt : WtLe w (n * w) F) {P : K[X]} (hP : P.natDegree ≤ w) {j : ℕ} (hj : j < w) (δ : K)
    (hn : 0 < n) (e : ℕ) (he : n * w - w + j ≤ e) :
    (F.eval (P + C δ * X ^ j)).coeff e = (F.eval P).coeff e +
      if e = n * w - w + j then δ * (derivative (topPart w (n * w) F)).eval (P.coeff w) else 0 := by
  have hwle : w ≤ n * w := Nat.le_mul_of_pos_left w hn
  rw [eval_add_eq_sum_hasseDeriv, finsetSum_coeff]

  have key2 : ∀ m, 2 ≤ m → ((hasseDeriv m F).eval P * (C δ * X ^ j) ^ m).coeff e = 0 := by
    intro m h2
    rcases le_or_gt m n with hmn | hmn
    · rw [mul_pow, ← C_pow, ← pow_mul, coeff_mul_C_mul_X_pow']
      split_ifs with hi
      · rw [(hwt.hasseDeriv m).coeff_eval_eq_zero hP, mul_zero]
        have h1 : m * w ≤ n * w := Nat.mul_le_mul_right w hmn
        zify [h1, hi, hwle] at he ⊢
        nlinarith
      · rfl
    · rw [hasseDeriv_eq_zero_of_lt_natDegree F m (lt_of_le_of_lt hF hmn), eval_zero, zero_mul,
        coeff_zero]
  have keyN : ∀ m, F.natDegree + 1 ≤ m → ((hasseDeriv m F).eval P * (C δ * X ^ j) ^ m).coeff e = 0 :=
    fun m hm => by
      rw [hasseDeriv_eq_zero_of_lt_natDegree F m (by lia), eval_zero, zero_mul, coeff_zero]
  rw [sum_range_eq_of_vanish keyN key2, sum_range_succ, sum_range_one, pow_zero, mul_one,
    hasseDeriv_zero', pow_one, hasseDeriv_one', coeff_mul_C_mul_X_pow', if_pos (by lia)]
  congr 1
  split_ifs with heq
  · subst heq
    rw [show n * w - w + j - j = n * w - w by lia]
    have h1 : WtLe w (n * w - w) (derivative F) := by
      have := hwt.hasseDeriv 1
      rwa [one_mul, hasseDeriv_one'] at this
    rw [h1.coeff_eval_top hP, topPart_derivative F]
  · have h1 : WtLe w (n * w - w) (derivative F) := by
      have := hwt.hasseDeriv 1
      rwa [one_mul, hasseDeriv_one'] at this
    rw [h1.coeff_eval_eq_zero hP (by lia), mul_zero]

theorem stage_zero {n w : ℕ} {F : K[X][X]} (hwt : WtLe w (n * w) F) (r : K)
    (h0 : (topPart w (n * w) F).eval r = 0) :
    ∀ e, n * w ≤ e → (F.eval (C r * X ^ w)).coeff e = 0 := by
  have hP : (C r * X ^ w : K[X]).natDegree ≤ w := (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le w)
  intro e he
  rcases he.lt_or_eq with hlt | heq
  · exact hwt.coeff_eval_eq_zero hP hlt
  · subst heq
    rw [hwt.coeff_eval_top hP, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, h0]

set_option maxHeartbeats 4000000 in
theorem exists_approximant {n w : ℕ} {F : K[X][X]} (hF : F.natDegree ≤ n) (hn : 0 < n)
    (hwt : WtLe w (n * w) F) (r : K) (h0 : (topPart w (n * w) F).eval r = 0)
    (h1 : (derivative (topPart w (n * w) F)).eval r ≠ 0) :
    ∃ P : K[X], P.natDegree ≤ w ∧ P.coeff w = r ∧ ∀ e, n * w - w ≤ e → (F.eval P).coeff e = 0 := by

  suffices ∀ s, s ≤ w → ∃ P : K[X], P.natDegree ≤ w ∧ P.coeff w = r ∧
      ∀ e, n * w - s ≤ e → (F.eval P).coeff e = 0 by
    exact this w le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨C r * X ^ w, (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le w), ?_, ?_⟩
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · simpa using stage_zero hwt r h0
  | succ s ih =>
    intro hs
    obtain ⟨P, hPdeg, hPw, hPe⟩ := ih (Nat.le_of_succ_le hs)
    have hwle : w ≤ n * w := Nat.le_mul_of_pos_left w hn

    set j := w - (s + 1) with hj
    have hjw : j < w := by lia
    have hej : n * w - w + j = n * w - (s + 1) := by lia
    set δ : K := -(F.eval P).coeff (n * w - (s + 1)) / (derivative (topPart w (n * w) F)).eval r
    refine ⟨P + C δ * X ^ j, ?_, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le hPdeg ((natDegree_C_mul_le _ _).trans
        ((natDegree_X_pow_le j).trans hjw.le)))
    · rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by lia), mul_zero, add_zero, hPw]
    · intro e he
      rw [coeff_eval_add_monomial hF hwt hPdeg hjw δ hn e (by lia), hPw]
      split_ifs with heq
      · rw [heq, hej, div_mul_cancel₀ _ h1, add_neg_cancel]
      · rw [add_zero]
        exact hPe e (by lia)

set_option maxHeartbeats 4000000 in
theorem wt_lt_of_eval_approximants {n w D₀ : ℕ} {R : K[X][X]}
    (hRdeg : ∀ k, n ≤ k → R.coeff k = 0) (P : Fin n → K[X]) (hP : ∀ i, (P i).natDegree ≤ w)
    (hinj : Function.Injective fun i => (P i).coeff w)
    (heval : ∀ i e, D₀ ≤ e → ((R.eval (P i)).coeff e) = 0) :
    ∀ k j, D₀ ≤ j + w * k → (R.coeff k).coeff j = 0 := by
  classical
  by_contra hcon
  push Not at hcon

  set S : Finset ℕ := R.support.biUnion fun k => ((R.coeff k).support).image fun j => j + w * k
    with hS
  have hmemS : ∀ {k j}, (R.coeff k).coeff j ≠ 0 → j + w * k ∈ S := by
    intro k j h
    refine mem_biUnion.mpr ⟨k, mem_support_iff.mpr ?_, mem_image.mpr ⟨j, mem_support_iff.mpr h, rfl⟩⟩
    intro hk; rw [hk, coeff_zero] at h; exact h rfl
  obtain ⟨k₀, j₀, hkj₀, hne₀⟩ := hcon
  have hSne : S.Nonempty := ⟨_, hmemS hne₀⟩
  set d := S.max' hSne with hd
  have hdmem : d ∈ S := max'_mem S hSne
  have hdle : ∀ {k j}, (R.coeff k).coeff j ≠ 0 → j + w * k ≤ d := fun h => le_max' S _ (hmemS h)

  have hRd : WtLe w d R := fun k j hj => by
    by_contra h; exact absurd (hdle h) (not_le.mpr hj)
  have hD₀d : D₀ ≤ d := hkj₀.trans (hdle hne₀)

  set ρ := topPart w d R with hρ
  have hρdeg : ρ.natDegree < n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · exfalso
      subst hn0
      obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hdmem
      exact (mem_support_iff.mp hk) (hRdeg k (Nat.zero_le k))
    · rw [Nat.lt_iff_le_pred hnpos]
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hρ, coeff_topPart, hRdeg k (by exact_mod_cast Nat.le_of_pred_lt hk), coeff_zero]
  have hρne : ρ ≠ 0 := by
    obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hdmem
    obtain ⟨j, hj, hjk⟩ := mem_image.mp hk'
    intro h0
    have := congr_arg (fun q => q.coeff k) h0
    simp only [hρ, coeff_topPart, coeff_zero] at this
    rw [← hjk, Nat.add_sub_cancel] at this
    exact (mem_support_iff.mp hj) this
  have hroots : ∀ i, ρ.eval ((P i).coeff w) = 0 := fun i => by
    rw [hρ, ← hRd.coeff_eval_top (hP i), heval i d hD₀d]
  have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero ρ hinj hroots (by simpa using hρdeg)
  exact hρne this

theorem topPart_eq_sum {n w : ℕ} (F : K[X][X]) (hF : F.natDegree ≤ n) :
    topPart w (n * w) F = ∑ k ∈ range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k := by
  ext k
  rw [coeff_topPart, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with hk
  · congr 1
    rw [Nat.mul_sub, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (p := F) (by simp at hk; lia), coeff_zero]

set_option maxHeartbeats 4000000 in
theorem exists_approximants_at_infty (n w : ℕ) (F : K[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (c : K) (hlead : F.coeff n = C c)
    (r : Fin n → K) (hr : Function.Injective r)
    (h0 : ∀ i, (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k).eval (r i) = 0)
    (h1 : ∀ i, (derivative (∑ k ∈ Finset.range (n + 1),
      C ((F.coeff k).coeff (w * (n - k))) * X ^ k)).eval (r i) ≠ 0) :
    ∃ P : Fin n → K[X], (∀ i, (P i).natDegree ≤ w) ∧ (∀ i, (P i).coeff w = r i) ∧
      ∀ k j : ℕ, w * (n - k) ≤ j + w →
        ((F - C (C c) * ∏ i, (X - C (P i))).coeff k).coeff j = 0 := by
  classical

  have hwtF : WtLe w (n * w) F := by
    intro k j hj
    rcases le_or_gt k n with hk | hk
    · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hk
      rw [mul_comm n w] at hj
      exact hwt k j (by rw [Nat.mul_sub]; lia)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hk), coeff_zero]
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  ·
    subst hn0
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun k j hkj => ?_⟩
    have hFC : F = C (C c) := by
      rw [eq_C_of_natDegree_le_zero hF, ← hlead]
    rw [hFC, Finset.univ_eq_empty, prod_empty, mul_one, sub_self, coeff_zero, coeff_zero]
  rw [← topPart_eq_sum F hF] at h0 h1

  choose P hPdeg hPw hPe using fun i => exists_approximant hF hn hwtF (r i) (h0 i) (h1 i)
  refine ⟨P, hPdeg, hPw, ?_⟩

  set R := F - C (C c) * ∏ i, (X - C (P i)) with hRdef
  have hRdeg : ∀ k, n ≤ k → R.coeff k = 0 := by
    intro k hk
    have hmonic : (∏ i, (X - C (P i)) : K[X][X]).Monic := monic_prod_of_monic _ _ fun i _ =>
      monic_X_sub_C (P i)
    have hdegp : (∏ i, (X - C (P i)) : K[X][X]).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (P i)]
      simp
    rcases hk.lt_or_eq with hlt | heq
    · rw [hRdef, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hlt),
        coeff_eq_zero_of_natDegree_lt (by rw [hdegp]; exact hlt), mul_zero, sub_zero]
    · subst heq
      rw [hRdef, coeff_sub, coeff_C_mul, hlead]
      have : (∏ i, (X - C (P i)) : K[X][X]).coeff n = 1 := by
        have h1 := hmonic.coeff_natDegree; rwa [hdegp] at h1
      rw [this, mul_one, sub_self]
  have heval : ∀ i e, n * w - w ≤ e → (R.eval (P i)).coeff e = 0 := by
    intro i e he
    rw [hRdef, eval_sub, eval_mul, eval_C, eval_prod, coeff_sub]
    rw [prod_eq_zero (mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero,
      coeff_zero, sub_zero]
    exact hPe i e he
  have hinj : Function.Injective fun i => (P i).coeff w := by
    intro i j hij; apply hr; simp only [hPw] at hij; exact hij
  intro k j hkj
  refine wt_lt_of_eval_approximants hRdeg P hPdeg hinj heval k j ?_
  rcases le_or_gt k n with hk | hk
  · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hk
    rw [Nat.mul_sub] at hkj
    rw [mul_comm n w]
    lia
  · have : n * w ≤ w * k := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left w hk.le
    lia

end

/-! ## Complex estimates for the distance to a branch -/

section

open Polynomial Finset

noncomputable def bnd (p : ℂ[X]) (d : ℕ) : ℝ := ∑ i ∈ range (d + 1), ‖p.coeff i‖

theorem bnd_nonneg (p : ℂ[X]) (d : ℕ) : 0 ≤ bnd p d := sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eval_le_bnd (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d) {t : ℂ} (ht : 1 ≤ ‖t‖) :
    ‖p.eval t‖ ≤ bnd p d * ‖t‖ ^ d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), bnd, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    (norm_nonneg _)

set_option maxHeartbeats 4000000 in
theorem norm_eval_ge (q : ℂ[X]) {w : ℕ} (hq : q.natDegree ≤ w) {t : ℂ} (ht : 1 ≤ ‖t‖) :
    ‖q.coeff w‖ * ‖t‖ ^ w - bnd (q - C (q.coeff w) * X ^ w) (w - 1) * ‖t‖ ^ (w - 1) ≤ ‖q.eval t‖ := by
  set q' := q - C (q.coeff w) * X ^ w with hq'
  have hq'deg : q'.natDegree ≤ w - 1 := by
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      have : q' = 0 := by
        rw [hq', eq_C_of_natDegree_le_zero hq, coeff_C_zero, pow_zero, mul_one, sub_self]
      rw [this, natDegree_zero]
    · rw [Nat.le_sub_one_iff_lt hw]
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) (Nat.sub_one_lt hw.ne')
      have hi' : w - 1 < i := by exact_mod_cast hi
      rw [hq', coeff_sub, coeff_C_mul, coeff_X_pow]
      have hwi : w ≤ i := by lia
      rcases hwi.lt_or_eq with hlt | heq
      · rw [if_neg hlt.ne', mul_zero, sub_zero]; exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt)
      · subst heq; simp
  have hdecomp : q.eval t = q.coeff w * t ^ w + q'.eval t := by
    rw [hq', eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  have h1 := norm_eval_le_bnd q' hq'deg ht
  rw [hdecomp]
  have h2 : ‖q.coeff w * t ^ w‖ - ‖q'.eval t‖ ≤ ‖q.coeff w * t ^ w + q'.eval t‖ := by
    have := norm_sub_norm_le (q.coeff w * t ^ w) (-q'.eval t)
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_mul, norm_pow] at h2
  linarith only [h1, h2]

theorem eval_map_eval (H : ℂ[X][X]) (t x : ℂ) :
    (H.map (evalRingHom t)).eval x = ∑ k ∈ range (H.natDegree + 1), (H.coeff k).eval t * x ^ k := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map, coe_evalRingHom]

theorem eval_map_factorization (F : ℂ[X][X]) (c : ℂ) {n : ℕ} (P : Fin n → ℂ[X]) (t x : ℂ) :
    (F.map (evalRingHom t)).eval x = c * ∏ i, (x - (P i).eval t) +
      ((F - C (C c) * ∏ i, (X - C (P i))).map (evalRingHom t)).eval x := by
  have : F = C (C c) * ∏ i, (X - C (P i)) + (F - C (C c) * ∏ i, (X - C (P i))) := by ring
  conv_lhs => rw [this]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, map_C,
    map_X, coe_evalRingHom, eval_C, eval_add, eval_mul, eval_prod, eval_sub, eval_X]

set_option maxHeartbeats 4000000 in
theorem root_bound {n : ℕ} (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) (f : ℕ → ℂ) (hf : f n = c) {M : ℝ}
    (hM : 0 ≤ M) (hfk : ∀ k, k < n → ‖f k‖ ≤ ‖c‖ * M ^ (n - k)) {x : ℂ}
    (hx : ∑ k ∈ range (n + 1), f k * x ^ k = 0) : ‖x‖ ≤ 2 * n * M := by
  by_contra hxM
  push Not at hxM
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hxM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMx : M ≤ ‖x‖ := by nlinarith only [hxM, hn1, hM]

  rw [sum_range_succ, hf] at hx
  have heq : ‖c‖ * ‖x‖ ^ n = ‖∑ k ∈ range n, f k * x ^ k‖ := by
    rw [← norm_pow, ← norm_mul, ← norm_neg, show -(c * x ^ n) = ∑ k ∈ range n, f k * x ^ k by
      rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, hx]]

  have hterm : ∀ k ∈ range n, ‖f k * x ^ k‖ ≤ ‖c‖ * (M * ‖x‖ ^ (n - 1)) := by
    intro k hk
    have hkn := mem_range.mp hk
    rw [norm_mul, norm_pow]
    obtain ⟨m, hm, hmk⟩ : ∃ m, n - k = m + 1 ∧ m + k = n - 1 := ⟨n - k - 1, by lia, by lia⟩
    calc ‖f k‖ * ‖x‖ ^ k ≤ ‖c‖ * M ^ (n - k) * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (hfk k hkn) (by positivity)
      _ = ‖c‖ * (M * (M ^ m * ‖x‖ ^ k)) := by
          rw [hm, pow_succ]; ring
      _ ≤ ‖c‖ * (M * (‖x‖ ^ m * ‖x‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMx _) (by positivity)) hM) hcpos.le
      _ = ‖c‖ * (M * ‖x‖ ^ (n - 1)) := by
          rw [← pow_add, hmk]
  have hsum : ‖∑ k ∈ range n, f k * x ^ k‖ ≤ n * (‖c‖ * (M * ‖x‖ ^ (n - 1))) := by
    refine (norm_sum_le _ _).trans ?_
    have := sum_le_sum hterm
    rwa [sum_const, card_range, nsmul_eq_mul] at this

  have hlt : n * (‖c‖ * (M * ‖x‖ ^ (n - 1))) < ‖c‖ * ‖x‖ ^ n := by
    have : ‖x‖ ^ n = ‖x‖ * ‖x‖ ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by lia]
    rw [this]
    have h1 : 0 < ‖x‖ ^ (n - 1) := by positivity
    have h2 : (n : ℝ) * M < ‖x‖ := by nlinarith only [hxM, hnpos, hM]
    calc (n : ℝ) * (‖c‖ * (M * ‖x‖ ^ (n - 1))) = ‖c‖ * ‖x‖ ^ (n - 1) * (n * M) := by ring
      _ < ‖c‖ * ‖x‖ ^ (n - 1) * ‖x‖ := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ‖c‖ * (‖x‖ * ‖x‖ ^ (n - 1)) := by ring
  linarith only [heq, hsum, hlt]

set_option maxHeartbeats 4000000 in
theorem exists_branch_near_root {n w : ℕ} (F : ℂ[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (c : ℂ) (hc : c ≠ 0)
    (hlead : F.coeff n = C c) (P : Fin n → ℂ[X]) (hP : ∀ i, (P i).natDegree ≤ w)
    (hPinj : Function.Injective fun i => (P i).coeff w)
    (hR : ∀ k j : ℕ, w * (n - k) ≤ j + w → ((F - C (C c) * ∏ i, (X - C (P i))).coeff k).coeff j = 0) :
    ∃ C₀ T : ℝ, 0 < C₀ ∧ ∀ t : ℂ, T ≤ ‖t‖ → ∀ x : ℂ, (F.map (Polynomial.evalRingHom t)).IsRoot x →
      ∃ i, ‖x - (P i).eval t‖ ≤ C₀ / ‖t‖ := by
  classical
  set R := F - C (C c) * ∏ i, (X - C (P i)) with hRdef

  by_cases hR0 : R = 0
  · refine ⟨1, 1, one_pos, fun t ht x hx => ?_⟩
    have h := eval_map_factorization F c P t x
    rw [← hRdef, hR0, Polynomial.map_zero, eval_zero, add_zero, hx.eq_zero] at h
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hc)
    exact ⟨i, by rw [sub_eq_zero.mp hi, sub_self, norm_zero]; positivity⟩

  obtain ⟨k₁, j₁, hne₁⟩ : ∃ k j, (R.coeff k).coeff j ≠ 0 := by
    by_contra h; push Not at h
    exact hR0 (Polynomial.ext fun k => Polynomial.ext fun j => by rw [h k j]; simp)
  have hslot₁ : j₁ + w < w * (n - k₁) := not_le.mp fun h => hne₁ (hR k₁ j₁ h)
  have hn2 : 2 ≤ n := by
    by_contra h; push Not at h
    have : n - k₁ ≤ 1 := by lia
    have := Nat.mul_le_mul_left w this; lia
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hslot₁
    · exact h
  have hn : 0 < n := by lia
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc

  have hRcoeff : ∀ k, n - 1 ≤ k → R.coeff k = 0 := fun k hk =>
    Polynomial.ext fun j => by
      rw [coeff_zero]; exact hR k j (by have : n - k ≤ 1 := by lia
                                        have := Nat.mul_le_mul_left w this; lia)
  have hRnat : R.natDegree < n := by
    have : R.natDegree ≤ n - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hRcoeff k hk.le
    lia
  have hRdeg : ∀ k, k + 2 ≤ n → (R.coeff k).natDegree ≤ w * (n - k) - w - 1 := by
    intro k hk
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hR k j ?_
    have hj' : w * (n - k) - w - 1 < j := by exact_mod_cast hj
    lia

  set L : ℝ := 1 + ∑ k ∈ range n, bnd (F.coeff k) (w * (n - k)) / ‖c‖ with hL
  have hL1 : 1 ≤ L := by
    rw [hL]; refine le_add_of_nonneg_right (sum_nonneg fun k _ => div_nonneg (bnd_nonneg _ _) hcpos.le)
  have hLk : ∀ k, k < n → bnd (F.coeff k) (w * (n - k)) ≤ ‖c‖ * L := by
    intro k hk
    have : bnd (F.coeff k) (w * (n - k)) / ‖c‖ ≤ ∑ k ∈ range n, bnd (F.coeff k) (w * (n - k)) / ‖c‖ :=
      single_le_sum (f := fun k => bnd (F.coeff k) (w * (n - k)) / ‖c‖)
        (fun k _ => div_nonneg (bnd_nonneg _ _) hcpos.le) (mem_range.mpr hk)
    rw [div_le_iff₀ hcpos] at this
    rw [hL]
    linarith only [this, hcpos]

  set pairs := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2 with hpairs
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, hn⟩, ⟨1, hn2⟩), by simp [hpairs, Fin.ext_iff]⟩
  set dif : Fin n × Fin n → ℂ[X] := fun p => P p.1 - P p.2 with hdif
  set κ : ℝ := pairs.inf' hpairs_ne fun p => ‖(dif p).coeff w‖ / 2 with hκ
  set T₁ : ℝ := pairs.sup' hpairs_ne fun p =>
    2 * bnd (dif p - C ((dif p).coeff w) * X ^ w) (w - 1) / ‖(dif p).coeff w‖ with hT₁
  have hdw : ∀ p ∈ pairs, (dif p).coeff w ≠ 0 := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (mem_filter.mp hp).2
    rw [hdif]; dsimp only; rw [coeff_sub, sub_ne_zero]
    exact fun h => hp' (hPinj h)
  have hκpos : 0 < κ := by
    rw [hκ, Finset.lt_inf'_iff]
    intro p hp
    exact div_pos (norm_pos_iff.mpr (hdw p hp)) two_pos

  have hsep : ∀ t : ℂ, 1 ≤ ‖t‖ → T₁ ≤ ‖t‖ → ∀ i j, i ≠ j →
      κ * ‖t‖ ^ w ≤ ‖(P i).eval t - (P j).eval t‖ := by
    intro t ht1 htT i j hij
    have hp : (i, j) ∈ pairs := by simp [hpairs, hij]
    have hdeg : (dif (i, j)).natDegree ≤ w := (natDegree_sub_le _ _).trans (max_le (hP i) (hP j))
    have hlow := norm_eval_ge (dif (i, j)) hdeg ht1
    rw [show (dif (i, j)).eval t = (P i).eval t - (P j).eval t by simp [hdif]] at hlow
    set a := ‖(dif (i, j)).coeff w‖
    set Bq := bnd (dif (i, j) - C ((dif (i, j)).coeff w) * X ^ w) (w - 1)
    have hapos : 0 < a := norm_pos_iff.mpr (hdw _ hp)
    have hκle : κ ≤ a / 2 := Finset.inf'_le _ hp
    have hTle : 2 * Bq / a ≤ ‖t‖ := le_trans (Finset.le_sup' (f := fun p =>
      2 * bnd (dif p - C ((dif p).coeff w) * X ^ w) (w - 1) / ‖(dif p).coeff w‖) hp) htT
    have hBq0 : 0 ≤ Bq := bnd_nonneg _ _

    have hpow : ‖t‖ ^ w = ‖t‖ * ‖t‖ ^ (w - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hw1]
    have h1 : Bq * ‖t‖ ^ (w - 1) ≤ a / 2 * ‖t‖ ^ w := by
      rw [hpow]
      have h2 : Bq ≤ a / 2 * ‖t‖ := by
        rw [div_le_iff₀ hapos] at hTle; linarith only [hTle]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : κ * ‖t‖ ^ w ≤ a / 2 * ‖t‖ ^ w := mul_le_mul_of_nonneg_right hκle (by positivity)
    linarith only [h1, h4, hlow]

  set Λ : ℝ := 2 * n * L with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set C₂ : ℝ := ∑ k ∈ range n, bnd (R.coeff k) (w * (n - k) - w - 1) * Λ ^ k with hC₂
  have hC₂0 : 0 ≤ C₂ := sum_nonneg fun k _ => mul_nonneg (bnd_nonneg _ _) (by positivity)

  set C₀ : ℝ := C₂ / (‖c‖ * (κ / 2) ^ (n - 1)) + 1 with hC₀
  have hden : 0 < ‖c‖ * (κ / 2) ^ (n - 1) := by positivity
  have hC₀pos : 0 < C₀ := by rw [hC₀]; positivity
  refine ⟨C₀, max 1 T₁, hC₀pos, fun t ht x hx => ?_⟩
  have ht1 : 1 ≤ ‖t‖ := le_trans (le_max_left _ _) ht
  have htT : T₁ ≤ ‖t‖ := le_trans (le_max_right _ _) ht
  have htpos : 0 < ‖t‖ := lt_of_lt_of_le one_pos ht1

  have hdegF : ∀ k, (F.coeff k).natDegree ≤ w * (n - k) := fun k =>
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hwt k j (by exact_mod_cast hj)

  have hxroot : ∑ k ∈ range (n + 1), (F.coeff k).eval t * x ^ k = 0 := by
    have h : (F.map (evalRingHom t)).eval x = 0 := hx
    rw [eval_map_eval] at h
    rw [← h]
    symm
    refine sum_subset (range_subset_range.mpr (by lia)) fun k _ hk' => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hk'; lia), eval_zero, zero_mul]
  have hxbd : ‖x‖ ≤ Λ * ‖t‖ ^ w := by
    have key := root_bound hn hc (fun k => (F.coeff k).eval t) (by simp [hlead])
      (M := L * ‖t‖ ^ w) (by positivity) ?_ hxroot
    · simpa [hΛ, mul_assoc] using key
    · intro k hk
      calc ‖(F.coeff k).eval t‖ ≤ bnd (F.coeff k) (w * (n - k)) * ‖t‖ ^ (w * (n - k)) :=
            norm_eval_le_bnd _ (hdegF k) ht1
        _ ≤ ‖c‖ * L * ‖t‖ ^ (w * (n - k)) :=
            mul_le_mul_of_nonneg_right (hLk k hk) (by positivity)
        _ ≤ ‖c‖ * L ^ (n - k) * ‖t‖ ^ (w * (n - k)) := by
            gcongr
            exact le_self_pow₀ hL1 (by lia)
        _ = ‖c‖ * (L * ‖t‖ ^ w) ^ (n - k) := by
            rw [mul_pow, ← pow_mul, mul_comm w (n - k)]; ring

  have hRx : ‖(R.map (evalRingHom t)).eval x‖ ≤ C₂ * ‖t‖ ^ (n * w - w - 1) := by
    rw [eval_map_eval]
    have hext : ∑ k ∈ range (R.natDegree + 1), (R.coeff k).eval t * x ^ k =
        ∑ k ∈ range n, (R.coeff k).eval t * x ^ k := by
      refine sum_subset (range_subset_range.mpr (by lia)) fun k _ hk' => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by simp at hk'; lia), eval_zero, zero_mul]
    rw [hext, hC₂, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    have hkn := mem_range.mp hk
    rcases Nat.lt_or_ge k (n - 1) with hk2 | hk2
    · rw [norm_mul, norm_pow]
      have hwk : w * k + 2 * w ≤ w * n := by
        have := Nat.mul_le_mul_left w (show k + 2 ≤ n by lia); rw [Nat.mul_add] at this; lia
      have hexp : w * (n - k) - w - 1 + w * k = n * w - w - 1 := by
        rw [Nat.mul_sub, mul_comm n w]; lia
      calc ‖(R.coeff k).eval t‖ * ‖x‖ ^ k
          ≤ (bnd (R.coeff k) (w * (n - k) - w - 1) * ‖t‖ ^ (w * (n - k) - w - 1)) *
              (Λ * ‖t‖ ^ w) ^ k :=
            mul_le_mul (norm_eval_le_bnd _ (hRdeg k (by lia)) ht1)
              (pow_le_pow_left₀ (norm_nonneg _) hxbd k) (by positivity)
              (mul_nonneg (bnd_nonneg _ _) (by positivity))
        _ = bnd (R.coeff k) (w * (n - k) - w - 1) * Λ ^ k * ‖t‖ ^ (n * w - w - 1) := by
            rw [mul_pow, ← pow_mul, ← hexp, pow_add]; ring
    · rw [hRcoeff k hk2, eval_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (bnd_nonneg _ _) (pow_nonneg hΛ0 k)) (by positivity)

  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_min_image univ (fun i => ‖x - (P i).eval t‖) univ_nonempty
  refine ⟨i₀, ?_⟩
  have hfar : ∀ i, i ≠ i₀ → κ * ‖t‖ ^ w / 2 ≤ ‖x - (P i).eval t‖ := by
    intro i hi
    have h1 := hsep t ht1 htT i₀ i (Ne.symm hi)
    have h2 : ‖(P i₀).eval t - (P i).eval t‖ ≤ ‖x - (P i₀).eval t‖ + ‖x - (P i).eval t‖ := by
      calc ‖(P i₀).eval t - (P i).eval t‖ = ‖(x - (P i).eval t) - (x - (P i₀).eval t)‖ := by
            congr 1; ring
        _ ≤ ‖x - (P i).eval t‖ + ‖x - (P i₀).eval t‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h3 := hi₀ i (mem_univ i)
    linarith only [h1, h2, h3]

  have hprod : ‖c‖ * ∏ i, ‖x - (P i).eval t‖ = ‖(R.map (evalRingHom t)).eval x‖ := by
    have h := eval_map_factorization F c P t x
    rw [← hRdef, show (F.map (evalRingHom t)).eval x = 0 from hx] at h
    have h' : c * ∏ i, (x - (P i).eval t) = -((R.map (evalRingHom t)).eval x) :=
      eq_neg_of_add_eq_zero_left h.symm
    rw [← norm_neg ((R.map (evalRingHom t)).eval x), ← h', norm_mul, norm_prod]

  have hlow : ‖c‖ * (‖x - (P i₀).eval t‖ * (κ * ‖t‖ ^ w / 2) ^ (n - 1)) ≤
      ‖c‖ * ∏ i, ‖x - (P i).eval t‖ := by
    apply mul_le_mul_of_nonneg_left _ hcpos.le
    rw [← mul_prod_erase univ (fun i => ‖x - (P i).eval t‖) (mem_univ i₀)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc (κ * ‖t‖ ^ w / 2) ^ (n - 1) = ∏ _i ∈ univ.erase i₀, (κ * ‖t‖ ^ w / 2) := by
          rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      _ ≤ ∏ i ∈ univ.erase i₀, ‖x - (P i).eval t‖ :=
          prod_le_prod (fun i _ => by positivity) fun i hi => hfar i (ne_of_mem_erase hi)

  set Dκ : ℝ := ‖c‖ * (κ / 2) ^ (n - 1) with hDκ
  have hpowsplit : (κ * ‖t‖ ^ w / 2) ^ (n - 1) = (κ / 2) ^ (n - 1) * ‖t‖ ^ (w * (n - 1)) := by
    rw [show κ * ‖t‖ ^ w / 2 = κ / 2 * ‖t‖ ^ w by ring, mul_pow, ← pow_mul]
  have hexp2 : w * (n - 1) = n * w - w - 1 + 1 := by
    rw [Nat.mul_sub, mul_one, mul_comm n w]
    have : 2 * w ≤ w * n := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left w hn2
    lia
  have hmain : ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ * ‖t‖ ^ (n * w - w - 1) ≤
      C₂ * ‖t‖ ^ (n * w - w - 1) := by
    calc ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ * ‖t‖ ^ (n * w - w - 1)
        = ‖c‖ * (‖x - (P i₀).eval t‖ * (κ * ‖t‖ ^ w / 2) ^ (n - 1)) := by
          rw [hpowsplit, hexp2, pow_succ, hDκ]; ring
      _ ≤ ‖c‖ * ∏ i, ‖x - (P i).eval t‖ := hlow
      _ = ‖(R.map (evalRingHom t)).eval x‖ := hprod
      _ ≤ C₂ * ‖t‖ ^ (n * w - w - 1) := hRx
  have htpow : 0 < ‖t‖ ^ (n * w - w - 1) := by positivity
  have hmain' : ‖x - (P i₀).eval t‖ * Dκ * ‖t‖ ≤ C₂ := le_of_mul_le_mul_right hmain htpow
  have hmain'' : ‖x - (P i₀).eval t‖ * ‖t‖ ≤ C₂ / Dκ := by
    rw [le_div_iff₀ hden]; linarith only [hmain']
  rw [le_div_iff₀ htpos, hC₀]
  exact hmain''.trans (by rw [hDκ]; exact le_add_of_nonneg_right one_pos.le)

end

/-! ## Interpolation on monochromatic arithmetic progressions -/

section

open Polynomial Finset fwdDiff

theorem fwdDiff_iter_natCast (Q : ℂ[X]) (N j : ℕ) :
    ((fwdDiff 1)^[N] fun m : ℕ => Q.eval (m : ℂ)) j = ((fwdDiff (1 : ℂ))^[N] Q.eval) (j : ℂ) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun k _ => ?_
  simp [Nat.cast_add]

theorem fwdDiff_iter_intCast (y : ℕ → ℤ) (N j : ℕ) :
    ((((fwdDiff 1)^[N] y) j : ℤ) : ℂ) = ((fwdDiff 1)^[N] fun m : ℕ => ((y m : ℤ) : ℂ)) j := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  simp [zsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem norm_fwdDiff_iter_lt (e : ℕ → ℂ) (N j : ℕ) {ε : ℝ}
    (he : ∀ k, k ≤ N → ‖e (j + k)‖ < ε) : ‖((fwdDiff 1)^[N] e) j‖ < 2 ^ N * ε := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (he 0 (Nat.zero_le _))
  calc ‖∑ k ∈ range (N + 1), ((-1 : ℤ) ^ (N - k) * N.choose k) • e (j + k • 1)‖
      ≤ ∑ k ∈ range (N + 1), ‖((-1 : ℤ) ^ (N - k) * N.choose k) • e (j + k • 1)‖ := norm_sum_le _ _
    _ < ∑ k ∈ range (N + 1), (N.choose k : ℝ) * ε := by
        apply sum_lt_sum_of_nonempty nonempty_range_add_one
        intro k hk
        rw [zsmul_eq_mul, norm_mul]
        have h1 : ‖(((-1 : ℤ) ^ (N - k) * N.choose k : ℤ) : ℂ)‖ = N.choose k := by
          rw [Complex.norm_intCast]; push_cast; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, Nat.abs_cast]
        rw [h1, smul_eq_mul, mul_one]
        rcases Nat.eq_zero_or_pos (N.choose k) with h0 | hpos
        · exfalso; exact absurd h0 (Nat.choose_ne_zero (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        · exact mul_lt_mul_of_pos_left (he k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (by exact_mod_cast hpos)
    _ = 2 ^ N * ε := by
        rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose N

theorem int_eq_zero_of_norm_lt_one {z : ℤ} (h : ‖(z : ℂ)‖ < 1) : z = 0 := by
  rw [Complex.norm_intCast] at h
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h)

noncomputable def newtonPoly (D : ℕ) (w : ℕ) (d : ℕ → ℤ) : ℚ[X] :=
  C ((D : ℚ)⁻¹) * ∑ k ∈ range (w + 1), C ((d k : ℚ) / k.factorial) * descPochhammer ℚ k

theorem natDegree_newtonPoly (D w : ℕ) (d : ℕ → ℤ) : (newtonPoly D w d).natDegree ≤ w := by
  unfold newtonPoly
  refine (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.lt_succ_iff.mp (mem_range.mp hk)

theorem eval_newtonPoly (D w : ℕ) (d : ℕ → ℤ) (j : ℕ) :
    (newtonPoly D w d).eval (j : ℚ) = (D : ℚ)⁻¹ * ∑ k ∈ range (w + 1), (j.choose k : ℚ) * d k := by
  unfold newtonPoly
  rw [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial ℚ j k,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp

set_option maxHeartbeats 4000000 in
theorem exists_polynomial_eq_on_arithProg {n w L m₀ D : ℕ} (hD : 0 < D) (μ : ℂ)
    (P : Fin n → ℂ[X]) (hP : ∀ i, (P i).natDegree ≤ w) (x : ℕ → ℚ)
    (hint : ∀ m, m₀ ≤ m → ∃ z : ℤ, (D : ℚ) * x m = z)
    (hnear : ∀ m, m₀ ≤ m → ∃ i, ‖(x m : ℂ) - (P i).eval (μ * m)‖ < 1 / ((D : ℝ) * 2 ^ (w + 1))) :
    ∃ a b : ℕ, 0 < a ∧ m₀ ≤ b ∧ ∃ G : ℚ[X], G.natDegree ≤ w ∧
      ∀ j < L, x (b + a * j) = G.eval (j : ℚ) := by
  classical
  set ε : ℝ := 1 / ((D : ℝ) * 2 ^ (w + 1)) with hε
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD

  choose col hcol using fun m => hnear (m₀ + m) (Nat.le_add_right _ _)
  obtain ⟨a, ha, b, c, hmono⟩ := Combinatorics.exists_mono_homothetic_copy (range L) col
  refine ⟨a, m₀ + b, ha, Nat.le_add_right _ _, ?_⟩

  set mj : ℕ → ℕ := fun j => m₀ + b + a * j with hmj
  have hmj' : ∀ j, mj j = m₀ + (a • j + b) := fun j => by simp only [hmj, smul_eq_mul]; ring
  have hclose : ∀ j, j < L → ‖(x (mj j) : ℂ) - (P c).eval (μ * (mj j : ℕ))‖ < ε := by
    intro j hj
    have := hcol (a • j + b)
    rw [hmono j (mem_range.mpr hj)] at this
    rwa [hmj']

  choose y hy using fun j => hint (mj j) (by simp only [hmj]; omega)

  set Q : ℂ[X] := C (D : ℂ) * (P c).comp (C (μ * (m₀ + b : ℕ)) + C (μ * a) * X) with hQ
  have hlin : (C (μ * (m₀ + b : ℕ)) + C (μ * a) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hQdeg : Q.natDegree < w + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_))
    exact (Nat.mul_le_mul (hP c) hlin).trans (mul_one w).le
  have hQeval : ∀ j : ℕ, Q.eval (j : ℂ) = D * (P c).eval (μ * (mj j : ℕ)) := by
    intro j
    simp only [hQ, hmj, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    congr 2
    push_cast
    ring

  set e : ℕ → ℂ := fun j => (x (mj j) : ℂ) - (P c).eval (μ * (mj j : ℕ)) with he
  have hsplit : (fun j : ℕ => ((y j : ℤ) : ℂ)) = (D : ℂ) • e + fun j : ℕ => Q.eval (j : ℂ) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, hQeval]
    have : (((D : ℚ) * x (mj j) : ℚ) : ℂ) = ((y j : ℤ) : ℂ) := by rw [hy j]; norm_cast
    push_cast at this
    rw [← this]
    ring

  have hvan : ∀ j, j + (w + 1) < L → ((fwdDiff 1)^[w + 1] y) j = 0 := by
    intro j hj
    apply int_eq_zero_of_norm_lt_one
    rw [fwdDiff_iter_intCast, hsplit, fwdDiff_iter_add, fwdDiff_iter_const_smul, Pi.add_apply,
      Pi.smul_apply, fwdDiff_iter_natCast, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg,
      Pi.zero_apply, add_zero, smul_eq_mul, norm_mul, Complex.norm_natCast]
    have hlt : ‖((fwdDiff 1)^[w + 1] e) j‖ < 2 ^ (w + 1) * ε :=
      norm_fwdDiff_iter_lt e (w + 1) j fun k hk => hclose (j + k) (by omega)
    calc (D : ℝ) * ‖((fwdDiff 1)^[w + 1] e) j‖ < D * (2 ^ (w + 1) * ε) := mul_lt_mul_of_pos_left hlt hDpos
      _ = 1 := by rw [hε]; field_simp

  set d : ℕ → ℤ := fun k => ((fwdDiff 1)^[k] y) 0 with hd
  have hGN : ∀ j, j < L → y j = ∑ k ∈ range (w + 1), (j.choose k : ℤ) * d k := by
    intro j hj
    have h0 := shift_eq_sum_fwdDiff_iter (1 : ℕ) y j 0
    rw [zero_add, smul_eq_mul, mul_one] at h0
    rw [h0]
    simp only [hd, nsmul_eq_mul]
    apply sum_range_eq_of_vanish
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk), Nat.cast_zero, zero_mul]
    · intro k hk
      rcases lt_or_ge j k with hjk | hjk
      · rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul]
      ·
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm (w + 1) l, Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift]
        rw [sum_eq_zero, mul_zero]
        intro i hi
        rw [zero_add, smul_eq_mul, smul_eq_mul, mul_one, hvan i (by have := mem_range.mp hi; omega),
          mul_zero]
  refine ⟨newtonPoly D w d, natDegree_newtonPoly D w d, fun j hj => ?_⟩
  rw [eval_newtonPoly]
  have hyj : (y j : ℚ) = ∑ k ∈ range (w + 1), (j.choose k : ℚ) * d k := by
    rw [hGN j hj]; push_cast; rfl
  rw [← hyj, ← hy j, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hD.ne'), one_mul]

end

/-! ## Specialisation for a weighted family with separable leading form -/

section

open Polynomial Finset

section Homs

variable {R S : Type*} [CommRing R] [CommRing S]

theorem eval_eval_eq_eval_map (H : R[X][X]) (G : R[X]) (r : R) :
    (H.eval G).eval r = (H.map (evalRingHom r)).eval (G.eval r) := by
  rw [← coe_evalRingHom, ← eval₂_id (p := H) (x := G), hom_eval₂, RingHom.comp_id, eval_map,
    coe_evalRingHom]

theorem ringHom_eval (H : R[X][X]) (G : R[X]) (ψ : R[X] →+* S) :
    ψ (H.eval G) = (H.map ψ).eval (ψ G) := by
  rw [← eval₂_id (p := H) (x := G), hom_eval₂, RingHom.comp_id, eval_map]

theorem map_evalRingHom_comp (F : R[X][X]) (ℓ : R[X]) (r : R) :
    (F.map (compRingHom ℓ)).map (evalRingHom r) = F.map (evalRingHom (ℓ.eval r)) := by
  rw [Polynomial.map_map]
  congr 1
  ext p <;> simp

end Homs

noncomputable def commonDen (F : ℚ[X][X]) (n N : ℕ) : ℕ :=
  ∏ k ∈ range (n + 1), ∏ j ∈ range (N + 1), ((F.coeff k).coeff j).den

theorem commonDen_pos (F : ℚ[X][X]) (n N : ℕ) : 0 < commonDen F n N :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

theorem den_dvd_commonDen (F : ℚ[X][X]) {n N k j : ℕ} (hk : k ≤ n) (hj : j ≤ N) :
    ((F.coeff k).coeff j).den ∣ commonDen F n N :=
  (Finset.dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ j ∈ range (N + 1), ((F.coeff k).coeff j).den)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem exists_int_of_den_dvd {q : ℚ} {E : ℕ} (h : q.den ∣ E) : ∃ z : ℤ, (E : ℚ) * q = z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u * q.num, ?_⟩
  rw [hu]; push_cast
  rw [mul_comm (q.den : ℚ) u, mul_assoc, Rat.den_mul_eq_num]

theorem exists_int_coeff (F : ℚ[X][X]) {n w : ℕ} (hF : F.natDegree ≤ n)
    (hdeg : ∀ k, (F.coeff k).natDegree ≤ w * n) (t₀ : ℤ) (k : ℕ) :
    ∃ z : ℤ, (commonDen F n (w * n) : ℚ) * (F.coeff k).eval (t₀ : ℚ) = z := by
  rcases le_or_gt k n with hk | hk
  · rw [eval_eq_sum_range, mul_sum]
    have : ∀ j ∈ range ((F.coeff k).natDegree + 1),
        ∃ z : ℤ, (commonDen F n (w * n) : ℚ) * ((F.coeff k).coeff j * (t₀ : ℚ) ^ j) = z := by
      intro j hj
      have hj' : j ≤ w * n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (hdeg k)
      obtain ⟨z, hz⟩ := exists_int_of_den_dvd (den_dvd_commonDen F hk hj')
      exact ⟨z * t₀ ^ j, by rw [← mul_assoc, hz]; push_cast; ring⟩
    choose z hz using this
    refine ⟨∑ j ∈ (range ((F.coeff k).natDegree + 1)).attach, z j j.2, ?_⟩
    rw [← sum_attach]; push_cast
    exact sum_congr rfl fun j _ => hz j j.2
  · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hk), eval_zero, mul_zero]; simp⟩

set_option maxHeartbeats 4000000 in
theorem exists_uniform_den (F : ℚ[X][X]) {n w : ℕ} (hF : F.natDegree ≤ n)
    (hdeg : ∀ k, (F.coeff k).natDegree ≤ w * n) {c : ℚ} (hc : c ≠ 0) (hlead : F.coeff n = C c) :
    ∃ D : ℕ, 0 < D ∧ ∀ (t₀ : ℤ) (x : ℚ), (F.map (evalRingHom (t₀ : ℚ))).IsRoot x →
      ∃ z : ℤ, (D : ℚ) * x = z := by
  set E := commonDen F n (w * n) with hE
  have hEpos : 0 < E := commonDen_pos F n (w * n)

  obtain ⟨zc, hzc⟩ : ∃ z : ℤ, (E : ℚ) * c = z := by
    have := exists_int_coeff F hF hdeg 0 n
    rwa [hlead, eval_C] at this
  have hzc0 : zc ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_eq_zero, Nat.cast_eq_zero] at hzc
    exact hzc.elim (fun h => hEpos.ne' h) hc
  refine ⟨zc.natAbs, Int.natAbs_pos.mpr hzc0, fun t₀ x hx => ?_⟩

  choose z hz using fun k => exists_int_coeff F hF hdeg t₀ k
  set G : ℤ[X] := ∑ k ∈ range (n + 1), C (z k) * X ^ k with hG
  have hGcoeff : ∀ k, G.coeff k = if k < n + 1 then z k else 0 := fun k => by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  have hGmap : G.map (Int.castRingHom ℚ) = C (E : ℚ) * F.map (evalRingHom (t₀ : ℚ)) := by
    ext k
    rw [coeff_map, hGcoeff, coeff_C_mul, coeff_map, coe_evalRingHom, hz k]
    split_ifs with hk
    · simp
    · have h0 := hz k
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF (by lia)), eval_zero, mul_zero] at h0
      simp only [eq_intCast, Int.cast_zero]
      exact_mod_cast h0
  have hGn : G.coeff n = zc := by
    rw [hGcoeff, if_pos (Nat.lt_succ_self n)]
    have := hz n
    rw [hlead, eval_C, hzc] at this
    exact_mod_cast this.symm
  have hGdeg : G.natDegree ≤ n := by
    rw [hG]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_X_pow_le k).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hGnat : G.natDegree = n := by
    refine le_antisymm hGdeg (le_natDegree_of_ne_zero ?_)
    rw [hGn]; exact hzc0
  have hGlead : G.leadingCoeff = zc := by rw [leadingCoeff, hGnat, hGn]

  have hroot : aeval x G = 0 := by
    rw [aeval_def, ← eval_map, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hGmap, eval_mul,
      eval_C, hx.eq_zero, mul_zero]

  obtain ⟨u, hu⟩ := (hGlead ▸ den_dvd_of_is_root hroot :
    ((IsFractionRing.den ℤ x : ℤ)) ∣ zc)
  have hx' : x * ((IsFractionRing.den ℤ x : ℤ) : ℚ) = (IsFractionRing.num ℤ x : ℚ) := by
    have := IsLocalization.mk'_spec ℚ (IsFractionRing.num ℤ x) (IsFractionRing.den ℤ x)
    rw [IsFractionRing.mk'_num_den] at this
    simpa using this
  have key : (zc : ℚ) * x = ((u * IsFractionRing.num ℤ x : ℤ) : ℚ) := by
    rw [hu]; push_cast
    rw [← hx']; ring
  have hq : ((zc.natAbs : ℕ) : ℚ) = |(zc : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rcases abs_choice (zc : ℚ) with h | h
  · exact ⟨u * IsFractionRing.num ℤ x, by rw [hq, h, key]⟩
  · exact ⟨-(u * IsFractionRing.num ℤ x), by rw [hq, h, neg_mul, key]; push_cast; ring⟩

theorem isRoot_complexify (F : ℚ[X][X]) (t₀ x : ℚ) (hx : (F.map (evalRingHom t₀)).IsRoot x) :
    ((F.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t₀ : ℂ)))).IsRoot (x : ℂ) := by
  have hι : ∀ q : ℚ, algebraMap ℚ ℂ q = (q : ℂ) := fun q => rfl
  have hmap : (F.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom ((t₀ : ℂ))) =
      (F.map (evalRingHom t₀)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext p <;> simp [hι]
  rw [IsRoot, hmap, eval_map, ← hι x, eval₂_at_apply, hx.eq_zero, map_zero]

set_option maxHeartbeats 4000000 in
theorem exists_forall_not_isRoot_of_weighted (n w : ℕ) (F : ℚ[X][X]) (hF : F.natDegree ≤ n)
    (hwt : ∀ k j : ℕ, w * (n - k) < j → (F.coeff k).coeff j = 0) (hlead : (F.coeff n).coeff 0 ≠ 0)
    (hsep : (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k : ℚ[X]).Separable)
    (hroot : ∀ g : ℚ[X], F.eval g ≠ 0) (M : ℕ) (hM : M ≠ 0) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ, ¬ (F.map (evalRingHom ((M : ℚ) * m))).IsRoot x := by
  classical
  by_contra hcon
  push Not at hcon

  set c : ℚ := (F.coeff n).coeff 0 with hc
  have hleadC : F.coeff n = C c := by
    ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_C_zero]
    · rw [coeff_C, if_neg hj.ne', hwt n j (by rw [Nat.sub_self, mul_zero]; exact hj)]
  have hdegF : ∀ k, (F.coeff k).natDegree ≤ w * (n - k) := fun k =>
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hwt k j hj
  have hdegF' : ∀ k, (F.coeff k).natDegree ≤ w * n := fun k =>
    (hdegF k).trans (Nat.mul_le_mul_left w (Nat.sub_le n k))

  obtain ⟨D, hD, hDint⟩ := exists_uniform_den F hF hdegF' hlead hleadC

  set Fc : ℂ[X][X] := F.map (mapRingHom (algebraMap ℚ ℂ)) with hFc
  have hFcdeg : Fc.natDegree ≤ n := natDegree_map_le.trans hF
  have hFccoeff : ∀ k j, (Fc.coeff k).coeff j = algebraMap ℚ ℂ ((F.coeff k).coeff j) :=
    fun k j => by rw [hFc, coeff_map, coe_mapRingHom, coeff_map]
  have hwtc : ∀ k j : ℕ, w * (n - k) < j → (Fc.coeff k).coeff j = 0 := fun k j h => by
    rw [hFccoeff, hwt k j h, map_zero]
  have hleadc : Fc.coeff n = C (algebraMap ℚ ℂ c) := by
    rw [hFc, coeff_map, coe_mapRingHom, hleadC, map_C]
  have hcC : algebraMap ℚ ℂ c ≠ 0 := (_root_.map_ne_zero _).mpr hlead

  set Tc : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C ((Fc.coeff k).coeff (w * (n - k))) * X ^ k
    with hTc
  have hTmap : Tc = (∑ k ∈ Finset.range (n + 1), C ((F.coeff k).coeff (w * (n - k))) * X ^ k :
      ℚ[X]).map (algebraMap ℚ ℂ) := by
    rw [hTc, Polynomial.map_sum]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hFccoeff]
  have hTcsep : Tc.Separable := by rw [hTmap]; exact hsep.map
  have hTc0 : Tc ≠ 0 := hTcsep.ne_zero
  have hTcdeg : Tc.natDegree = n := by
    have hle : Tc.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans
        (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    rw [hTc, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range,
      Nat.lt_succ_self, if_true, Nat.sub_self, hFccoeff]
    exact hcC
  have hcard : Tc.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hTcdeg]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = Tc.roots := Quotient.exists_rep Tc.roots
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hcard]
  have hlnodup : l.Nodup := by rw [← Multiset.coe_nodup, hl]; exact nodup_roots hTcsep
  set r : Fin n → ℂ := fun i => l.get (Fin.cast hlen.symm i) with hr
  have hrinj : Function.Injective r := by
    intro i j hij
    have := (List.nodup_iff_injective_get.mp hlnodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hrmem : ∀ i, r i ∈ Tc.roots := fun i => by rw [← hl]; exact Multiset.mem_coe.mpr (List.get_mem _ _)
  have h0 : ∀ i, Tc.eval (r i) = 0 := fun i => (mem_roots hTc0).mp (hrmem i)
  have h1 : ∀ i, (derivative Tc).eval (r i) ≠ 0 := fun i => by
    have := hTcsep.aeval_derivative_ne_zero (x := r i) (by rw [coe_aeval_eq_eval]; exact h0 i)
    rwa [coe_aeval_eq_eval] at this

  obtain ⟨P, hPdeg, hPw, hRslot⟩ :=
    exists_approximants_at_infty n w Fc hFcdeg hwtc (algebraMap ℚ ℂ c) hleadc r hrinj h0 h1
  have hPinj : Function.Injective fun i => (P i).coeff w := by
    intro i j h; apply hrinj; simpa only [hPw] using h

  obtain ⟨C₀, T₀, hC₀, hest⟩ :=
    exists_branch_near_root Fc hFcdeg hwtc (algebraMap ℚ ℂ c) hcC hleadc P hPdeg hPinj hRslot

  set ε : ℝ := 1 / ((D : ℝ) * 2 ^ (w + 1)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  set m₁ : ℕ := max m₀ (⌈T₀ / M⌉₊ + ⌈C₀ / (ε * M)⌉₊ + 1) with hm₁
  have hnormMm : ∀ m : ℕ, ‖((M : ℂ) * m)‖ = (M : ℝ) * m := fun m => by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hm₁' : ∀ m, m₁ ≤ m → ⌈T₀ / M⌉₊ + ⌈C₀ / (ε * M)⌉₊ + 1 ≤ m := fun m hm =>
    le_trans (le_max_right _ _) hm
  have hm₁T : ∀ m, m₁ ≤ m → T₀ ≤ ‖((M : ℂ) * m)‖ := fun m hm => by
    rw [hnormMm]
    have h1 : (⌈T₀ / M⌉₊ : ℝ) ≤ m := by
      have := hm₁' m hm
      exact_mod_cast (by omega : ⌈T₀ / M⌉₊ ≤ m)
    have h2 : T₀ / M ≤ m := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hMpos] at h2; linarith only [h2]
  have hm₁ε : ∀ m, m₁ ≤ m → C₀ / ‖((M : ℂ) * m)‖ < ε := fun m hm => by
    rw [hnormMm]
    have h1 : (⌈C₀ / (ε * M)⌉₊ : ℝ) + 1 ≤ m := by
      have := hm₁' m hm
      exact_mod_cast (by omega : ⌈C₀ / (ε * M)⌉₊ + 1 ≤ m)
    have h2 : C₀ / (ε * M) < m := lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)) h1
    have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) h2
    rw [div_lt_iff₀ (by positivity)] at h2 ⊢
    linarith only [h2]

  choose xs hxs using hcon
  set x : ℕ → ℚ := fun m => if h : m₀ ≤ m then xs m h else 0 with hxdef
  have hxroot : ∀ m, m₀ ≤ m → (F.map (evalRingHom ((M : ℚ) * m))).IsRoot (x m) := fun m h => by
    simp only [hxdef, dif_pos h]; exact hxs m h
  have hm₀₁ : m₀ ≤ m₁ := le_max_left _ _
  have hint : ∀ m, m₁ ≤ m → ∃ z : ℤ, (D : ℚ) * x m = z := fun m hm => by
    have e : (((M * m : ℕ) : ℤ) : ℚ) = (M : ℚ) * m := by push_cast; ring
    exact hDint _ (x m) (by rw [e]; exact hxroot m (hm₀₁.trans hm))
  have hnear : ∀ m, m₁ ≤ m → ∃ i, ‖(x m : ℂ) - (P i).eval ((M : ℂ) * m)‖ < ε := fun m hm => by
    have hcx : (Fc.map (evalRingHom ((M : ℂ) * m))).IsRoot ((x m : ℚ) : ℂ) := by
      have := isRoot_complexify F ((M : ℚ) * m) (x m) (hxroot m (hm₀₁.trans hm))
      push_cast at this
      exact this
    obtain ⟨i, hi⟩ := hest ((M : ℂ) * m) (hm₁T m hm) _ hcx
    exact ⟨i, lt_of_le_of_lt hi (hm₁ε m hm)⟩
  obtain ⟨a, b, ha, hb, G, hGdeg, hGeval⟩ := exists_polynomial_eq_on_arithProg (L := n * w + 1)
    hD ((M : ℂ)) P hPdeg x hint hnear

  set ℓ : ℚ[X] := C ((M : ℚ) * b) + C ((M : ℚ) * a) * X with hℓ
  have hℓdeg : ℓ.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C]; exact Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  set H : ℚ[X] := (F.map (compRingHom ℓ)).eval G with hH
  have hHeval : ∀ j : ℕ, j < n * w + 1 → H.eval (j : ℚ) = 0 := fun j hj => by
    rw [hH, eval_eval_eq_eval_map, map_evalRingHom_comp]
    have hℓj : ℓ.eval (j : ℚ) = (M : ℚ) * (b + a * j : ℕ) := by
      simp only [hℓ, eval_add, eval_mul, eval_C, eval_X]; push_cast; ring
    rw [hℓj, ← hGeval j hj]
    exact hxroot (b + a * j) (hm₀₁.trans (hb.trans (Nat.le_add_right _ _)))
  have hHdeg : H.natDegree ≤ n * w := by
    rw [hH, eval_eq_sum_range]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    rw [coeff_map, coe_compRingHom_apply]
    rcases le_or_gt k n with hkn | hkn
    · have hwk : w * k ≤ w * n := Nat.mul_le_mul_left w hkn
      calc ((F.coeff k).comp ℓ * G ^ k).natDegree
          ≤ ((F.coeff k).comp ℓ).natDegree + (G ^ k).natDegree := natDegree_mul_le
        _ ≤ w * (n - k) * 1 + k * w :=
            Nat.add_le_add (natDegree_comp_le.trans (Nat.mul_le_mul (hdegF k) hℓdeg))
              (natDegree_pow_le.trans (Nat.mul_le_mul_left k hGdeg))
        _ = n * w := by rw [mul_one, Nat.mul_sub, mul_comm k w, Nat.sub_add_cancel hwk, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hkn), zero_comp, zero_mul,
        natDegree_zero]
      exact Nat.zero_le _
  have hH0 : H = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero H
      (f := fun j : Fin (n * w + 1) => ((j : ℕ) : ℚ)) (Nat.cast_injective.comp Fin.val_injective)
      (fun j => hHeval j j.2) ?_
    simpa using Nat.lt_succ_of_le hHdeg

  have hMa : ((M : ℚ) * a) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (Nat.cast_ne_zero.mpr ha.ne')
  set ℓ' : ℚ[X] := C ((M : ℚ) * a)⁻¹ * (X - C ((M : ℚ) * b)) with hℓ'
  have hℓℓ' : ℓ.comp ℓ' = X := by
    rw [hℓ, hℓ']
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hMa, C_1, one_mul, add_sub_cancel]
  have hid : (compRingHom ℓ').comp (compRingHom ℓ) = RingHom.id _ := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_compRingHom_apply, RingHom.id_apply]
    rw [comp_assoc, hℓℓ', comp_X]
  have hg : F.eval (G.comp ℓ') = 0 := by
    have := congrArg (compRingHom ℓ') hH0
    rw [map_zero, hH, ringHom_eval, Polynomial.map_map, hid, Polynomial.map_id,
      coe_compRingHom_apply] at this
    exact this
  exact hroot _ hg

end

/-! ## Weight ten for the 3-division polynomial of a short model -/

section

open Polynomial

theorem psi3_short {S : Type*} [CommRing S] (a b : S) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve S).Ψ₃ = C 3 * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X
      + C (-a ^ 2) := by
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, map_ofNat, map_neg, map_add, map_sub, map_mul, map_pow, map_zero]
  ring

/- The Bézout identity for a short model uses only two coefficients. -/
set_option maxHeartbeats 800000 in
theorem separable_psi3_short (a b : ℚ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Ψ₃.Separable := by
  rw [separable_def', psi3_short]
  let d : ℚ := 4 * (4 * a ^ 3 + 27 * b ^ 2)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) h
  have hk : C d⁻¹ * C d = 1 := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  refine ⟨C d⁻¹ * (-12 * X ^ 2 - 16 * C a), C d⁻¹ * (3 * X ^ 3 + 7 * C a * X + 9 * C b), ?_⟩
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [d, map_neg, map_mul, map_pow, map_add, map_ofNat] at hk ⊢
  linear_combination hk

theorem coeff_psi3_short {S : Type*} [CommRing S] (a b : S) (k : ℕ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve S).Ψ₃.coeff k =
      if k = 4 then 3 else if k = 2 then 6 * a else if k = 1 then 12 * b else if k = 0 then -a ^ 2
        else 0 := by
  rw [psi3_short]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

theorem coeff_psi3_coeff_eq_zero (a b : ℚ[X]) (ha : a.natDegree ≤ 20) (hb : b.natDegree ≤ 30)
    (k j : ℕ) (hkj : 10 * (4 - k) < j) :
    (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff j = 0 := by
  rw [coeff_psi3_short]
  split_ifs with h4 h2 h1 h0
  ·
    subst h4
    have hj : j ≠ 0 := by omega
    rw [show (3 : ℚ[X]) = C 3 from rfl, coeff_C, if_neg hj]
  ·
    subst h2
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 20 < j by omega))
    rw [show (6 : ℚ[X]) = C 6 from rfl]
    exact (natDegree_C_mul_le _ _).trans ha
  ·
    subst h1
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 30 < j by omega))
    rw [show (12 : ℚ[X]) = C 12 from rfl]
    exact (natDegree_C_mul_le _ _).trans hb
  ·
    subst h0
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ (show 40 < j by omega))
    rw [natDegree_neg]
    exact natDegree_pow_le.trans (by omega)
  · exact coeff_zero j

theorem coeff_psi3_four (a b : ℚ[X]) :
    (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 4).coeff 0 = 3 := by
  rw [coeff_psi3_short, if_pos rfl, show (3 : ℚ[X]) = C 3 from rfl, coeff_C_zero]

set_option maxHeartbeats 4000000 in
theorem topForm_psi3 (a b : ℚ[X]) (ha : a.natDegree ≤ 20) :
    (∑ k ∈ Finset.range (4 + 1),
        C ((((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff (10 * (4 - k))) * X ^ k
      : ℚ[X]) = (⟨0, 0, 0, a.coeff 20, b.coeff 30⟩ : WeierstrassCurve ℚ).Ψ₃ := by

  have c0 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 0).coeff 40 = -a.coeff 20 ^ 2 := by
    rw [coeff_psi3_short]
    simp only [show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
      if_false, if_true, coeff_neg]
    rw [show (40 : ℕ) = 2 * 20 by norm_num, coeff_pow_of_natDegree_le ha]
  have c1 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 1).coeff 30 = 12 * b.coeff 30 := by
    rw [coeff_psi3_short]
    simp only [show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 2 by decide, if_false, if_true]
    rw [show (12 : ℚ[X]) = C 12 from rfl, coeff_C_mul]
  have c2 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 2).coeff 20 = 6 * a.coeff 20 := by
    rw [coeff_psi3_short]
    simp only [show (2 : ℕ) ≠ 4 by decide, if_false, if_true]
    rw [show (6 : ℚ[X]) = C 6 from rfl, coeff_C_mul]
  have c3 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 3).coeff 10 = 0 := by
    rw [coeff_psi3_short]
    simp only [show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, if_false, coeff_zero]
  have c4 : (((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff 4).coeff 0 = 3 :=
    coeff_psi3_four a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num only [Nat.sub_self, Nat.mul_zero]
  rw [c0, c1, c2, c3, c4, psi3_short]
  simp only [map_ofNat, map_neg, map_mul, map_pow, map_zero]
  ring

theorem map_psi3_eval (a b : ℚ[X]) (t₀ : ℚ) :
    ((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).map (evalRingHom t₀) =
      (⟨0, 0, 0, a.eval t₀, b.eval t₀⟩ : WeierstrassCurve ℚ).Ψ₃ := by
  rw [← WeierstrassCurve.map_Ψ₃]
  congr 1
  simp [WeierstrassCurve.map]

theorem exists_forall_not_isRoot_psi3_specialization (a b : ℚ[X]) (ha : a.natDegree ≤ 20)
    (hb : b.natDegree ≤ 30) (hinf : 4 * a.coeff 20 ^ 3 + 27 * b.coeff 30 ^ 2 ≠ 0)
    (hroot : ∀ g : ℚ[X], (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃.eval g ≠ 0)
    (M : ℕ) (hM : M ≠ 0) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ x : ℚ,
      ¬ (⟨0, 0, 0, a.eval ((M : ℚ) * m), b.eval ((M : ℚ) * m)⟩ : WeierstrassCurve ℚ).Ψ₃.IsRoot x := by
  have hsep : (∑ k ∈ Finset.range (4 + 1),
      C ((((⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃).coeff k).coeff (10 * (4 - k))) * X ^ k :
        ℚ[X]).Separable := by
    rw [topForm_psi3 a b ha]
    exact separable_psi3_short _ _ hinf
  obtain ⟨m, hm, hnone⟩ := exists_forall_not_isRoot_of_weighted 4 10
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ[X]).Ψ₃ (WeierstrassCurve.natDegree_Ψ₃_le _)
    (coeff_psi3_coeff_eq_zero a b ha hb) (by rw [coeff_psi3_four]; norm_num) hsep hroot M hM m₀
  exact ⟨m, hm, fun x hx => hnone x (by rwa [map_psi3_eval])⟩

end

end HasseWeilSpecialisation

theorem prove : WilesSwitchred.H3 :=
  HasseWeilSpecialisation.exists_forall_not_isRoot_psi3_specialization

end WilesHilbert

/-!
# Recovering the trace from one nonzero five-torsion point

An injection on torsion suffices at every prime of good reduction.
Use the same lift of Frobenius on both curves and transport its quadratic
equation along the given equivalence. The two equations differ only by
an integer multiple of a point of order five.
-/

section TorsionDescent

-- Adapted from Fermat's Last Theorem in Lean 4. Copyright 2026 Anthropic, PBC.
-- Divisibility sequence predicates from Mathlib. Copyright 2024 David Kurniadi Angdinata.
-- Both licensed under Apache-2.0.

/-!
# Descent of two five-torsion bases

Count the geometric five-torsion by division polynomials and a regular fibre.
Transport a basis across an equivariant isomorphism, then adjoin all coordinates
of the two bases and take a finite Galois closure. An embedding into the complex
numbers realises this field as a subfield. Each of its automorphisms lifts to
the algebraic closure, so both bases give the same action.
-/

section IsEllDivSequence430

universe u

variable {R : Type u} [CommRing R]

variable (W : ℤ → R)

def IsEllSequence' : Prop :=
  ∀ m n r : ℤ, W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

def IsDivSequence' : Prop :=
  ∀ m n : ℕ, m ∣ n → W m ∣ W n

def IsEllDivSequence' : Prop :=
  IsEllSequence' W ∧ IsDivSequence' W

lemma isEllSequence'_id : IsEllSequence' id :=
  fun _ _ _ => by simp_rw [id_eq]; ring1

variable {W}

lemma IsEllSequence'.smul (h : IsEllSequence' W) (x : R) : IsEllSequence' (x • W) :=
  fun m n r => by
    linear_combination (norm := (simp_rw [Pi.smul_apply, smul_eq_mul]; ring1)) x ^ 4 * h m n r

lemma IsDivSequence'.smul (h : IsDivSequence' W) (x : R) : IsDivSequence' (x • W) :=
  fun m n r => mul_dvd_mul_left x <| h m n r

end IsEllDivSequence430

namespace WeierstrassCurve

instance instIsEllipticBaseChange {R : Type*} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange A).IsElliptic :=
  inferInstanceAs <| (W.map (algebraMap R A)).IsElliptic

end WeierstrassCurve

section PortEllSequenceCore

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : ℤ → R)
variable {F} [FunLike F R S] [RingHomClass F R S] (f : F)

open scoped nonZeroDivisors

namespace EllSequence

def addMulSub (m n : ℤ) : R := W ((m + n).tdiv 2) * W ((m - n).tdiv 2)

def rel₄ (a b c d : ℤ) : R :=
  addMulSub W a b * addMulSub W c d
    - addMulSub W a c * addMulSub W b d + addMulSub W a d * addMulSub W b c

def net (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r
    - W (p + r + s) * W (p - r) * W (q + s) * W q
    + W (q + r + s) * W (q - r) * W (p + s) * W p

variable {W} in
lemma net_eq_rel₄ {p q r s : ℤ} :
    net W p q r s = rel₄ W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [net, rel₄, addMulSub, add_add_add_comm _ s, add_sub_add_comm, sub_self, add_zero,
    add_assoc, ← two_mul, add_sub_cancel_right, ← left_distrib, ← mul_sub_left_distrib,
    Int.mul_tdiv_cancel_left _ two_ne_zero]
  ring

def Rel₃ (m n r : ℤ) : Prop :=
  W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

lemma _root_.isEllSequence_iff_rel₃ : IsEllSequence' W ↔ ∀ m n r : ℤ, Rel₃ W m n r :=
  Iff.rfl

def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

theorem invar_of_net (net_eq_zero : ∀ p q r s, net W p q r s = 0) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  simp_rw [invarNum, invarDenom]
  linear_combination (norm := (simp_rw [net]; ring_nf))
    net_eq_zero m n s 0 * W m * W n * W (2 * s) ^ 2
      - (net_eq_zero m n s s * W (m - s) * W (n - s)
        + net_eq_zero (m - s) (n - s) s s * W (m + s) * W (n + s)
        - net_eq_zero (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

lemma net_add_sub_iff (m n : ℤ) :
    net W (m + n) m (m - n) n = 0 ↔
      W (2 * (m + n)) * W (m - n) * W m * W n =
        (W (2 * m + n) * W (2 * n) * W m - W (m + 2 * n) * W (2 * m) * W n) * W (m + n) := by
  rw [net]; conv_rhs => rw [← sub_eq_zero]
  ring_nf

lemma addMulSub_even (m n : ℤ) : addMulSub W (2 * m) (2 * n) = W (m + n) * W (m - n) := by
  simp_rw [addMulSub, ← left_distrib, ← mul_sub_left_distrib, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma addMulSub_odd (m n : ℤ) :
    addMulSub W (2 * m + 1) (2 * n + 1) = W (m + n + 1) * W (m - n) := by
  have h k := Int.mul_tdiv_cancel_left k two_ne_zero
  rw [addMulSub, ← h (m + n + 1), ← h (m - n)]; congr <;> ring

lemma addMulSub_same (zero : W 0 = 0) (m : ℤ) : addMulSub W m m = 0 := by
  rw [addMulSub, sub_self, Int.zero_tdiv, zero, mul_zero]

lemma addMulSub_neg₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W (-m) n = addMulSub W m n := by
  simp_rw [addMulSub, ← neg_add', neg_add_eq_sub, ← neg_sub m, Int.neg_tdiv, neg]; ring

lemma addMulSub_neg₁ (m n : ℤ) : addMulSub W m (-n) = addMulSub W m n := by
  rw [addMulSub, addMulSub, mul_comm]; abel_nf

lemma addMulSub_abs₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W |m| n = addMulSub W m n := by
  obtain h | h := abs_choice m <;> simp only [h, addMulSub_neg₀ W neg]

lemma addMulSub_abs₁ (m n : ℤ) : addMulSub W m |n| = addMulSub W m n := by
  obtain h | h := abs_choice n <;> simp only [h, addMulSub_neg₁]

lemma addMulSub_swap (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W m n = - addMulSub W n m := by
  rw [addMulSub, addMulSub, ← neg_sub, Int.neg_tdiv, neg]; ring_nf

section transf

variable (a b c d : ℤ)

def StrictAnti₄ : Prop := 0 ≤ d ∧ d < c ∧ c < b ∧ b < a

def HaveSameParity₄ : Prop :=
  a.negOnePow = b.negOnePow ∧ b.negOnePow = c.negOnePow ∧ c.negOnePow = d.negOnePow

def avg₄ : ℤ := (a + b + c + d) / 2

namespace HaveSameParity₄
open Int Equiv

variable {W a b c d} (same : HaveSameParity₄ a b c d)

include same in
lemma even_sum : Even (a + b + c + d) := by
  simp_rw [← negOnePow_eq_one_iff, negOnePow_add,
    same.1, same.2.1, same.2.2, units_mul_self, one_mul, units_mul_self]

include same in
lemma avg₄_add_avg₄ : avg₄ a b c d + avg₄ a b c d = a + b + c + d := by
  rw [← two_mul]; exact Int.mul_ediv_cancel' same.even_sum.two_dvd

include same in
lemma same₀₃ : a.negOnePow = d.negOnePow := by rw [same.1, same.2.1, same.2.2]

include same in
protected lemma abs : HaveSameParity₄ |a| |b| |c| |d| := by
  simpa only [HaveSameParity₄, negOnePow_abs] using same

lemma perm (σ : Perm (Fin 4)) :
    ∀ t : Fin 4 → ℤ, HaveSameParity₄ (t 0) (t 1) (t 2) (t 3) →
      HaveSameParity₄ (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (fun _ ↦ id) (fun σ τ _ _ hσ hτ t same ↦ ?_) this
  on_goal 2 => simp_rw [Perm.mul_apply]; exact hτ (t ∘ σ) (hσ _ same)
  rintro _ ⟨i, rfl⟩ t ⟨h₀₁, h₁₂, h₂₃⟩; fin_cases i
  exacts [⟨h₀₁.symm, h₀₁ ▸ h₁₂, h₂₃⟩, ⟨h₀₁ ▸ h₁₂, h₁₂.symm, h₁₂ ▸ h₂₃⟩, ⟨h₀₁, h₁₂ ▸ h₂₃, h₂₃.symm⟩]
include same in
lemma six_le_of_strictAnti₄ (anti : StrictAnti₄ a b c d) : 6 ≤ a := by
  simp_rw [HaveSameParity₄, negOnePow_eq_iff] at same
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  rw [← add_two_le_iff_lt_of_even_sub] at hdc hcb hba
  · linarith
  exacts [same.1, same.2.1, same.2.2]

variable (W) in

def addMulSub₄ (a b c d : ℤ) : R := W ((a + b).tdiv 2) * W ((c - d).tdiv 2)

lemma addMulSub₄_mul_addMulSub₄ :
    addMulSub₄ W a b c d * addMulSub₄ W c d a b = addMulSub W a b * addMulSub W c d := by
  simp_rw [addMulSub₄, addMulSub]; ring

include same in
lemma addMulSub_transf :
    addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - c) = addMulSub₄ W a b c d ∧
      addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - b) = addMulSub₄ W a c b d ∧
      addMulSub W (avg₄ a b c d - d) |avg₄ a b c d - a| = addMulSub₄ W b c a d ∧
      addMulSub W (avg₄ a b c d - c) (avg₄ a b c d - b) = addMulSub₄ W a d b c ∧
      addMulSub W (avg₄ a b c d - c) |avg₄ a b c d - a| = addMulSub₄ W b d a c ∧
      addMulSub W (avg₄ a b c d - b) |avg₄ a b c d - a| = addMulSub₄ W c d a b := by
  simp_rw [addMulSub_abs₁, addMulSub, addMulSub₄, sub_add_sub_comm, same.avg₄_add_avg₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

include same in
theorem rel₄_transf :
    rel₄ W (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| =
      rel₄ W a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := same.addMulSub_transf (W := W)
  simp_rw [rel₄, h₁, h₂, h₃, h₄, h₅, h₆, addMulSub₄_mul_addMulSub₄, mul_comm]

include same in
theorem transf : HaveSameParity₄
    (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  simp_rw [HaveSameParity₄, negOnePow_abs, negOnePow_sub, same.1, same.2.1, same.2.2, true_and]

include same in
theorem strictAnti₄_transf (anti : StrictAnti₄ a b c d) :
    StrictAnti₄ (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← sub_pos]
  · rw [sub_neg_eq_add, sub_add_sub_comm, same.avg₄_add_avg₄]; linarith only [hd, hdc]
  all_goals linarith only [hdc, hcb, hba]

end HaveSameParity₄

end transf

def rel₆ (k l a b c d : ℤ) : R := addMulSub W k l * rel₄ W a b c d

lemma rel₃_iff₄ (m n r : ℤ) :
    Rel₃ W m n r ↔ rel₄ W (2 * m) (2 * n) (2 * r) 0 = 0 := by
  rw [rel₄, ← mul_zero 2, Rel₃]
  simp_rw [addMulSub_even, add_zero, sub_zero]
  convert sub_eq_zero.symm using 2; ring

lemma rel₆_eq₃ (c d m n r : ℤ) :
    rel₆ W c d m n r c = rel₆ W m c n r c d - rel₆ W n c m r c d + rel₆ W r c m n c d := by
  simp_rw [rel₆, rel₄]; ring

lemma rel₆_eq₃' (c d m n r : ℤ) :
    rel₆ W c d m n r d = rel₆ W m d n r c d - rel₆ W n d m r c d + rel₆ W r d m n c d := by
  simp_rw [rel₆, rel₄]; ring

theorem rel₆_eq₁₀ (c d m n r s : ℤ) :
    rel₆ W c d m n r s =
      rel₆ W n d m r s c - rel₆ W r d m n s c + rel₆ W s d m n r c
      + rel₆ W n c m r s d - rel₆ W r c m n s d + rel₆ W s c m n r d
      + rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d
      - 2 * rel₆ W m d n r s c := by
  simp_rw [rel₆, rel₄]; ring

def OddRec (m : ℤ) : Prop :=
  W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

def EvenRec (m : ℤ) : Prop :=
  W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)

lemma rel₃_iff_oddRec (m : ℤ) : Rel₃ W (m + 1) m 1 ↔ OddRec W m := by
  rw [Rel₃, OddRec]; ring_nf

lemma rel₃_iff_evenRec (m : ℤ) : Rel₃ W (m + 1) (m - 1) 1 ↔ EvenRec W m := by
  rw [Rel₃, EvenRec]; ring_nf

lemma rel₄_iff_evenRec (m : ℤ) : rel₄ W (2 * m + 1) (2 * m - 1) 3 1 = 0 ↔ EvenRec W m := by
  rw [iff_comm, EvenRec, ← sub_eq_zero, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
  change _ ↔ rel₄ W (2 * m + 1) (2 * (m - 1) + 1) (2 * 1 + 1) (2 * 0 + 1) = 0
  simp_rw [rel₄, addMulSub_odd]; ring_nf

def dMin (a : ℤ) : ℤ := if Even a then 0 else 1

def cMin (a : ℤ) : ℤ := dMin a + 2

lemma dMin_nonneg (a : ℤ) : 0 ≤ dMin a := by rw [dMin]; split_ifs <;> decide

lemma dMin_lt_cMin (a : ℤ) : dMin a < cMin a := lt_add_of_pos_right _ zero_lt_two

lemma negOnePow_cMin_eq_dMin (a : ℤ) : (cMin a).negOnePow = (dMin a).negOnePow := by
  rw [cMin, Int.negOnePow_add]; exact mul_one _

lemma negOnePow_dMin (a : ℤ) : (dMin a).negOnePow = a.negOnePow := by
  rw [dMin]; split_ifs with h
  · simp [Int.negOnePow_even a h]
  · simp [Int.negOnePow_odd a (Int.not_even_iff_odd.mp h)]
lemma negOnePow_cMin (a : ℤ) : (cMin a).negOnePow = a.negOnePow := by
  rw [negOnePow_cMin_eq_dMin, negOnePow_dMin]

variable {W}
lemma addMulSub_mem_nonZeroDivisors (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (a : ℤ) :
    addMulSub W (cMin a) (dMin a) ∈ R⁰ := by
  rw [cMin, dMin]; split_ifs; exacts [mul_mem one one, mul_mem two one]

lemma dMin_le {a b : ℤ} (same : a.negOnePow = b.negOnePow) (h : 0 ≤ b) : dMin a ≤ b := by
  rw [dMin]; split_ifs with odd
  exacts [h, h.lt_of_ne (by rintro rfl; exact odd (a.negOnePow_eq_one_iff.mp same))]

open Int

section Rel₄OfValid

variable (W) in

def Rel₄OfValid (a b c d : ℤ) : Prop :=
  HaveSameParity₄ a b c d → StrictAnti₄ a b c d → rel₄ W a b c d = 0

variable {a c₀ d₀ : ℤ} (par : c₀.negOnePow = d₀.negOnePow) (le : 0 ≤ d₀) (lt : d₀ < c₀)
  (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b c₀ d₀) (mem : addMulSub W c₀ d₀ ∈ R⁰)

include par le lt rel mem in

lemma rel₄_fix₁_of_fix₂ (b c : ℤ) :
    Rel₄OfValid W a b c c₀ ∧ (c₀ < c → Rel₄OfValid W a b c d₀) := by
  refine ⟨fun same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_,
    fun _hc same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_⟩ <;> rw [mul_comm, ← rel₆]
  on_goal 1 => rw [rel₆_eq₃]; have _hc := trivial
  on_goal 2 => rw [rel₆_eq₃']
  all_goals simp_rw [rel₆]; rw [rel le_rfl, rel le_rfl, rel anti.2.2.2.le]
  iterate 2
    simp_rw [mul_zero, add_zero, sub_zero]
    iterate 3
      simp only [HaveSameParity₄, par, same.1, same.2.1, same.2.2, true_and]
      refine ⟨le, lt, ?_, ?_⟩ <;> linarith only [_hc, anti.2.1, anti.2.2.1, anti.2.2.2]
include par le lt rel mem in

lemma rel₄_of_fix₂ (b c d : ℤ) (hc : c₀ < d) (par' : d.negOnePow = d₀.negOnePow) :
    Rel₄OfValid W a b c d := fun same ⟨_, hdc, hcb, hba⟩ ↦
      (mem_nonZeroDivisors_iff.mp mem).2 _ <| by
  rw [mul_comm, ← rel₆, rel₆_eq₁₀]; simp_rw [rel₆]
  have fix₁ b c := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).1
  have fix₂ {b c} := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).2
  rw [fix₁, fix₁, fix₁, fix₂ hc, fix₂ hc, fix₂ (hc.trans hdc), rel le_rfl, rel le_rfl,
    rel le_rfl, (rel₄_fix₁_of_fix₂ par le lt (fun h ↦ rel <| h.trans hba.le) mem _ _).1]
  · simp_rw [mul_zero, add_zero, sub_zero]
  iterate 10
    simp only [HaveSameParity₄, par, par', same.1, same.2.1, same.2.2, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hc, le, lt, hdc, hcb, hba]

theorem rel₄_of_min₂ (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b (cMin a) (dMin a)) (b c d : ℤ) :
    Rel₄OfValid W a b c d := fun same anti ↦ by
  obtain hc|hc := lt_or_ge (cMin a) d
  · refine rel₄_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
      (addMulSub_mem_nonZeroDivisors one two a) _ _ _ hc ?_ same anti
    rw [negOnePow_dMin, same.1, same.2.1, same.2.2]
  have fix := rel₄_fix₁_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
    (addMulSub_mem_nonZeroDivisors one two a) b c
  obtain rfl|hc := (show d ≤ cMin a from hc).eq_or_lt
  · exact fix.1 same anti
  obtain rfl : dMin a = d := (dMin_le same.same₀₃ anti.1).antisymm <| by
    rwa [← add_two_le_iff_lt_of_even_sub, cMin, add_le_add_iff_right] at hc
    rw [← negOnePow_eq_iff, negOnePow_cMin, same.same₀₃]
  obtain rfl|hc : cMin a = c ∨ _ := ((add_two_le_iff_lt_of_even_sub <| by
    rw [← negOnePow_eq_iff, negOnePow_dMin, same.1, same.2.1]).mpr anti.2.1).eq_or_lt
  exacts [rel le_rfl same anti, fix.2 hc same anti]
theorem rel₄_of_anti_oddRec_evenRec (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m) :
    ∀ ⦃a b c d : ℤ⦄, Rel₄OfValid W a b c d :=
  Int.strongRec (m := 6)
    (fun a ha b c d same anti ↦
      absurd (ha.trans_le (same.six_le_of_strictAnti₄ anti)) (lt_irrefl a))
    fun a h6 ih ↦ rel₄_of_min₂ one two fun {a' b} haa same anti ↦ by
  obtain ha'|ha' := haa.lt_or_eq
  · exact ih _ ha' same anti
  obtain hba|rfl := lt_or_eq_of_le <| show b + 2 ≤ a' from
    (add_two_le_iff_lt_of_even_sub <| (negOnePow_eq_iff _ _).1 same.1).mpr anti.2.2.2
  · rw [← same.rel₄_transf]
    refine ih _ ?_ same.transf (same.strictAnti₄_transf anti)
    rw [avg₄, sub_lt_iff_lt_add, Int.ediv_lt_iff_lt_mul zero_lt_two, ← ha', cMin]
    linarith only [hba]
  obtain ⟨m, rfl|rfl⟩ := b.even_or_odd'
  · have ea : Even a := by rw [← ha']; exact (even_two_mul _).add even_two
    simp_rw [cMin, dMin, if_pos ea]
    have hm : m ≥ 2 := by linarith only [h6, ha']
    convert (rel₃_iff₄ W (m + 1) m 1).mp ((rel₃_iff_oddRec W m).mpr <| oddRec _ hm) using 2
    all_goals ring
  · have nea : ¬ Even a := by
      rw [← ha', Int.not_even_iff_odd]; convert odd_two_mul_add_one (m + 1) using 1; ring
    simp_rw [cMin, dMin, if_neg nea]
    have hm : m + 1 ≥ 3 := by linarith only [h6, ha']
    convert (rel₄_iff_evenRec W (m + 1)).mpr (evenRec _ hm) using 2
    all_goals ring
end Rel₄OfValid

section Perm

variable (neg : ∀ k, W (-k) = -W k)

include neg in
lemma rel₄_abs {m n r s : ℤ} : rel₄ W |m| |n| |r| |s| = rel₄ W m n r s := by
  simp_rw [rel₄, addMulSub_abs₀ W neg, addMulSub_abs₁]

include neg in
lemma rel₄_swap₀₁ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W n m r s := by
  simp_rw [rel₄, addMulSub_swap W neg n m]; ring

include neg in
lemma rel₄_swap₁₂ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m r n s := by
  simp_rw [rel₄, addMulSub_swap W neg r n]; ring

include neg in
lemma rel₄_swap₂₃ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m n s r := by
  simp_rw [rel₄, addMulSub_swap W neg s r]; ring

open Equiv

variable (W) in

def relFin4 (t : Fin 4 → ℤ) : R := rel₄ W (t 0) (t 1) (t 2) (t 3)

include neg in

theorem relFin4_perm (σ : Perm (Fin 4)) : ∀ t, relFin4 W (t ∘ σ) = Perm.sign σ • relFin4 W t := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (by simp) (fun σ τ _ _ hσ hτ t ↦ ?_) this
  · rintro _ ⟨i, rfl⟩ t; fin_cases i <;>
      rw [Perm.sign_swap (Fin.castSucc_lt_succ).ne, Units.neg_smul, one_smul]
    exacts [rel₄_swap₀₁ neg, rel₄_swap₁₂ neg, rel₄_swap₂₃ neg]
  rw [Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, map_mul, mul_comm, mul_smul]
include neg in
lemma relFin4_perm' (σ : Perm (Fin 4)) (t) : Perm.sign σ • relFin4 W (t ∘ σ) = relFin4 W t := by
  rw [relFin4_perm neg, ← mul_smul, Int.units_mul_self, one_smul]
variable (zero : W 0 = 0)

include zero in
lemma rel₄_same₀₁ (m r s : ℤ) : rel₄ W m m r s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₁₂ (m n s : ℤ) : rel₄ W m n n s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₂₃ (m n r : ℤ) : rel₄ W m n r r = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m)

include neg zero one two oddRec evenRec in

theorem rel₄_of_oddRec_evenRec {a b c d : ℤ} (same : HaveSameParity₄ a b c d) :
    rel₄ W a b c d = 0 := by
  let t := ![|a|, |b|, |c|, |d|]
  have nonneg i : 0 ≤ t i := by fin_cases i <;> exact abs_nonneg _
  let σ := Fin.revPerm.trans (Tuple.sort t)
  have anti : Antitone (t ∘ σ) := by
    simp_rw [σ, coe_trans, ← Function.comp_assoc]
    exact (Tuple.monotone_sort t).comp_antitone fun _ _ ↦ Fin.rev_le_rev.mpr
  clear_value σ
  rw [← rel₄_abs neg]; change relFin4 W t = 0
  rw [← relFin4_perm' neg σ, relFin4]; simp_rw [Function.comp]
  by_cases h₃₂ : t (σ 3) = t (σ 2); · rw [h₃₂, rel₄_same₂₃ zero, smul_zero]
  by_cases h₂₁ : t (σ 2) = t (σ 1); · rw [h₂₁, rel₄_same₁₂ zero, smul_zero]
  by_cases h₁₀ : t (σ 1) = t (σ 0); · rw [h₁₀, rel₄_same₀₁ zero, smul_zero]
  rw [rel₄_of_anti_oddRec_evenRec one two oddRec evenRec (same.abs.perm _ _), smul_zero]
  exact ⟨nonneg _, (anti <| by decide).lt_of_ne h₃₂,
    (anti <| by decide).lt_of_ne h₂₁, (anti <| by decide).lt_of_ne h₁₀⟩
include neg zero one two oddRec evenRec in

theorem _root_.IsEllSequence'.of_oddRec_evenRec : IsEllSequence' W := by
  rw [isEllSequence_iff_rel₃]
  intro m n r
  rw [rel₃_iff₄, rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [negOnePow_two_mul, negOnePow_zero]
end Perm

end EllSequence

open EllSequence

variable {W}

lemma IsEllSequence'.map (h : IsEllSequence' W) : IsEllSequence' (f ∘ W) :=
  fun m n r => by simpa using congr_arg f (h m n r)

lemma IsDivSequence'.map (h : IsDivSequence' W) : IsDivSequence' (f ∘ W) :=
  (map_dvd f <| h · · ·)

lemma IsEllDivSequence'.map (h : IsEllDivSequence' W) : IsEllDivSequence' (f ∘ W) :=
  ⟨h.1.map f, h.2.map f⟩

namespace IsEllSequence'

open EllSequence

variable (ell : IsEllSequence' W)

include ell in
lemma oddRec (m : ℤ) : OddRec W m := (rel₃_iff_oddRec W m).mp (ell _ _ _)
include ell in
lemma evenRec (m : ℤ) : EvenRec W m := (rel₃_iff_evenRec W m).mp (ell _ _ _)
include ell in

lemma zero (m : ℤ) (mem : W (2 * m) ∈ R⁰) : W 0 = 0 := by
  have := ell m m (2 * m)
  rw [add_comm, sub_self, sub_self, ← two_mul, mul_comm (W _)] at this
  exact (mem_nonZeroDivisors_iff.mp mem).2 _
    ((mem_nonZeroDivisors_iff.mp (pow_mem mem 2)).2 _ this)
include ell in
lemma sub_add_neg_sub_mul_eq_zero (m n r : ℤ) :
    (W (m - n) + W (-(m - n))) * W (m + n) * W r ^ 2 = 0 := by
  have := congr($(ell m n r) + $(ell n m r))
  rw [add_comm n, ← right_distrib, ← left_distrib, mul_comm (W _)] at this
  convert this using 4 <;> ring_nf

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)

include ell one two in

lemma neg (m : ℤ) : W (-m) = - W m := by
  rw [eq_neg_iff_add_eq_zero]
  obtain ⟨m, rfl|rfl⟩ := m.even_or_odd'
  on_goal 1 => apply (mem_nonZeroDivisors_iff.mp two).2
  on_goal 2 => apply (mem_nonZeroDivisors_iff.mp one).2
  all_goals apply (mem_nonZeroDivisors_iff.mp (pow_mem one 2)).2
  · convert sub_add_neg_sub_mul_eq_zero ell (1 - m) (m + 1) 1 using 2; ring_nf
  · convert sub_add_neg_sub_mul_eq_zero ell (-m) (m + 1) 1 using 2; ring_nf
include ell one two in
protected lemma rel₄ {a b c d : ℤ} (same : HaveSameParity₄ a b c d) : rel₄ W a b c d = 0 :=
  rel₄_of_oddRec_evenRec (ell.neg one two) (ell.zero 1 two) one two
    (fun _ _ ↦ ell.oddRec _) (fun _ _ ↦ ell.evenRec _) same
include ell one two in
protected lemma net (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  refine ell.rel₄ one two ?_
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, true_and]
include ell in
include one two in
lemma invar (s m n : ℤ) : invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m :=
  invar_of_net _ (ell.net one two) _ _ _
end IsEllSequence'

variable (b c d : R)

lemma invarNum_normEDS (n : ℤ) : letI W := normEDS b c d
    invarNum W 1 n = W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) + W n ^ 3 * b ^ 2 := by
  simp [invarNum]
lemma invarNum_normEDS_two : invarNum (normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp [invarNum, right_distrib, ← pow_succ, ← pow_add]
lemma invarDenom_normEDS_two : invarDenom (normEDS b c d) 1 2 = c * b := by simp [invarDenom]

section Complement

variable (b c d : R) (m : ℤ)

def compl₂EDSAux : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b

@[simp] lemma compl₂EDSAux_zero : compl₂EDSAux b c d 0 = -1 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_one : compl₂EDSAux b c d 1 = -b := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_one : compl₂EDSAux b c d (-1) = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_two : compl₂EDSAux b c d 2 = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_two : compl₂EDSAux b c d (-2) = -d := by simp [compl₂EDSAux]

lemma compl₂EDSAux_mul_b :
    compl₂EDSAux b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [compl₂EDSAux, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]; split_ifs <;> ring

def compl₂EDS : R :=
  letI p := preNormEDS (b ^ 4) c d
  (p (m - 1) ^ 2 * p (m + 2) - p (m - 2) * p (m + 1) ^ 2) * if Even m then 1 else b

@[simp] lemma compl₂EDS_zero : compl₂EDS b c d 0 = 2 := by simp [compl₂EDS, one_add_one_eq_two]
@[simp] lemma compl₂EDS_one : compl₂EDS b c d 1 = b := by simp [compl₂EDS]
@[simp] lemma compl₂EDS_two : compl₂EDS b c d 2 = d := by simp [compl₂EDS]

@[simp] lemma compl₂EDS_neg : compl₂EDS b c d (-m) = compl₂EDS b c d m := by
  simp_rw [compl₂EDS, neg_sub_left, neg_add_eq_sub, ← neg_sub m, preNormEDS_neg, even_neg]; ring_nf

lemma normEDS_mul_compl₂EDS :
    normEDS b c d m * compl₂EDS b c d m = normEDS b c d (2 * m) := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact normEDS_mul_complEDS₂ b c d m

lemma compl₂EDS_mul_b : letI W := normEDS b c d
    compl₂EDS b c d m * b = W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2 := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact complEDS₂_mul_b b c d m

lemma normEDS_six_eq_mul : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  rw [show (6 : ℤ) = 2 * 3 by rfl, ← normEDS_mul_compl₂EDS, compl₂EDS, if_neg (by decide)]
  simp_rw [Int.reduceAdd, Int.reduceSub, normEDS_three, normEDS]
  rw [preNormEDS_one, preNormEDS_two, preNormEDS_four, if_neg (by decide)]
  ring

namespace EllSequence

variable (W₁ compl₂ : ℤ → R) (m : ℤ)

def compl' : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => letI k := n / 2 + 1
    have : k < n + 2 := by omega
    if hn : Even n
      then compl₂ ((k : ℤ) * m) * compl' k
      else
        have : k + 1 < n + 2 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn; omega
        W₁ (((k : ℤ) + 1) * m + 1) * W₁ (((k : ℤ) + 1) * m - 1) * compl' k ^ 2
      - W₁ ((k : ℤ) * m + 1) * W₁ ((k : ℤ) * m - 1) * compl' (k + 1) ^ 2

def compl (n : ℤ) : R := (n.sign : ℤ) * compl' W₁ compl₂ m n.natAbs

lemma compl_ofNat (n : ℕ) : compl W₁ compl₂ m n = compl' W₁ compl₂ m n := by
  by_cases hn : n = 0
  · simp [hn, compl, compl']
  · simp [compl, Int.sign_natCast_of_ne_zero hn]

lemma compl_neg (n : ℤ) : compl W₁ compl₂ m (-n) = -compl W₁ compl₂ m n := by
  simp [compl]

def complEDS := compl (normEDS b c d) (compl₂EDS b c d) m

end EllSequence

end Complement

section Map

variable {b c d}

lemma map_compl₂EDS (n : ℤ) : f (compl₂EDS b c d n) = compl₂EDS (f b) (f c) (f d) n :=
  map_complEDS₂ f b c d n

lemma EllSequence.map_compl' (W₁ compl₂ : ℤ → R) (m : ℤ) (n : ℕ) :
    f (compl' W₁ compl₂ m n) = compl' (f ∘ W₁) (f ∘ compl₂) m n := by
  refine n.strong_induction_on fun n ih ↦ ?_
  obtain _|_|n := n
  iterate 2 simp [compl']
  rw [compl']; conv_rhs => rw [compl']
  split_ifs with hn
  · rw [map_mul, ih _ (by omega)]; rfl
  simp_rw [map_sub, map_mul, map_pow]
  rw [ih _ (by omega), ih]; · rfl
  have := (Nat.not_even_iff_odd.mp hn).pos
  omega

lemma EllSequence.map_compl (W₁ compl₂ : ℤ → R) (m n : ℤ) :
    f (compl W₁ compl₂ m n) = compl (f ∘ W₁) (f ∘ compl₂) m n := by
  simp [compl, map_compl']

private lemma map_normEDS_fl (n : ℤ) : f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
  map_normEDS f b c d n

lemma EllSequence.map_complEDS (m n : ℤ) :
    f (EllSequence.complEDS b c d m n) = EllSequence.complEDS (f b) (f c) (f d) m n := by
  simp_rw [EllSequence.complEDS, EllSequence.map_compl, Function.comp_def, map_normEDS_fl,
    map_compl₂EDS]

lemma map_addMulSub (m n : ℤ) : f (addMulSub W m n) = addMulSub (f ∘ W) m n := by
  simp_rw [addMulSub, map_mul, Function.comp]

lemma map_rel₄ (p q r s : ℤ) : f (rel₄ W p q r s) = rel₄ (f ∘ W) p q r s := by
  simp_rw [rel₄, map_add, map_sub, map_mul, map_addMulSub]

lemma map_net (p q r s : ℤ) : f (net W p q r s) = net (f ∘ W) p q r s := by
  simp_rw [net_eq_rel₄, map_rel₄]

lemma map_invarNum (s m : ℤ) : f (invarNum W s m) = invarNum (f ∘ W) s m := by
  simp only [invarNum, map_add, map_mul, map_pow, Function.comp]

lemma map_invarDenom (s m : ℤ) : f (invarDenom W s m) = invarDenom (f ∘ W) s m := by
  simp only [invarDenom, map_mul, Function.comp_apply]

inductive Param : Type | B : Param | C : Param | D : Param

open Param MvPolynomial

noncomputable def universalNormEDS : ℤ → MvPolynomial Param ℤ := normEDS (X B) (X C) (X D)

lemma normEDS_eq_aeval : normEDS b c d = (aeval (Param.rec b c d) <| universalNormEDS ·) := by
  simp_rw [universalNormEDS, map_normEDS_fl, aeval_X]

lemma complEDS_eq_aeval :
    EllSequence.complEDS b c d =
      (aeval (Param.rec b c d) <| EllSequence.complEDS (X (R := ℤ) B) (X C) (X D) · ·) := by
  simp_rw [EllSequence.map_complEDS, aeval_X]

end Map

section

variable {b c d} {U : ℤ → R} (ellW : IsEllSequence' W) (ellU : IsEllSequence' U)
open MvPolynomial

private lemma normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) : IsEllSequence' (normEDS b c d) :=
  IsEllSequence'.of_oddRec_evenRec (normEDS_neg b c d) (normEDS_zero b c d)
    (by rw [normEDS_one]; exact one_mem _) (by rwa [normEDS_two])
    (fun m _ => by simp only [OddRec, normEDS_one, one_pow, mul_one]; exact normEDS_odd b c d m)
    (fun m _ => by
      simp only [EvenRec, normEDS_one, normEDS_two, one_pow, mul_one]
      rw [normEDS_even]; ring)

protected lemma IsEllSequence'.normEDS : IsEllSequence' (normEDS b c d) := by
  rw [normEDS_eq_aeval]
  exact IsEllSequence'.map _
    (normEDS_of_mem_nonZeroDivisors <| mem_nonZeroDivisors_of_ne_zero <| X_ne_zero _)

include ellW ellU in

protected lemma IsEllSequence'.ext (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (h1 : W 1 = U 1) (h2 : W 2 = U 2) (h3 : W 3 = U 3) (h4 : W 4 = U 4) : W = U := by
  funext n
  induction n using Int.negInduction with
  | nat n =>
    refine normEDSRec ?_ h1 h2 h3 h4 (fun m h₁ h₂ h₃ h₄ h₅ ↦ ?_) (fun m h₁ h₂ h₃ h₄ ↦ ?_) n
    · rw [Nat.cast_zero, ellW.zero 1 two, ellU.zero 1 (h2 ▸ two)]
    · erw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem two <| pow_mem one 2), ← mul_assoc,
        ← mul_assoc, Nat.cast_mul, Nat.cast_add, ellW.evenRec, h1, h2, ellU.evenRec]
      convert congr($h₃ * ($h₂ ^ 2 * $h₅ - $h₁ * $h₄ ^ 2)) <;> omega
    · rw [← mul_cancel_right_mem_nonZeroDivisors (pow_mem one 3)]
      erw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, ellW.oddRec, h1, ellU.oddRec]
      convert congr($h₄ * $h₂ ^ 3 - $h₁ * $h₃ ^ 3) <;> omega
  | neg ih n => rw [ellW.neg one two, ellU.neg (h1 ▸ one) (h2 ▸ two), ih]

lemma normEDS_two_three_two : normEDS 2 3 2 = id := by
  apply IsEllSequence'.normEDS.ext isEllSequence'_id <;>
    simp only [normEDS_one, normEDS_two, normEDS_three, normEDS_four]
  exacts [mem_nonZeroDivisors_of_ne_zero one_ne_zero,
    mem_nonZeroDivisors_of_ne_zero two_ne_zero, rfl, rfl, rfl, rfl]

lemma universalNormEDS_ne_zero {n : ℤ} (hn : n ≠ 0) : universalNormEDS n ≠ 0 := by
  intro h
  refine hn ?_
  apply_fun aeval (Param.rec (2 : ℤ) 3 2) at h
  simpa [universalNormEDS, map_normEDS_fl, normEDS_two_three_two] using h

lemma universalNormEDS_mem_nonZeroDivisors {n : ℤ} (hn : n ≠ 0) :
    universalNormEDS n ∈ (MvPolynomial Param ℤ)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (universalNormEDS_ne_zero hn)

section Divisibility

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (dvd₁₂ : W 1 ∣ W 2) (dvd₁₃ : W 1 ∣ W 3) (dvd₂₄ : W 2 ∣ W 4)

section Complement

variable (W₁ compl₂ : ℤ → R)
  (h₁ : ∀ m, W 1 * W₁ m = W m) (h₂ : ∀ m, W m * compl₂ m = W (2 * m)) (m n : ℤ)

include ellW one two h₁ h₂ in

lemma IsEllSequence'.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (mem : W m ∈ R⁰) :
    W m * compl W₁ compl₂ m n = W (n * m) := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _ | n := n
    · simp [EllSequence.compl, ellW.zero 1 two]
    obtain _ | n := n
    · simp [EllSequence.compl, compl']
    rw [EllSequence.compl, Int.sign_eq_one_of_pos (by omega),
      Int.natAbs_natCast, compl', Int.cast_one, one_mul]
    obtain ⟨k, rfl|rfl⟩ := n.even_or_odd'
    · rw [dif_pos (even_two_mul _), k.mul_div_cancel_left zero_lt_two, mul_comm (compl₂ _),
        ← mul_assoc, ← compl_ofNat, ih _ (by omega), h₂, ← mul_assoc, add_assoc, ← two_mul,
        ← left_distrib, Nat.cast_mul]; rfl
    simp_rw [dif_neg (Nat.not_even_two_mul_add_one _), show (2 * k + 1) / 2 = k by omega]
    rw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem mem <| pow_mem one 2)]
    have := (ellW ((k + 1 + 1) * m) ((k + 1) * m) 1).symm
    simp_rw [← right_distrib, ← mul_sub_right_distrib, add_sub_cancel_left,
      ← h₁ (_ + 1), ← h₁ (_ - 1), ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at this
    rw [← ih _ (by omega), ← ih _ (by omega)] at this
    simp_rw [compl_ofNat, Nat.cast_add] at this ⊢
    convert this using 1
    · ring_nf
    rw [Nat.cast_mul]; ring_nf
  | neg hn n => rw [neg_mul, ellW.neg one two, compl_neg, mul_neg, hn]

lemma normEDS_mul_complEDS (m n : ℤ) :
    normEDS b c d m * EllSequence.complEDS b c d m n = normEDS b c d (n * m) := by
  obtain rfl|hm := eq_or_ne m 0
  · simp
  rw [normEDS_eq_aeval, universalNormEDS, complEDS_eq_aeval, ← map_mul]; congr 1
  have := @universalNormEDS_mem_nonZeroDivisors
  exact IsEllSequence'.normEDS.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (this one_ne_zero)
    (this two_ne_zero) _ _ (fun _ ↦ by simp) (fun _ ↦ normEDS_mul_compl₂EDS _ _ _ _) _ _ (this hm)

lemma normEDS_mul_complEDS_div (hm : m ≠ 0) (n : ℤ) (dvd : m ∣ n) :
    normEDS b c d m * EllSequence.complEDS b c d m (n / m) = normEDS b c d n := by
  obtain ⟨n, rfl⟩ := dvd
  rw [Int.mul_ediv_cancel_left _ hm, normEDS_mul_complEDS, mul_comm]

namespace EllSequence

variable (b c d)

def redInvarNum : R :=
  compl₂EDS b c d m + normEDS b c d m ^ 3 * b + 2 * compl₂EDSAux b c d m

lemma compl₂EDS_eq_redInvarNum_sub :
    compl₂EDS b c d m =
      redInvarNum b c d m - normEDS b c d m ^ 3 * b - 2 * compl₂EDSAux b c d m := by
  rw [redInvarNum]; ring

lemma invarNum_eq_redInvarNum_mul : invarNum (normEDS b c d) 1 m = redInvarNum b c d m * b := by
  simp_rw [redInvarNum, right_distrib, compl₂EDS_mul_b, mul_assoc 2 _ b,
    compl₂EDSAux_mul_b, invarNum_normEDS]; ring

def redInvarDenom : R :=
  letI C := complEDS b c d
  letI W := normEDS b c d
  letI r₆ := normEDS b c d 5 - d ^ 2
  if m % 6 = 0 then r₆ * C 6 (m / 6) * W (m + 1) * W (m - 1) else
  if m % 6 = 1 then r₆ * C 6 ((m - 1) / 6) * W (m + 1) * W m else
  if m % 6 = 5 then r₆ * C 6 ((m + 1) / 6) * W m * W (m - 1) else
  if m % 6 = 2 then C 3 ((m + 1) / 3) * C 2 (m / 2) * W (m - 1) else
  if m % 6 = 4 then C 3 ((m - 1) / 3) * C 2 (m / 2) * W (m + 1) else
  if m % 6 = 3 then C 3 (m / 3) * C 2 ((m - 1) / 2) * W (m + 1) else 0

lemma invarDenom_eq_redInvarDenom_mul :
    invarDenom (normEDS b c d) 1 m = redInvarDenom b c d m * b * c := by
  have h6 : (6 : ℤ) ≠ 0 := by decide
  have h3 : (3 : ℤ) ≠ 0 := by decide
  have hd (k m : ℤ) (dvd : k ∣ 6) (eq : m % 6 % k = 0) : k ∣ m :=
    Int.dvd_iff_emod_eq_zero.mpr ((Int.emod_emod_of_dvd m dvd).symm.trans eq)
  have hd2 {m} := hd 2 m ⟨3, rfl⟩
  have hd3 {m} := hd 3 m ⟨2, rfl⟩

  have dvd_sub {a b c : ℤ} (h : a % b = c) : b ∣ a - c := by
    rw [← h, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  have mul_eq := @normEDS_mul_complEDS_div _ _ b c d
  rw [invarDenom, redInvarDenom]; split_ifs with h h h h h h
  · rw [← mul_eq _ h6 _ (Int.dvd_of_emod_eq_zero h), normEDS_six_eq_mul]; ring
  · rw [← mul_eq _ h6 _ (dvd_sub h), normEDS_six_eq_mul]; ring
  · rw [show m + 1 = m + 6 - 5 by abel, ← mul_eq _ h6, normEDS_six_eq_mul]; ring
    exact dvd_sub (show (m + 6) % 6 = 5 by omega)
  on_goal 1 => rw [← mul_eq _ h3 _ (hd3 <| by simp [h, Int.add_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 2 => rw [← mul_eq _ h3 (m - 1) (hd3 <| by simp [h, Int.sub_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 3 => rw [← mul_eq _ h3 m (hd3 <| by simp [h]),
    ← mul_eq _ two_ne_zero (m - 1) (hd2 <| by simp [h, Int.sub_emod])]
  on_goal 4 =>
    have h0 := Int.emod_nonneg m h6
    have lt := Int.emod_lt_of_pos m (show 0 < 6 by decide)
    interval_cases m % 6 <;> contradiction
  all_goals rw [normEDS_three, normEDS_two]; ring

@[simp] lemma redInvarDenom_zero : redInvarDenom b c d 0 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_one : redInvarDenom b c d 1 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_two : redInvarDenom b c d 2 = 1 := by
  simp [redInvarDenom, complEDS, compl', compl]

lemma map_compl₂EDSAux : f (compl₂EDSAux b c d m) = compl₂EDSAux (f b) (f c) (f d) m := by
  have mp : ∀ n : ℤ, f (preNormEDS (b ^ 4) c d n) = preNormEDS (f b ^ 4) (f c) (f d) n :=
    fun n ↦ by
      rw [show f b ^ 4 = f (b ^ 4) from (map_pow f b 4).symm]
      exact map_preNormEDS f (b ^ 4) c d n
  simp [compl₂EDSAux, apply_ite f, mp]

lemma map_redInvarNum : f (redInvarNum b c d m) = redInvarNum (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarNum, map_compl₂EDS, mn, map_compl₂EDSAux, map_ofNat]

lemma map_redInvarDenom : f (redInvarDenom b c d m) = redInvarDenom (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarDenom, apply_ite f, mn, map_complEDS]

end EllSequence

end Complement

protected theorem IsDivSequence'.normEDS : IsDivSequence' (normEDS b c d) := by
  rintro m _ ⟨n, rfl⟩
  rw [Nat.cast_mul, mul_comm (m : ℤ), ← normEDS_mul_complEDS]
  exact dvd_mul_right _ _

protected theorem IsEllDivSequence'.normEDS : IsEllDivSequence' (normEDS b c d) :=
  ⟨IsEllSequence'.normEDS, IsDivSequence'.normEDS⟩

end Divisibility

section

lemma net_normEDS (p q r s : ℤ) : net (normEDS b c d) p q r s = 0 := by
  rw [normEDS_eq_aeval, ← Function.comp_def, ← map_net,
    universalNormEDS, IsEllSequence'.normEDS.net, map_zero] <;>
    apply mem_nonZeroDivisors_of_ne_zero <;>
    simp only [normEDS_one, normEDS_two] <;>
    first
      | exact one_ne_zero
      | exact MvPolynomial.X_ne_zero _

lemma invar_normEDS (s m n : ℤ) :
    invarNum (normEDS b c d) s m * invarDenom (normEDS b c d) s n =
      invarNum (normEDS b c d) s n * invarDenom (normEDS b c d) s m :=
  invar_of_net _ net_normEDS _ _ _

private lemma invar₂_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (m : ℤ) :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, mul_assoc, mul_assoc, mul_comm (invarDenom _ _ _)]
  convert invar_normEDS 1 m 2 <;> simp only [invarNum_normEDS_two, invarDenom_normEDS_two]

open MvPolynomial Param in
lemma invar₂_normEDS {m : ℤ} :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(invar₂_normEDS_of_mem_nonZeroDivisors
    (c := X Param.C) (d := X D) (mem_nonZeroDivisors_of_ne_zero <| X_ne_zero (R := ℤ) B) m))
  rw [← universalNormEDS] at this
  simpa only [map_mul, map_invarNum, map_invarDenom,
    Function.comp_def, ← normEDS_eq_aeval, map_add, map_pow, aeval_X] using this

private lemma redInvar_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (hc : c ∈ R⁰) (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, ← mul_cancel_right_mem_nonZeroDivisors hc,
    ← invarNum_eq_redInvarNum_mul, invar₂_normEDS, invarDenom_eq_redInvarDenom_mul]
  ring

open MvPolynomial Param in
lemma redInvar_normEDS (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(redInvar_normEDS_of_mem_nonZeroDivisors
    (b := X (R := ℤ) B) (c := X Param.C) (d := X D) ?_ ?_ m))
  · simpa only [map_redInvarNum, map_mul, map_add, map_pow, map_redInvarDenom, aeval_X] using this
  all_goals exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)
end

end

end PortEllSequenceCore

section PortEllSequenceUniversal

noncomputable section

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff

namespace Affine.CoordinateRing

lemma algebraMap_injective' {R : Type*} [CommRing R] (W : Affine R) :
    Function.Injective (algebraMap R W.CoordinateRing) := by
  have h : Function.Injective (algebraMap (Polynomial R) W.CoordinateRing) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ And.left <|
      smul_basis_eq_zero (W' := W) (q := 0) <| by
        rw [smul, smul, mul_one, Polynomial.C_0, map_zero, zero_mul, add_zero]
        exact hp
  exact h.comp Polynomial.C_injective

end Affine.CoordinateRing

namespace Univ

open scoped Polynomial Polynomial.Bivariate
open Coeff

open MvPolynomial (X) in

def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }

lemma Δ_curve_ne_zero : curve.Δ ≠ 0 := fun h ↦ by
  simp_rw [Δ, b₂, b₄, b₆, b₈, curve] at h
  apply_fun MvPolynomial.eval (Coeff.rec 0 0 0 0 1) at h
  simp at h

abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]

protected abbrev Ring : Type := curve.CoordinateRing

protected abbrev Field : Type := FractionRing Univ.Ring

instance : CommRing Poly := Polynomial.commRing

lemma Poly.two_ne_zero : (2 : Poly) ≠ 0 :=
  Polynomial.C_ne_zero.mpr <| Polynomial.C_ne_zero.mpr fun h ↦ two_ne_zero' (α := ℤ) <|
    MvPolynomial.C_injective _ _ <| by rwa [← MvPolynomial.C_0] at h

def polyToField : Poly →+* Univ.Field := (algebraMap Univ.Ring _).comp <| AdjoinRoot.mk _

lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Univ.Ring _ (AdjoinRoot.mk _ p) := rfl

lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Field = polyToField.comp (algebraMap _ _) := rfl

lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  rfl

@[simp] lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

lemma algebraMap_field_injective :
    Function.Injective (algebraMap (MvPolynomial Coeff ℤ) Univ.Field) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp
    (Affine.CoordinateRing.algebraMap_injective' _)

abbrev pointedCurve : WeierstrassCurve Univ.Field :=
  baseChange curve Univ.Field

instance : pointedCurve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by

    simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
      using Δ_curve_ne_zero

open Polynomial in
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  simp_rw [Affine.Equation, pointedCurve, baseChange, algebraMap_field_eq_comp, ← map_map,
    Affine.map_polynomial, map_mapRingHom_evalEval, evalEval, eval_map,
    eval_C_X_eval₂_map_C_X, polyToField_polynomial]

open Polynomial Affine in

def Affine.point : (WeierstrassCurve.Affine.baseChange curve Univ.Field).Point :=
  .some (polyToField (C X)) (polyToField Y)
    ((pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
        using Δ_curve_ne_zero)).mp equation_point)

def Jacobian.point : Jacobian.Point (WeierstrassCurve.baseChange curve Univ.Field) :=
  Jacobian.Point.fromAffine Affine.point

open Polynomial (CC)

@[simp] lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := rfl
@[simp] lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := rfl
@[simp] lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := rfl
@[simp] lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := rfl
@[simp] lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := rfl

abbrev curvePoly : WeierstrassCurve Poly := WeierstrassCurve.baseChange curve Poly

abbrev curveRing : WeierstrassCurve Univ.Ring :=
  WeierstrassCurve.baseChange curve Univ.Ring

abbrev curveField : WeierstrassCurve Univ.Field :=
  WeierstrassCurve.baseChange curve Univ.Field

end Univ

def cusp : Affine ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

lemma cusp_equation_one_one : cusp.Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, cusp, Polynomial.evalEval]

open Univ
variable {R} [CommRing R] (W : WeierstrassCurve R)

def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom

lemma map_specialize : WeierstrassCurve.map Univ.curve W.specialize = W := by
  simp [specialize, curve, map]

namespace Univ

variable (x y : R)

open Polynomial (eval₂RingHom) in

def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specialize x) y

open Polynomial in
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specialize).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

variable {W x y} (eqn : Affine.Equation W x y)

open Polynomial in

def ringEval : Univ.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specialize x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]

    rw [← Affine.map_polynomial]
    simpa only [Affine.map, map_specialize, Affine.Equation, evalEval, coe_evalRingHom] using eqn

lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specialize := by
  ext <;> simp [polyEval]

lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specialize := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

protected lemma Field.two_ne_zero : (2 : Univ.Field) ≠ 0 := by
  rw [← map_ofNat (algebraMap Univ.Ring _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; replace h := congr(ringEval cusp_equation_one_one $h)
  rw [map_ofNat, map_zero] at h; cases h

lemma curveRing_map_ringEval : curveRing.map (ringEval eqn) = W := by
  rw [curveRing, WeierstrassCurve.baseChange, map_map, ringEval_comp_eq_specialize, map_specialize]

end Univ

end WeierstrassCurve

end

end PortEllSequenceUniversal

section PortEllSequenceDivisionPolys

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)

noncomputable section

def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

def ψc : ℤ → R[X][Y] := compl₂EDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

open Affine (polynomial polynomialX polynomialY negPolynomial)
open EllSequence

lemma C_Ψ₃_eq :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * polynomialX W - CC W.a₁ ^ 2 * polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, polynomial, polynomialX, ψ₂, polynomialY, b₂, b₄, b₆, b₈, CC]; simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invar * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring_nf)) congr(C $W.b_relation) * (@X R _) ^ 2

lemma preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invar * W.Ψ₃) + 8 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq,
    ← add_assoc, ← C_pow, ← C_add, preΨ₄_add_Ψ₂Sq_sq]; simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma φ_mul_ψ (n : ℤ) : W.φ n * W.ψ n = C X * W.ψ n ^ 3 - invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, invarDenom]; ring

protected def ωe (n : ℤ) : R[X][Y] :=
  redInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - compl₂EDSAux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

lemma ωe_spec (n : ℤ) :
    2 * W.ωe n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψc n := by
  have hψ : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl
  rw [ψc, compl₂EDS_eq_redInvarNum_sub, redInvar_normEDS, preΨ₄_add_ψ₂_pow_four,
    mul_assoc (C _), φ_mul_ψ, hψ, invarDenom_eq_redInvarDenom_mul, WeierstrassCurve.ωe, ← hψ,
    invar, b₂, b₄, ψ₂, Affine.polynomialY, Affine.polynomialX, Affine.negPolynomial]
  simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow]; ring

lemma two_mul_ωe (n : ℤ) :
    2 * W.ωe n = W.ψc n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ωe_spec]; abel

lemma ψc_spec (n : ℤ) : W.ψ n * W.ψc n = W.ψ (2 * n) := normEDS_mul_compl₂EDS _ _ _ _

@[simp] lemma ωe_zero : W.ωe 0 = 1 := by simp [WeierstrassCurve.ωe]

@[simp] lemma ωe_one : W.ωe 1 = Y := by simp [WeierstrassCurve.ωe, ψ₂, ← Affine.Y_sub_polynomialY]

@[simp] lemma ψc_neg (n : ℤ) : W.ψc (-n) = W.ψc n := by simp [ψc]

end

section Map

variable (f : R →+* S)

open Affine EllSequence in
lemma map_ωe (n : ℤ) : (W.map f).ωe n = (W.ωe n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ωe, ← coe_mapRingHom, map_add, map_sub, map_mul, map_redInvarDenom,
    map_compl₂EDSAux, map_polynomial, map_polynomialX, map_polynomialY, map_negPolynomial,
    map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]; simp

end Map

end WeierstrassCurve

end PortEllSequenceDivisionPolys

section PortEllSequenceZSMul

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (f : R →+* S)

noncomputable section

variable {x y : R}

namespace Univ

lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]

lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]

lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]

variable {m n : ℤ}

lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]

open WeierstrassCurve (ψ φ ωe)

lemma cusp_ψ₂ : cusp.ψ₂ = 2 * Y := by
  simp [cusp, ψ₂, Affine.polynomialY, map_ofNat]

lemma cusp_Ψ₃ : cusp.Ψ₃ = 3 * X ^ 4 := by simp [cusp, Ψ₃, b₂, b₄, b₆, b₈]
lemma cusp_preΨ₄ : cusp.preΨ₄ = 2 * X ^ 6 := by simp [cusp, preΨ₄, b₂, b₄, b₆, b₈]

lemma polyEval_cusp_ψ : polyEval cusp 1 1 (curve.ψ n) = n := by
  rw [ψ, map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂, cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval, normEDS_two_three_two]

lemma polyEval_cusp_φ : polyEval cusp 1 1 (curve.φ n) = 1 := by
  simp_rw [φ, map_sub, map_mul, map_pow, polyEval_cusp_ψ, polyEval]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]; ring

abbrev ψᵤ (n : ℤ) : Univ.Field := polyToField (curve.ψ n)

lemma ψᵤ_eq_normEDS :
    ψᵤ = normEDS
      (polyToField curve.ψ₂) (polyToField <| C curve.Ψ₃) (polyToField <| C curve.preΨ₄) := by
  ext; rw [← map_normEDS]; rfl

lemma isEllSequence_ψᵤ : IsEllSequence' ψᵤ := by rw [ψᵤ_eq_normEDS]; exact IsEllSequence'.normEDS
lemma net_ψᵤ (p q r s) : EllSequence.net ψᵤ p q r s = 0 := by rw [ψᵤ_eq_normEDS]; apply net_normEDS

lemma ψᵤ_ne_zero (h0 : n ≠ 0) : ψᵤ n ≠ 0 := fun h ↦ by
  rw [ψᵤ, polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h

lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h

lemma polyToField_ψ₂Sq : polyToField (C curve.Ψ₂Sq) = ψᵤ 2 ^ 2 := by
  rw [← map_pow, ψ_two, ψ₂_sq, map_add, map_mul, polyToField_polynomial, mul_zero, add_zero]

namespace Affine

variable (n)

def smulX : Univ.Field := polyToField (curve.φ n) / (ψᵤ n) ^ 2

def smulY : Univ.Field := polyToField (curve.ωe n) / (ψᵤ n) ^ 3
variable {n}

@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX, ψᵤ]
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY, ψᵤ]
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX, ψᵤ]
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY, ψᵤ]

lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - ψᵤ (n + 1) * ψᵤ (n - 1) / (ψᵤ n) ^ 2 := by
  rw [smulX, smulX_one, φ, map_sub, sub_div, map_mul, map_pow, mul_div_cancel_right₀, map_mul]
  exact pow_ne_zero _ (ψᵤ_ne_zero hn)

lemma smulX_two : smulX 2 = smulX 1 - ψᵤ 3 / (ψᵤ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero, ψᵤ]

lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = (ψᵤ (n + m) * ψᵤ (n - m)) / (ψᵤ n * ψᵤ m) ^ 2 := by
  rw [smulX_eq hm, smulX_eq hn, sub_sub_sub_cancel_left, div_sub_div]
  · rw [mul_pow]; congr; convert (isEllSequence_ψᵤ n m 1).symm using 1
    · ring
    · simp [ψᵤ]
  all_goals exact pow_ne_zero _ (ψᵤ_ne_zero <| by assumption)

lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) = (ψᵤ (2 * n) * ψᵤ (2 * m)) / (ψᵤ (n + m) * ψᵤ (n - m)) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]; ring_nf

lemma smulX_neg : smulX (-n) = smulX n := by simp_rw [smulX, φ_neg, ψᵤ, ψ_neg, ← map_pow, neg_sq]

lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| ψᵤ_ne_zero h0)

lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [smulX_zero]; exact (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · rw [smulX_zero]; exact smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  rw [ne_comm, ← sub_ne_zero] at ne
  rw [Ne, ← add_eq_zero_iff_eq_neg, add_comm] at ne_neg
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply ψᵤ_ne_zero <;> assumption

private lemma smulY_sub_negY_aux {F} [Field F] {a₁ a₃ x y z : F} (h0 : z ≠ 0) :
    y / z ^ 3 - (-(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃) =
      z * (2 * y + a₁ * x * z + a₃ * z ^ 3) / z ^ 4 := by
  field_simp; ring

lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) = ψᵤ (2 * n) / (ψᵤ n) ^ 4 := by
  simp_rw [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψᵤ, ← ψc_spec, ← ωe_spec,
    map_mul, map_add, map_mul, map_pow, map_ofNat]
  exact smulY_sub_negY_aux (ψᵤ_ne_zero h0)

lemma smulY_one_sub_negY :
    smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) = ψᵤ 2 := by
  rw [smulY_sub_negY one_ne_zero, mul_one, ψᵤ, ψᵤ, ψ_one, map_one, one_pow, div_one]

lemma smulY_one_ne_negY : smulY 1 ≠ pointedCurve.toAffine.negY (smulX 1) (smulY 1) := by
  rw [← sub_ne_zero, smulY_one_sub_negY]; exact ψᵤ_ne_zero two_ne_zero

def slopeOne : Univ.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)

lemma slopeOne_eq_neg_div : slopeOne = -polyToField curve.polynomialX / ψᵤ 2 := by
  rw [slopeOne, Affine.slope_of_Y_ne rfl smulY_one_ne_negY, smulY_one_sub_negY, Affine.polynomialX]
  congr
  simp [algebraMap_field_eq_comp, Polynomial.algebraMap_apply, map_ofNat]

private lemma addX_smul_one_smul_one_aux {F} [Field F] {a₁ a₂ x dx dy : F} (h0 : dy ≠ 0) :
    (-dx / dy) ^ 2 + a₁ * (-dx / dy) - a₂ - x - x - x =
      (dx ^ 2 - a₁ * dx * dy - (3 * x + a₂) * dy ^ 2) / dy ^ 2 := by

  field_simp; ring

lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := .symm <| by
  rw [smulX_two, Affine.addX, sub_eq_neg_add, ← eq_sub_iff_add_eq, ← neg_div _ (polyToField _),
    slopeOne_eq_neg_div, addX_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, polyToField_ψ₂Sq, ψᵤ,
    ψ_two, ψ_three, C_Ψ₃_eq, polyToField_polynomial, pointedCurve_a₁, pointedCurve_a₂, smulX_one]
  ring

private lemma addY_smul_one_smul_one_aux {F} [Field F] {a₁ a₃ dx dy x y ψ₃ t : F} (h0 : dy ≠ 0) :
    ((a₁ * dy - dx) * ψ₃ + 0 * t + (-y - (a₁ * x + a₃)) * dy ^ 3) / dy ^ 3 =
      -(-dx / dy * (x - ψ₃ / dy ^ 2 - x) + y) - a₁ * (x - ψ₃ / dy ^ 2) - a₃ := by
  field_simp; ring

open EllSequence in
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := .symm <| by
  rw [smulY, ωe, redInvarDenom_two, one_mul, compl₂EDSAux_two, sub_zero, Affine.addY,
    Affine.negAddY, addX_smul_one_smul_one, smulX_two, Affine.negY, Affine.negPolynomial,
    slopeOne_eq_neg_div, ← ψ₂, ← ψ_two, smulX_one, smulY_one, ψᵤ, ψᵤ, ψ_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, polyToField_polynomial, mul_zero]
  exact addY_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)

private lemma smulY_neg_aux {F} [Field F] {a₁ a₃ x y z : F} (hz : z ≠ 0) :
    (y + a₁ * x * z + a₃ * z ^ 3) / (-z) ^ 3 = -(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃ := by
  rw [neg_pow]; field_simp; ring

open Polynomial (CC) in

lemma ωe_neg' : curve.ωe (-n) =
    curve.ωe n + CC curve.a₁ * curve.φ n * curve.ψ n + CC curve.a₃ * curve.ψ n ^ 3 := by
  rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Poly.two_ne_zero)]
  simp_rw [left_distrib, two_mul_ωe, ψc_neg, ψ_neg, φ_neg]; ring

lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  simp only [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψ_neg, ωe_neg',
    map_add, map_neg, map_mul, map_pow, ψᵤ]
  exact smulY_neg_aux (ψᵤ_ne_zero h0)

private lemma smulX_add_aux {F} [Field F] {m n m₂ n₂ a s : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    n₂ / n ^ 4 * (m₂ / m ^ 4) / (a * s / (n * m) ^ 2) ^ 2 = n₂ * m₂ / (a * s) ^ 2 := by
  field_simp

lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    smulX (n + m) = smulX (n - m) -
      ψ₂ (smulX n) (smulY n) * ψ₂ (smulX m) (smulY m) / (smulX m - smulX n) ^ 2 := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', smulX_sub_sub_smulX_add add_ne sub_ne]
  simp_rw [smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hm hn]
  apply smulX_add_aux <;> apply ψᵤ_ne_zero <;> assumption

private lemma smulY_add_sub_negY_aux {F} [Field F] {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) - n₂ / n ^ 4 * (am * n / (a * m) ^ 2))
      / (a * s / (n * m) ^ 2)
      = (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by

  field_simp

lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    ψ₂ (smulX (n + m)) (smulY (n + m)) =
      (ψ₂ (smulX m) (smulY m) * (smulX n - smulX (n + m))
        - ψ₂ (smulX n) (smulY n) * (smulX m - smulX (n + m))) / (smulX m - smulX n) := by
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hn add_ne,
    smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn, add_sub_cancel_left, add_sub_cancel_right]
  rw [smulY_add_sub_negY_aux]
  · congr; rw [eq_div_iff]
    · linear_combination (norm := ring_nf) (EllSequence.net_add_sub_iff _ n m).mp (net_ψᵤ _ _ _ _)
    apply_rules [mul_ne_zero, ψᵤ_ne_zero]
  all_goals apply ψᵤ_ne_zero; assumption

open Affine.Point

open WeierstrassCurve.Affine in
instance : AddGroup ((WeierstrassCurve.Affine.baseChange curve Univ.Field).Point) := inferInstance

theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : Affine.Nonsingular curveField (smulX n) (smulY n),
      n • Affine.point = .some (smulX n) (smulY n) h := by

  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _|_|_|n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨(pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
        (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
          using Δ_curve_ne_zero)).mp equation_point, rfl⟩
    all_goals obtain ⟨ns, eq⟩ := ih 1 (by omega) one_ne_zero
    · erw [← addX_smul_one_smul_one, ← addY_smul_one_smul_one, zero_add, add_zsmul _ 1 1, eq]
      exact ⟨Affine.nonsingular_add ns ns fun h ↦ smulY_one_ne_negY h.2,
        dif_neg fun h ↦ smulY_one_ne_negY h.2⟩
    set n2 := n + 1 + 1
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    simp_rw [show (n + 1 : ℕ) = n2 + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    let _U := pointedCurve.toAffine
    erw [eq2, eq, add_of_X_ne ne, Affine.Point.some.injEq] at eq1
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX (n2 + 1 : ℕ) = _U.addX (smulX n2) (smulX 1) L := by
      rw [Nat.cast_add, Nat.cast_one, smulX_add one_ne_zero (by omega) (by omega) (by omega),
        Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ), ← eq1.1]; rfl
    have Y_eq : smulY (n2 + 1 : ℕ) = _U.addY (smulX n2) (smulX 1) (smulY n2) L := by
      rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Field.two_ne_zero),
        ← add_right_cancel_iff (a := _U.a₁ * smulX (n2 + 1 : ℕ) + _U.a₃)]
      convert smulY_add_sub_negY (n := n2) one_ne_zero (by omega) (by omega) (by omega) using 1
      · simp_rw [Affine.negY, Nat.cast_add]; simp only [_U]; ring_nf
      convert _U.addY_sub_negY_addY (smulY n2) (smulY 1) ne using 1
      · rw [Affine.negY, ← X_eq]; ring
      · rw [← X_eq]; rfl
    rw [X_eq, Y_eq, n2.cast_add, add_zsmul, eq, eq2]
    exact ⟨Affine.nonsingular_add ns2 ns fun h ↦ (ne h.1).elim, add_of_X_ne ne⟩
  | neg hn n =>
    rw [neg_ne_zero]; intro h0
    obtain ⟨ns, eq⟩ := hn n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, neg_some]
    exact ⟨(Affine.nonsingular_neg ..).mpr ns, trivial⟩

lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Affine.point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]; exact Affine.Point.some_ne_zero ns

end Affine

namespace Jacobian

open WeierstrassCurve.Jacobian

open Point in
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point, ← toAffineAddEquiv_symm_apply, ← map_zsmul (toAffineAddEquiv _).symm,
    Ne, map_eq_zero_iff _ (toAffineAddEquiv _).symm.injective]
  exact Affine.zsmul_point_ne_zero h0

lemma zsmul_point_ne (h : m ≠ n) : m • Jacobian.point ≠ n • Jacobian.point := by
  rw [← sub_ne_zero, sub_eq_add_neg, ← sub_zsmul]
  exact zsmul_point_ne_zero (sub_ne_zero.mpr h)

abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, curve.ωe n, curve.ψ n]

abbrev smulRing (n : ℤ) : Fin 3 → Univ.Ring := AdjoinRoot.mk _ ∘ smulPoly n

abbrev smulField (n : ℤ) : Fin 3 → Univ.Field := polyToField ∘ smulPoly n

theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n), smulField, smulPoly]
  simp_rw [Function.comp, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ωe_zero, ψ_zero, map_zero, map_one]; rfl
  obtain ⟨ns, eq⟩ := Affine.zsmul_point_eq_smulX_smulY hn
  change (n • (Point.toAffineAddEquiv _).symm Affine.point).point = _
  rw [← map_zsmul, eq]
  have := ψᵤ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero this), ?_⟩
  simp_rw [Units.smul_def, Jacobian.smul_fin3]
  ext i; fin_cases i <;>
    simp only [Units.val_mk0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [Affine.smulX, Affine.smulY, this] <;> rfl

lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  simp_rw [dblZ, smulPoly, negY, fin3_def_ext, curvePoly, baseChange, map, coe_algebraMap_eq_CC]
  rw [← ψc_spec _ n]; congr; convert curve.ωe_spec n using 1; ring

lemma nonsingular_smulField : Nonsingular curveField (smulField n) := by
  simpa only [zsmul_point_eq_smulField, Jacobian.nonsingularLift_iff] using (n • Jacobian.point).nonsingular

lemma dblXYZ_smulField : dblXYZ curveField (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  ·

    rw [mul_zero]
    have h0 : smulField (0 : ℤ) = ![1, 1, 0] := by
      ext i
      fin_cases i <;> simp [smulField, smulPoly, φ_zero, ωe_zero, ψ_zero]
    rw [h0, dblXYZ_of_Z_eq_zero equation_zero rfl]
    simp

  have h2 : ((2 : ℤ) • (n • Jacobian.point)).point =
      ⟦dblXYZ curveField (smulField n)⟧ := by
    rw [two_zsmul, Point.add_point, zsmul_point_eq_smulField, addMap_eq, add_self]
  refine (equiv_iff_eq_of_Z_eq ?_ (ψᵤ_ne_zero <| mul_ne_zero two_ne_zero hn)).mp
    (Quotient.exact ?_)
  · simp only [smulField, smulPoly, fin3_def_ext, Function.comp, ← dblZ_smulPoly, ← map_dblZ]
    rfl
  rw [← h2, ← mul_zsmul]
  exact zsmul_point_eq_smulField

lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) :=
  (IsFractionRing.injective _ Univ.Field).comp_left <| by
    simp_rw [← map_dblXYZ]; exact dblXYZ_smulField

lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  have hES : IsEllSequence' (WeierstrassCurve.ψ curve) := IsEllSequence'.normEDS
  simp_rw [addZ, smulPoly, φ]; convert (hES n m 1).symm using 1
  · simp only [fin3_def_ext]; ring
  · rw [ψ_one]; ring

lemma ωe_neg_eq_neg_negY : curve.ωe (-n) = -negY curvePoly (smulPoly n) := by

  simp_rw [Affine.ωe_neg' (n := n), negY, smulPoly, fin3_def_ext, curvePoly, baseChange, map,
    coe_algebraMap_eq_CC]
  ring

lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  simp [smulPoly, ωe_neg_eq_neg_negY, neg, smul_fin3, (show Odd 3 by decide).neg_pow]

lemma smulRing_neg : smulRing (-n) = (-1 : Univ.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulField_neg : smulField (-n) = (-1 : Univ.Field) • neg curveField (smulField n) := by
  simp_rw [smulField, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]
lemma smulField_zero : smulField 0 = ![1, 1, 0] := by simp [smulField, smulPoly_zero, comp_fin3]

lemma addXYZ_smulField :
    addXYZ curveField (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, smul_fin3,
      addXYZ_self nonsingular_smulField.1, zero_pow two_ne_zero, zero_pow (by decide)]
    simp_rw [zero_mul]
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · rw [← one_smul (M := Univ.Field) (smulField m), smulField_neg, neg_add_cancel,
      addXYZ_smul, one_mul, neg_one_sq (R := Univ.Field), addXYZ_neg nonsingular_smulField.1,
      one_smul, ← neg_add', ← two_mul, ψ_neg, map_neg, ← dblZ_smulPoly, ← map_dblZ, smulField_zero]
    rfl
  have hne : ¬ smulField m ≈ smulField n := fun heq ↦ zsmul_point_ne h <| by
    rw [Point.ext_iff, zsmul_point_eq_smulField, zsmul_point_eq_smulField]
    exact Quotient.sound heq
  have key : (m • Jacobian.point + n • Jacobian.point).point =
      ⟦addXYZ curveField (smulField m) (smulField n)⟧ := by
    rw [Point.add_point, zsmul_point_eq_smulField, zsmul_point_eq_smulField, addMap_eq,
      add_of_not_equiv hne]
  erw [← equiv_iff_eq_of_Z_eq]
  · exact Quotient.exact (by
      rw [smul_eq _ (ψᵤ_ne_zero <| sub_ne_zero_of_ne h.symm).isUnit,
        ← zsmul_point_eq_smulField, add_comm, add_zsmul, key])
  · conv_rhs => rw [smulField, comp_fin3, smul_fin3, (fin3_def_ext _ _ _).2.2, mul_comm]
    simp_rw [addXYZ, fin3_def_ext, ← map_mul, ← addZ_smulPoly, ← map_addZ]
  · rw [(smul_fin3_ext _ _).2.2]
    apply mul_ne_zero <;> apply ψᵤ_ne_zero <;> omega

lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.polynomial (curve.ψ (n - m)) • smulRing (n + m) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp_left <| by
    simp_rw [← map_addXYZ, Jacobian.comp_smul]; exact addXYZ_smulField

lemma addXYZ_smulRing₁ :
    addXYZ curveRing (smulRing n) (smulRing (n + 1)) = smulRing (2 * n + 1) := by
  rw [addXYZ_smulRing, add_sub_cancel_left, ψ_one, map_one, one_smul, two_mul, add_comm, add_assoc]

end Jacobian

end Univ

variable (x y) in

abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, W.ωe n, W.ψ n]

variable {W} (eqn : W.toAffine.Equation x y)

open Univ Jacobian

lemma ringEval_comp_smulRing (n : ℤ) : ringEval eqn ∘ smulRing n = smulEval W x y n := by

  conv_rhs => rw [smulEval, ← W.map_specialize, map_φ, map_ωe, map_ψ, ← coe_mapRingHom,
    ← Jacobian.comp_fin3, ← Function.comp_assoc, ← smulPoly, ← coe_evalEvalRingHom,
    ← RingHom.coe_comp, ← eval₂RingHom_eval₂RingHom]
  rw [smulRing, ← Function.comp_assoc, ← RingHom.coe_comp, ringEval_comp_mk, polyEval]

include eqn in
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← dblXYZ_smulRing, ← map_dblXYZ, curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval₁ (n : ℤ) :
    addXYZ W (smulEval W x y n) (smulEval W x y (n + 1)) = smulEval W x y (2 * n + 1) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← addXYZ_smulRing₁, ← map_addXYZ, curveRing_map_ringEval]

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

open Univ

theorem zsmul_eq_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    (n • Point.fromAffine (Affine.Point.some x y h)).point = ⟦smulEval W x y n⟧ := by

  have add_point_eq : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F),
      P.point = ⟦P'⟧ → Q.point = ⟦Q'⟧ → (P + Q).point = ⟦Jacobian.add W P' Q'⟧ := by
    intro P Q P' Q' hP hQ
    rw [Point.add_point, hP, hQ, addMap_eq]
  have two_zsmul_point : ∀ (P : Jacobian.Point W) (P' : Fin 3 → F), P.point = ⟦P'⟧ →
      (2 • P).point = ⟦dblXYZ W P'⟧ := by
    intro P P' hP
    rw [two_smul, add_point_eq P P P' P' hP hP, Jacobian.add_self]
  have add_point_of_ne : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F), P.point = ⟦P'⟧ →
      Q.point = ⟦Q'⟧ → P ≠ Q → (P + Q).point = ⟦addXYZ W P' Q'⟧ := by
    intro P Q P' Q' hP hQ ne
    rw [add_point_eq P Q P' Q' hP hQ, Jacobian.add_of_not_equiv fun h' ↦
      ne (Point.ext <| hP.trans <| (Quotient.sound h').trans hQ.symm)]
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _|_|n := n
    · rw [Nat.cast_zero, zero_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    · rw [Nat.cast_one, one_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    obtain ⟨n, rfl|rfl⟩ := n.even_or_odd'
    · rw [add_assoc, ← two_mul, ← left_distrib, Nat.cast_mul, mul_smul, natCast_zsmul,
        two_zsmul_point _ _ (ih _ <| by omega), dblXYZ_smulEval h.1]; rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul,
        add_point_of_ne _ _ _ _ (ih _ <| by omega) (ih _ <| by omega), Nat.cast_add (n + 1),
        Nat.cast_one, addXYZ_smulEval₁ h.1, ← add_assoc, two_mul]
      simp_rw [Nat.cast_add]
      rw [ne_comm, ← sub_ne_zero, ← sub_smul, add_sub_cancel_left, Nat.cast_one, one_smul]
      apply Point.fromAffine_some_ne_zero
  | neg hn n =>
    simp_rw [_root_.neg_smul, Point.neg_point, hn, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [← ringEval_comp_smulRing h.1, smulRing_neg, Jacobian.comp_smul, ← Jacobian.map_neg,
      curveRing_map_ringEval, map_neg, map_one]
    rfl

end

end WeierstrassCurve

end PortEllSequenceZSMul

section PortEllSequenceAffineBridge

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

omit [DecidableEq F] in

theorem evalEval_ψ_sq {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    ((W.ψ n).evalEval x y) ^ 2 = (W.ΨSq n).eval x := by
  have h0 : W.toAffine.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rw [eval₂_evalRingHom]; exact h
  let e : W.toAffine.CoordinateRing →+* F := AdjoinRoot.lift (evalRingHom x) y h0
  have he : ∀ p : F[X][Y], e (Affine.CoordinateRing.mk W p) = p.evalEval x y := fun p ↦ by
    show AdjoinRoot.lift (evalRingHom x) y h0 (AdjoinRoot.mk _ p) = _
    rw [AdjoinRoot.lift_mk, eval₂_evalRingHom]
  calc ((W.ψ n).evalEval x y) ^ 2
      = e (Affine.CoordinateRing.mk W (W.ψ n)) ^ 2 := by rw [he]
    _ = e (Affine.CoordinateRing.mk W (W.ψ n) ^ 2) := (map_pow e _ 2).symm
    _ = e (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
        rw [Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]
    _ = (C (W.ΨSq n)).evalEval x y := he _
    _ = (W.ΨSq n).eval x := evalEval_C x y _

omit [DecidableEq F] in

theorem evalEval_φ {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp (Affine.CoordinateRing.mk_φ W n)
  have h0 : (W.toAffine.polynomial).evalEval x y = 0 := h
  have h1 := congrArg (evalEval x y) hp
  rw [evalEval_sub, evalEval_mul, h0, zero_mul, sub_eq_zero, evalEval_C] at h1
  exact h1

theorem smul_eq_zero_iff_evalEval_ψ {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    n • (Affine.Point.some x y h) = 0 ↔ (W.ψ n).evalEval x y = 0 := by
  have key := zsmul_eq_smulEval (W := W) h n
  have hQns := (n • Jacobian.Point.fromAffine (Affine.Point.some x y h)).nonsingular
  rw [key] at hQns
  calc n • (Affine.Point.some x y h) = 0
      ↔ (Jacobian.Point.toAffineAddEquiv W).symm (n • Affine.Point.some x y h) =
        (Jacobian.Point.toAffineAddEquiv W).symm 0 := (AddEquiv.injective _).eq_iff.symm
    _ ↔ n • Jacobian.Point.fromAffine (Affine.Point.some x y h) = 0 := by
        rw [map_zsmul, map_zero, Jacobian.Point.toAffineAddEquiv_symm_apply]
    _ ↔ (⟦smulEval W x y n⟧ : Jacobian.PointClass F) = ⟦![1, 1, 0]⟧ := by
        rw [Jacobian.Point.ext_iff, key, Jacobian.Point.zero_point]
    _ ↔ (W.ψ n).evalEval x y = 0 := by
        constructor
        · intro heq
          have hz := (Jacobian.Z_eq_zero_of_equiv (Quotient.eq.mp heq)).mpr rfl
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz
        · intro hz
          refine Quotient.eq.mpr (Jacobian.equiv_zero_of_Z_eq_zero
            ((Jacobian.nonsingularLift_iff _).mp hQns) ?_)
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz

end WeierstrassCurve

end PortEllSequenceAffineBridge

section PortTorsionSmulFormulaEngine

namespace Deep

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Engine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

omit [DecidableEq F] in

theorem sub_negY_sq_eq_Ψ₂Sq_eval {x y : F} (e : W.Equation x y) :
    (y - W.negY x y) ^ 2 = (WeierstrassCurve.Ψ₂Sq W).eval x := by
  rw [equation_iff] at e
  simp only [negY, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination 4 * e

end Engine

end Deep

end PortTorsionSmulFormulaEngine

section PortGenNetIdentities

namespace Deep
namespace Gen

open WeierstrassCurve Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable (W : WeierstrassCurve F)

theorem ΨSq_eval_eq_zero_of_preΨ {m : ℕ} {x₀ : K}
    (h : ((W.baseChange K).preΨ (m : ℤ)).eval x₀ = 0) :
    ((W.baseChange K).ΨSq m).eval x₀ = 0 := by
  rw [preΨ_ofNat] at h
  rw [ΨSq_ofNat, eval_mul, eval_pow, h, zero_pow two_ne_zero, zero_mul]

variable [IsAlgClosed K] [DecidableEq K]

theorem isCoprime_ΨSq_succ [W.IsElliptic] (n : ℕ) :
    IsCoprime ((W.baseChange K).ΨSq n) ((W.baseChange K).ΨSq (n + 1)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hn0, hn1⟩ := hcon
  rw [coe_aeval_eq_eval] at hn0 hn1

  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root
    (C (1 : K) * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X +
      C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
        (W.baseChange K).a₆)))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := by
    rw [Affine.equation_iff]
    simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy₀
    linear_combination hy₀
  have hns : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    (Affine.equation_iff_nonsingular).mp heq

  have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq (n : ℤ)
    rw [hn0] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  have hψ1 : ((W.baseChange K).ψ ((n : ℤ) + 1)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq ((n : ℤ) + 1)
    rw [hn1] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2

  have h0 : (n : ℤ) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns (n : ℤ)).mpr hψ0
  have h1 : ((n : ℤ) + 1) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns ((n : ℤ) + 1)).mpr hψ1
  have hP : (Affine.Point.some x₀ y₀ hns : (W.baseChange K).toAffine.Point) = 0 := by
    have hsub := sub_smul ((n : ℤ) + 1) (n : ℤ) (Affine.Point.some x₀ y₀ hns)
    rw [h1, h0, sub_zero, add_sub_cancel_left, one_smul] at hsub
    exact hsub
  exact Affine.Point.some_ne_zero hns hP

end Deep.Gen

end PortGenNetIdentities

section PortGenInduction

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_formula_or_zero [W.IsElliptic] {n : ℕ} (_hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀) :
    (((W.baseChange K).ΨSq n).eval x₀ ≠ 0 →
      ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
        n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = Point.some x' y' h' ∧
          x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀) ∧
    (((W.baseChange K).ΨSq n).eval x₀ = 0 →
      n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = 0) := by
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := h.left
  have hψsq := (W.baseChange K).evalEval_ψ_sq heq (n : ℤ)
  constructor
  ·
    intro hΨ
    have hψ : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ≠ 0 := by
      intro h0
      exact hΨ (by rw [← hψsq, h0]; exact zero_pow two_ne_zero)
    have key := zsmul_eq_smulEval (W.baseChange K) h (n : ℤ)
    have hVz : smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ≠ 0 := hψ
    have hV := key ▸ ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)).nonsingular
    have hQeq : ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) =
        Jacobian.Point.mk hV := Jacobian.Point.ext key
    refine ⟨smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 0 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 2,
      smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 1 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 3,
      (Jacobian.nonsingular_of_Z_ne_zero hVz).mp hV, ?_, ?_⟩
    · calc n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point)
          = Jacobian.Point.toAffineAddEquiv (W.baseChange K)
            ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) := by
            rw [map_zsmul, ← Jacobian.Point.toAffineAddEquiv_symm_apply,
              AddEquiv.apply_symm_apply, natCast_zsmul]
        _ = _ := by
            rw [hQeq, Jacobian.Point.toAffineAddEquiv_apply]
            exact Jacobian.Point.toAffineLift_of_Z_ne_zero hVz
    · show ((W.baseChange K).φ (n : ℤ)).evalEval x₀ y₀ /
          ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ^ 2 *
          ((W.baseChange K).ΨSq (n : ℤ)).eval x₀ =
          ((W.baseChange K).Φ (n : ℤ)).eval x₀
      rw [← hψsq, div_mul_cancel₀ _ (pow_ne_zero 2 hψ),
        (W.baseChange K).evalEval_φ heq]
  ·
    intro hΨ
    have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 :=
      sq_eq_zero_iff.mp (hψsq.trans hΨ)
    rw [← natCast_zsmul]
    exact ((W.baseChange K).smul_eq_zero_iff_evalEval_ψ h (n : ℤ)).mpr hψ0

end Deep.Gen

end PortGenInduction

section PortGenSmulFormula

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_x_eq [W.IsElliptic] {n : ℕ} (hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hns : ((W.baseChange K).ΨSq n).eval x₀ ≠ 0) :
    ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
      n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = Point.some x' y' h' ∧
        x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀ :=
  (smul_formula_or_zero W hn h).1 hns

omit [DecidableEq K] in

private lemma eval_ne_of_isCoprime {f g : Polynomial K} (h : IsCoprime f g) {x₀ : K}
    (hf : f.eval x₀ = 0) (hg : g.eval x₀ = 0) : False := by
  obtain ⟨a, b, hab⟩ := h
  have h1 := congrArg (Polynomial.eval x₀) hab
  simp only [eval_add, eval_mul, hf, hg, mul_zero, add_zero, eval_one] at h1
  exact zero_ne_one h1

theorem isCoprime_Φ_ΨSq [IsAlgClosed K] [W.IsElliptic] {n : ℕ} (hn : 0 < n) :
    IsCoprime ((W.baseChange K).Φ n) ((W.baseChange K).ΨSq n) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hΦ0, hΨ0⟩ := hcon
  rw [coe_aeval_eq_eval] at hΦ0 hΨ0
  have hΦdef : (W.baseChange K).Φ (n : ℤ) =
      X * (W.baseChange K).ΨSq (n : ℤ) -
        (W.baseChange K).preΨ ((n : ℤ) + 1) * (W.baseChange K).preΨ ((n : ℤ) - 1) *
          (if Even (n : ℤ) then 1 else (W.baseChange K).Ψ₂Sq) := rfl
  have h0 : ((W.baseChange K).preΨ ((n : ℤ) + 1)).eval x₀ *
      ((W.baseChange K).preΨ ((n : ℤ) - 1)).eval x₀ *
      (if Even (n : ℤ) then (1 : K) else ((W.baseChange K).Ψ₂Sq).eval x₀) = 0 := by
    have h1 := congrArg (Polynomial.eval x₀) hΦdef
    rw [hΦ0] at h1
    simp only [eval_sub, eval_mul, eval_X, apply_ite (Polynomial.eval x₀), eval_one, hΨ0,
      mul_zero, zero_sub] at h1
    linear_combination h1
  rcases mul_eq_zero.mp h0 with h12 | hG
  · rcases mul_eq_zero.mp h12 with hE | hF
    ·
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 := ΨSq_eval_eq_zero_of_preΨ W (m := n + 1) (K := K)
          (by rwa [Nat.cast_add, Nat.cast_one])
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb
    ·
      have hb : ((W.baseChange K).ΨSq ((n - 1 : ℕ) : ℤ)).eval x₀ = 0 :=
        ΨSq_eval_eq_zero_of_preΨ W (m := n - 1) (K := K)
          (by rwa [Nat.cast_sub hn, Nat.cast_one])
      have hA := isCoprime_ΨSq_succ W (K := K) (n - 1)
      have hc : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [hc] at hA
      exact eval_ne_of_isCoprime hA hb hΨ0
  ·
    by_cases hev : Even (n : ℤ)
    · rw [if_pos hev] at hG
      exact one_ne_zero hG
    · rw [if_neg hev] at hG
      have hnodd : ¬Even n := fun h => hev (by exact_mod_cast h)
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 : ((W.baseChange K).ΨSq ((n + 1 : ℕ) : ℤ)).eval x₀ = 0 := by
          rw [ΨSq_ofNat, if_pos (Nat.even_add_one.mpr hnodd), eval_mul, hG, mul_zero]
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb

theorem smul_eq_zero_of_ΨSq_eval_eq_zero [W.IsElliptic] {n : ℕ} (hn : 0 < n)
    {x₀ y₀ : K} (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hz : ((W.baseChange K).ΨSq n).eval x₀ = 0) :
    n • (Point.some x₀ y₀ h : (W.baseChange K).toAffine.Point) = 0 :=
  (smul_formula_or_zero W hn h).2 hz

end Deep.Gen

end PortGenSmulFormula

section PortGenCardViaFibers

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

def nTorsion (n : ℕ) : AddSubgroup (W.baseChange K).toAffine.Point where
  carrier := {P | n • P = 0}
  zero_mem' := smul_zero n
  add_mem' {P Q} hP hQ := by
    have hP' : n • P = 0 := hP
    have hQ' : n • Q = 0 := hQ
    show n • (P + Q) = 0
    calc n • (P + Q) = n • P + n • Q := smul_add n P Q
    _ = 0 := by rw [hP', hQ', add_zero]
  neg_mem' {P} hP := by
    have hP' : n • P = 0 := hP
    show n • (-P) = 0
    calc n • (-P) = -(n • P) := smul_neg n P
    _ = 0 := by rw [hP', neg_zero]

theorem squarefree_roots_nodup {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hsq : Squarefree p) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  have h2 : (X - C a) * (X - C a) ∣ p := by
    calc (X - C a) * (X - C a) = (X - C a) ^ 2 := (sq _).symm
      _ ∣ (X - C a) ^ rootMultiplicity a p := pow_dvd_pow _ h
      _ ∣ p := pow_rootMultiplicity_dvd p a
  exact not_isUnit_X_sub_C a (hsq _ h2)

omit [DecidableEq K] in

theorem wronskian_Φ_ΨSq_ne_zero [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    derivative ((W.baseChange K).Φ n) * (W.baseChange K).ΨSq n -
      (W.baseChange K).Φ n * derivative ((W.baseChange K).ΨSq n) ≠ 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp [Φ_one, ΨSq_one]
  · set E := W.baseChange K with hE
    have hnQ : ((n : ℕ) : K) ≠ 0 := hn
    have hm4 : 4 ≤ n ^ 2 := by nlinarith

    have hFlc : (E.Φ n).coeff (n ^ 2) = 1 := by
      simpa using WeierstrassCurve.coeff_Φ E (n : ℤ)
    have hGlc : (E.ΨSq n).coeff (n ^ 2 - 1) = (n : K) ^ 2 := by
      simpa using WeierstrassCurve.coeff_ΨSq E (n : ℤ)
    have hF'c : (derivative (E.Φ n)).coeff (n ^ 2 - 1) =
        ((n ^ 2 - 1 : ℕ) : K) + 1 := by
      rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n ^ 2), hFlc, one_mul]
    have hG'c : (derivative (E.ΨSq n)).coeff (n ^ 2 - 2) =
        (n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1) := by
      rw [coeff_derivative, (by omega : n ^ 2 - 2 + 1 = n ^ 2 - 1), hGlc]

    have hFdegle : (E.Φ n).natDegree ≤ n ^ 2 := by
      have h := WeierstrassCurve.natDegree_Φ_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hGdegle : (E.ΨSq n).natDegree ≤ n ^ 2 - 1 := by
      have h := WeierstrassCurve.natDegree_ΨSq_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hF'le : (derivative (E.Φ n)).natDegree ≤ n ^ 2 - 1 := by
      have h := natDegree_derivative_le (E.Φ (n : ℤ))
      omega
    have hG'le : (derivative (E.ΨSq n)).natDegree ≤ n ^ 2 - 2 := by
      have h := natDegree_derivative_le (E.ΨSq (n : ℤ))
      omega
    intro hzero
    have hco : (derivative (E.Φ n) * E.ΨSq n - E.Φ n * derivative (E.ΨSq n)).coeff
        (2 * n ^ 2 - 2) = 0 := by rw [hzero, coeff_zero]
    have e1 : (derivative (E.Φ n) * E.ΨSq n).coeff (2 * n ^ 2 - 2) =
        (((n ^ 2 - 1 : ℕ) : K) + 1) * (n : K) ^ 2 := by
      rw [(by omega : 2 * n ^ 2 - 2 = (n ^ 2 - 1) + (n ^ 2 - 1)),
        coeff_mul_add_eq_of_natDegree_le hF'le hGdegle, hF'c, hGlc]
    have e2 : (E.Φ n * derivative (E.ΨSq n)).coeff (2 * n ^ 2 - 2) =
        1 * ((n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1)) := by
      rw [(by omega : 2 * n ^ 2 - 2 = n ^ 2 + (n ^ 2 - 2)),
        coeff_mul_add_eq_of_natDegree_le hFdegle hG'le, hFlc, hG'c]
    rw [coeff_sub, e1, e2] at hco
    have c1 : ((n ^ 2 - 1 : ℕ) : K) = (n : K) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]
      ring
    have c2 : ((n ^ 2 - 2 : ℕ) : K) = (n : K) ^ 2 - 2 := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n ^ 2)]
      ring
    rw [c1, c2] at hco
    exact pow_ne_zero 2 hnQ (by linear_combination hco)

theorem finite_not_squarefree_fiber [IsAlgClosed K] [W.IsElliptic] {n : ℕ}
    (hn : (n : K) ≠ 0) :
    {c : K | ¬ Squarefree
      ((W.baseChange K).Φ n - C c * (W.baseChange K).ΨSq n)}.Finite := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hWr : derivative F' * G - F' * derivative G ≠ 0 := wronskian_Φ_ΨSq_ne_zero W hn
  have hroots : {x : K | (derivative F' * G - F' * derivative G).IsRoot x}.Finite :=
    finite_setOf_isRoot hWr
  refine Set.Finite.subset (hroots.image (fun x => F'.eval x / G.eval x)) ?_
  intro c hc
  rw [Set.mem_setOf_eq] at hc
  unfold Squarefree at hc
  push Not at hc
  obtain ⟨q, hq2, hqu⟩ := hc
  have hqdeg : q.degree ≠ 0 := fun h => hqu (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hqdeg
  have hdvd : (X - C x) * (X - C x) ∣ F' - C c * G :=
    dvd_trans (mul_dvd_mul (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr hx)) hq2
  obtain ⟨r, hr⟩ := hdvd
  have hpx : (F' - C c * G).eval x = 0 := by rw [hr]; simp
  have hp'x : (derivative (F' - C c * G)).eval x = 0 := by
    rw [hr]
    simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
  have hFx : F'.eval x = c * G.eval x := by
    have h := hpx
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hF'x : (derivative F').eval x = c * (derivative G).eval x := by
    have h := hp'x
    rw [derivative_sub, derivative_C_mul] at h
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hGx : G.eval x ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x = 0 := by rw [hFx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  refine ⟨x, ?_, ?_⟩
  · show (derivative F' * G - F' * derivative G).IsRoot x
    simp only [IsRoot, eval_sub, eval_mul]
    rw [hFx, hF'x]
    ring
  · show F'.eval x / G.eval x = c
    rw [hFx, mul_div_assoc, div_self hGx, mul_one]

section AlgClosed

variable [IsAlgClosed K]

theorem smul_surjective [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0) :
    Function.Surjective (fun P : (W.baseChange K).toAffine.Point => n • P) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  intro Q
  rcases Q with _ | ⟨xQ, yQ, hQ⟩
  · refine ⟨0, ?_⟩
    show n • (0 : (W.baseChange K).toAffine.Point) = Point.zero
    rw [nsmul_zero]
    exact Point.zero_def
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ
  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have h1n : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  set p : K[X] := F' - C xQ * G with hpdef
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le xQ G) ?_
    rw [hFdeg, hGdeg]
    omega
  have hpdegne : p.degree ≠ 0 := by
    have hpos' : 0 < p.natDegree := by rw [hpdeg]; omega
    exact (natDegree_pos_iff_degree_pos.mp hpos').ne'
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hpdegne
  have hpx : p.eval x₀ = 0 := hx₀
  have hroot : F'.eval x₀ = xQ * G.eval x₀ := by
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hpx
    exact hpx
  have hGx : G.eval x₀ ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x₀ = 0 := by rw [hroot, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x₀) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1

  obtain ⟨y₀, hy₀⟩ : ∃ y : K, (W.baseChange K).toAffine.Equation x₀ y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (C 1 * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X
        + C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
            (W.baseChange K).a₆)))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hy
    linear_combination hy
  have h₀ : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy₀
  obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h₀ hGx
  rw [← hFdef, ← hGdef] at hx'
  have hx'Q : x' = xQ := by
    rw [hroot] at hx'
    exact mul_right_cancel₀ hGx hx'
  subst hx'Q
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQ.1 rfl with rfl | rfl
  · exact ⟨Point.some x₀ y₀ h₀, hsmul⟩
  · have hnegQ : -(Point.some x' yQ hQ : (W.baseChange K).toAffine.Point) =
        Point.some x' ((W.baseChange K).toAffine.negY x' yQ)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQ) := Point.neg_some hQ
    have hprev : n • (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) =
        -(Point.some x' yQ hQ) := by
      rw [hnegQ]
      exact hsmul
    have hsn : n • -(Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) =
        -(n • (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point)) :=
      neg_nsmul (Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) n
    refine ⟨-(Point.some x₀ y₀ h₀), ?_⟩
    show n • -(Point.some x₀ y₀ h₀ : (W.baseChange K).toAffine.Point) = Point.some x' yQ hQ
    rw [hsn, hprev, neg_neg]

theorem card_smul_fiber [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0)
    (Q : (W.baseChange K).toAffine.Point) :
    Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q} = Nat.card (nTorsion W (K := K) n) := by
  obtain ⟨P₀, hP₀⟩ := smul_surjective W hodd hn Q
  have hP₀' : n • P₀ = Q := hP₀
  have e : nTorsion W (K := K) n ≃ {P : (W.baseChange K).toAffine.Point // n • P = Q} := by
    refine Equiv.subtypeEquiv (Equiv.addRight P₀) fun P => ?_
    show (P ∈ nTorsion W n) ↔ n • (P + P₀) = Q
    have hsa : n • (P + P₀) = n • P + n • P₀ := nsmul_add P P₀ n
    rw [hsa, hP₀']
    constructor
    · intro h
      have h' : n • P = 0 := h
      rw [h', zero_add]
    · intro h
      show n • P = 0
      exact add_right_cancel (h.trans (zero_add Q).symm)
  exact (Nat.card_congr e).symm

private noncomputable def qpoly (x : K) : K[X] :=
  X ^ 2 + (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
    C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
      (W.baseChange K).a₆)))

omit [DecidableEq K] [IsAlgClosed K] in
private lemma degree_qpoly (x : K) : (qpoly W x).degree = 2 := by
  have hlt : (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
      C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
        (W.baseChange K).a₆))).degree < ((X : K[X]) ^ 2).degree := by
    refine lt_of_le_of_lt degree_linear_le ?_
    rw [degree_X_pow]
    exact_mod_cast one_lt_two
  unfold qpoly
  rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  exact Nat.cast_ofNat

omit [DecidableEq K] [IsAlgClosed K] in
private lemma qpoly_ne_zero (x : K) : qpoly W x ≠ 0 := by
  intro h
  have hd := degree_qpoly W x
  rw [h, degree_zero] at hd
  simp at hd

omit [DecidableEq K] [IsAlgClosed K] in
private lemma isRoot_qpoly_iff (x y : K) :
    (qpoly W x).IsRoot y ↔ (W.baseChange K).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold qpoly
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq K] in
private lemma exists_equation_y (x : K) :
    ∃ y : K, (W.baseChange K).toAffine.Equation x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (qpoly W x)
    (by rw [degree_qpoly]; norm_num)
  exact ⟨y, (isRoot_qpoly_iff W x y).mp hy⟩

private noncomputable def coords : (W.baseChange K).toAffine.Point → K × K
  | .zero => (0, 0)
  | .some x y _ => (x, y)

omit [DecidableEq K] [IsAlgClosed K] in

theorem Ψ₂Sq_ne_zero_of_isElliptic [W.IsElliptic] : (W.baseChange K).Ψ₂Sq ≠ 0 := by
  intro h0
  set E := W.baseChange K with hE
  rw [Ψ₂Sq_eq, Cubic.toPoly_eq_zero_iff] at h0
  have h4 : (4 : K) = 0 := congrArg Cubic.a h0
  have hb₂ : E.b₂ = 0 := congrArg Cubic.b h0
  have hb₆ : E.b₆ = 0 := congrArg Cubic.d h0
  have h2 : (2 : K) = 0 := by
    have h22 : (2 : K) * 2 = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h22 with h | h <;> exact h
  have hΔ : E.Δ = 0 := by
    rw [show E.Δ = -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 +
        9 * E.b₂ * E.b₄ * E.b₆ from rfl]
    linear_combination (-E.b₂ * E.b₈ + 9 * E.b₄ * E.b₆) * hb₂ +
      (-27 * E.b₆) * hb₆ + (-4 * E.b₄ ^ 3) * h2
  exact E.isUnit_Δ.ne_zero hΔ

theorem exists_double_fiber_card [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    ∃ Q : (W.baseChange K).toAffine.Point,
      Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q ∨ n • P = -Q} = 2 * n ^ 2 := by
  classical
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ

  have hB : {c : K | ¬ Squarefree (F' - C c * G)}.Finite := finite_not_squarefree_fiber W hn
  have hΨ₂ne : (W.baseChange K).Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero_of_isElliptic W
  have hB' : ((fun x => F'.eval x / G.eval x) ''
      {x : K | (W.baseChange K).Ψ₂Sq.IsRoot x}).Finite :=
    (finite_setOf_isRoot hΨ₂ne).image _
  obtain ⟨c, hc⟩ := (hB.union hB').infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union] at hc
  push Not at hc
  obtain ⟨hcB, hcB'⟩ := hc
  have hsqf : Squarefree (F' - C c * G) := not_not.mp hcB

  obtain ⟨yQ, hyQ⟩ := exists_equation_y W c
  have hQns : (W.baseChange K).toAffine.Nonsingular c yQ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hyQ
  refine ⟨Point.some c yQ hQns, ?_⟩
  set p : K[X] := F' - C c * G with hpdef

  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le c G) ?_
    rw [hFdeg, hGdeg]
    have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
    omega
  have hpco : p.coeff (n ^ 2) = 1 := by
    have hF1 : F'.coeff (n ^ 2) = 1 := by
      have h := WeierstrassCurve.coeff_Φ (W.baseChange K) (n : ℤ)
      rw [Int.natAbs_natCast] at h
      rw [hFdef, h]
    have hG0 : G.coeff (n ^ 2) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [hGdeg]
      have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      omega
    rw [hpdef, coeff_sub, coeff_C_mul, hF1, hG0, mul_zero, sub_zero]
  have hpne : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hpco
    exact zero_ne_one hpco

  have hnodup : p.roots.Nodup := squarefree_roots_nodup hsqf
  have hroots_card : p.roots.toFinset.card = n ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hpdeg]

  have key_F : ∀ x : K, p.eval x = 0 → F'.eval x = c * G.eval x := by
    intro x hx
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    exact hx
  have key_G : ∀ x : K, p.eval x = 0 → G.eval x ≠ 0 := by
    intro x hx hG0
    have hF0 : F'.eval x = 0 := by rw [key_F x hx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  have key_Ψ₂ : ∀ x : K, p.eval x = 0 → (W.baseChange K).Ψ₂Sq.eval x ≠ 0 := by
    intro x hx h2
    refine hcB' ⟨x, h2, ?_⟩
    show F'.eval x / G.eval x = c
    rw [key_F x hx, mul_div_assoc, div_self (key_G x hx), mul_one]

  set R2fin : Finset (K × K) := p.roots.toFinset.biUnion
    (fun x => (qpoly W x).roots.toFinset.image (fun y => (x, y))) with hR2def
  have hmemR2 : ∀ z : K × K, z ∈ R2fin ↔
      p.eval z.1 = 0 ∧ (W.baseChange K).toAffine.Equation z.1 z.2 := by
    intro z
    rw [hR2def, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Multiset.mem_toFinset, mem_roots hpne] at hx
      rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)] at hy
      exact ⟨hx, (isRoot_qpoly_iff W x y).mp hy⟩
    · rintro ⟨h1, h2⟩
      refine ⟨z.1, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots hpne]
        exact h1
      · rw [Finset.mem_image]
        exact ⟨z.2, by
          rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W z.1)]
          exact (isRoot_qpoly_iff W z.1 z.2).mpr h2, rfl⟩

  have hfiber2 : ∀ x ∈ p.roots.toFinset,
      ((qpoly W x).roots.toFinset.image (fun y => (x, y))).card = 2 := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hpne] at hx
    obtain ⟨y₀, hy₀⟩ := exists_equation_y W x
    have hny₀ : (W.baseChange K).toAffine.Equation x
        ((W.baseChange K).toAffine.negY x y₀) :=
      (WeierstrassCurve.Affine.equation_neg x y₀).mpr hy₀
    have hyne : y₀ ≠ (W.baseChange K).toAffine.negY x y₀ := by
      intro hy
      refine key_Ψ₂ x hx ?_
      have hsq := sub_negY_sq_eq_Ψ₂Sq_eval ((W.baseChange K).toAffine) hy₀
      rw [← hsq, ← hy, sub_self]
      ring
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).2)]
    refine le_antisymm ?_ ?_
    · refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
      rw [natDegree_eq_of_degree_eq_some (degree_qpoly W x)]
    · have hsub : ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K) ⊆
          (qpoly W x).roots.toFinset := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)]
        rcases hy with rfl | rfl
        · exact (isRoot_qpoly_iff W x y).mpr hy₀
        · exact (isRoot_qpoly_iff W x _).mpr hny₀
      calc 2 = ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K).card :=
            (Finset.card_pair hyne).symm
        _ ≤ _ := Finset.card_le_card hsub

  have hR2card : R2fin.card = 2 * n ^ 2 := by
    rw [hR2def, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hfiber2, Finset.sum_const, smul_eq_mul, hroots_card,
        mul_comm]
    · intro x₁ hx₁ x₂ hx₂ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      rw [Finset.mem_image] at hz₁ hz₂
      obtain ⟨y₁, -, rfl⟩ := hz₁
      obtain ⟨y₂, -, hz⟩ := hz₂
      exact hne ((Prod.ext_iff.mp hz).1.symm)

  set Q : (W.baseChange K).toAffine.Point := Point.some c yQ hQns with hQdef
  have hQ0 : Q ≠ 0 := Point.some_ne_zero hQns
  have hnegQ : -Q = Point.some c ((W.baseChange K).toAffine.negY c yQ)
      ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQns) := Point.neg_some hQns
  have hPne0 : ∀ P : (W.baseChange K).toAffine.Point, (n • P = Q ∨ n • P = -Q) → P ≠ 0 := by
    rintro P hP rfl
    rw [nsmul_zero] at hP
    rcases hP with h | h
    · exact hQ0 h.symm
    · exact hQ0 (neg_eq_zero.mp h.symm)

  have hmaps : Set.MapsTo (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro P hP
    have hP0 : P ≠ 0 := hPne0 P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd Point.zero_def.symm hP0
    · have hP' : n • (Point.some x y h : (W.baseChange K).toAffine.Point) = Q ∨
          n • (Point.some x y h : (W.baseChange K).toAffine.Point) = -Q := hP
      have hGx : G.eval x ≠ 0 := by
        intro hG0
        have hz : n • (Point.some x y h : (W.baseChange K).toAffine.Point) = 0 :=
          smul_eq_zero_of_ΨSq_eval_eq_zero W hpos h hG0
        rw [hz] at hP'
        rcases hP' with h' | h'
        · exact hQ0 h'.symm
        · exact hQ0 (neg_eq_zero.mp h'.symm)
      obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
      have hx'c : x' = c := by
        rw [hsmul] at hP'
        rcases hP' with h'' | h''
        · rw [hQdef] at h''
          exact (Point.some.inj h'').1
        · rw [hnegQ] at h''
          exact (Point.some.inj h'').1
      have hpx : p.eval x = 0 := by
        rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero, ← hx'c]
        exact hx'.symm
      rw [Finset.mem_coe, hmemR2]
      exact ⟨hpx, h.1⟩
  have hinj : Set.InjOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q} := by
    rintro P₁ hP₁ P₂ hP₂ hco
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact absurd Point.zero_def.symm (hPne0 _ hP₁)
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · exact absurd Point.zero_def.symm (hPne0 _ hP₂)
      · simp only [coords] at hco
        obtain ⟨hx, hy⟩ := Prod.ext_iff.mp hco
        subst hx
        subst hy
        rfl
  have hsurj : Set.SurjOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro z hz
    rw [Finset.mem_coe, hmemR2] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨x, y⟩ := z
    have h : (W.baseChange K).toAffine.Nonsingular x y :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hz2
    have hGx : G.eval x ≠ 0 := key_G x hz1
    obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
    have hx'c : x' = c := by
      have hFc := key_F x hz1
      rw [hFc] at hx'
      exact mul_right_cancel₀ hGx hx'
    subst hx'c
    have hy' := WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQns.1 rfl
    refine ⟨Point.some x y h, ?_, rfl⟩
    rcases hy' with rfl | rfl
    · exact Or.inl hsmul
    · refine Or.inr ?_
      rw [hnegQ]
      exact hsmul

  have hbij : Set.BijOn (coords W) {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}
      ↑R2fin := ⟨hmaps, hinj, hsurj⟩
  calc Nat.card {P : (W.baseChange K).toAffine.Point // n • P = Q ∨ n • P = -Q}
      = Set.ncard {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q} :=
        Nat.card_coe_set_eq _
    _ = (coords W '' {P : (W.baseChange K).toAffine.Point | n • P = Q ∨ n • P = -Q}).ncard :=
        (hbij.injOn.ncard_image).symm
    _ = (↑R2fin : Set (K × K)).ncard := by rw [hbij.image_eq]
    _ = R2fin.card := Set.ncard_coe_finset _
    _ = 2 * n ^ 2 := hR2card

theorem card_nTorsion_odd_fibers [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) n) = n ^ 2 := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨Q, hQ⟩ := exists_double_fiber_card W hodd hn
  by_cases hQQ : Q = -Q
  ·
    exfalso
    simp only [← hQQ, or_self] at hQ
    rw [card_smul_fiber W hodd hn Q] at hQ
    have hfin : Finite (nTorsion W (K := K) n) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    have hdvd : 2 ∣ Nat.card (nTorsion W (K := K) n) := by
      rw [hQ]; exact dvd_mul_right 2 _
    have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' 2 hdvd
    have hcoe : addOrderOf (g : (W.baseChange K).toAffine.Point) = 2 :=
      (AddSubgroup.addOrderOf_coe g).trans hg
    have hgn : n • (g : (W.baseChange K).toAffine.Point) = 0 := g.2
    have hdvdn : addOrderOf (g : (W.baseChange K).toAffine.Point) ∣ n :=
      addOrderOf_dvd_of_nsmul_eq_zero hgn
    rw [hcoe] at hdvdn
    have hodd' := Nat.odd_iff.mp hodd
    omega
  ·
    have hdisj : Disjoint (fun P : (W.baseChange K).toAffine.Point => n • P = Q)
        (fun P : (W.baseChange K).toAffine.Point => n • P = -Q) := by
      rw [Pi.disjoint_iff]
      intro P
      rw [Prop.disjoint_iff]
      rintro ⟨h1, h2⟩
      exact hQQ (h1 ▸ h2)
    have e := subtypeOrEquiv (fun P : (W.baseChange K).toAffine.Point => n • P = Q)
      (fun P : (W.baseChange K).toAffine.Point => n • P = -Q) hdisj
    rw [Nat.card_congr e] at hQ
    haveI hfinsum : Finite ({P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕
        {P : (W.baseChange K).toAffine.Point // n • P = -Q}) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    haveI : Finite {P : (W.baseChange K).toAffine.Point // n • P = Q} :=
      Finite.of_injective
        (Sum.inl : {P : (W.baseChange K).toAffine.Point // n • P = Q} →
          {P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕ {P : (W.baseChange K).toAffine.Point // n • P = -Q})
        Sum.inl_injective
    haveI : Finite {P : (W.baseChange K).toAffine.Point // n • P = -Q} :=
      Finite.of_injective
        (Sum.inr : {P : (W.baseChange K).toAffine.Point // n • P = -Q} →
          {P : (W.baseChange K).toAffine.Point // n • P = Q} ⊕ {P : (W.baseChange K).toAffine.Point // n • P = -Q})
        Sum.inr_injective
    rw [Nat.card_sum, card_smul_fiber W hodd hn Q, card_smul_fiber W hodd hn (-Q),
      ← two_mul] at hQ
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hQ

end AlgClosed

end Deep.Gen

end PortGenCardViaFibers

namespace FiveBasisDescent

open WeierstrassCurve
open scoped Classical

/-- A model over the rationals has a full plane of geometric points of order dividing five. -/
private theorem basis (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve ℤ) (hw : W.Δ ≠ 0) :
    Nonempty ((Fin 2 → ZMod 5) ≃+
      AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5) := by
  let E := W.baseChange K
  have hE : E.Δ ≠ 0 := by
    rw [show E = W.map (algebraMap ℤ K) from rfl, map_Δ]
    exact (Int.cast_ne_zero.mpr hw : (W.Δ : K) ≠ 0)
  haveI : E.IsElliptic := by rwa [isElliptic_iff, isUnit_iff_ne_zero]
  let T := AddSubgroup.torsionBy E.toAffine.Point 5
  have hT : Nat.card T = 5 ^ 2 := by
    have h : Nat.card (AddSubgroup.torsionBy (E.baseChange K).toAffine.Point 5) = 5 ^ 2 := by
      have h5 : ((5 : ℕ) : K) ≠ 0 := by norm_num
      rw [← Deep.Gen.card_nTorsion_odd_fibers E (by decide : Odd 5) h5]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
        AddSubgroup.torsionBy.nsmul_iff (n := 5))
    rw [show E.baseChange K = E from rfl] at h
    exact h
  letI : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; decide)
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Module (ZMod 5) T :=
    AddSubgroup.torsionBy.zmodModule (A := E.toAffine.Point) (n := 5)
  have hdim : Module.finrank (ZMod 5) T = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 5)
    have h := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := T)
    rw [Nat.card_zmod] at h
    exact h.symm.trans hT
  let e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] T :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hdim])
  exact ⟨e.toAddEquiv⟩

/-- A single finite normal extension contains the specified coordinates.
Represent it as a subfield of the complex numbers, and retain the
embedding back into the original algebraic closure. -/
private theorem containing (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (S : Set K) (hs : S.Finite) :
    ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L) (j : L →ₐ[ℚ] K),
      S ⊆ Set.range j ∧ ∀ σ : L ≃ₐ[ℚ] L, ∃ τ : K ≃ₐ[ℚ] K,
        τ.toAlgHom.comp j = j.comp σ.toAlgHom := by
  haveI : Normal ℚ K := { splits' := fun _ => IsAlgClosed.splits _ }
  haveI : IsGalois ℚ K := ⟨⟩
  haveI : Finite S := hs.to_subtype
  let D := FiniteGaloisIntermediateField.adjoin ℚ S
  let E := D.toIntermediateField
  haveI : FiniteDimensional ℚ E := D.finiteDimensional
  haveI : IsGalois ℚ E := D.isGalois
  have hsE : S ⊆ E := FiniteGaloisIntermediateField.subset_adjoin ℚ S
  let a : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L : Subfield ℂ := a.toRingHom.fieldRange
  let b : E ≃ₐ[ℚ] L := a.toRingHom.rangeRestrictFieldEquiv.toRatAlgEquiv
  haveI : FiniteDimensional ℚ L := FiniteDimensional.of_surjective b.toLinearMap b.surjective
  letI : NumberField L := NumberField.of_module_finite ℚ L
  haveI : IsGalois ℚ L := IsGalois.of_algEquiv b
  let j : L →ₐ[ℚ] K := E.val.comp b.symm.toAlgHom
  refine ⟨L, inferInstance, inferInstance, j, ?_, ?_⟩
  · intro u hu
    let z : E := ⟨u,hsE hu⟩
    exact ⟨b z, congrArg E.val (b.symm_apply_apply z)⟩
  · intro σ
    let g : E ≃ₐ[ℚ] E := b.trans (σ.trans b.symm)
    refine ⟨g.liftNormal K, AlgHom.ext fun x => ?_⟩
    change g.liftNormal K (algebraMap E K (b.symm x)) = algebraMap E K (b.symm (σ x))
    rw [g.liftNormal_commutes K]
    simp only [g, AlgEquiv.trans_apply, b.apply_symm_apply]

/-- A family of points descends as soon as the two finite coordinate sets do.
The group law descends by injectivity of the map on points. -/
private theorem coordinates {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve ℤ)
    (e : (Fin 2 → ZMod 5) →+ (W.baseChange K).toAffine.Point) :
    ∃ S : Set K, S.Finite ∧
      ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (j : L →ₐ[ℚ] K),
        S ⊆ Set.range j →
          ∃ u : (Fin 2 → ZMod 5) →+ (W.baseChange L).toAffine.Point,
            ∀ x, Affine.Point.map (W' := W.toAffine) j (u x) = e x := by
  let X : (W.baseChange K).toAffine.Point → K := fun P => match P with
    | .zero => 0
    | .some x _ _ => x
  let Y : (W.baseChange K).toAffine.Point → K := fun P => match P with
    | .zero => 0
    | .some _ y _ => y
  let S := Set.range (fun v => X (e v)) ∪ Set.range (fun v => Y (e v))
  refine ⟨S, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  intro L _ _ _ j hs
  let f := Affine.Point.map (W' := W.toAffine) j
  have hf : Function.Injective f := Affine.Point.map_injective (W' := W.toAffine) j
  have pre (P : (W.baseChange K).toAffine.Point)
      (hx : X P ∈ S) (hy : Y P ∈ S) : ∃ Q, f Q = P := by
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y he =>
      obtain ⟨a, ha⟩ : x ∈ Set.range j := hs hx
      obtain ⟨b, hb⟩ : y ∈ Set.range j := hs hy
      subst x
      subst y
      exact ⟨.some a b ((W.toAffine.baseChange_nonsingular j.injective a b).mp he), rfl⟩
  have points (v : Fin 2 → ZMod 5) : ∃ Q, f Q = e v :=
    pre (e v) (Or.inl ⟨v,rfl⟩) (Or.inr ⟨v,rfl⟩)
  choose g hg using points
  refine ⟨{ toFun := g
            map_zero' := hf (by rw [hg, map_zero, map_zero])
            map_add' := ?_ }, hg⟩
  intro x y
  apply hf
  rw [hg, map_add, map_add, hg, hg]

end FiveBasisDescent

open scoped Classical

open WeierstrassCurve

private theorem descendPair (W V : WeierstrassCurve ℤ) (hw : W.Δ ≠ 0) (hv : V.Δ ≠ 0) :
    (let K := AlgebraicClosure ℚ
     let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
     ∃ e : T W ≃+ T V, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T W),
       Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
       Affine.Point.map (W' := V.toAffine) σ.toAlgHom (e P).val = (e Q).val) →
    let X := Fin 2 → ZMod 5
    ∃ (L : Subfield ℂ) (_ : NumberField L) (_ : IsGalois ℚ L)
        (e : X →+ (W.baseChange L).toAffine.Point)
        (f : X →+ (V.baseChange L).toAffine.Point),
        Function.Injective e ∧ Function.Injective f ∧
        (∀ P : (W.baseChange L).toAffine.Point, 5 • P = 0 ↔ ∃ v, e v = P) ∧
        (∀ (σ : L ≃ₐ[ℚ] L) (v w : X),
          WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom (e v) = e w →
          WeierstrassCurve.Affine.Point.map (W' := V.toAffine) σ.toAlgHom (f v) = f w) := by
  intro iso
  let K := AlgebraicClosure ℚ
  let TW := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
  let TV := AddSubgroup.torsionBy (V.baseChange K).toAffine.Point 5
  obtain ⟨i, hi⟩ := iso
  obtain ⟨b⟩ := FiveBasisDescent.basis K W hw
  let e := TW.subtype.comp b.toAddMonoidHom
  let f := TV.subtype.comp (b.trans i).toAddMonoidHom
  obtain ⟨S, hS, dS⟩ := FiveBasisDescent.coordinates W e
  obtain ⟨T, hT, dT⟩ := FiveBasisDescent.coordinates V f
  obtain ⟨L, hL, hg, j, hj, lift⟩ :=
    @FiveBasisDescent.containing K _ _ _ (AlgebraicClosure.isAlgebraic ℚ)
      (S ∪ T) (hS.union hT)
  obtain ⟨u, hu⟩ := dS L j (fun _ h => hj (Or.inl h))
  obtain ⟨r, hr⟩ := dT L j (fun _ h => hj (Or.inr h))
  have inj := Affine.Point.map_injective (W' := W.toAffine) j
  have inj' := Affine.Point.map_injective (W' := V.toAffine) j
  refine ⟨L, hL, hg, u, r, ?_, ?_, ?_, ?_⟩
  · intro x y h
    apply b.injective
    apply Subtype.ext
    change e x = e y
    exact (hu x).symm.trans ((congrArg (Affine.Point.map (W' := W.toAffine) j) h).trans (hu y))
  · intro x y h
    apply (b.trans i).injective
    apply Subtype.ext
    change f x = f y
    exact (hr x).symm.trans ((congrArg (Affine.Point.map (W' := V.toAffine) j) h).trans (hr y))
  · intro P
    constructor
    · intro hp
      let t : TW := ⟨Affine.Point.map (W' := W.toAffine) j P, by
        apply (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr
        rw [← map_nsmul, hp, map_zero]⟩
      obtain ⟨x, hx⟩ := b.surjective t
      refine ⟨x, inj ((hu x).trans ?_)⟩
      exact congrArg (fun z : TW => z.val) hx
    · rintro ⟨x, rfl⟩
      apply inj
      erw [map_nsmul, hu x, map_zero]
      exact (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp (b x).property
  · intro σ x y h
    obtain ⟨τ, hτ⟩ := lift σ
    have he : Affine.Point.map (W' := W.toAffine) τ.toAlgHom (e x) = e y := by
      erw [← hu x, ← hu y, Affine.Point.map_map, hτ, ← Affine.Point.map_map, h]
      rfl
    have hf : Affine.Point.map (W' := V.toAffine) τ.toAlgHom (f x) = f y :=
      hi τ (b x) (b y) he
    apply inj'
    erw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, hr x, hr y]
    exact hf

end TorsionDescent

open Polynomial WeierstrassCurve
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro W hΔ hcop hroot
  have family : WilesSwitchred.H1 := (WilesFamily.combine
      (WilesRational.combine
        (WilesPencil.combine
          WilesConstruction.prove
          WilesInvert.prove
          (WilesTransport.combine
            WilesShort.prove
            WilesSections.prove
            WilesBasis.prove
            WilesConstant.prove))
        WilesIntegral.prove
        WilesInvariants.prove)
      WilesExceptional.prove
      WilesKleinproof.prove)
  have localGood := WilesProgression.prove
  have avoid := WilesHilbert.prove
  obtain ⟨F, a, b, hzero, hd, hr, ha, hb, hinf, hgen, fibres⟩ := family W hΔ hcop hroot
  have hc : F.c₄.eval 0 = W.c₄ := by rw [← hzero, map_c₄] <;> rfl
  have hg : F.Δ.eval 0 = W.Δ := by rw [← hzero, map_Δ] <;> rfl
  obtain ⟨M, hM, good⟩ := localGood F.c₄ F.Δ hd hr (by rwa [hg]) (by rwa [hc, hg])
  obtain ⟨m, _, hn⟩ := avoid a b ha hb hinf hgen M hM 0
  let t : ℤ := M * (m : ℤ)
  let V := F.map (evalRingHom t)
  have ht : (t : ℚ) = (M : ℚ) * m := by simp [t]
  have hgV : V.Δ ≠ 0 ∧ IsCoprime V.c₄ V.Δ := by
    unfold V
    rw [map_Δ, map_c₄]
    exact good t (dvd_mul_right _ _)
  obtain ⟨hA, hB, he⟩ := fibres t
  refine ⟨V, hgV.1, ?_, ?_, descendPair W V hΔ hgV.1 (he hgV.1)⟩
  · intro x hx
    apply hn (36 * x + 3 * (V.baseChange ℚ).b₂)
    rw [← ht, hA, hB]
    exact (WilesSwitchred.short_eval (V.baseChange ℚ) x).trans (by rw [hx, mul_zero])
  · rintro p hp ⟨h₄,hD⟩
    obtain ⟨a,b,hab⟩ := hgV.2
    have h : (p : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h₄) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hD) _)
    rcases hp with rfl | rfl <;> norm_num at h
