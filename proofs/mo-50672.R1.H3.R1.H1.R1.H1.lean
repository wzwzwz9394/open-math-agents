import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
When the coordinate polynomials are algebraically independent, use their
transcendence basis to extract coordinate equations. An equation with nonzero
constant coefficient gives a principal open whose preimage avoids the zero
set of the excluded polynomial.
-/

private theorem rel_with_constant {A B : Type*} [CommRing A] [Nontrivial A] [CommRing B] [IsDomain B]
    (s : A →+* B) (a : B) (ha : a ≠ 0) (q : Polynomial A)
    (hq : q ≠ 0) (he : q.eval₂ s a = 0) :
    ∃ r : Polynomial A, r.coeff 0 ≠ 0 ∧ r.eval₂ s a = 0 := by
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hc : q.coeff 0 = 0
    · obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc
      have hr0 : r ≠ 0 := fun hz => hq (by simp [hr, hz])
      have hlt : r.natDegree < n := by
        rw [hr, Polynomial.natDegree_X_mul hr0] at hn
        omega
      rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_X] at he
      exact ih r.natDegree hlt r hr0 ((mul_eq_zero.mp he).resolve_left ha) rfl
    · exact ⟨q, hc, he⟩

theorem OMA.solution : OMA.R_mo_50672_R1_H3_R1_H1_R1.H1 := by
  classical
  intro p hp f g h hh
  let R := MvPolynomial (Fin 2) (ZMod p)
  let u : Fin 2 → R := ![f, g]
  let s := MvPolynomial.aeval (R := ZMod p) u
  change ∃ d : R, d ≠ 0 ∧
    (s d = 0 ∨ AlgebraicIndependent (ZMod p) u ∧ h ∣ s d ∧
      ∀ i : Fin 2, ∃ q : Polynomial R, q ≠ 0 ∧ q.leadingCoeff ∣ d ∧
        q.eval₂ s.toRingHom (MvPolynomial.X i) = 0)
  by_cases hu : AlgebraicIndependent (ZMod p) u
  · have hb : IsTranscendenceBasis (ZMod p) u :=
      hu.isTranscendenceBasis_of_trdeg_le_of_finite (by
        rw [MvPolynomial.trdeg_of_isDomain]
        simp)
    let A := Algebra.adjoin (ZMod p) (Set.range u)
    have ha : Algebra.IsAlgebraic A (R) := hb.isAlgebraic
    have rel (a : R) : ∃ q : Polynomial (R), q ≠ 0 ∧
        q.eval₂ s.toRingHom a = 0 := by
      obtain ⟨q, hq, hroot⟩ := ha.isAlgebraic a
      have hs : s.toRingHom.comp hu.repr.toRingHom = algebraMap A (R) := by
        apply RingHom.ext
        intro c
        exact hu.aeval_repr c
      exact ⟨q.map hu.repr.toRingHom, (Polynomial.map_ne_zero_iff hu.aevalEquiv.symm.injective).mpr hq,
        by rwa [Polynomial.eval₂_map, hs]⟩
    obtain ⟨qh, hqh, heh⟩ := rel h
    obtain ⟨r, hr, he⟩ := rel_with_constant s.toRingHom h hh qh hqh heh
    have hdvd : h ∣ s (r.coeff 0) := by
      have e := congrArg (fun t : Polynomial (R) => t.eval₂ s.toRingHom h)
        (Polynomial.X_mul_divX_add r)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at e
      rw [he] at e
      exact ⟨-r.divX.eval₂ s.toRingHom h, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right e⟩
    obtain ⟨q₀, hq₀, he₀⟩ := rel (MvPolynomial.X 0)
    obtain ⟨q₁, hq₁, he₁⟩ := rel (MvPolynomial.X 1)
    refine ⟨r.coeff 0 * (q₀.leadingCoeff * q₁.leadingCoeff), mul_ne_zero hr
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₀)
        (Polynomial.leadingCoeff_ne_zero.mpr hq₁)), Or.inr ⟨hu, ?_, ?_⟩⟩
    · rw [map_mul]
      exact dvd_mul_of_dvd_left hdvd _
    · intro i
      fin_cases i
      · exact ⟨q₀, hq₀, dvd_mul_of_dvd_right (dvd_mul_right _ _) _, he₀⟩
      · exact ⟨q₁, hq₁, dvd_mul_of_dvd_right (dvd_mul_left _ _) _, he₁⟩
  · rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hu
    push Not at hu
    obtain ⟨d, hd, hn⟩ := hu
    exact ⟨d, hn, Or.inl hd⟩

