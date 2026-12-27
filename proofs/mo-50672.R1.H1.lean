import OMAReductions.R_mo_50672_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.R_mo_50672_R1

theorem OMA.solution : OMA.R_mo_50672_R1.H1 := by
  classical
  intro p hp f g
  let K := AlgebraicClosure (ZMod p)
  let R := MvPolynomial (Fin 2) (ZMod p)
  let ev := fun z : K × K => MvPolynomial.aeval (R := ZMod p) ![z.1, z.2]
  let u : Fin 2 → R := ![f,g]
  let m := fun z => (ev z f, ev z g)
  change ∃ h : R, h ≠ 0 ∧ ∀ y, ev y h ≠ 0 → {z | m z = y}.Finite
  have eval_subst (q : R) (z : K × K) : ev z (MvPolynomial.aeval u q) = ev (m z) q := by
    simp only [ev, MvPolynomial.aeval_def, m]
    rw [show algebraMap (ZMod p) R = MvPolynomial.C from rfl, ← MvPolynomial.eval₂_assoc]
    congr 1
    funext j
    fin_cases j <;> rfl
  by_cases hh : AlgebraicIndependent (ZMod p) u
  · have hb : IsTranscendenceBasis (ZMod p) u :=
      hh.isTranscendenceBasis_of_trdeg_le_of_finite (by
        change Algebra.trdeg (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) ≤ _
        rw [MvPolynomial.trdeg_of_isDomain]
        simp)
    let A := Algebra.adjoin (ZMod p) (Set.range u)
    have ha : Algebra.IsAlgebraic A R := hb.isAlgebraic
    have rel (i : Fin 2) :
        ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i : R) q = 0 :=
      ha.isAlgebraic _
    obtain ⟨q₀, hq₀, he₀⟩ := rel 0
    obtain ⟨q₁, hq₁, he₁⟩ := rel 1
    let a₀ := hh.repr q₀.leadingCoeff
    let a₁ := hh.repr q₁.leadingCoeff
    have hne (q : Polynomial A) (hq : q ≠ 0) : hh.repr q.leadingCoeff ≠ 0 := by
      intro h
      have he := hh.aeval_repr q.leadingCoeff
      rw [h, map_zero] at he
      exact (Polynomial.leadingCoeff_ne_zero.mpr hq) (Subtype.ext he.symm)
    refine ⟨a₀ * a₁, mul_ne_zero (hne q₀ hq₀) (hne q₁ hq₁), ?_⟩
    intro y hy
    have hy₀ : ev y a₀ ≠ 0 := fun e => hy (by rw [map_mul, e, zero_mul])
    have hy₁ : ev y a₁ ≠ 0 := fun e => hy (by rw [map_mul, e, mul_zero])
    let sp : A →ₐ[ZMod p] K := (ev y).comp hh.repr
    have roots (q : Polynomial A) (i : Fin 2)
        (hq : ev y (hh.repr q.leadingCoeff) ≠ 0)
        (he : Polynomial.aeval (MvPolynomial.X i : R) q = 0) :
        (q.map sp.toRingHom).coeff q.natDegree ≠ 0 ∧
          ∀ z, m z = y → Polynomial.IsRoot (q.map sp.toRingHom) (![z.1,z.2] i) := by
      refine ⟨?_, ?_⟩
      · rw [Polynomial.coeff_map]
        exact hq
      intro z hz
      have hsp : (ev z).toRingHom.comp (algebraMap A R) = sp.toRingHom := by
        apply RingHom.ext
        intro a
        change ev z (a : R) = ev y (hh.repr a)
        rw [← hz, ← eval_subst, hh.aeval_repr]
      have hz' := congrArg (ev z) he
      change (ev z).toRingHom (q.eval₂ (algebraMap A R) (MvPolynomial.X i)) = ev z 0 at hz'
      rw [Polynomial.hom_eval₂, hsp, map_zero] at hz'
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      simpa [ev] using hz'
    have h₀ := roots q₀ 0 hy₀ he₀
    have h₁ := roots q₁ 1 hy₁ he₁
    have hq₀' : q₀.map sp.toRingHom ≠ 0 := fun e => h₀.1 (by rw [e, Polynomial.coeff_zero])
    have hq₁' : q₁.map sp.toRingHom ≠ 0 := fun e => h₁.1 (by rw [e, Polynomial.coeff_zero])
    exact ((Polynomial.finite_setOfPred_isRoot hq₀').prod
      (Polynomial.finite_setOfPred_isRoot hq₁')).subset fun z hz =>
        ⟨h₀.2 z hz, h₁.2 z hz⟩
  · rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hh
    push Not at hh
    obtain ⟨q, hq, hn⟩ := hh
    refine ⟨q, hn, fun y hy => Set.finite_empty.subset ?_⟩
    intro z hz
    exact hy (by rw [← hz, ← eval_subst, hq, map_zero])
