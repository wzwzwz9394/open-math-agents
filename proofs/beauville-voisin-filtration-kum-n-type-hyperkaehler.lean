import OMAStatements.S_beauville_voisin_filtration_kum_n_type_hyperkaehler
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_beauville_voisin_filtration_kum_n_type_hyperkaehler MvPolynomial

namespace OMA.P_beauville_voisin_filtration_kum_n_type_hyperkaehler
lemma vanishesAtOrigin {N d : ℕ} {p : MvPolynomial (Fin (N + 1)) ℂ}
    (h : p.IsHomogeneous d) (hd : 0 < d) : eval 0 p = 0 := by
  simpa [zero_pow hd.ne'] using aeval_smul_eq p h (0 : ℂ) (0 : Fin (N + 1) → ℂ)

lemma impossible {N n : ℕ} {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)}
    (hI : IsSmoothProjectivePresentation (n := 2 * n) I) (hn : 2 ≤ n)
    {p : MvPolynomial (Fin (N + 1)) ℂ} (hp : eval 0 p = 0)
    (h : ∀ x : Fin (N + 1) → ℂ, x ≠ 0 → (∀ g ∈ I, eval x g = 0) →
      eval x p ≠ 0) : False := by
  classical
  letI : I.IsPrime := hI.1
  let e := eval (0 : Fin (N + 1) → ℂ)
  let M := RingHom.ker e
  have he : Function.Surjective e := fun c => ⟨C c, by simp [e]⟩
  haveI : M.IsPrime := RingHom.ker_isPrime e
  have hMmax : M.IsMaximal := RingHom.ker_isMaximal_of_surjective e he
  have hrad (J : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
      (hj : ∀ x ∈ zeroLocus ℂ J, x = 0) : M ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro g hg x hx
    rw [hj x hx]
    exact hg
  have hx : ∃ x : Fin (N + 1) → ℂ, x ≠ 0 ∧ ∀ g ∈ I, eval x g = 0 := by
    by_contra! hh
    have hle := hrad I fun x hx => by
      by_contra hx0
      obtain ⟨g, hg, hne⟩ := hh x hx0
      exact hne (hx g hg)
    rw [hI.1.radical] at hle
    have hEq := hMmax.eq_of_le hI.1.ne_top hle
    have hdim := hI.2.2.1
    rw [← hEq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective he),
      ringKrullDim_eq_zero_of_field] at hdim
    norm_cast at hdim
  obtain ⟨x, hx, hxI⟩ := hx
  let Q := pointOf hI.2.1 hx hxI
  have hQM : Q.1 ≤ M := by
    intro g hg
    have hev : aeval (fun i => Polynomial.C (x i) * Polynomial.X) g = 0 := hg
    have hcomp : (Polynomial.aeval (0 : ℂ)).comp
        (aeval (fun i => Polynomial.C (x i) * Polynomial.X)) = aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    exact (DFunLike.congr_fun hcomp g).symm.trans (by simp [hev])
  have hIQ : I < Q.1 := by
    refine lt_of_le_of_ne Q.2.2.2.1 ?_
    intro heq
    have hdim := hI.2.2.1
    rw [heq, Q.2.2.2.2.1] at hdim
    norm_cast at hdim
    omega
  have hQMlt : Q.1 < M := by
    refine lt_of_le_of_ne hQM ?_
    intro heq
    have hdim := Q.2.2.2.2.1
    rw [heq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective he),
      ringKrullDim_eq_zero_of_field] at hdim
    norm_num at hdim
  let J := I ⊔ Ideal.span {p}
  have hJ : J ≤ M := sup_le (hIQ.le.trans hQM) ((Ideal.span_singleton_le_iff_mem M).mpr hp)
  have hMJ : M ≤ J.radical := hrad J fun y hy => by
    by_contra hy0
    exact h y hy0 (fun g hg => hy g (Ideal.mem_sup_left hg))
      (hy p (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton p))))
  have hheight := Ideal.map_height_le_one_of_mem_minimalPrimes (p := M)
    (I := I) (x := p) ⟨⟨inferInstance, hJ⟩, fun P hP _ =>
      hMJ.trans (hP.1.radical_le_iff.mpr hP.2)⟩
  let f := Ideal.Quotient.mk I
  have hlt {P P' : Ideal (MvPolynomial (Fin (N + 1)) ℂ)} (hP : I ≤ P)
      (hh : P < P') : P.map f < P'.map f := by
    refine (Ideal.map_mono hh.le).lt_of_not_ge fun hh' => hh.not_ge ?_
    simpa only [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, f, Ideal.mk_ker, sup_eq_left.mpr hP,
      sup_eq_left.mpr (hP.trans hh.le)] using Ideal.comap_mono (f := f) hh'
  haveI : (Q.1.map f).IsPrime :=
    letI : Q.1.IsPrime := Q.2.1
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      simpa [f, Ideal.mk_ker] using hIQ.le)
  haveI : (M.map f).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      simpa [f, Ideal.mk_ker] using hIQ.le.trans hQM)
  haveI : IsDomain (MvPolynomial (Fin (N + 1)) ℂ ⧸ I) := Ideal.Quotient.isDomain _
  have hfirst : (⊥ : Ideal (MvPolynomial (Fin (N + 1)) ℂ ⧸ I)) < Q.1.map f := by
    simpa [f, Ideal.map_quotient_self] using hlt le_rfl hIQ
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hfirst
  rw [Ideal.height_bot, zero_add] at h₁
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime (hlt hIQ.le hQMlt)
  have hh := (add_le_add_left h₁ 1).trans (h₂.trans hheight)
  norm_num at hh

end OMA.P_beauville_voisin_filtration_kum_n_type_hyperkaehler


open OMA.P_beauville_voisin_filtration_kum_n_type_hyperkaehler

theorem OMA.solution : type_of% @OMA.S_beauville_voisin_filtration_kum_n_type_hyperkaehler.main := by
  intro N n hn I σ hσ K
  exfalso
  let Y := fibreIdeal K.Jtot K.t1
  let D := K.kummer
  obtain ⟨j, hj⟩ : ∃ j, D.A.one j ≠ 0 := by
    by_contra! h
    exact D.A.one_ne (funext h)
  let p := aeval D.incl.F (D.sumMap.F j)
  apply impossible D.Ysmooth hn (p := p)
  · have hcomp : (aeval (0 : Fin (N + 1) → ℂ)).comp (aeval D.incl.F) =
        aeval (0 : Fin (D.NH + 1) → ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using vanishesAtOrigin (D.incl.homogeneous i) D.incl.deg_pos
    exact (DFunLike.congr_fun hcomp (D.sumMap.F j)).trans
      (vanishesAtOrigin (D.sumMap.homogeneous j) D.sumMap.deg_pos)
  · intro x hx hxI
    obtain ⟨t, ht, he⟩ := D.incl_fibre x hx hxI
    have hcomp : (aeval x).comp (aeval D.incl.F) =
        aeval (D.incl.evalPoint x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [PresentedMorphism.evalPoint]
    intro hz
    have hz' : D.sumMap.evalPoint (D.incl.evalPoint x) j = 0 :=
      (DFunLike.congr_fun hcomp (D.sumMap.F j)).symm.trans hz
    apply hj
    rw [he, Pi.smul_apply, smul_eq_mul, hz', mul_zero]
