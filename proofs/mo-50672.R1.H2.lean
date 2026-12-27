import OMAReductions.R_mo_50672_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.R_mo_50672_R1

namespace OMA.P_mo_50672_R1_H2

private theorem finite_zero_locus {K : Type*} [Field K]
    (J : Ideal (MvPolynomial (Fin 2) K))
    (hJ : ∀ P ∈ J.minimalPrimes, P.IsMaximal) :
    (MvPolynomial.zeroLocus K J).Finite := by
  let m := fun x : Fin 2 → K => MvPolynomial.vanishingIdeal K {x}
  apply Set.Finite.of_injOn (f := m) (t := J.minimalPrimes) ?_ ?_
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J)
  · intro x hx
    have hle : J ≤ m x := fun f hf =>
      (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mpr (hx f hf)
    obtain ⟨P, hP, he⟩ := Ideal.exists_minimalPrimes_le hle
    rwa [← (hJ P hP).eq_of_le (Ideal.IsPrime.ne_top inferInstance) he]
  · intro x _ y _ he
    funext i
    have hm : MvPolynomial.X i - MvPolynomial.C (x i) ∈ m x :=
      (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mpr (by simp)
    rw [he] at hm
    have hy := (MvPolynomial.mem_vanishingIdeal_singleton_iff y _).mp hm
    exact (sub_eq_zero.mp (by simpa only [map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using hy)).symm

private theorem minimal_if_nonmax {K : Type*} [Field K]
    {I P : Ideal (MvPolynomial (Fin 2) K)} (hI : I ≠ ⊥)
    (hP : P.IsPrime) (hmax : ¬ P.IsMaximal) (hIP : I ≤ P) :
    P ∈ I.minimalPrimes := by
  refine ⟨⟨hP, hIP⟩, fun Q hQ hQP => ?_⟩
  have : Q.IsPrime := hQ.1
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have : M.IsMaximal := hM
  have hPM' : P < M := lt_of_le_of_ne hPM (fun e => hmax (e ▸ hM))
  have hbot : (⊥ : Ideal (MvPolynomial (Fin 2) K)) < Q := by
    exact bot_lt_iff_ne_bot.mpr (fun he => hI (le_antisymm (he ▸ hQ.2) bot_le))
  by_contra hnot
  have hQP' : Q < P := lt_of_le_not_ge hQP hnot
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hQP'
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hPM'
  rw [Ideal.height_bot, zero_add] at h0
  have hh : (3 : ℕ∞) ≤ M.height := calc
    (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ (Q.height + 1) + 1 := by gcongr
    _ ≤ P.height + 1 := by gcongr
    _ ≤ M.height := h2
  have hdim : ringKrullDim (MvPolynomial (Fin 2) K) = 2 := by simp
  have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
  rw [hdim] at h3
  have hh' : (3 : WithBot ℕ∞) ≤ 2 := (WithBot.coe_le_coe.mpr hh).trans h3
  exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) hh'

end OMA.P_mo_50672_R1_H2

open OMA.P_mo_50672_R1_H2

theorem OMA.solution : OMA.R_mo_50672_R1.H2 := by
  classical
  intro p hp f g h hn
  let K := AlgebraicClosure (ZMod p)
  let k := algebraMap (ZMod p) K
  let F := f.map k
  let G := g.map k
  let H := h.map k
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {H}
  have hI : I ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact fun e => hn (MvPolynomial.map_injective k k.injective (e.trans (map_zero _).symm))
  let J := fun y : K × K => Ideal.span {H, F - MvPolynomial.C y.1, G - MvPolynomial.C y.2}
  let v := fun (a : MvPolynomial (Fin 2) (ZMod p)) (z : K × K) =>
    MvPolynomial.aeval ![z.1, z.2] a
  let B := {y | ¬ {z | v h z = 0 ∧ (v f z, v g z) = y}.Finite}
  change B.Finite
  have hyp (y : B) : ∃ P ∈ I.minimalPrimes, J y ≤ P := by
    have hi : I ≤ J y := Ideal.span_mono (by simp)
    by_contra he
    have hf : (MvPolynomial.zeroLocus K (J y)).Finite := by
      apply finite_zero_locus
      intro P hP
      by_contra hp'
      exact he ⟨P, minimal_if_nonmax hI hP.isPrime hp' (hi.trans hP.le), hP.le⟩
    apply y.property
    apply Set.Finite.of_injOn (f := fun z : K × K => ![z.1, z.2]) ?_ ?_ hf
    · intro z hz
      have e : v h z = 0 ∧ (v f z, v g z) = y.val := hz
      change ![z.1,z.2] ∈ MvPolynomial.zeroLocus K
        (Ideal.span {H, F - MvPolynomial.C y.val.1, G - MvPolynomial.C y.val.2})
      rw [MvPolynomial.zeroLocus_span]
      simp only [Prod.ext_iff] at e
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · simpa [H, v, k, MvPolynomial.aeval_def] using e.1
      · simpa [F, v, k, MvPolynomial.aeval_def, MvPolynomial.eval₂_sub,
          MvPolynomial.eval₂_C, sub_eq_zero] using e.2.1
      · simpa [G, v, k, MvPolynomial.aeval_def, MvPolynomial.eval₂_sub,
          MvPolynomial.eval₂_C, sub_eq_zero] using e.2.2
    · intro a _ b _ hab
      exact Prod.ext (congrFun hab 0) (congrFun hab 1)
  choose P hP hpJ using hyp
  let : Finite I.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).to_subtype
  have hu (y z : B) (e : P y = P z) : y = z := by
    have hproper : P y ≠ ⊤ := (hP y).isPrime.ne_top
    have hc (a : K) (hm : MvPolynomial.C a ∈ P y) : a = 0 := by
      by_contra ha
      apply hproper
      exact (P y).eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)
    have hy1 : F - MvPolynomial.C y.val.1 ∈ P y := hpJ y (Ideal.subset_span (by simp))
    have hz1 : F - MvPolynomial.C z.val.1 ∈ P y := e.symm ▸
      hpJ z (Ideal.subset_span (by simp))
    have hy2 : G - MvPolynomial.C y.val.2 ∈ P y := hpJ y (Ideal.subset_span (by simp))
    have hz2 : G - MvPolynomial.C z.val.2 ∈ P y := e.symm ▸
      hpJ z (Ideal.subset_span (by simp))
    have hd1 : MvPolynomial.C (y.val.1 - z.val.1) ∈ P y := by
      rw [map_sub, show MvPolynomial.C y.val.1 - MvPolynomial.C z.val.1 =
        (F - MvPolynomial.C z.val.1) - (F - MvPolynomial.C y.val.1) by abel]
      exact (P y).sub_mem hz1 hy1
    have hd2 : MvPolynomial.C (y.val.2 - z.val.2) ∈ P y := by
      rw [map_sub, show MvPolynomial.C y.val.2 - MvPolynomial.C z.val.2 =
        (G - MvPolynomial.C z.val.2) - (G - MvPolynomial.C y.val.2) by abel]
      exact (P y).sub_mem hz2 hy2
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp (hc _ hd1)) (sub_eq_zero.mp (hc _ hd2)))
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun y : B => (⟨P y, hP y⟩ : I.minimalPrimes)) (fun _ _ e => hu _ _ (congrArg Subtype.val e)))
