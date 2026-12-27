import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1

private theorem extractFactor {F : Type} [Field F] (q b : F[X])
    (hq : q.Separable) (hn : ¬ q ∣ b) :
    ∃ r : F[X], r.Monic ∧ Irreducible r ∧ r ∣ q ∧ ¬ r ∣ b := by
  classical
  let c := gcd q b
  have hcq : c ∣ q := gcd_dvd_left _ _
  obtain ⟨s, hs⟩ := hcq
  have hs0 : s ≠ 0 := by
    intro h
    exact hq.ne_zero (by rw [hs, h, mul_zero])
  have hsu : ¬ IsUnit s := by
    intro hu
    apply hn
    rw [hs]
    exact (associated_mul_unit_left c s hu).dvd.trans (gcd_dvd_right q b)
  obtain ⟨r, hir, hrs⟩ := WfDvdMonoid.exists_irreducible_factor hsu hs0
  have hcop : IsCoprime c s := Separable.isCoprime (hs ▸ hq)
  have hrq : r ∣ q := hs ▸ dvd_mul_of_dvd_right hrs c
  refine ⟨normalize r, monic_normalize hir.ne_zero, ?_, ?_, ?_⟩
  · exact (associated_normalize r).irreducible hir
  · exact (normalize_associated r).dvd.trans hrq
  · intro hrb
    have hrb' : r ∣ b := (associated_normalize r).dvd.trans hrb
    exact hir.not_isUnit (hcop.isUnit_of_dvd' (dvd_gcd hrq hrb') hrs)

private theorem extractResidue {F : Type} [Field F] (f : F[X][X]) (d q g h : F[X])
    (hq : q.Separable) (hsol : Group.IsSolvable q.Gal)
    (hdiv : q ∣ f.eval₂ (aeval g).toRingHom h)
    (hn : ¬ q ∣ aeval g d) :
    ∃ r : F[X], r ∣ q ∧ r.Monic ∧ Irreducible r ∧ r.Separable ∧ Group.IsSolvable r.Gal ∧
      ∃ g' h' : F[X], g'.natDegree < r.natDegree ∧ h'.natDegree < r.natDegree ∧
        f.eval₂ (aeval g').toRingHom h' %ₘ r = 0 ∧ aeval g' d %ₘ r ≠ 0 := by
  obtain ⟨r, hm, hi, hrq, hrn⟩ := extractFactor q (aeval g d) hq hn
  have hr1 : r ≠ 1 := fun he ↦ hi.not_isUnit (he ▸ isUnit_one)
  let φ : F[X] →ₐ[F] AdjoinRoot r := aeval (AdjoinRoot.root r)
  have hzero (v : F[X]) : φ v = 0 ↔ r ∣ v := by
    change aeval (AdjoinRoot.root r) v = 0 ↔ _
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have hrem (v : F[X]) : φ (v %ₘ r) = φ v := by
    apply aeval_modByMonic_eq_self_of_root
    exact (hzero r).2 dvd_rfl
  have hcomp (v : F[X]) :
      φ.toRingHom.comp (aeval (R := F) v).toRingHom = (aeval (R := F) (φ v)).toRingHom := by
    apply RingHom.ext
    intro p
    exact (aeval_algHom_apply φ v p).symm
  have heval (a b : F[X]) :
      φ (f.eval₂ (aeval a).toRingHom b) = f.eval₂ (aeval (φ a)).toRingHom (φ b) := by
    change φ.toRingHom (f.eval₂ (aeval a).toRingHom b) = _
    rw [hom_eval₂, hcomp]
    rfl
  have hrsol : Group.IsSolvable r.Gal :=
    Group.isSolvable_of_surjective (Gal.restrictDvd_surjective hrq hq.ne_zero)
  refine ⟨r, hrq, hm, hi, hq.of_dvd hrq, hrsol, g %ₘ r, h %ₘ r,
    natDegree_modByMonic_lt _ hm hr1, natDegree_modByMonic_lt _ hm hr1, ?_, ?_⟩
  · apply (modByMonic_eq_zero_iff_dvd hm).2
    apply (hzero _).1
    rw [heval, hrem, hrem, ← heval]
    exact (hzero _).2 (hrq.trans hdiv)
  · intro he
    apply hrn
    apply (hzero _).1
    have hz := (hzero _).2 ((modByMonic_eq_zero_iff_dvd hm).1 he)
    change φ.toRingHom.comp (aeval (g %ₘ r)).toRingHom d = 0 at hz
    rw [hcomp, hrem, ← hcomp g] at hz
    exact hz

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro F _ f d q g h hq hSolv hDiv hAvoid
  exact OMA.P_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1.extractResidue f d q g h hq hSolv hDiv hAvoid
