import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial UniqueFactorizationMonoid

/-! Split the Belyi carrier statement into the Belyi polynomial itself, in clean
ramification form, and the extremal Mason-Stothers degree count.

The carrier S is taken to be the radical of F * (F - C d).  Two facts are then
needed.  First, a Belyi polynomial over the integers: a nonconstant F and a
nonzero d such that every marked point is a root of F * (F - C d) and every
prime factor of the derivative of F already divides F * (F - C d).  That is
Belyi (1979) in polynomial form, scaled so that the constant prime factors of
the derivative are absorbed.  Second, the extremal case of the Mason-Stothers
inequality: clean ramification forces the radical of F * (F - C d) to have
degree at most F.natDegree + 1.  Over an algebraic closure this is the count
2 * n - (r + s) = n - 1, where r and s are the numbers of distinct roots of F
and of F - C d, since every root of the derivative is a root of F * (F - C d)
with multiplicity exactly one less than its multiplicity there.

The remaining steps are in Mathlib: a nonzero element divides a power of its
radical, and a prime divides the radical exactly when it divides the element. -/

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Belyi (1979) in clean polynomial form over the integers.
-- The marked points land in the fibre of F over the two values 0 and d, and
-- the ramification of F is carried by that fibre, including the constant
-- primes, which is arranged by scaling F and d by a common integer factor.
def H1 : Prop :=
  ∀ z : Fin 49 → ℕ, Function.Injective z →
    ∃ (F : ℤ[X]) (d : ℤ), d ≠ 0 ∧ F.natDegree ≠ 0 ∧
      (∀ i, F.eval ((z i : ℕ) : ℤ) * (F.eval ((z i : ℕ) : ℤ) - d) = 0) ∧
      (∀ w : ℤ[X], Prime w → w ∣ derivative F → w ∣ F * (F - Polynomial.C d))

-- The extremal case of the Mason-Stothers inequality.
-- Clean ramification makes the radical of F * (F - C d) as small as it can be.
def H2 : Prop :=
  ∀ (F : ℤ[X]) (d : ℤ), d ≠ 0 → F.natDegree ≠ 0 →
    (∀ w : ℤ[X], Prime w → w ∣ derivative F → w ∣ F * (F - Polynomial.C d)) →
    (radical (F * (F - Polynomial.C d))).natDegree ≤ F.natDegree + 1

theorem main : H1 → H2 →
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hbelyi hdegree z hz
  obtain ⟨F, d, hd, hdeg, hmarks, hclean⟩ := hbelyi z hz
  have hF : F ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact hdeg rfl
  have hFd : F - Polynomial.C d ≠ 0 := by
    intro h
    have hFC : F = Polynomial.C d := sub_eq_zero.mp h
    rw [hFC, natDegree_C] at hdeg
    exact hdeg rfl
  have hA : F * (F - Polynomial.C d) ≠ 0 := mul_ne_zero hF hFd
  obtain ⟨k, hk⟩ := (exists_dvd_pow_iff_radical_dvd hA).2 dvd_rfl
  refine ⟨F, radical (F * (F - Polynomial.C d)), d, k, hd, radical_ne_zero,
    hdegree F d hd hdeg hclean, ?_, hk⟩
  intro i
  rw [dvd_radical_iff_of_irreducible (prime_X_sub_C _).irreducible hA, dvd_iff_isRoot]
  show (F * (F - Polynomial.C d)).eval ((z i : ℕ) : ℤ) = 0
  simp only [eval_mul, eval_sub, eval_C]
  exact hmarks i

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
