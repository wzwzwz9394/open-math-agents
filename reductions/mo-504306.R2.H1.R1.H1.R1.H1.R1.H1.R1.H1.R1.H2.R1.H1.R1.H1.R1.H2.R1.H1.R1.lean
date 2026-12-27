import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators Polynomial

/-! Split the Belyi existence statement into the Belyi polynomial itself,
presented through a single carrier polynomial S for the radical of F * (F - C d),
and the elementary extraction of the 49 marked linear factors from that carrier. -/

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Belyi (1979) in polynomial form over the integers.  The radical of
-- F * (F - C d) is recorded by a carrier S: every marked point is a root of S,
-- the carrier has degree at most F.natDegree + 1, and F * (F - C d) divides a
-- power of the carrier.  The degree bound is the extremal case of the
-- Mason-Stothers inequality, and it is exactly the Belyi property: the
-- composition of the marked polynomial with the Belyi polynomials
-- c * X ^ m * (1 - X) ^ n keeps every finite critical value in two points.
def H1 : Prop :=
  ∀ z : Fin 49 → ℕ, Function.Injective z →
    ∃ (F S : ℤ[X]) (d : ℤ) (k : ℕ), d ≠ 0 ∧ S ≠ 0 ∧
      S.natDegree ≤ F.natDegree + 1 ∧
      (∀ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ)) ∣ S) ∧
      F * (F - Polynomial.C d) ∣ S ^ k

-- Extraction of the marked linear factors: distinct monic linear factors of a
-- nonzero integer polynomial split off together, and they drop the degree by
-- exactly 49.
def H2 : Prop :=
  ∀ z : Fin 49 → ℕ, Function.Injective z → ∀ S : ℤ[X], S ≠ 0 →
    (∀ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ)) ∣ S) →
    ∃ T : ℤ[X], T ≠ 0 ∧
      S = T * ∏ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ)) ∧
      T.natDegree + 49 = S.natDegree

theorem main : H1 → H2 →
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hbelyi hsplit z hz
  obtain ⟨F, S, d, k, hd, hS, hSdeg, hroot, hdvd⟩ := hbelyi z hz
  obtain ⟨T, hT, hTS, hTdeg⟩ := hsplit z hz S hS hroot
  refine ⟨F, T, d, 1, k, hd, one_ne_zero, hT, by omega, ?_⟩
  have hrw : Polynomial.C (1 : ℤ) *
      (T * ∏ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ))) ^ k = S ^ k := by
    rw [← hTS, Polynomial.C_1, one_mul]
  rw [hrw]
  exact hdvd

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
