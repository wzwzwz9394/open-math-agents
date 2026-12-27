import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/ZMod/Units.lean
-- The coprime lift generalises the prime-factor argument of ZMod.unitsMap_surjective.
-- Copyright (c) 2023 Moritz Firsching. Released under Apache 2.0.

/-!
# Cusp expansions of the level-m discriminant quotient

Write T = exp(2πiz/m). The regularised function is Δ(mz)/E₄(z)³.
Each triangular representative contributes a branch of initial degree
a². Its leading coefficient separates the b-indices after reduction at
every prime away from m.
-/

noncomputable section

namespace KummerBranches

open scoped PowerSeries

structure Index (m : ℕ) where
  a : ℕ
  b : ℕ
  d : ℕ
  fact : a * d = m
  lt : b < d
  cop : Nat.gcd a (Nat.gcd b d) = 1

variable {m : ℕ} [NeZero m]

lemma Index.a_pos (i : Index m) : 0 < i.a := by
  apply Nat.pos_of_ne_zero
  intro h
  exact NeZero.ne m (by rw [← i.fact, h, zero_mul])

lemma Index.d_pos (i : Index m) : 0 < i.d :=
  lt_of_le_of_lt (Nat.zero_le _) i.lt

lemma Index.label_lt (i : Index m) : i.a * i.b < m :=
  (Nat.mul_lt_mul_of_pos_left i.lt i.a_pos).trans_eq i.fact

lemma Index.ext {i j : Index m} (a : i.a = j.a) (b : i.b = j.b) : i = j := by
  have hd : i.a * i.d = i.a * j.d := i.fact.trans (by rw [a, j.fact])
  have d : i.d = j.d := Nat.eq_of_mul_eq_mul_left i.a_pos hd
  cases i
  cases j
  simp only at a b d
  subst_vars
  rfl

section Series

variable {R S : Type} [CommRing R] [CommRing S]

private def integralSeries (R : Type) [CommRing R] : ℤ⟦X⟧ →+* R⟦X⟧ :=
  PowerSeries.map (Int.castRingHom R)

private lemma map_integral (π : R →+* S) (D : ℤ⟦X⟧) :
    PowerSeries.map π (integralSeries R D) = integralSeries S D := by
  apply PowerSeries.ext
  intro n
  simp only [integralSeries, PowerSeries.coeff_map]
  exact map_intCast π _

private lemma constant_integral {D : ℤ⟦X⟧} (h : PowerSeries.constantCoeff D = 1) :
    PowerSeries.constantCoeff (integralSeries R D) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, integralSeries,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_one]

private lemma map_rescale (π : R →+* S) (t : R) (D : R⟦X⟧) :
    PowerSeries.map π (PowerSeries.rescale t D) =
      PowerSeries.rescale (π t) (PowerSeries.map π D) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow,
    PowerSeries.coeff_rescale, PowerSeries.coeff_map]

private lemma constant_rescale (t : R) (D : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale t D) = PowerSeries.constantCoeff D := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Here D is the integral series of Δ, E the inverse series of E₄³,
ζ a primitive m-th root and ν an inverse of m. -/
def branch (D E : ℤ⟦X⟧) (ζ ν : R) (i : Index m) : R⟦X⟧ :=
  PowerSeries.C ((i.a * ν) ^ 12) *
    PowerSeries.expand (i.a ^ 2) (pow_ne_zero _ i.a_pos.ne')
      (PowerSeries.rescale (ζ ^ (i.a * i.b)) (integralSeries R D)) *
    PowerSeries.expand m (NeZero.ne m) (integralSeries R E)

theorem map_branch (π : R →+* S) (D E : ℤ⟦X⟧) (ζ ν : R) (i : Index m) :
    PowerSeries.map π (branch D E ζ ν i) = branch D E (π ζ) (π ν) i := by
  simp only [branch, map_mul, map_pow, map_natCast, PowerSeries.map_C,
    PowerSeries.map_expand, map_rescale, map_integral]

private lemma branch_factor {D E : ℤ⟦X⟧}
    (h₀ : PowerSeries.constantCoeff D = 0) (h₁ : PowerSeries.coeff 1 D = 1)
    (he : PowerSeries.constantCoeff E = 1) (ζ ν : R) (i : Index m) :
    ∃ U : R⟦X⟧, branch D E ζ ν i = PowerSeries.X ^ (i.a ^ 2) * U ∧
      PowerSeries.constantCoeff U = (i.a * ν) ^ 12 * ζ ^ (i.a * i.b) := by
  obtain ⟨L,hL⟩ := PowerSeries.X_dvd_iff.mpr h₀
  have hc : PowerSeries.constantCoeff L = 1 := by
    rw [hL, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₁
    exact h₁
  let t := ζ ^ (i.a * i.b)
  let A := PowerSeries.expand (i.a ^ 2) (pow_ne_zero _ i.a_pos.ne') (R := R)
  let C := PowerSeries.C ((i.a * ν) ^ 12)
  refine ⟨C * A (PowerSeries.C t) * A (PowerSeries.rescale t (integralSeries R L)) *
    PowerSeries.expand m (NeZero.ne m) (integralSeries R E), ?_, ?_⟩
  · dsimp only [branch, A, C, t, integralSeries]
    rw [hL, map_mul, PowerSeries.map_X, map_mul, PowerSeries.rescale_X,
      map_mul, map_mul, PowerSeries.expand_X]
    ring
  · dsimp only [A, C, t]
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_expand,
      constant_rescale, constant_integral hc, constant_integral he, mul_one]

variable {D E : ℤ⟦X⟧} {ζ ν : R}

theorem coeff_branch
    (h₀ : PowerSeries.constantCoeff D = 0) (h₁ : PowerSeries.coeff 1 D = 1)
    (he : PowerSeries.constantCoeff E = 1) (ζ ν : R) (i : Index m) :
    PowerSeries.coeff (i.a ^ 2) (branch D E ζ ν i) = (i.a * ν) ^ 12 * ζ ^ (i.a * i.b) := by
  obtain ⟨U, hu, hc⟩ := branch_factor h₀ h₁ he ζ ν i
  rw [hu, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]

lemma scalar_unit (hν : (m : R) * ν = 1) (i : Index m) :
    (i.d : R) * (i.a * ν) = 1 := by
  rw [← mul_assoc, mul_comm (i.d : R), ← Nat.cast_mul, i.fact, hν]

theorem order_branch [IsDomain R]
    (h₀ : PowerSeries.constantCoeff D = 0) (h₁ : PowerSeries.coeff 1 D = 1)
    (he : PowerSeries.constantCoeff E = 1) (hζ : IsPrimitiveRoot ζ m)
    (hν : (m : R) * ν = 1) (i : Index m) :
    (branch D E ζ ν i).order = ↑(i.a ^ 2) := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [coeff_branch h₀ h₁ he]
    have hn : i.a * ν ≠ 0 := by
      intro h
      have hu := scalar_unit hν i
      rw [h, mul_zero] at hu
      exact zero_ne_one hu
    exact mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ (hζ.ne_zero (NeZero.ne m)))
  · intro n hn
    obtain ⟨U, hu, _⟩ := branch_factor h₀ h₁ he ζ ν i
    rw [hu, PowerSeries.coeff_X_pow_mul', if_neg hn.not_ge]

theorem branch_injective [IsDomain R]
    (h₀ : PowerSeries.constantCoeff D = 0) (h₁ : PowerSeries.coeff 1 D = 1)
    (he : PowerSeries.constantCoeff E = 1) (hζ : IsPrimitiveRoot ζ m)
    (hν : (m : R) * ν = 1) :
    Function.Injective (branch D E ζ ν (m := m)) := by
  intro i j e
  have ho := congrArg PowerSeries.order e
  rw [order_branch h₀ h₁ he hζ hν, order_branch h₀ h₁ he hζ hν] at ho
  have ha : i.a = j.a := Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.cast_inj.mp ho)
  have hc := congrArg (PowerSeries.coeff (R := R) (i.a ^ 2)) e
  rw [coeff_branch h₀ h₁ he, ha, coeff_branch h₀ h₁ he] at hc
  have hn : j.a * ν ≠ 0 := by
    intro h
    have hu := scalar_unit hν j
    rw [h, mul_zero] at hu
    exact zero_ne_one hu
  have hp := mul_left_cancel₀ (pow_ne_zero 12 hn) hc
  have hk : j.a * i.b < m := by rw [← ha]; exact i.label_lt
  exact Index.ext ha (Nat.eq_of_mul_eq_mul_left j.a_pos (hζ.pow_inj hk j.label_lt hp))

theorem primitive_specialises [IsDomain R] [IsDomain S] (π : R →+* S)
    (hζ : IsPrimitiveRoot ζ m) (hm : (m : S) ≠ 0) : IsPrimitiveRoot (π ζ) m := by
  letI : NeZero (m : S) := ⟨hm⟩
  apply Polynomial.isRoot_cyclotomic_iff.mp
  have h := (hζ.isRoot_cyclotomic (NeZero.pos m)).map (f := π)
  rwa [Polynomial.map_cyclotomic] at h

theorem residue_injective [IsDomain R] [IsDomain S] (π : R →+* S)
    (h₀ : PowerSeries.constantCoeff D = 0) (h₁ : PowerSeries.coeff 1 D = 1)
    (he : PowerSeries.constantCoeff E = 1) (hζ : IsPrimitiveRoot ζ m)
    (hν : (m : R) * ν = 1) :
    Function.Injective (fun i : Index m => PowerSeries.map π (branch D E ζ ν i)) := by
  have h := congrArg π hν
  rw [map_mul, map_natCast, map_one] at h
  have hm : (m : S) ≠ 0 := by
    intro e
    rw [e, zero_mul] at h
    exact zero_ne_one h
  simp only [map_branch]
  exact branch_injective h₀ h₁ he (primitive_specialises π hζ hm) h

end Series

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold

section Classification

variable (m)

def M : Matrix (Fin 2) (Fin 2) ℤ := !![(m : ℤ),0; 0,1]

variable {m}

def tri (i : Index m) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(i.a : ℤ), i.b; 0, i.d]

/-- Left Hermite normal form of the integral determinant-m matrix diag(m,1) A. -/
def Normal (A : SL(2, ℤ)) (i : Index m) : Prop :=
  ∃ B : SL(2, ℤ), B.val * M m * A.val = tri i

private lemma mat_mul (A B : SL(2, ℤ)) : (A * B).val = A.val * B.val := rfl

private lemma mat_inv (A : SL(2, ℤ)) : (A⁻¹).val * A.val = 1 := by
  rw [← mat_mul, inv_mul_cancel] <;> rfl

private lemma mat_inv' (A : SL(2, ℤ)) : A.val * (A⁻¹).val = 1 := by
  rw [← mat_mul, mul_inv_cancel] <;> rfl

private lemma primitive_entries {a b d : ℕ} (A B : SL(2, ℤ))
    (h : B.val * M m * A.val = !![(a : ℤ), b; 0, d]) :
    Nat.gcd a (Nat.gcd b d) = 1 := by
  let r := Nat.gcd a (Nat.gcd b d)
  have ha : (r : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hb : (r : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr
    ((Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_left _ _))
  have hd : (r : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr
    ((Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_right _ _))
  have hu : M m * A.val = (B⁻¹).val * !![(a : ℤ), b; 0, d] := by
    rw [← h, ← mul_assoc, ← mul_assoc, mat_inv, one_mul]
  have h₀ := congrArg (fun P => P 1 0) hu
  have h₁ := congrArg (fun P => P 1 1) hu
  simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have h₀' : (r : ℤ) ∣ A 1 0 := by rw [h₀]; exact dvd_mul_of_dvd_right ha _
  have h₁' : (r : ℤ) ∣ A 1 1 := by
    rw [h₁]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hd _)
  have hdet : (r : ℤ) ∣ A.val.det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_right h₁' _) (dvd_mul_of_dvd_right h₀' _)
  rw [A.property] at hdet
  exact Nat.dvd_one.mp (by exact_mod_cast hdet : r ∣ 1)

variable (m)

private lemma fixed_upper (P : FixedDetMatrix (Fin 2) ℤ (m : ℤ)) :
    ∃ B : SL(2, ℤ), B • P ∈ FixedDetMatrices.reps (m : ℤ) := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  induction P using FixedDetMatrices.induction_on hm with
  | h0 P h₀ ha hb hu =>
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact ⟨h₀, ha, hb, hu⟩
  | hS P ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B * ModularGroup.S⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]
    exact hB
  | hT P ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B * ModularGroup.T⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]
    exact hB

theorem normal_exists (A : SL(2, ℤ)) : ∃ i : Index m, Normal A i := by
  let P : FixedDetMatrix (Fin 2) ℤ (m : ℤ) := ⟨M m * A.val, by
    rw [Matrix.det_mul, A.property, M, Matrix.det_fin_two_of]
    ring⟩
  obtain ⟨B,h₀,ha,hb,hu⟩ := fixed_upper m P
  let H := (B • P).1
  change H 1 0 = 0 at h₀
  change 0 < H 0 0 at ha
  change 0 ≤ H 0 1 at hb
  change |H 0 1| < |H 1 1| at hu
  have hm : H 0 0 * H 1 1 = (m : ℤ) := by
    have he : H.det = (m : ℤ) := (B • P).2
    rwa [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at he
  have hd : 0 < H 1 1 := by
    have hp : 0 < (m : ℤ) := by exact_mod_cast NeZero.pos m
    rw [← hm] at hp
    exact pos_of_mul_pos_right hp ha.le
  rw [abs_of_nonneg hb, abs_of_pos hd] at hu
  let a := (H 0 0).toNat
  let b := (H 0 1).toNat
  let d := (H 1 1).toNat
  have h₁ : (a : ℤ) = H 0 0 := Int.toNat_of_nonneg ha.le
  have h₂ : (b : ℤ) = H 0 1 := Int.toNat_of_nonneg hb
  have h₃ : (d : ℤ) = H 1 1 := Int.toNat_of_nonneg hd.le
  have hf : a * d = m := by
    have : (a : ℤ) * d = m := by rw [h₁, h₃, hm]
    exact_mod_cast this
  have hl : b < d := by
    have : (b : ℤ) < d := by rwa [h₂, h₃]
    exact_mod_cast this
  have hn : B.val * M m * A.val = !![(a : ℤ), b; 0, d] := by
    rw [mul_assoc, h₁, h₂, h₃]
    change H = _
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₀
  exact ⟨⟨a,b,d,hf,hl,primitive_entries A B hn⟩, B, hn⟩

variable {m}

private lemma coprime_lift (i : Index m) :
    ∃ t : ℕ, Nat.Coprime i.a (i.b + t * i.d) := by
  let s := i.a.primeFactors.filter (fun p => ¬ p ∣ i.b)
  refine ⟨s.prod id, Nat.coprime_of_dvd ?_⟩
  intro p hp hpa hpc
  by_cases hb : p ∣ i.b
  · have h : p ∣ s.prod id * i.d := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hpc hb
    rcases hp.dvd_mul.mp h with ht | hd
    · obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ht
      have hq' := Finset.mem_filter.mp hq
      have hpq' := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq'.1)).mp hpq
      exact hq'.2 (hpq' ▸ hb)
    · have hu := Nat.dvd_gcd hpa (Nat.dvd_gcd hb hd)
      rw [i.cop] at hu
      exact hp.ne_one (Nat.dvd_one.mp hu)
  · have hs : p ∈ s := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpa,i.a_pos.ne'⟩, hb⟩
    have ht : p ∣ s.prod id := Finset.dvd_prod_of_mem id hs
    exact hb (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hpc (ht.mul_right i.d))

set_option maxHeartbeats 700000 in
theorem index_represented (i : Index m) : ∃ A : SL(2, ℤ), Normal A i := by
  obtain ⟨n,hn⟩ := coprime_lift i
  obtain ⟨r,s,hrs⟩ := hn.isCoprime
  push_cast at hrs
  let a : ℤ := i.a
  let d : ℤ := i.d
  let t : ℤ := n
  let c : ℤ := i.b + t * d
  have h : r * a + s * c = 1 := hrs
  have hm : (m : ℤ) = a * d := by
    dsimp only [a, d]
    exact_mod_cast i.fact.symm
  let A : SL(2, ℤ) := ⟨!![s,-r; a,c], by
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩
  let B : SL(2, ℤ) := ⟨!![t,1 - t * d * s; -1,d * s], by
    rw [Matrix.det_fin_two_of]
    ring⟩
  refine ⟨A, B, ?_⟩
  have hb : (i.b : ℤ) = c - t * d := by unfold c; ring
  change B.val * M m * A.val = !![a,(i.b : ℤ); 0,d]
  rw [M, hm, hb]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B]
  · ring
  · linear_combination -t * d * h
  · ring
  · linear_combination d * h

private lemma gamma_conjugate {G : SL(2, ℤ)} (hG : G ∈ Gamma0 m) :
    ∃ E : SL(2, ℤ), M m * G.val = E.val * M m := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hG)
  have hd := G.property
  rw [Matrix.det_fin_two, hc] at hd
  let E : SL(2, ℤ) := ⟨!![G 0 0, (m : ℤ) * G 0 1; c, G 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd⟩
  refine ⟨E, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, E, M, hc] <;> ring

private lemma gamma_of_conjugate {G E : SL(2, ℤ)}
    (he : M m * G.val = E.val * M m) : G ∈ Gamma0 m := by
  apply Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨E 1 0, ?_⟩
  have h := congrArg (fun P => P 1 0) he
  simpa [Matrix.mul_apply, Fin.sum_univ_two, M, mul_comm] using h

theorem Normal.same {A C : SL(2, ℤ)} {i : Index m}
    (hA : Normal A i) (hC : Normal C i) : A * C⁻¹ ∈ Gamma0 m := by
  obtain ⟨B,hB⟩ := hA
  obtain ⟨D,hD⟩ := hC
  apply gamma_of_conjugate (E := B⁻¹ * D)
  calc
    M m * (A * C⁻¹).val = (B⁻¹).val * (B.val * M m * A.val) * (C⁻¹).val := by
      rw [mat_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, mat_inv, one_mul]
    _ = (B⁻¹ * D).val * M m := by
      rw [hB, ← hD, mat_mul]
      simp only [mul_assoc, mat_inv', mul_one]

theorem Normal.transport {A C : SL(2, ℤ)} {i : Index m}
    (hC : Normal C i) (h : A * C⁻¹ ∈ Gamma0 m) : Normal A i := by
  obtain ⟨D,hD⟩ := hC
  obtain ⟨E,hE⟩ := gamma_conjugate h
  refine ⟨D * E⁻¹, ?_⟩
  have h' : M m * A.val = E.val * M m * C.val := by
    rw [← hE, mat_mul, mul_assoc, mul_assoc, mat_inv, mul_one]
  rw [mat_mul, mul_assoc (D.val * _), h', ← mul_assoc, ← mul_assoc,
    mul_assoc D.val (E⁻¹).val E.val, mat_inv, mul_one, hD]

private lemma unique_tri {i j : Index m} (P : SL(2, ℤ))
    (h : tri i = P.val * tri j) : i = j := by
  have hz : (0 : ℤ) = P 1 0 * j.a := by
    simpa [tri, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun R => R 1 0) h
  have h₀ : P 1 0 = 0 := (mul_eq_zero.mp hz.symm).resolve_right
    (by exact_mod_cast j.a_pos.ne')
  have ha : (i.a : ℤ) = P 0 0 * j.a := by
    simpa [tri, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun R => R 0 0) h
  have hp := P.property
  rw [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at hp
  have h₁ : P 0 0 = 1 ∧ P 1 1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp with he | he
    · exact he
    · rw [he.1, neg_one_mul] at ha
      have hi := i.a_pos
      omega
  have hd : i.d = j.d := by
    have : (i.d : ℤ) = j.d := by
      simpa [tri, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁.2] using
        congrArg (fun R => R 1 1) h
    exact_mod_cast this
  have hb : (i.b : ℤ) = j.b + P 0 1 * j.d := by
    simpa [tri, Matrix.mul_apply, Fin.sum_univ_two, h₁.1] using congrArg (fun R => R 0 1) h
  have hr := congrArg (fun t : ℤ => t % j.d) hb
  have hi : (i.b : ℤ) < j.d := by rw [← hd]; exact_mod_cast i.lt
  have hj : (j.b : ℤ) < j.d := by exact_mod_cast j.lt
  change (i.b : ℤ) % j.d = (j.b + P 0 1 * j.d : ℤ) % j.d at hr
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at hr
  rw [h₁.1, one_mul] at ha
  exact Index.ext (Int.ofNat_inj.mp ha) (Int.ofNat_inj.mp hr)

theorem Normal.unique {A : SL(2, ℤ)} {i j : Index m}
    (hi : Normal A i) (hj : Normal A j) : i = j := by
  obtain ⟨B,hB⟩ := hi
  obtain ⟨C,hC⟩ := hj
  apply unique_tri (B * C⁻¹)
  rw [← hB, ← hC, mat_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc B.val (C⁻¹).val C.val, mat_inv, mul_one]

variable (m)

private def label (x : SL(2, ℤ) ⧸ Gamma0 m) : Index m :=
  (normal_exists m x.out⁻¹).choose

private lemma label_spec (x : SL(2, ℤ) ⧸ Gamma0 m) :
    Normal x.out⁻¹ (label m x) :=
  (normal_exists m x.out⁻¹).choose_spec

private lemma label_injective : Function.Injective (label m) := by
  intro x y e
  have h := label_spec m x
  rw [e] at h
  have he := h.same (label_spec m y)
  rw [inv_inv] at he
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr he).trans (QuotientGroup.out_eq' y))

private lemma label_mk {A : SL(2, ℤ)} {i : Index m} (hi : Normal A i) :
    label m (QuotientGroup.mk A⁻¹) = i := by
  let x : SL(2, ℤ) ⧸ Gamma0 m := QuotientGroup.mk A⁻¹
  have h : x.out⁻¹ * A⁻¹ ∈ Gamma0 m :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' x)
  exact (label_spec m x).unique (hi.transport h)

private lemma label_surjective : Function.Surjective (label m) := by
  intro i
  obtain ⟨A,hA⟩ := index_represented i
  exact ⟨QuotientGroup.mk A⁻¹, label_mk m hA⟩

/-- A coset x labels the branch at the translate x.out⁻¹. -/
def equiv : (SL(2, ℤ) ⧸ Gamma0 m) ≃ Index m :=
  Equiv.ofBijective (label m) ⟨label_injective m, label_surjective m⟩

theorem equiv_spec (x : SL(2, ℤ) ⧸ Gamma0 m) :
    Normal x.out⁻¹ (equiv m x) := label_spec m x

instance : Finite (Index m) := Finite.of_equiv _ (equiv m)

end Classification

open ModularForm EisensteinSeries Function Filter Topology Set
open scoped ModularForm

section Charts

lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'

variable (m)

private def dilate (z : ℍ) : ℍ :=
  ⟨m * (z : ℂ), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    simpa using mul_pos hm z.im_pos⟩

private lemma dilate_im (z : ℍ) : (dilate m z).im = (m : ℝ) * z.im := by
  change ((m : ℂ) * (z : ℂ)).im = (m : ℝ) * (z : ℂ).im
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]

def D (z : ℍ) : ℂ := discriminant (dilate m z) / discriminant z

theorem D_nonzero (z : ℍ) : D m z ≠ 0 :=
  div_ne_zero (discriminant_ne_zero _) (discriminant_ne_zero _)

private lemma dilated_holo : MDiff (fun z => discriminant (dilate m z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hu : MapsTo (fun z : ℂ => (m : ℂ) * z) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    change 0 < z.im at hz
    change 0 < ((m : ℂ) * z).im
    simpa using mul_pos (show 0 < (m : ℝ) by exact_mod_cast NeZero.pos m) hz
  have hf : MDiff discriminant := delta_holo
  refine ((UpperHalfPlane.mdifferentiable_iff.mp hf).comp (by fun_prop) hu).congr ?_
  intro z hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hu hz)] <;> rfl

theorem D_holo : MDiff (D m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp (dilated_holo m)).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma entry_denom (A : SL(2, ℤ)) (z : ℍ) :
    denom A z = (A 1 0 : ℂ) * z + A 1 1 := by simp [denom]

private lemma entry_smul (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = ((A 0 0 : ℂ) * z + A 0 1) / denom A z := by
  rw [coe_specialLinearGroup_apply]
  simp [entry_denom]

theorem D_invariant : ∀ g : Gamma0 m, ∀ z : ℍ, D m (g.val • z) = D m z := by
  rintro ⟨A,hA⟩ z
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hA)
  have hd := A.property
  rw [Matrix.det_fin_two, hc] at hd
  let B : SL(2, ℤ) := ⟨!![A 0 0, (m : ℤ) * A 0 1; c, A 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd⟩
  have hb : denom B (dilate m z) = denom A z := by
    rw [entry_denom, entry_denom, hc]
    change (c : ℂ) * ((m : ℂ) * z) + (A 1 1 : ℂ) = _
    push_cast
    ring
  have he : B • dilate m z = dilate m (A • z) := by
    rw [UpperHalfPlane.ext_iff, entry_smul, hb]
    change ((A 0 0 : ℂ) * ((m : ℂ) * z) + (((m : ℤ) * A 0 1 : ℤ) : ℂ)) / denom A z =
      (m : ℂ) * ((A • z : ℍ) : ℂ)
    rw [entry_smul]
    push_cast
    ring
  change D m (A • z) = D m z
  rw [D, D, ← he, delta_move, hb, delta_move,
    mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

private lemma exp_bound {f : ℍ → ℂ} {n : ℕ}
    (hf : IsBoundedAtImInfty (fun z => f z * discriminant z ^ n)) :
    ∃ K : ℝ, ∀ᶠ z : ℍ in atImInfty, ‖f z‖ ≤ Real.exp (K * z.im) := by
  obtain ⟨e, he, heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => f z * Periodic.qParam 1 z ^ n) := by
    have he' : IsBoundedAtImInfty (fun z => (e z ^ n)⁻¹) :=
      ((he.pow n).inv₀ (by simp)).isBigO_one ℝ
    have heq' : (fun z => f z * Periodic.qParam 1 z ^ n) =
        (fun z => f z * discriminant z ^ n) * (fun z => (e z ^ n)⁻¹) := by
      funext z
      have he0 : e z ≠ 0 := (mul_ne_zero_iff.mp
        (show Periodic.qParam 1 z * e z ≠ 0 by rw [← heq]; exact discriminant_ne_zero z)).2
      rw [Pi.mul_apply, heq, mul_pow, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ he0)]
    rw [heq']
    exact BoundedAtFilter.mul hf he'
  obtain ⟨M,B,hB⟩ := isBoundedAtImInfty_iff.mp hq
  refine ⟨1 + (n : ℝ) * 2 * Real.pi, ?_⟩
  apply (atImInfty_mem _).mpr
  refine ⟨max M B, fun z hz => ?_⟩
  have h := hB z ((le_max_right M B).trans hz)
  rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul] at h
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((n : ℝ) * (-2 * Real.pi * z.im)))).mp
  refine h.trans (((le_max_left M B).trans hz).trans ?_)
  rw [← Real.exp_add, show (1 + (n : ℝ) * 2 * Real.pi) * z.im +
    ↑n * (-2 * Real.pi * z.im) = z.im by ring]
  linarith [Real.add_one_le_exp z.im]

open OnePoint in
private lemma rational_growth {f : ℍ → ℂ}
    (hf : ∀ A : SL(2, ℤ), ∃ n : ℕ,
      IsBoundedAtImInfty (fun z : ℍ => f (A • z) * discriminant z ^ n))
    (g : GL (Fin 2) ℚ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im) := by
  let G := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
  have hc : IsCusp (G • (∞ : OnePoint ℝ)) 𝒮ℒ := by
    apply isCusp_SL2Z_iff.mpr
    refine ⟨g • ∞, ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty]
  obtain ⟨A,hA⟩ := isCusp_SL2Z_iff'.mp hc
  let H := (A : GL (Fin 2) ℝ)⁻¹ * G
  have hH : H 1 0 = 0 := by
    apply smul_infty_eq_self_iff.mp
    unfold H
    rw [mul_smul, hA]
    exact inv_smul_smul _ _
  let r := |H 0 0 / H 1 1|
  have him (z : ℍ) : (H • z).im = r * z.im := by
    simp [r, im_smul, num, denom, hH, abs_div, abs_mul, abs_of_pos z.im_pos,
      mul_div_right_comm]
  obtain ⟨n,hn⟩ := hf A
  obtain ⟨K,hK⟩ := exp_bound (f := fun z => f (A • z)) hn
  have ht := (tendsto_smul_atImInfty hH).eventually hK
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp ht
  let C := max 0 (max B (K * r))
  refine ⟨C, le_max_left _ _, fun z hz => ?_⟩
  have hBC : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : K * r ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h : ‖f (A • (H • z))‖ ≤ Real.exp (K * (H • z).im) := hB z (hBC.trans hz.le)
  have hAG : A • (H • z) = G • z := by
    change (A : GL (Fin 2) ℝ) • (H • z) = _
    rw [← mul_smul, show (A : GL (Fin 2) ℝ) * H = G by exact mul_inv_cancel_left _ _]
  rw [hAG, him, ← mul_assoc] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKC z.im_pos.le))

/-- The regularisation by the inverse j-invariant. -/
def Z (z : ℍ) : ℂ := D m z / J z

def phase : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

theorem primitive_phase : IsPrimitiveRoot (phase m) m :=
  Complex.isPrimitiveRoot_exp m (NeZero.ne m)

theorem choose_phase {K : Type} [Field K] (ι : K →+* ℂ)
    {«η» : K} (hη : IsPrimitiveRoot «η» m) :
    ∃ ζ : K, IsPrimitiveRoot ζ m ∧ ι ζ = phase m := by
  obtain ⟨n,_,hn⟩ := (hη.map_of_injective ι.injective).eq_pow_of_pow_eq_one
    (primitive_phase m).pow_eq_one
  have he : ι («η» ^ n) = phase m := by rw [map_pow, hn]
  refine ⟨«η» ^ n, ?_, he⟩
  apply IsPrimitiveRoot.of_map_of_injective _ ι.injective
  rw [he]
  exact primitive_phase m

private lemma pow_qParam (z : ℍ) :
    Periodic.qParam 1 z = Periodic.qParam m z ^ m := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  dsimp only [Periodic.qParam]
  rw [Complex.ofReal_one, div_one, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  field_simp <;> ring

variable {m}

def transform (i : Index m) (z : ℍ) : ℍ :=
  ⟨((i.a : ℂ) * z + i.b) / i.d, by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, Complex.natCast_im, zero_mul, add_zero, add_zero]
    exact div_pos (mul_pos (by exact_mod_cast i.a_pos) z.im_pos) (by exact_mod_cast i.d_pos)⟩

theorem transform_im (i : Index m) (z : ℍ) :
    (transform i z).im = (i.a / (i.d : ℝ)) * z.im := by
  change (((i.a : ℂ) * z + i.b) / i.d).im = _
  rw [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, Complex.natCast_im, zero_mul, add_zero, add_zero, coe_im]
  ring

theorem transform_tendsto (i : Index m) : Tendsto (transform i) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simp only [Function.comp_def, transform_im]
  exact tendsto_comap.const_mul_atTop (div_pos (by exact_mod_cast i.a_pos)
    (by exact_mod_cast i.d_pos))

theorem qParam_transform (i : Index m) (z : ℍ) :
    Periodic.qParam 1 (transform i z) =
      phase m ^ (i.a * i.b) * (Periodic.qParam m z) ^ (i.a ^ 2) := by
  have ha : (i.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.a_pos.ne'
  have hd : (i.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.d_pos.ne'
  have hm : (m : ℂ) = i.a * (i.d : ℂ) := by exact_mod_cast i.fact.symm
  dsimp only [transform, phase, Periodic.qParam]
  rw [Complex.ofReal_one, div_one, Complex.ofReal_natCast, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, hm]
  congr 1
  push_cast
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem Normal.substitution {A : SL(2, ℤ)} {i : Index m} (hi : Normal A i) (z : ℍ) :
    ∃ B : SL(2, ℤ), B • dilate m (A • z) = transform i z ∧
      denom B (dilate m (A • z)) * denom A z = (i.d : ℂ) := by
  obtain ⟨B,hB⟩ := hi
  have h₀ : B 0 0 * (m : ℤ) * A 0 0 + B 0 1 * A 1 0 = i.a := by
    simpa [tri, M, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun P => P 0 0) hB
  have h₁ : B 0 0 * (m : ℤ) * A 0 1 + B 0 1 * A 1 1 = i.b := by
    simpa [tri, M, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun P => P 0 1) hB
  have h₂ : B 1 0 * (m : ℤ) * A 0 0 + B 1 1 * A 1 0 = 0 := by
    simpa [tri, M, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun P => P 1 0) hB
  have h₃ : B 1 0 * (m : ℤ) * A 0 1 + B 1 1 * A 1 1 = i.d := by
    simpa [tri, M, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun P => P 1 1) hB
  have h₀' : (B 0 0 : ℂ) * m * A 0 0 + B 0 1 * A 1 0 = i.a := by exact_mod_cast h₀
  have h₁' : (B 0 0 : ℂ) * m * A 0 1 + B 0 1 * A 1 1 = i.b := by exact_mod_cast h₁
  have h₂' : (B 1 0 : ℂ) * m * A 0 0 + B 1 1 * A 1 0 = 0 := by exact_mod_cast h₂
  have h₃' : (B 1 0 : ℂ) * m * A 0 1 + B 1 1 * A 1 1 = i.d := by exact_mod_cast h₃
  have hd : denom B (dilate m (A • z)) * denom A z = (i.d : ℂ) := by
    rw [entry_denom B]
    change ((B 1 0 : ℂ) * ((m : ℂ) * ((A • z : ℍ) : ℂ)) + B 1 1) * denom A z = _
    rw [entry_smul, add_mul, mul_assoc (B 1 0 : ℂ), mul_assoc (m : ℂ),
      div_mul_cancel₀ _ (denom_ne_zero _ _), entry_denom]
    linear_combination (z : ℂ) * h₂' + h₃'
  refine ⟨B,?_,hd⟩
  rw [UpperHalfPlane.ext_iff, entry_smul B]
  change ((B 0 0 : ℂ) * ((m : ℂ) * ((A • z : ℍ) : ℂ)) + B 0 1) /
    denom B (dilate m (A • z)) = ((i.a : ℂ) * z + i.b) / i.d
  rw [← hd, ← mul_div_mul_right _ _ (denom_ne_zero A z)]
  congr 1
  rw [entry_smul, add_mul, mul_assoc (B 0 0 : ℂ), mul_assoc (m : ℂ),
    div_mul_cancel₀ _ (denom_ne_zero _ _), entry_denom]
  linear_combination (z : ℂ) * h₀' + h₁'

theorem Normal.D_formula {A : SL(2, ℤ)} {i : Index m} (hi : Normal A i) (z : ℍ) :
    D m (A • z) = (i.d : ℂ)⁻¹ ^ 12 * discriminant (transform i z) / discriminant z := by
  obtain ⟨B,hv,hd⟩ := hi.substitution z
  rw [D, ← hv, delta_move, delta_move, ← hd, zpow_ofNat, zpow_ofNat]
  have hn := denom_ne_zero B (dilate m (A • z))
  have hn' := denom_ne_zero A z
  have hδ := discriminant_ne_zero z
  field_simp <;> ring

theorem Normal.Z_formula {A : SL(2, ℤ)} {i : Index m} (hi : Normal A i) (z : ℍ) :
    Z m (A • z) = (i.d : ℂ)⁻¹ ^ 12 * discriminant (transform i z) / E₄ z ^ 3 := by
  rw [Z, J_move, hi.D_formula, J, div_div_div_cancel_right₀ (discriminant_ne_zero _)]

variable (m)

theorem D_growth (g : GL (Fin 2) ℚ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖D m (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im) := by
  refine rational_growth (f := D m) (fun A => ?_) g
  obtain ⟨i,hi⟩ := normal_exists m A
  refine ⟨1, ?_⟩
  have ht : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  refine (Tendsto.congr (f₂ := fun z : ℍ => D m (A • z) * discriminant z ^ 1) ?_
    ((ht.comp (transform_tendsto i)).const_mul ((i.d : ℂ)⁻¹ ^ 12))).isBigO_one ℝ
  intro z
  rw [pow_one, hi.D_formula, div_mul_cancel₀ _ (discriminant_ne_zero _)] <;> rfl

end Charts

section Expansions

private def s (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

private lemma sigma_congruence : ∃ W : ℤ⟦X⟧, s 5 = s 3 + 12 * W := by
  have hp : ∀ x : ZMod 12, x ^ 5 = x ^ 3 := by decide +kernel
  have hd (n : ℕ) : (12 : ℤ) ∣
      (ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 3 n : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
    rw [Int.cast_sub, sub_eq_zero]
    rw [Int.cast_natCast, Int.cast_natCast]
    simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun d _ => hp _
  choose w hw using hd
  refine ⟨PowerSeries.mk w, PowerSeries.ext fun n => ?_⟩
  rw [show (12 : ℤ⟦X⟧) = PowerSeries.C (12 : ℤ) by rw [map_ofNat], map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, s, s,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact sub_eq_iff_eq_add'.mp (hw n)

private lemma four :
    qExpansion 1 E₄ = 1 + 240 * PowerSeries.map (Int.castRingHom ℂ) (s 3) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 4) _ ⟨2, rfl⟩,
    show (240 : ℂ⟦X⟧) = PowerSeries.C (240 : ℂ) by rw [map_ofNat],
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 4 = -1 / 30 by decide +kernel]

private lemma six :
    qExpansion 1 E₆ = 1 - 504 * PowerSeries.map (Int.castRingHom ℂ) (s 5) := by
  refine PowerSeries.ext fun n => ?_
  rw [E_qExpansion_coeff (k := 6) _ ⟨3, rfl⟩,
    show (504 : ℂ⟦X⟧) = PowerSeries.C (504 : ℂ) by rw [map_ofNat],
    map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, s,
    PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num
  · norm_num [hn, show bernoulli 6 = 1 / 42 by decide +kernel] <;> ring

private lemma discriminant_series :
    1728 * qExpansion 1 discriminant = (qExpansion 1 E₄) ^ 3 - (qExpansion 1 E₆) ^ 2 := by
  have h : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) =
      (E₄.pow 3 : ℍ → ℂ) - (E₆.pow 2 : ℍ → ℂ) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, Pi.sub_apply,
      ModularForm.coe_pow, Pi.pow_apply, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hg := congrArg (qExpansion 1) h
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ)
      CuspForm.discriminant,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.smul_eq_C_mul, map_ofNat] at hg
  exact hg

theorem discriminant_integral :
    ∃ D : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 discriminant ∧
      PowerSeries.constantCoeff D = 0 ∧ PowerSeries.coeff 1 D = 1 := by
  obtain ⟨W,hW⟩ := sigma_congruence
  let D := s 3 + 7 * W + 100 * s 3 ^ 2 + 8000 * s 3 ^ 3 - 147 * s 5 ^ 2
  have hD : PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 discriminant := by
    have h1728 : (1728 : ℂ⟦X⟧) ≠ 0 := by
      intro he
      have h0 := congrArg (PowerSeries.constantCoeff (R := ℂ)) he
      rw [map_ofNat, map_zero] at h0
      norm_num at h0
    apply mul_left_cancel₀ h1728
    rw [discriminant_series, four, six]
    dsimp only [D]
    simp only [hW, map_add, map_mul, map_pow, map_ofNat, map_sub]
    ring
  refine ⟨D,hD,?_,?_⟩
  · have h0 : PowerSeries.coeff 0 (qExpansion 1 discriminant) = 0 := by
      simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL
    rw [← hD, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simpa using h0
  · have h1 := discriminant_qExpansion_coeff_one
    rw [← hD, PowerSeries.coeff_map] at h1
    simpa using h1

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_expand (q : ℕ) (hq : q ≠ 0) (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) :
    Sums t (PowerSeries.expand q hq F) a ↔ Sums (t^q) F a := by
  let H := fun n => PowerSeries.coeff n (PowerSeries.expand q hq F) * t ^ n
  have hi : Function.Injective (fun n : ℕ => q * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hz : ∀ n ∉ Set.range (fun m : ℕ => q * m), H n = 0 := by
    intro n hn
    have h : ¬ q ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    dsimp only [H]
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul]
  have he : (H ∘ (fun n : ℕ => q * n)) = fun n => PowerSeries.coeff n F * (t ^ q) ^ n := by
    funext n
    simp only [Function.comp_apply, H, PowerSeries.coeff_expand_mul, pow_mul]
  change HasSum H a ↔ HasSum (fun n => PowerSeries.coeff n F * (t ^ q) ^ n) a
  rw [← hi.hasSum_iff hz, he]

def Expansion (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∀ᶠ z : ℍ in atImInfty, Sums (Periodic.qParam 1 z) F (f z)

private lemma sums_rescale (ξ t : ℂ) (F : ℂ⟦X⟧) (a : ℂ)
    (h : Sums (ξ * t) F a) : Sums t (PowerSeries.rescale ξ F) a := by
  have e : (fun n => PowerSeries.coeff n (PowerSeries.rescale ξ F) * t ^ n) =
      (fun n => PowerSeries.coeff n F * (ξ * t)^n) := by
    funext n
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  rwa [Sums, e]

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

lemma Expansion.mul (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

lemma Expansion.pow (hf : Expansion f F) (n : ℕ) :
    Expansion (f ^ n) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

-- Extract the constant term by dominated convergence. Discarding a
-- vanishing term and dividing by q lets us repeat at every order.
private lemma first_term (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    a 0 = 0 := by
  obtain ⟨w,hw⟩ := h.exists
  let q := fun z : ℍ => Periodic.qParam 1 z
  have ht : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty zero_lt_one
  have ht' : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < ‖q w‖ := by
    have hw' : 0 < ‖q w‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
    exact ht.norm.eventually (gt_mem_nhds (by simpa using hw'))
  have hl : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty
      (𝓝 (∑' n, a n * (0 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun z n => a n * q z ^ n) (g := fun n => a n * (0 : ℂ) ^ n)
      hw.summable.norm (fun n => (ht.pow n).const_mul (a n)) ?_
    filter_upwards [ht'] with z hz n
    change ‖a n * q z ^ n‖ ≤ ‖a n * q w ^ n‖
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)
  have hz : Tendsto (fun z : ℍ => ∑' n, a n * q z ^ n) atImInfty (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with z he using he.tsum_eq.symm
  have hc : HasSum (fun n => a n * (0 : ℂ) ^ n) (a 0) := by
    simpa using hasSum_single (f := fun n => a n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn])
  exact hc.tsum_eq.symm.trans (tendsto_nhds_unique hl hz)

lemma zero_series (a : ℕ → ℂ)
    (h : ∀ᶠ z : ℍ in atImInfty, HasSum (fun n => a n * Periodic.qParam 1 z ^ n) 0) :
    ∀ i, a i = 0 := by
  have hs (i : ℕ) : ∀ᶠ z : ℍ in atImInfty,
      HasSum (fun n => a (n+i) * Periodic.qParam 1 z ^ n) 0 := by
    induction i with
    | zero => simpa only [Nat.add_zero] using h
    | succ i ih =>
      have h0 := first_term (fun n => a (n+i)) ih
      rw [zero_add] at h0
      filter_upwards [ih] with z hz
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, zero_add, h0, zero_mul,
        sub_zero] at hz
      have hq : Periodic.qParam 1 z ≠ 0 := Periodic.qParam_ne_zero _
      have he (n : ℕ) : n + 1 + i = n + i.succ := by omega
      simpa only [he, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hq, zero_mul]
        using hz.mul_right (Periodic.qParam 1 z)⁻¹
  intro i
  simpa only [zero_add] using first_term (fun n => a (n+i)) (hs i)

theorem Expansion.unique (hf : Expansion f F) (hg : Expansion f G) : F = G := by
  apply PowerSeries.ext
  have hz : ∀ n, PowerSeries.coeff n F - PowerSeries.coeff n G = 0 := by
    apply zero_series
    filter_upwards [hf,hg] with z h₁ h₂
    unfold Sums at h₁ h₂
    simpa only [sub_mul, sub_self] using h₁.sub h₂
  exact fun n => sub_eq_zero.mp (hz n)

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
    HasSum (fun n => PowerSeries.coeff n F *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ n) (f z)

lemma expansion_iff : Expansion f F ↔ AtInfinity f F := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := (atImInfty_mem _).mp h
    refine ⟨max 0 B, le_max_left _ _, fun z hz => ?_⟩
    have h' : Sums (Periodic.qParam 1 z) F (f z) := hB z ((le_max_right 0 B).trans hz.le)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using h'
  · rintro ⟨B,_,hB⟩
    apply (atImInfty_mem _).mpr
    refine ⟨B+1, fun z hz => ?_⟩
    change Sums (Periodic.qParam 1 z) F (f z)
    simpa only [Sums, Periodic.qParam, Complex.ofReal_one, div_one] using hB z (by linarith)

lemma Expansion.add (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f + g) (F + G) := by
  filter_upwards [hf,hg] with z h k
  unfold Sums at h k
  simpa only [Sums, map_add, add_mul, Pi.add_apply] using h.add k

lemma Expansion.ne_zero (hf : Expansion f F) (ha : MDiff f) (hne : f ≠ 0) :
    F ≠ 0 := by
  rintro rfl
  have hhigh : ∀ᶠ z : ℍ in atImInfty, f z = 0 := by
    filter_upwards [hf] with z h
    unfold Sums at h
    refine h.unique ?_
    simp
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp hhigh
  let C := max B 0
  let z : ℂ := ⟨0,C+1⟩
  have hz : C < z.im := by change C < C+1; linarith
  have hz' : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
  have he : f ∘ ofComplex =ᶠ[𝓝 z] 0 := by
    have ev : ∀ᶠ w : ℂ in 𝓝 z, C < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [ev] with w hw
    have hpos : 0 < w.im := lt_of_le_of_lt (le_max_right _ _) hw
    change f (ofComplex w) = 0
    apply hB
    rw [ofComplex_apply_of_im_pos hpos]
    exact le_trans (le_max_left _ _) hw.le
  have hol : AnalyticOnNhd ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    fun _ hw => (UpperHalfPlane.mdifferentiable_iff.mp ha).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have connected : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have heq := hol.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    connected (show z ∈ {w : ℂ | 0 < w.im} from hz') he
  apply hne
  funext w
  simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using heq
    (show (w : ℂ) ∈ {w : ℂ | 0 < w.im} from w.im_pos)

lemma delta_expansion : Expansion discriminant (qExpansion 1 discriminant) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

lemma four_expansion : Expansion (E₄ : ℍ → ℂ) (qExpansion 1 E₄) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z

private lemma e_limit : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hq : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  have he : cuspFunction 1 E₄ 0 = 1 := by
    rw [cuspFunction_apply_zero one_pos ha hp, ← qExpansion_coeff_zero one_pos ha hp, hq]
  rw [← he]
  exact (ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun z => eq_cuspFunction z one_ne_zero hp)

/-- Integral coefficients used at all levels and all cusps. -/
structure Coefficients (δ ε : ℤ⟦X⟧) : Prop where
  delta : PowerSeries.map (Int.castRingHom ℂ) δ = qExpansion 1 discriminant
  zero : PowerSeries.constantCoeff δ = 0
  one : PowerSeries.coeff 1 δ = 1
  unit : PowerSeries.constantCoeff ε = 1
  inv : PowerSeries.map (Int.castRingHom ℂ) ε * qExpansion 1 E₄ ^ 3 = 1

theorem coefficients_exist : ∃ δ ε : ℤ⟦X⟧, Coefficients δ ε := by
  obtain ⟨δ,hδ,h₀,h₁⟩ := discriminant_integral
  let A : ℤ⟦X⟧ := 1 + 240 * s 3
  have hA : PowerSeries.map (Int.castRingHom ℂ) A = qExpansion 1 E₄ := by
    simp only [A, map_add, map_one, map_mul, map_ofNat, four]
  have hA₀ : PowerSeries.constantCoeff A = 1 := by simp [A, s]
  have hu : IsUnit (A ^ 3) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hA₀])
  obtain ⟨ε,hε⟩ := hu.exists_right_inv
  refine ⟨δ, ε, hδ, h₀, h₁, ?_, ?_⟩
  · simpa [hA₀] using congrArg PowerSeries.constantCoeff hε
  · rw [← hA, ← map_pow, ← map_mul, mul_comm ε, hε, map_one]

variable {δ ε : ℤ⟦X⟧}

theorem Coefficients.base (h : Coefficients δ ε) :
    PowerSeries.map (Int.castRingHom ℂ) (δ * ε) * qExpansion 1 E₄ ^ 3 =
      qExpansion 1 discriminant := by
  rw [map_mul, mul_assoc, h.inv, mul_one, h.delta]

theorem Coefficients.base_leading (h : Coefficients δ ε) :
    PowerSeries.constantCoeff (δ * ε) = 0 ∧ PowerSeries.coeff 1 (δ * ε) = 1 := by
  constructor
  · rw [map_mul, h.zero, zero_mul]
  · obtain ⟨L,hL⟩ := PowerSeries.X_dvd_iff.mpr h.zero
    have he := h.one
    rw [hL, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
    rw [hL, mul_assoc, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, he, h.unit, one_mul]

private lemma taylor_expansion {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ F : ℂ⟦X⟧, Expansion (fun z => g (Periodic.qParam 1 z)) F := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    fun z hz => (hs hz : AnalyticAt ℂ g z).differentiableAt.differentiableWithinAt
  let F := PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  refine ⟨F, ?_⟩
  filter_upwards [(qParam_tendsto_atImInfty one_pos).eventually (Metric.ball_mem_nhds 0 hr)]
    with z hz
  have h : Periodic.qParam 1 z ∈ Metric.ball (0 : ℂ) r := hz
  unfold Sums
  convert! Complex.hasSum_taylorSeries_on_ball hd h using 2 with n
  dsimp only [F]
  rw [PowerSeries.coeff_mk, smul_eq_mul, smul_eq_mul, sub_zero]
  ring

private lemma Coefficients.inverse_expansion (h : Coefficients δ ε) :
    Expansion (fun z : ℍ => (E₄ z ^ 3)⁻¹) (PowerSeries.map (Int.castRingHom ℂ) ε) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hq : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  have he : cuspFunction 1 E₄ 0 = 1 := by
    rw [cuspFunction_apply_zero one_pos ha hp, ← qExpansion_coeff_zero one_pos ha hp, hq]
  have han : AnalyticAt ℂ (fun t => (cuspFunction 1 E₄ t ^ 3)⁻¹) 0 :=
    (ha.pow 3).inv (by simp [he])
  obtain ⟨G,hG⟩ := taylor_expansion han
  have hex : Expansion (fun z : ℍ => (E₄ z ^ 3)⁻¹) G := by
    filter_upwards [hG] with z hz
    simpa only [eq_cuspFunction z one_ne_zero hp] using hz
  have hx : Expansion 1 (G * qExpansion 1 E₄ ^ 3) := by
    filter_upwards [hex, four_expansion.pow 3, e_limit.eventually (eventually_ne_nhds one_ne_zero)]
      with z h₁ h₂ hz
    have hh := Sums.mul h₁ h₂
    rw [Pi.pow_apply, inv_mul_cancel₀ (pow_ne_zero _ hz)] at hh
    exact hh
  have hu : Expansion 1 1 := Eventually.of_forall fun _ => sums_one _
  have hunit := hx.unique hu
  have hid : PowerSeries.map (Int.castRingHom ℂ) ε = G := by
    calc
      _ = PowerSeries.map (Int.castRingHom ℂ) ε * (G * qExpansion 1 E₄ ^ 3) := by
        rw [hunit, mul_one]
      _ = G := by rw [mul_left_comm, h.inv, mul_one]
  rwa [hid]

theorem Coefficients.base_expansion (h : Coefficients δ ε) :
    Expansion (fun z => (J z)⁻¹) (PowerSeries.map (Int.castRingHom ℂ) (δ * ε)) := by
  rw [map_mul, h.delta]
  filter_upwards [delta_expansion,h.inverse_expansion] with z hz hε
  rw [J, inv_div, div_eq_mul_inv]
  exact Sums.mul hz hε

variable (m)

private lemma dilate_tendsto : Tendsto (dilate m) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simp only [Function.comp_def, dilate_im]
  exact tendsto_comap.const_mul_atTop (by exact_mod_cast NeZero.pos m)

private lemma qParam_dilate (z : ℍ) :
    Periodic.qParam 1 (dilate m z) = Periodic.qParam 1 z ^ m := by
  simp only [Periodic.qParam, dilate, coe_mk, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma qParam_scale (z : ℍ) :
    Periodic.qParam m (dilate m z) = Periodic.qParam 1 z := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [Periodic.qParam, dilate, coe_mk, Complex.ofReal_one, div_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp <;> ring

def Width (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∀ᶠ z : ℍ in atImInfty, Sums (Periodic.qParam m z) F (f z)

variable {m}

theorem Width.unique (hf : Width m f F) (hg : Width m f G) : F = G := by
  have hs {H : ℂ⟦X⟧} (hh : Width m f H) : Expansion (f ∘ dilate m) H := by
    filter_upwards [(dilate_tendsto m).eventually hh] with z hz
    change Sums (Periodic.qParam m (dilate m z)) H (f (dilate m z)) at hz
    rw [qParam_scale] at hz
    exact hz
  exact (hs hf).unique (hs hg)

private lemma sums_C (t c : ℂ) : Sums t (PowerSeries.C c) c := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * t ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C, hn])
  simpa [Sums] using h

theorem Coefficients.branch_expansion (h : Coefficients δ ε) {i : Index m} {A : SL(2, ℤ)}
    (hi : Normal A i) :
    Width m (fun z => Z m (A • z)) (branch δ ε (phase m) (m : ℂ)⁻¹ i) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : i.a * (m : ℂ)⁻¹ = (i.d : ℂ)⁻¹ := by
    have hd : (i.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.d_pos.ne'
    apply mul_left_cancel₀ hd
    rw [scalar_unit (mul_inv_cancel₀ hm), mul_inv_cancel₀ hd]
  filter_upwards [h.inverse_expansion] with z hz
  rw [hi.Z_formula, div_eq_mul_inv, branch, he]
  refine Sums.mul (Sums.mul (sums_C _ _) ?_) ?_
  · apply (sums_expand _ _ _ _ _).mpr
    apply sums_rescale
    rw [← qParam_transform, integralSeries, h.delta]
    exact ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (transform i z)
  · apply (sums_expand m _ _ _ _).mpr
    rw [← pow_qParam]
    exact hz

theorem Coefficients.branch_over (h : Coefficients δ ε) {K : Type} [Field K] (ι : K →+* ℂ)
    {ζ : K} (hζ : ι ζ = phase m) (x : SL(2, ℤ) ⧸ Gamma0 m) :
    Width m (fun z => Z m (x.out⁻¹ • z))
      (PowerSeries.map ι (branch δ ε ζ (m : K)⁻¹ (equiv m x))) := by
  rw [map_branch, hζ, map_inv₀, map_natCast]
  exact h.branch_expansion (equiv_spec m x)

variable (m)

theorem D_eq_iff (A B : SL(2, ℤ)) :
    (∀ z : ℍ, D m (A • z) = D m (B • z)) ↔ A * B⁻¹ ∈ Gamma0 m := by
  constructor
  · intro h
    obtain ⟨δ,ε,hδε⟩ := coefficients_exist
    obtain ⟨i,hi⟩ := normal_exists m A
    obtain ⟨j,hj⟩ := normal_exists m B
    have e : (fun z => Z m (A • z)) = fun z => Z m (B • z) := by
      funext z
      rw [Z, Z, h, J_move, J_move]
    have he := hδε.branch_expansion hi
    rw [e] at he
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hij := branch_injective hδε.zero hδε.one hδε.unit (primitive_phase m)
      (mul_inv_cancel₀ hm) (he.unique (hδε.branch_expansion hj))
    rw [hij] at hi
    exact hi.same hj
  · intro h z
    have he := D_invariant m ⟨A * B⁻¹, h⟩ (B • z)
    change D m ((A * B⁻¹) • B • z) = _ at he
    rwa [mul_smul, inv_smul_smul] at he

theorem D_injective :
    Function.Injective (fun x : SL(2, ℤ) ⧸ Gamma0 m => fun z : ℍ => D m (x.out⁻¹ • z)) := by
  intro x y he
  have h := (D_eq_iff m x.out⁻¹ y.out⁻¹).mp (congrFun he)
  rw [inv_inv] at h
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' y))

private lemma D_periodic : Periodic (D m ∘ ofComplex) (1 : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have hp : ∀ z : ℍ, D m (ModularGroup.T ^ ((1 : ℕ) : ℤ) • z) = D m z := by
    intro z
    rw [Nat.cast_one, zpow_one]
    exact D_invariant m a z
  simpa only [Nat.cast_one] using periodic_of_shift (d := 1) hp

private lemma D_bounded : IsBoundedAtImInfty (D m) := by
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ht := ((hq.pow (m-1)).mul (he.comp (dilate_tendsto m))).div he one_ne_zero
  refine (ht.congr (f₂ := D m) (fun z => ?_)).isBigO_one ℝ
  change Periodic.qParam 1 z ^ (m-1) * e (dilate m z) / e z = D m z
  have h : Periodic.qParam 1 z ^ m =
      Periodic.qParam 1 z ^ (m-1) * Periodic.qParam 1 z := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m)]
  rw [D, heq, heq, qParam_dilate, h, mul_right_comm _ (Periodic.qParam 1 z),
    mul_comm (Periodic.qParam 1 z) (e z), mul_div_mul_right _ _ (Periodic.qParam_ne_zero _)]

private lemma D_integral_aux (h : Coefficients δ ε) :
    ∃ F : ℤ⟦X⟧, F * δ = PowerSeries.expand m (NeZero.ne m) δ := by
  obtain ⟨L,hL⟩ := PowerSeries.X_dvd_iff.mpr h.zero
  have he := h.one
  rw [hL, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
  obtain ⟨P,hP⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff L) by rw [he]; exact isUnit_one)).exists_right_inv
  let Lm := PowerSeries.expand m (NeZero.ne m) L
  refine ⟨PowerSeries.X ^ (m-1) * Lm * P, ?_⟩
  rw [hL, map_mul, PowerSeries.expand_X]
  calc
    _ = PowerSeries.X ^ (m-1) * PowerSeries.X * Lm * (L * P) := by ring
    _ = PowerSeries.X ^ m * Lm := by rw [hP, mul_one, ← pow_succ, Nat.sub_add_cancel (NeZero.pos m)]

theorem D_expansion :
    ∃ F : ℤ⟦X⟧, AtInfinity (D m) (PowerSeries.map (Int.castRingHom ℂ) F) := by
  obtain ⟨δ,ε,h⟩ := coefficients_exist
  obtain ⟨F,hF⟩ := D_integral_aux m h
  have hf : Expansion (D m) (qExpansion 1 (D m)) := by
    refine Eventually.of_forall fun z => ?_
    exact UpperHalfPlane.hasSum_qExpansion one_pos (D_periodic m) (D_holo m) (D_bounded m) z
  have hs : Expansion (D m * discriminant)
      (PowerSeries.expand m (NeZero.ne m) (qExpansion 1 discriminant)) := by
    refine Eventually.of_forall fun z => ?_
    apply (sums_expand _ _ _ _ _).mpr
    rw [← qParam_dilate, Pi.mul_apply, D, div_mul_cancel₀ _ (discriminant_ne_zero _)]
    exact ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (dilate m z)
  have he : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 (D m) := by
    have hne : qExpansion 1 discriminant ≠ 0 := by
      intro hz
      have h₁ := discriminant_qExpansion_coeff_one
      rw [hz, map_zero] at h₁
      exact zero_ne_one h₁
    apply mul_right_cancel₀ hne
    rw [(hf.mul delta_expansion).unique hs, ← h.delta, ← map_mul, hF,
      PowerSeries.map_expand]
  exact ⟨F, expansion_iff.mp (by rw [he]; exact hf)⟩

end Expansions

end KummerBranches
end

/-!
# Monic orbit equations over the original coefficient field

Use one copy of each distinct analytic translate. The coefficients of
their product are polynomials in J. A linear retraction of the constants
preserves its monicity and its identity at the original series. The
translated roots force the projected polynomial to be the full product,
by working in an integral domain of functions on the half-plane.
-/

noncomputable section
namespace A1Projection

open Polynomial
open scoped Polynomial Polynomial.Bivariate PowerSeries

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {σ : K →+* ℂ}

structure Retraction (σ : K →+* ℂ) where
  eval : ℂ →+ K
  one : eval 1 = 1
  mul : ∀ c b, eval (c * σ b) = eval c * b

theorem exists_retraction (σ : K →+* ℂ) : Nonempty (Retraction σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  let u := Algebra.linearMap K ℂ
  have hi : Function.Injective u := σ.injective
  obtain ⟨f, hf⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨f.toAddMonoidHom, ?_, fun c b => ?_⟩
  · have he := DFunLike.congr_fun hf 1
    change f (σ 1) = 1 at he
    rwa [_root_.map_one] at he
  · change f (c * algebraMap K ℂ b) = f c * b
    rw [mul_comm, ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

def poly (μ : R →+ S) : R[X] →+ S[X] where
  toFun p := ofFinsupp (AddMonoidAlgebra.map μ p.toFinsupp)
  map_zero' := by
    apply Polynomial.ext
    intro i
    change μ ((0 : R[X]).coeff i) = _
    rw [coeff_zero, coeff_zero, _root_.map_zero]
  map_add' := by
    intro p q
    apply Polynomial.ext
    intro i
    rw [coeff_add]
    change μ ((p+q).coeff i) = μ (p.coeff i) + μ (q.coeff i)
    rw [coeff_add, _root_.map_add]

lemma coeff_poly (μ : R →+ S) (p : R[X]) (n : ℕ) :
    (poly μ p).coeff n = μ (p.coeff n) := rfl

lemma poly_monomial (μ : R →+ S) (n : ℕ) (a : R) :
    poly μ (monomial n a) = monomial n (μ a) := by
  apply Polynomial.ext
  intro i
  rw [coeff_poly, coeff_monomial, coeff_monomial]
  split <;> simp

lemma poly_one (μ : R →+ S) (h : μ 1 = 1) : poly μ 1 = 1 := by
  apply Polynomial.ext
  intro i
  rw [coeff_poly, coeff_one, coeff_one]
  split <;> simp [h]

lemma poly_monic (μ : R →+ S) (h : μ 1 = 1) [Nontrivial S]
    {p : R[X]} (hp : p.Monic) : (poly μ p).Monic ∧ (poly μ p).natDegree = p.natDegree := by
  have hl : (poly μ p).natDegree ≤ p.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_poly, coeff_eq_zero_of_natDegree_lt hn, _root_.map_zero]
  have he : (poly μ p).coeff p.natDegree = 1 := by rw [coeff_poly, hp.coeff_natDegree, h]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hl (by rw [he]; exact one_ne_zero)
  exact ⟨show (poly μ p).coeff (poly μ p).natDegree = 1 by rw [hd, he], hd⟩

def series (r : Retraction σ) : ℂ⟦X⟧ →+ K⟦X⟧ where
  toFun F := PowerSeries.mk fun n => r.eval (PowerSeries.coeff n F)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, _root_.map_zero]
  map_add' := by
    intro F G
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, _root_.map_add]

lemma coeff_series (r : Retraction σ) (F : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (series r F) = r.eval (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n (fun i => r.eval (PowerSeries.coeff i F))

lemma series_C (r : Retraction σ) (c : ℂ) :
    series r (PowerSeries.C c) = PowerSeries.C (r.eval c) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_series, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split <;> simp

lemma series_mul (r : Retraction σ) (F : ℂ⟦X⟧) (G : K⟦X⟧) :
    series r (F * PowerSeries.map σ G) = series r F * G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_series, PowerSeries.coeff_mul, PowerSeries.coeff_mul, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_map, r.mul, coeff_series]

end A1Projection
end

noncomputable section
namespace A1Orbit

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set
open scoped MatrixGroups Manifold PowerSeries

open KummerBranches (delta_move delta_holo J J_move Sums Expansion AtInfinity
  expansion_iff delta_expansion four_expansion)

variable {m : ℕ}

def Invariant (m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Gamma0 m, ∀ z : ℍ, f (g.val • z) = f z

section Algebraic

open ModularForm
open scoped ModularForm

private lemma bpow {F : ℍ → ℂ} (hF : BoundedAtFilter atImInfty F) (n : ℕ) :
    BoundedAtFilter atImInfty (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ n ih =>
    rw [pow_succ]
    exact BoundedAtFilter.mul ih hF

private lemma delta_bdd (n : ℕ) : BoundedAtFilter atImInfty (discriminant ^ n) :=
  bpow discriminant_isZeroAtImInfty.isBoundedAtImInfty n

/-- A ring of functions on the half-plane whose growth at infinity can be
cleared by multiplying by a power of the discriminant. -/
private def growth : Subring (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ ∃ n : ℕ, BoundedAtFilter atImInfty (F * discriminant ^ n)}
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (0 : ℂ)
    · rw [zero_mul]
      exact const_boundedAtFilter _ (0 : ℂ)
  one_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (1 : ℂ)
    · rw [one_mul]
      exact delta_bdd 0
  add_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).add
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [show (F + G) * discriminant ^ (n+p) =
          F * discriminant ^ n * discriminant ^ p +
          G * discriminant ^ p * discriminant ^ n by rw [pow_add]; ring]
      exact BoundedAtFilter.add (BoundedAtFilter.mul hn (delta_bdd _))
        (BoundedAtFilter.mul hp (delta_bdd _))
  neg_mem' := by
    rintro F ⟨hf, n, hn⟩
    refine ⟨?_, n, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).neg
    · rw [neg_mul]
      exact BoundedAtFilter.neg hn
  mul_mem' := by
    rintro F G ⟨hf, n, hn⟩ ⟨hg, p, hp⟩
    refine ⟨?_, n+p, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
        (UpperHalfPlane.mdifferentiable_iff.mp hg)
    · rw [pow_add, mul_mul_mul_comm]
      exact BoundedAtFilter.mul hn hp

set_option maxHeartbeats 1200000 in
private lemma divide_level_one {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : KummerBranches.J ∈ B) (n : ℕ)
    (F : ModularForm 𝒮ℒ ((n : ℤ) * 12)) :
    (fun z => F z / discriminant z ^ n) ∈ B := by
  induction n with
  | zero =>
    let G : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by norm_num) F
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
    have he : (fun z => F z / discriminant z ^ 0) = algebraMap ℂ (ℍ → ℂ) c := by
      funext z
      rw [pow_zero, div_one]
      exact congrFun hc z
    rw [he]
    exact B.algebraMap_mem c
  | succ n ih =>
    let E : ModularForm 𝒮ℒ (((n + 1 : ℕ) : ℤ) * 12) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (n + 1)))
    have he (z : ℍ) : E z = E₄ z ^ (3 * (n + 1)) := by
      change (E₄.pow (3 * (n + 1))) z = _
      rw [ModularForm.coe_pow, Pi.pow_apply]
    have hE : (qExpansion 1 E).coeff 0 = 1 := by
      have h₄ : (qExpansion 1 E₄).coeff 0 = 1 :=
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
      change (qExpansion 1 (E₄.pow (3 * (n + 1)))).coeff 0 = 1
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, h₄, one_pow]
    let c := (qExpansion 1 F).coeff 0
    have hc := (ModularForm.isCuspForm_iff_coeffZero_eq_zero
      (F - (qExpansion 1 F).coeff 0 • E)).mp (ModularForm.sub_smul_isCuspForm F E hE)
    let G : ModularForm 𝒮ℒ ((n : ℤ) * 12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (ModularForm.toCuspForm (F - c • E) hc))
    have hg (z : ℍ) : G z = (F z - c * E z) / discriminant z := rfl
    have eq : (fun z => F z / discriminant z ^ (n+1)) =
        (fun z => G z / discriminant z ^ n) +
          algebraMap ℂ (ℍ → ℂ) c * KummerBranches.J ^ (n+1) := by
      funext z
      change F z / discriminant z ^ (n+1) =
        G z / discriminant z ^ n + c * KummerBranches.J z ^ (n+1)
      rw [hg, he, KummerBranches.J, div_pow, ← pow_mul, pow_succ (discriminant z)]
      have hd := discriminant_ne_zero z
      field_simp
      <;> ring
    rw [eq]
    exact B.add_mem (ih G) (B.mul_mem (B.algebraMap_mem c) (B.pow_mem hJ _))

open OnePoint in
private lemma full_mem {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : KummerBranches.J ∈ B) {F : ℍ → ℂ}
    (hF : F ∈ growth) (hi : ∀ (A : SL(2, ℤ)) z, F (A • z) = F z) : F ∈ B := by
  obtain ⟨hf,n,hn⟩ := hF
  let G := F * discriminant ^ n
  have hs (A : SL(2, ℤ)) : G ∣[(n : ℤ) * 12] A = G := by
    funext z
    rw [SL_slash_apply]
    change F (A • z) * discriminant (A • z) ^ n * denom A z ^ (-((n : ℤ) * 12)) =
      F z * discriminant z ^ n
    rw [hi, delta_move, mul_pow, _root_.zpow_neg, mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast]
    have h := denom_ne_zero A z
    field_simp
    <;> ring
  let H : ModularForm 𝒮ℒ ((n : ℤ) * 12) :=
    { toFun := G
      slash_action_eq' := by
        rintro _ ⟨A,rfl⟩
        exact hs A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
          ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro A _
        rw [hs]
        exact hn }
  have he : F = fun z => H z / discriminant z ^ n := by
    funext z
    exact (mul_div_cancel_right₀ (F z) (pow_ne_zero n (discriminant_ne_zero z))).symm
  rw [he]
  exact divide_level_one hJ n H

open scoped Classical

private abbrev Cosets (m : ℕ) := SL(2, ℤ) ⧸ Gamma0 m

private def rotate (A : SL(2, ℤ)) : (ℍ → ℂ) →+* (ℍ → ℂ) where
  toFun F z := F (A • z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def branch (m : ℕ) (F : ℍ → ℂ) (i : Cosets m) : ℍ → ℂ :=
  rotate i.out⁻¹ F

private lemma branch_mk {F : ℍ → ℂ} (hF : Invariant m F) (A : SL(2, ℤ)) :
    branch m F (QuotientGroup.mk A) = rotate A⁻¹ F := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 m) A
  unfold branch
  rw [hg, _root_.mul_inv_rev]
  funext z
  change F ((g.val⁻¹ * A⁻¹) • z) = F (A⁻¹ • z)
  rw [mul_smul]
  exact hF g⁻¹ _

private lemma growth_of_exponential {F : ℍ → ℂ} (hh : MDiff F)
    (c : ℝ) (hg : ∀ z : ℍ, c < z.im → ‖F z‖ ≤ Real.exp (c * z.im)) :
    F ∈ growth := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => F z * Periodic.qParam 1 z ^ n) := by
    refine isBoundedAtImInfty_iff.mpr ⟨1, c+1, fun z hz => ?_⟩
    rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right (hg z (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff, show c * z.im + (n : ℝ) *
      (-2 * Real.pi * z.im) = (c - n * (2 * Real.pi)) * z.im by ring]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hn.le.trans (le_mul_of_one_le_right (by positivity) hπ))) z.im_pos.le
  refine ⟨hh,n,?_⟩
  have h : F * discriminant ^ n =
      (fun z => F z * Periodic.qParam 1 z ^ n) * e ^ n := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply, heq, mul_pow, mul_assoc]
  rw [h]
  exact BoundedAtFilter.mul hq (bpow (he.isBigO_one ℝ) n)

section Expansions

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

private lemma expansion_const (c : ℂ) :
    Expansion (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  refine Eventually.of_forall fun z => ?_
  rw [PowerSeries.algebraMap_apply]
  change Sums _ (PowerSeries.C c) c
  have h := hasSum_single
    (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * Periodic.qParam 1 z ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [Sums] using h

end Expansions

private abbrev E : ℂ⟦X⟧ := qExpansion 1 E₄ ^ 3

private lemma E_nonzero : E ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h₄ : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  rw [h, map_zero] at h₄
  exact zero_ne_one h₄

-- Multiplying by a power of Δ on the analytic side and E₄³ on the
-- formal side avoids dividing by a function at an interior zero.
private def Link (n : ℕ) (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  Expansion (f * discriminant ^ n) (F * E ^ n)

section LinkProperties

variable {n k : ℕ} {f g : ℍ → ℂ} {F G U V : ℂ⟦X⟧}

private lemma Link.add (h : Link n f F) (h' : Link n g G) :
    Link n (f+g) (F+G) := by
  rw [Link, add_mul, add_mul]
  exact KummerBranches.Expansion.add h h'

private lemma Link.mul (h : Link n f F) (h' : Link k g G) :
    Link (n+k) (f*g) (F*G) := by
  rw [Link, pow_add, pow_add, mul_mul_mul_comm f g, mul_mul_mul_comm F G]
  exact KummerBranches.Expansion.mul h h'

private lemma Link.pow (h : Link n f F) (k : ℕ) : Link (n*k) (f^k) (F^k) := by
  unfold Link at *
  simpa only [mul_pow, ← pow_mul, Nat.mul_assoc] using h.pow k

private lemma link_J : Link 1 KummerBranches.J 1 := by
  have he : KummerBranches.J * discriminant = (E₄ : ℍ → ℂ) ^ 3 := by
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  rw [Link, pow_one, pow_one, one_mul, he]
  exact four_expansion.pow 3

private lemma link_U (hU : U * E = qExpansion 1 discriminant) : Link 1 1 U := by
  rw [Link, pow_one, pow_one, one_mul, hU]
  exact delta_expansion

private lemma link_scalar (c : ℂ) :
    Link 0 (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  simp only [Link, pow_zero, mul_one]
  exact expansion_const c

private lemma Link.left (h : Link n f F) (k : ℕ) : Link (n+k) (f*KummerBranches.J^k) F := by
  simpa only [one_mul, one_pow, mul_one] using h.mul (link_J.pow k)

private lemma Link.right (h : Link n f F) (hU : U * E = qExpansion 1 discriminant) (k : ℕ) :
    Link (n+k) f (F*U^k) := by
  simpa only [one_mul, one_pow, mul_one] using h.mul ((link_U hU).pow k)

end LinkProperties

lemma J_holo : MDiff KummerBranches.J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma times_delta {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ) :
    MDiff (f * discriminant ^ n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).mul
    ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow _)

open scoped Polynomial Polynomial.Bivariate Classical

private lemma bieval {A : Type} [CommRing A] [Algebra ℂ A] (x y : A) (p : ℂ[X][Y]) :
    Polynomial.aevalAeval x y p =
      (p.map (Polynomial.aeval (R := ℂ) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

section Synchronise

open A1Projection Polynomial
open scoped Polynomial Polynomial.Bivariate

variable {K : Type} [Field K] {σ : K →+* ℂ} {r : Retraction σ}
variable {F U : K⟦X⟧} {f g f' g' : ℍ → ℂ}

private abbrev Frac (K : Type) [Field K] := FractionRing K⟦X⟧
private abbrev inc (K : Type) [Field K] := algebraMap K⟦X⟧ (Frac K)

private lemma ne_inc {T : K⟦X⟧} (h : T ≠ 0) : inc K T ≠ 0 :=
  fun hz => h (IsFractionRing.injective K⟦X⟧ (Frac K) (hz.trans (_root_.map_zero (inc K)).symm))

-- After clearing poles at the cusp, record the original expansion, the
-- expansion after projecting coefficients and the formal identity over K.
private def Sync (r : Retraction σ) (U : K⟦X⟧) (f g : ℍ → ℂ) (x : Frac K) : Prop :=
  ∃ n : ℕ, ∃ H : ℂ⟦X⟧, Link n f H ∧ Link n g (PowerSeries.map σ (series r H)) ∧
    x * inc K U ^ n = inc K (series r H)

variable {x x' : Frac K}

private lemma Sync.add (h : Sync r U f g x) (h' : Sync r U f' g' x')
    (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant) :
    Sync r U (f+f') (g+g') (x+x') := by
  obtain ⟨n,H,h₁,h₂,h₃⟩ := h
  obtain ⟨k,T,h₄,h₅,h₆⟩ := h'
  refine ⟨n+k,H * PowerSeries.map σ (U^k) + T * PowerSeries.map σ (U^n), ?_, ?_, ?_⟩
  · rw [_root_.map_pow, _root_.map_pow]
    exact (h₁.right hU k).add (Nat.add_comm k n ▸ h₄.right hU n)
  · rw [_root_.map_add, series_mul, series_mul, _root_.map_add, _root_.map_mul,
      _root_.map_mul, _root_.map_pow, _root_.map_pow]
    exact (h₂.right hU k).add (Nat.add_comm k n ▸ h₅.right hU n)
  · rw [_root_.map_add, series_mul, series_mul, _root_.map_add, _root_.map_mul,
      _root_.map_mul, _root_.map_pow, _root_.map_pow, add_mul, pow_add, ← mul_assoc,
      h₃, mul_comm (inc K U ^ n) (inc K U ^ k), ← mul_assoc, h₆]

private lemma Sync.zero (h : Sync r U f g x) (hu : U ≠ 0) (hf : f = 0) (hg : MDiff g) :
    g = 0 ∧ x = 0 := by
  obtain ⟨n,H,h₁,h₂,h₃⟩ := h
  unfold Link at h₁ h₂
  rw [hf, zero_mul] at h₁
  have hz : Expansion 0 0 := Eventually.of_forall fun _ => by simp [Sums]
  have he := (mul_eq_zero.mp (h₁.unique hz)).resolve_right (pow_ne_zero _ E_nonzero)
  rw [he, _root_.map_zero, _root_.map_zero, zero_mul] at h₂
  rw [he, _root_.map_zero, _root_.map_zero] at h₃
  refine ⟨?_, (mul_eq_zero.mp h₃).resolve_right (pow_ne_zero _ (ne_inc hu))⟩
  have hzero : g * discriminant ^ n = 0 := by
    by_contra hn
    exact h₂.ne_zero (times_delta hg n) hn rfl
  funext z
  have h := congrFun hzero z
  rw [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (discriminant_ne_zero _))

private lemma term_link (hf : Expansion f (PowerSeries.map σ F)) (c : ℂ) (i j : ℕ) :
    Link j (algebraMap ℂ (ℍ → ℂ) c * KummerBranches.J ^ j * f ^ i)
      (PowerSeries.C c * PowerSeries.map σ (F ^ i)) := by
  have h : Link 0 f (PowerSeries.map σ F) := by
    simpa only [Link, pow_zero, mul_one] using hf
  have hs : Link 0 (algebraMap ℂ (ℍ → ℂ) c) (PowerSeries.C c) := link_scalar c
  rw [_root_.map_pow]
  simpa only [zero_add, zero_mul, add_zero] using (hs.left j).mul (h.pow i)

private lemma sync_term (r : Retraction σ) (hu : U ≠ 0)
    (hf : Expansion f (PowerSeries.map σ F)) (c : ℂ) (i j : ℕ) :
    Sync r U (algebraMap ℂ (ℍ → ℂ) c * KummerBranches.J ^ j * f ^ i)
      (algebraMap ℂ (ℍ → ℂ) (σ (r.eval c)) * KummerBranches.J ^ j * f ^ i)
      (algebraMap K (Frac K) (r.eval c) * (inc K U)⁻¹ ^ j * inc K F ^ i) := by
  refine ⟨j, _, term_link hf c i j, ?_, ?_⟩
  · rw [series_mul, series_C, _root_.map_mul, PowerSeries.map_C]
    exact term_link hf _ _ _
  · have hC : inc K (PowerSeries.C (r.eval c)) = algebraMap K (Frac K) (r.eval c) :=
      (IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K) _).symm
    rw [series_mul, series_C, _root_.map_mul, _root_.map_pow, hC,
      mul_right_comm _ (inc K F ^ i), mul_assoc _ ((inc K U)⁻¹ ^ j), ← mul_pow,
      inv_mul_cancel₀ (ne_inc hu), one_pow, mul_one]

private lemma sync_all (r : Retraction σ) (hu : U ≠ 0)
    (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant)
    (hf : Expansion f (PowerSeries.map σ F)) (p : ℂ[X][Y]) :
    Sync r U (p.aevalAeval KummerBranches.J f)
      (((poly (poly r.eval) p).map (mapRingHom σ)).aevalAeval KummerBranches.J f)
      ((poly (poly r.eval) p).aevalAeval (inc K U)⁻¹ (inc K F)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.map_add, Polynomial.map_add]
    exact hp.add hq hU
  | monomial i a =>
    rw [poly_monomial]
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [_root_.map_add, Polynomial.map_add]
      exact ha.add hb hU
    | monomial j c =>
      rw [poly_monomial]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, coe_mapRingHom, _root_.map_mul, _root_.map_pow,
        aevalAeval_C, aevalAeval_Y, aeval_C, aeval_X]
      exact sync_term r hu hf c i j

end Synchronise

section DistinctOrbit

open Polynomial
open scoped Polynomial Polynomial.Bivariate Classical

private lemma J_growth : KummerBranches.J ∈ growth := by
  refine ⟨J_holo, 1, ?_⟩
  have h : KummerBranches.J * discriminant ^ 1 = (E₄ : ℍ → ℂ) ^ 3 := by
    rw [pow_one]
    funext z
    exact div_mul_cancel₀ _ (discriminant_ne_zero _)
  rw [h]
  exact bpow (ModularFormClass.bdd_at_infty E₄) 3

private lemma scalar_growth (c : ℂ) : algebraMap ℂ (ℍ → ℂ) c ∈ growth := by
  refine ⟨?_, 0, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const c
  · rw [pow_zero, mul_one]
    exact const_boundedAtFilter _ c

private lemma jpoly_growth (p : ℂ[X]) : aeval KummerBranches.J p ∈ growth := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add]
    exact growth.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact growth.mul_mem (scalar_growth c) (growth.pow_mem J_growth n)

private def atJ : ℂ[X] →+* ↥growth :=
  (aeval (R := ℂ) KummerBranches.J).toRingHom.codRestrict growth jpoly_growth

private lemma atJ_value (p : ℂ[X]) (z : ℍ) : (atJ p).val z = p.eval (KummerBranches.J z) := by
  change (aeval KummerBranches.J p) z = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, Pi.add_apply, eval_add, hp, hq]
  | monomial n c => rw [aeval_monomial, eval_monomial, Pi.mul_apply, Pi.pow_apply] <;> rfl

private lemma realised (p : ℂ[X][Y]) (x : growth) :
    ((p.map atJ).eval x).val = p.aevalAeval KummerBranches.J x.val := by
  rw [bieval]
  change growth.subtype ((p.map atJ).eval x) = _
  rw [← eval_map_apply, Polynomial.map_map] <;> rfl

private lemma point_value (p : ℂ[X][Y]) (x : ℍ → ℂ) (z : ℍ) :
    (p.aevalAeval KummerBranches.J x) z = p.evalEval (KummerBranches.J z) (x z) := by
  rw [bieval]
  let ev := Pi.evalRingHom (fun _ : ℍ => ℂ) z
  have h : (p.map (aeval (R := ℂ) KummerBranches.J).toRingHom).map ev = p.map (evalRingHom (KummerBranches.J z)) := by
    apply Polynomial.ext
    intro n
    simp only [coeff_map]
    exact atJ_value _ z
  change ev ((p.map (aeval (R := ℂ) KummerBranches.J).toRingHom).eval x) = _
  rw [← eval_map_apply, h, map_evalRingHom_eval] <;> rfl

private def Complete (S : Finset ↥growth) (f : ℍ → ℂ) : Prop :=
  ∀ g, (∃ x ∈ S, x.val = g) ↔ ∃ A : SL(2, ℤ), g = rotate A f

variable {S : Finset ↥growth} {f : ℍ → ℂ}

private lemma Complete.identity (h : Complete S f) : ∃ x ∈ S, x.val = f := by
  apply (h f).mpr
  refine ⟨1, ?_⟩
  funext z
  change f z = f ((1 : SL(2, ℤ)) • z)
  rw [one_smul]

private lemma Complete.stable (h : Complete S f) (A : SL(2, ℤ)) :
    ∀ x ∈ S, ∃ y ∈ S, y.val = rotate A x.val := by
  intro x hx
  obtain ⟨B, hb⟩ := (h x.val).mp ⟨x,hx,rfl⟩
  refine (h _).mpr ⟨B * A, ?_⟩
  rw [hb]
  funext z
  change f (B • A • z) = f ((B * A) • z)
  rw [mul_smul]

private def orbit (S : Finset ↥growth) : Polynomial ↥growth :=
  ∏ x ∈ S, (X - C x)

private lemma orbit_monic (S : Finset ↥growth) : (orbit S).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma orbit_degree (S : Finset ↥growth) : (orbit S).natDegree = S.card := by
  exact natDegree_finsetProd_X_sub_C_eq_card S id

private lemma orbit_invariant (hs : Complete S f) (A : SL(2, ℤ)) :
    ((orbit S).map growth.subtype).map (rotate A) = (orbit S).map growth.subtype := by
  choose t ht ht' using hs.stable A
  choose u hu hu' using hs.stable A⁻¹
  unfold orbit
  simp only [Polynomial.map_prod]
  refine Finset.prod_bij' t u ht hu ?_ ?_ ?_
  · intro x hx
    apply Subtype.ext
    rw [hu', ht']
    funext z
    change x.val (A • A⁻¹ • z) = x.val z
    rw [smul_inv_smul]
  · intro x hx
    apply Subtype.ext
    rw [ht', hu']
    funext z
    change x.val (A⁻¹ • A • z) = x.val z
    rw [inv_smul_smul]
  · intro x hx
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun v : ℍ → ℂ => X - C v) (ht' _ _).symm

private lemma orbit_lifts (hs : Complete S f) : orbit S ∈ Polynomial.lifts atJ := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  have hJ : KummerBranches.J ∈ Algebra.adjoin ℂ ({KummerBranches.J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
  have hmem : ((orbit S).coeff n).val ∈ Algebra.adjoin ℂ ({KummerBranches.J} : Set (ℍ → ℂ)) := by
    refine full_mem hJ ((orbit S).coeff n).property ?_
    intro A z
    have h := congrArg (fun q : Polynomial (ℍ → ℂ) => q.coeff n) (orbit_invariant hs A)
    simp only [coeff_map] at h
    exact congrFun h z
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval ℂ KummerBranches.J hmem
  exact ⟨p, Subtype.ext hp⟩

private lemma orbit_annihilates (hs : Complete S f) {p : ℂ[X][Y]}
    (hp : p.map atJ = orbit S) : p.aevalAeval KummerBranches.J f = 0 := by
  obtain ⟨x,hx,rfl⟩ := hs.identity
  rw [← realised, hp, orbit, eval_prod]
  have he : ∏ y ∈ S, (X - C y).eval x = 0 := by
    apply Finset.prod_eq_zero hx
    rw [eval_sub, eval_X, eval_C, sub_self]
  rw [he] <;> rfl

private lemma all_roots (hs : Complete S f) {p : ℂ[X][Y]} (hp : p.aevalAeval KummerBranches.J f = 0) :
    ∀ x ∈ S, (p.map atJ).eval x = 0 := by
  intro x hx
  obtain ⟨A,ha⟩ := (hs x.val).mp ⟨x, hx, rfl⟩
  apply Subtype.ext
  rw [realised]
  funext z
  rw [point_value, ha]
  change p.evalEval (KummerBranches.J z) (f (A • z)) = 0
  rw [← J_move A z, ← point_value, hp] <;> rfl

private lemma growth_domain : IsDomain ↥growth := by
  letI : NoZeroDivisors ↥growth := ⟨by
    intro x y he
    have hz : x.val * y.val = 0 := congrArg Subtype.val he
    rcases (UpperHalfPlane.mul_eq_zero_iff x.property.1 y.property.1).mp hz with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)⟩
  exact NoZeroDivisors.to_isDomain _

private lemma unique_orbit (hs : Complete S f) {p : ℂ[X][Y]} (hp : p.Monic)
    (hd : p.natDegree = S.card) (hz : p.aevalAeval KummerBranches.J f = 0) : p.map atJ = orbit S := by
  letI := growth_domain
  have he : (p.map atJ).natDegree = S.card := (hp.natDegree_map atJ).trans hd
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero (all_roots hs hz) he.le (hp.map atJ).ne_zero
  have hc : (p.map atJ).roots.card = (p.map atJ).natDegree := by rw [hr, he] <;> rfl
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hp.map atJ) hc
  rw [hr] at h
  exact h.symm

private lemma constant_nonzero (hs : Complete S f) (hf : f ≠ 0) : (orbit S).coeff 0 ≠ 0 := by
  letI := growth_domain
  rw [coeff_zero_eq_eval_zero, orbit, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  obtain ⟨A,ha⟩ := (hs x.val).mp ⟨x,hx,rfl⟩
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
  intro h
  apply hf
  funext z
  have he := congrFun ha (A⁻¹ • z)
  rw [h] at he
  change 0 = f (A • A⁻¹ • z) at he
  rw [smul_inv_smul] at he
  exact he.symm

private lemma orbit_value {p : ℂ[X][Y]} (hp : p.map atJ = orbit S)
    (z : ℍ) (t : ℂ) : p.evalEval (KummerBranches.J z) t = ∏ x ∈ S, (t - x.val z) := by
  let ev := (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp growth.subtype
  have h : (p.map atJ).map ev = p.map (evalRingHom (KummerBranches.J z)) := by
    apply Polynomial.ext
    intro n
    simp only [coeff_map]
    exact atJ_value _ z
  rw [← map_evalRingHom_eval, ← h, hp, orbit, Polynomial.map_prod, eval_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C] <;> rfl

private def translates (m : ℕ) [Fintype (Cosets m)] (f : ℍ → ℂ)
    (hg : ∀ A : SL(2, ℤ), rotate A f ∈ growth) : Finset ↥growth :=
  Finset.univ.image fun i : Cosets m => (⟨branch m f i, hg i.out⁻¹⟩ : ↥growth)

private lemma complete_translates [Fintype (Cosets m)] (hi : Invariant m f)
    (hg : ∀ A : SL(2, ℤ), rotate A f ∈ growth) :
    Complete (translates m f hg) f := by
  intro g
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i.out⁻¹, rfl⟩
  · rintro ⟨A,rfl⟩
    let i : Cosets m := QuotientGroup.mk A⁻¹
    refine ⟨⟨branch m f i,hg i.out⁻¹⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩, ?_⟩
    change branch m f (QuotientGroup.mk A⁻¹) = _
    rw [branch_mk hi, inv_inv]

private lemma translate_growth (hf : MDiff f)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) :
    ∀ A : SL(2, ℤ), rotate A f ∈ growth := by
  intro A
  have hs : MDiff (fun z : ℍ => f (A • z)) :=
    hf.comp (mdifferentiable_smul (g := (A : GL (Fin 2) ℝ)) (by simp))
  obtain ⟨c,_,hc⟩ := hg (mapGL ℚ A)
  rw [show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl, map_mapGL] at hc
  exact growth_of_exponential hs c hc

end DistinctOrbit

section Descent

open A1Projection Polynomial
open scoped Polynomial Polynomial.Bivariate Classical

variable {K : Type} [Field K] {σ : K →+* ℂ}
variable {U F : K⟦X⟧} {S : Finset ↥growth} {f : ℍ → ℂ}

private lemma parameter_ne (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant) :
    U ≠ 0 := by
  intro h
  have hd := delta_expansion.ne_zero delta_holo (fun he =>
    discriminant_ne_zero UpperHalfPlane.I (congrFun he _))
  exact hd (by rw [← hU,h,_root_.map_zero,zero_mul])

private lemma representative_ne (hf : Expansion f (PowerSeries.map σ F)) (hn : F ≠ 0) :
    f ≠ 0 := by
  intro h
  rw [h] at hf
  have hz : Expansion 0 0 := Eventually.of_forall fun _ => by simp [Sums]
  apply hn
  apply PowerSeries.map_injective σ σ.injective
  rw [_root_.map_zero]
  exact hf.unique hz

private lemma descent_aux (hs : Complete S f)
    (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant)
    (hf : Expansion f (PowerSeries.map σ F)) (hn : F ≠ 0) :
    ∃ p : K[X][Y], p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.natDegree = S.card ∧
      (p.map (mapRingHom σ)).map atJ = orbit S ∧
      p.aevalAeval (inc K U)⁻¹ (inc K F) = 0 := by
  obtain ⟨q,hq,hd,hqm⟩ := lifts_and_natDegree_eq_and_monic (orbit_lifts hs) (orbit_monic S)
  obtain ⟨r⟩ := exists_retraction σ
  let p := poly (poly r.eval) q
  have hmon : p.Monic ∧ p.natDegree = q.natDegree :=
    poly_monic _ (poly_one _ r.one) hqm
  have hdeg := hmon.2.trans (hd.trans (orbit_degree S))
  have hu := parameter_ne hU
  have hy : MDiff ((p.map (mapRingHom σ)).aevalAeval KummerBranches.J f) := by
    obtain ⟨x,_,hx⟩ := hs.identity
    rw [← hx, ← realised]
    exact (((p.map (mapRingHom σ)).map atJ).eval x).property.1
  obtain ⟨hr,he⟩ := (sync_all r hu hU hf q).zero hu (orbit_annihilates hs hq) hy
  have ho : (p.map (mapRingHom σ)).map atJ = orbit S :=
    unique_orbit hs (hmon.1.map _) ((hmon.1.natDegree_map _).trans hdeg) hr
  refine ⟨p,hmon.1,?_,hdeg,ho,he⟩
  intro hz
  apply constant_nonzero hs (representative_ne hf hn)
  rw [← ho, coeff_map, coeff_map, hz, _root_.map_zero, _root_.map_zero]

end Descent

section OrbitEquation

open Polynomial
open scoped Polynomial Polynomial.Bivariate Classical

private def qA (t : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 E₄ t ^ 3

private lemma qA_val (z : ℍ) : qA (Periodic.qParam 1 z) = E₄ z ^ 3 := by
  unfold qA
  rw [SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero]

private lemma qA_zero : qA 0 = 1 := by
  have hh : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩
  have he : UpperHalfPlane.cuspFunction 1 E₄ 0 = 1 := by simpa [qExpansion_coeff] using hh
  simp [qA, he]

private lemma qA_analytic (q : ℂ) (hq : ‖q‖ < 1) : AnalyticAt ℂ qA q := by
  have h : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E₄) (Metric.ball 0 1) :=
    fun t ht => (ModularFormClass.differentiableAt_cuspFunction E₄
      one_pos one_mem_strictPeriods_SL (by simpa only [Metric.mem_ball, dist_zero_right] using ht)).differentiableWithinAt
  exact (h.analyticAt (Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : ℂ) 1 by simpa only [Metric.mem_ball, dist_zero_right] using hq))).pow 3

open OnePoint in
lemma J_surj : Function.Surjective KummerBranches.J := by
  intro c
  by_contra hc
  have hne (z : ℍ) : KummerBranches.J z - c ≠ 0 := sub_ne_zero.mpr (fun hz => hc ⟨z, hz⟩)
  let F := fun z : ℍ => (KummerBranches.J z - c)⁻¹
  have hh : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact ((UpperHalfPlane.mdifferentiable_iff.mp J_holo).sub (differentiableOn_const c)).inv
      (fun z _ => hne (ofComplex z))
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ht : Tendsto (fun z : ℍ => E₄ z ^ 3) atImInfty (𝓝 1) := by
    simpa only [Function.comp_def, qA_val, qA_zero] using
      ((qA_analytic 0 (by simp)).continuousAt.tendsto.comp hq)
  have hd : Tendsto discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have hf : Tendsto F atImInfty (𝓝 0) := by
    have he : F = fun z => discriminant z / (E₄ z ^ 3 - c * discriminant z) := by
      funext z
      have hi : KummerBranches.J z - c = (E₄ z ^ 3 - c * discriminant z) / discriminant z := by
        rw [KummerBranches.J, sub_div, mul_div_cancel_right₀ _ (discriminant_ne_zero _)]
      rw [show F z = (KummerBranches.J z - c)⁻¹ from rfl, hi, inv_div]
    rw [he]
    simpa only [zero_div, Pi.div_def] using hd.div (ht.sub (hd.const_mul c))
      (by simp : (1 : ℂ) - c * 0 ≠ 0)
  have hs (A : SL(2, ℤ)) : F ∣[(0 : ℤ)] A = F := by
    funext z
    rw [SL_slash_apply]
    simp only [F, J_move, neg_zero, zpow_zero, mul_one]
  let H : ModularForm 𝒮ℒ 0 :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact hs A
      holo' := hh
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [isBoundedAt_iff_forall_SL2Z ha]
        intro A _
        rw [hs]
        exact (show IsZeroAtImInfty F from hf).isBoundedAtImInfty }
  obtain ⟨b, he⟩ := ModularFormClass.levelOne_weight_zero_const H
  change F = Function.const _ b at he
  have hfb : Tendsto F atImInfty (𝓝 b) := by rw [he]; exact tendsto_const_nhds
  have hb := tendsto_nhds_unique hfb hf
  have hfi : F UpperHalfPlane.I = 0 := (congrFun he _).trans hb
  exact inv_ne_zero (hne _) hfi

variable {K : Type} [Field K]

/-- The equation over the constant field has every translated branch. -/
theorem primitive_orbit (m : ℕ) [NeZero m] [Fintype (SL(2, ℤ) ⧸ Gamma0 m)]
    (σ : K →+* ℂ) (U F : K⟦X⟧) (f : ℍ → ℂ)
    (hU : PowerSeries.map σ U * qExpansion 1 E₄ ^ 3 = qExpansion 1 discriminant)
    (hn : f ≠ 0) (hf : AtInfinity f (PowerSeries.map σ F))
    (hu : MDiff f) (hi : ∀ x : Gamma0 m, ∀ z : ℍ, f (x.val • z) = f z)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (hd : Function.Injective (fun i : SL(2, ℤ) ⧸ Gamma0 m => fun z : ℍ => f (i.out⁻¹ • z))) :
    ∃ p : K[X][Y], p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.natDegree = Fintype.card (SL(2, ℤ) ⧸ Gamma0 m) ∧
      (∀ (z : ℍ) (t : ℂ),
        (p.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t =
          ∏ i : SL(2, ℤ) ⧸ Gamma0 m, (t - f (i.out⁻¹ • z))) ∧
      p.aevalAeval (algebraMap K⟦X⟧ (FractionRing K⟦X⟧) U)⁻¹
        (algebraMap K⟦X⟧ (FractionRing K⟦X⟧) F) = 0 := by
  have hF : F ≠ 0 := by
    intro h
    exact (expansion_iff.mpr hf).ne_zero hu hn (by rw [h, _root_.map_zero])
  have hgr := translate_growth hu hg
  let g := fun i : Cosets m => (⟨branch m f i, hgr i.out⁻¹⟩ : ↥growth)
  have hin : Function.Injective g := fun _ _ he => hd (congrArg Subtype.val he)
  let T := translates m f hgr
  have ht : Complete T f := complete_translates hi hgr
  have hc : T.card = Fintype.card (Cosets m) :=
    (Finset.card_image_of_injective Finset.univ hin).trans Finset.card_univ
  obtain ⟨p,hp,h₀,hp',ho,he⟩ := descent_aux ht hU (expansion_iff.mpr hf) hF
  refine ⟨p,hp,h₀,hp'.trans hc,?_,he⟩
  · intro z t
    rw [orbit_value ho]
    change ∏ x ∈ Finset.univ.image g, (t - x.val z) = _
    rw [Finset.prod_image hin.injOn] <;> rfl

end OrbitEquation

end Algebraic
end A1Orbit
end

/-!
# Formal splitting of the discriminant equation

Analytic identities can be tested in a Puiseux series field by clearing a
power of U. The series of U starts in degree m. At every branch, the
series of U·D starts in degree a² and has the predicted unit coefficient.
-/

noncomputable section
namespace KummerBranches

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open ModularForm EisensteinSeries Filter Topology Function
open scoped MatrixGroups Manifold PowerSeries Polynomial Polynomial.Bivariate

variable {m : ℕ} [NeZero m] {δ ε : ℤ⟦X⟧}

abbrev Cusps (m : ℕ) := SL(2, ℤ) ⧸ Gamma0 m

def baseSeries (m : ℕ) [NeZero m] (R : Type) [CommRing R] (δ ε : ℤ⟦X⟧) : R⟦X⟧ :=
  PowerSeries.expand m (NeZero.ne m) (PowerSeries.map (Int.castRingHom R) (δ * ε))

def sheet {R : Type} [CommRing R] (δ ε : ℤ⟦X⟧) (ζ ν : R) (x : Cusps m) :=
  branch δ ε ζ ν (equiv m x)

section Base

variable {R S : Type} [CommRing R] [CommRing S]

theorem map_base (π : R →+* S) :
    PowerSeries.map π (baseSeries m R δ ε) = baseSeries m S δ ε := by
  rw [baseSeries, PowerSeries.map_expand, baseSeries]
  exact congrArg (PowerSeries.expand m (NeZero.ne m) (R := S)) (map_integral π _)

theorem map_sheet (π : R →+* S) (ζ ν : R) (x : Cusps m) :
    PowerSeries.map π (sheet δ ε ζ ν x) = sheet δ ε (π ζ) (π ν) x :=
  map_branch π _ _ _ _ _

theorem Coefficients.sheet_injective [IsDomain R] (h : Coefficients δ ε) {ζ ν : R}
    (hζ : IsPrimitiveRoot ζ m) (hν : (m : R) * ν = 1) :
    Injective (sheet δ ε ζ ν (m := m)) :=
  (branch_injective h.zero h.one h.unit hζ hν).comp (equiv m).injective

theorem Coefficients.reduce_injective [IsDomain R] [IsDomain S] (h : Coefficients δ ε)
    (π : R →+* S) {ζ ν : R} (hζ : IsPrimitiveRoot ζ m) (hν : (m : R) * ν = 1) :
    Injective (fun x : Cusps m => PowerSeries.map π (sheet δ ε ζ ν x)) :=
  (residue_injective π h.zero h.one h.unit hζ hν).comp (equiv m).injective

variable (m R)

theorem Coefficients.base_factor (h : Coefficients δ ε) :
    ∃ u : R⟦X⟧, baseSeries m R δ ε = PowerSeries.X ^ m * u ∧
      PowerSeries.constantCoeff u = 1 := by
  obtain ⟨h₀,h₁⟩ := h.base_leading
  obtain ⟨L,hL⟩ := PowerSeries.X_dvd_iff.mpr h₀
  rw [hL, ← pow_one (PowerSeries.X : ℤ⟦X⟧), PowerSeries.coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₁
  refine ⟨PowerSeries.expand m (NeZero.ne m) (integralSeries R L), ?_, ?_⟩
  · rw [baseSeries, hL, map_mul, PowerSeries.map_X, map_mul, PowerSeries.expand_X] <;> rfl
  · rw [PowerSeries.constantCoeff_expand, constant_integral h₁]

theorem Coefficients.base_zero (h : Coefficients δ ε) :
    PowerSeries.constantCoeff (baseSeries m R δ ε) = 0 := by
  obtain ⟨u,hu,_⟩ := h.base_factor m R
  rw [hu, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne m), zero_mul]

theorem Coefficients.base_ne [IsDomain R] (h : Coefficients δ ε) :
    baseSeries m R δ ε ≠ 0 := by
  obtain ⟨u,hu,h₀⟩ := h.base_factor m R
  rw [hu]
  apply mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
  intro he
  rw [he, map_zero] at h₀
  exact zero_ne_one h₀

end Base

section WidthAlgebra

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

private lemma Width.add (hf : Width m f F) (hg : Width m g G) : Width m (f + g) (F + G) := by
  filter_upwards [hf,hg] with z h k
  unfold Sums at h k
  simpa only [Sums, map_add, add_mul, Pi.add_apply] using h.add k

private lemma Width.mul (hf : Width m f F) (hg : Width m g G) : Width m (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

private lemma Width.pow (hf : Width m f F) (n : ℕ) : Width m (f ^ n) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

private lemma Width.constant (c : ℂ) :
    Width m (fun _ => c) (PowerSeries.C c) := Eventually.of_forall fun _ => sums_C _ _

theorem Coefficients.base_width (h : Coefficients δ ε) : Width m J⁻¹ (baseSeries m ℂ δ ε) := by
  filter_upwards [h.base_expansion] with z hz
  rw [baseSeries, sums_expand, ← pow_qParam]
  exact hz

end WidthAlgebra

section Identities

variable {K : Type} [Field K] {ι : K →+* ℂ} {U : K⟦X⟧}

abbrev Frac (K : Type) [Field K] := FractionRing K⟦X⟧

abbrev inc (K : Type) [Field K] := algebraMap K⟦X⟧ (Frac K)

def atBase (U : K⟦X⟧) : K[X] →+* Frac K :=
  (Polynomial.aeval (R := K) (inc K U)⁻¹).toRingHom

private lemma inc_ne {A : K⟦X⟧} (ha : A ≠ 0) : inc K A ≠ 0 :=
  fun h => ha (IsFractionRing.injective K⟦X⟧ (Frac K) (h.trans (map_zero (inc K)).symm))

/-- Multiplication by matching powers of 1/J and U removes the denominators
in both the analytic and formal expressions. -/
private def Tracks (m : ℕ) (ι : K →+* ℂ) (U : K⟦X⟧) (f : ℍ → ℂ) (x : Frac K) : Prop :=
  ∃ (n : ℕ) (A : K⟦X⟧), Width m (f * J⁻¹ ^ n) (PowerSeries.map ι A) ∧
    x * inc K U ^ n = inc K A

variable {f g : ℍ → ℂ} {x y : Frac K}

private lemma Tracks.mul (hf : Tracks m ι U f x) (hg : Tracks m ι U g y) :
    Tracks m ι U (f * g) (x * y) := by
  obtain ⟨n,A,h₁,h₂⟩ := hf
  obtain ⟨k,B,h₃,h₄⟩ := hg
  refine ⟨n+k, A*B, ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm, map_mul]
    exact h₁.mul h₃
  · rw [pow_add, mul_mul_mul_comm, map_mul, h₂, h₄]

private lemma Tracks.add (hf : Tracks m ι U f x) (hg : Tracks m ι U g y)
    (hU : Width m J⁻¹ (PowerSeries.map ι U)) : Tracks m ι U (f + g) (x + y) := by
  obtain ⟨n,A,h₁,h₂⟩ := hf
  obtain ⟨k,B,h₃,h₄⟩ := hg
  refine ⟨n+k, A * U^k + B * U^n, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, pow_add, ← mul_assoc,
      mul_comm (J⁻¹ ^ n) (J⁻¹ ^ k), ← mul_assoc]
    exact (h₁.mul (hU.pow k)).add (h₃.mul (hU.pow n))
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, pow_add, ← mul_assoc,
      h₂, mul_comm (inc K U ^ n) (inc K U ^ k), ← mul_assoc, h₄]

private lemma Tracks.pow (hf : Tracks m ι U f x) (k : ℕ) :
    Tracks m ι U (f ^ k) (x ^ k) := by
  induction k with
  | zero =>
    refine ⟨0,1,?_,?_⟩
    · simp only [pow_zero, map_one, mul_one]
      exact Eventually.of_forall fun _ => sums_one _
    · simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

private lemma Tracks.zero (hf : Tracks m ι U f x) (hu : U ≠ 0) (h : f = 0) : x = 0 := by
  obtain ⟨n,A,h₁,h₂⟩ := hf
  rw [h, zero_mul] at h₁
  have hz : Width m 0 0 := Eventually.of_forall fun _ => by simp [Sums]
  have he : A = 0 := PowerSeries.map_injective ι ι.injective
    ((h₁.unique hz).trans (map_zero _).symm)
  rw [he, map_zero] at h₂
  exact (mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ (inc_ne hu))

private lemma track_C (c : K) :
    Tracks m ι U (fun _ => ι c) (algebraMap K (Frac K) c) := by
  refine ⟨0,PowerSeries.C c,?_,?_⟩
  · rw [pow_zero, mul_one, PowerSeries.map_C]
    exact Width.constant _
  · rw [pow_zero, mul_one]
    exact IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K) _

private lemma track_J (hu : U ≠ 0) : Tracks m ι U J (inc K U)⁻¹ := by
  refine ⟨1,1,?_,?_⟩
  · rw [pow_one, map_one]
    filter_upwards [e_limit.eventually (eventually_ne_nhds one_ne_zero)] with z hz
    have hj : J z ≠ 0 := div_ne_zero (pow_ne_zero _ hz) (discriminant_ne_zero z)
    rw [Pi.mul_apply, Pi.inv_apply, mul_inv_cancel₀ hj]
    exact sums_one _
  · rw [pow_one, map_one, inv_mul_cancel₀ (inc_ne hu)]

private lemma evalRing_apply {A B D : Type*} [CommSemiring A] [Semiring B] [Semiring D]
    [Algebra A B] [Algebra A D] (f : B →ₐ[A] D) (b : B) : f.toRingHom b = f b := rfl

private lemma track_poly (hu : U ≠ 0) (hU : Width m J⁻¹ (PowerSeries.map ι U)) (p : K[X]) :
    Tracks m ι U (fun z => (p.map ι).eval (J z)) (atBase U p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, map_add]
    exact hp.add hq hU
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, atBase,
      evalRing_apply, Polynomial.aeval_monomial]
    exact (track_C (m := m) (ι := ι) (U := U) c).mul ((track_J (m := m) (ι := ι) hu).pow n)

private lemma Tracks.bipoly (hf : Tracks m ι U f x) (hu : U ≠ 0)
    (hU : Width m J⁻¹ (PowerSeries.map ι U)) (p : K[X][Y]) :
    Tracks m ι U (fun z => (p.map (Polynomial.mapRingHom ι)).evalEval (J z) (f z))
      ((p.map (atBase U)).eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [← Polynomial.map_evalRingHom_eval, Polynomial.map_add,
      Polynomial.eval_add] at hp hq ⊢
    exact hp.add hq hU
  | monomial n a =>
    simp only [← Polynomial.map_evalRingHom_eval, Polynomial.map_monomial,
      Polynomial.eval_monomial, Polynomial.coe_mapRingHom]
    exact (track_poly hu hU a).mul (hf.pow n)

private lemma Coefficients.track_sheet (h : Coefficients δ ε) {ζ : K}
    (hζ : ι ζ = phase m) (x : Cusps m) :
    Tracks m ι (baseSeries m K δ ε) (fun z => D m (x.out⁻¹ • z))
      (inc K (sheet δ ε ζ (m : K)⁻¹ x) / inc K (baseSeries m K δ ε)) := by
  refine ⟨1,sheet δ ε ζ (m : K)⁻¹ x,?_,?_⟩
  · rw [pow_one]
    have he : (fun z : ℍ => D m (x.out⁻¹ • z)) * J⁻¹ = (fun z => Z m (x.out⁻¹ • z)) := by
      funext z
      rw [Pi.mul_apply, Pi.inv_apply, Z, J_move, div_eq_mul_inv]
    rw [he]
    exact h.branch_over ι hζ x
  · rw [pow_one, div_mul_cancel₀ _ (inc_ne (h.base_ne m K))]

variable [Fintype (Cusps m)] {p : K[X][Y]}

/-- Analytic product identity for the discriminant quotient. -/
def Orbit (m : ℕ) [NeZero m] [Fintype (Cusps m)] (ι : K →+* ℂ) (p : K[X][Y]) : Prop :=
  ∀ (z : ℍ) (t : ℂ), (p.map (Polynomial.mapRingHom ι)).evalEval (J z) t =
    ∏ x : Cusps m, (t - D m (x.out⁻¹ • z))

theorem Coefficients.at_sheet (h : Coefficients δ ε) {ζ : K}
    (hζ : ι ζ = phase m) (hp : Orbit m ι p) (x : Cusps m) :
    ((p.map (atBase (baseSeries m K δ ε))).scaleRoots (inc K (baseSeries m K δ ε))).eval
      (inc K (sheet δ ε ζ (m : K)⁻¹ x)) = 0 := by
  let U := baseSeries m K δ ε
  let y := inc K (sheet δ ε ζ (m : K)⁻¹ x)
  have hu : U ≠ 0 := h.base_ne m K
  have hU : Width m J⁻¹ (PowerSeries.map ι U) := by
    unfold U
    rw [map_base]
    exact h.base_width
  have he : (p.map (atBase U)).eval (y / inc K U) = 0 := by
    refine ((h.track_sheet hζ x).bipoly hu hU p).zero hu ?_
    funext z
    rw [hp]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
  change ((p.map (atBase U)).scaleRoots (inc K U)).eval y = 0
  have hy : inc K U * (y / inc K U) = y := by
    rw [mul_comm, div_mul_cancel₀ _ (inc_ne hu)]
  simpa only [hy, he, mul_zero] using
    Polynomial.scaleRoots_eval_mul (p.map (atBase U)) (y / inc K U) (inc K U)

private lemma split_monic {I : Type} [Fintype I] {q : K[X]} (hq : q.Monic)
    (hd : q.natDegree = Fintype.card I) {r : I → K} (hinj : Injective r)
    (hr : ∀ i, q.eval (r i) = 0) :
    q = ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
  classical
  let S := Finset.univ.image r
  have hs : ∀ t ∈ S, q.eval t = 0 := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hr i
  have hc : S.card = q.natDegree :=
    (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_univ.trans hd.symm)
  have he := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hs hc.ge hq.ne_zero
  have hu : q.roots.card = q.natDegree := by rw [he]; exact hc
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq hu
  rw [he] at h
  have hp : q = ∏ x ∈ S, (Polynomial.X - Polynomial.C x) := h.symm
  rw [hp]
  exact Finset.prod_image hinj.injOn

private lemma cast_invertible (ι : K →+* ℂ) : (m : K) ≠ 0 := by
  intro h
  have he := congrArg ι h
  rw [map_natCast, map_zero] at he
  exact (Nat.cast_ne_zero.mpr (NeZero.ne m)) he

theorem Coefficients.split (h : Coefficients δ ε) {ζ : K} (hζ : ι ζ = phase m)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m)) :
    (p.map (atBase (baseSeries m K δ ε))).scaleRoots (inc K (baseSeries m K δ ε)) =
      ∏ x : Cusps m, (Polynomial.X - Polynomial.C (inc K (sheet δ ε ζ (m : K)⁻¹ x))) := by
  have hz : IsPrimitiveRoot ζ m := by
    apply IsPrimitiveRoot.of_map_of_injective _ ι.injective
    rw [hζ]
    exact primitive_phase m
  have hi := h.sheet_injective hz (mul_inv_cancel₀ (cast_invertible ι))
  refine split_monic ?_ ?_ ((IsFractionRing.injective K⟦X⟧ (Frac K)).comp hi) (h.at_sheet hζ hp)
  · exact (Polynomial.monic_scaleRoots_iff _).mpr (hm.map _)
  · rw [Polynomial.natDegree_scaleRoots, hm.natDegree_map, hd]

theorem Coefficients.primitive (h : Coefficients δ ε) (ι : K →+* ℂ) :
    ∃ (F : ℤ⟦X⟧) (p : K[X][Y]),
      AtInfinity (D m) (PowerSeries.map (Int.castRingHom ℂ) F) ∧
      p.Monic ∧ p.coeff 0 ≠ 0 ∧ p.natDegree = Fintype.card (Cusps m) ∧ Orbit m ι p ∧
      p.aevalAeval (inc K (PowerSeries.map (Int.castRingHom K) (δ * ε)))⁻¹
        (inc K (PowerSeries.map (Int.castRingHom K) F)) = 0 := by
  obtain ⟨F,hF⟩ := D_expansion m
  have hn : D m ≠ 0 := fun e => D_nonzero m UpperHalfPlane.I (congrFun e _)
  have hU : PowerSeries.map ι (integralSeries K (δ * ε)) * qExpansion 1 E₄ ^ 3 =
      qExpansion 1 discriminant := by
    rw [map_integral]
    exact h.base
  have hD : KummerBranches.AtInfinity (D m) (PowerSeries.map ι (integralSeries K F)) := by
    rw [map_integral]
    exact hF
  obtain ⟨q,hq,h₀,hd,he,hr⟩ := A1Orbit.primitive_orbit m ι _ _ _ hU hn hD
    (D_holo m) (D_invariant m) (D_growth m) (D_injective m)
  exact ⟨F,q,hF,hq,h₀,hd,he,hr⟩

end Identities

section Rotation

variable {R : Type} [CommRing R] {I : Type} [Fintype I] {m : ℕ} [NeZero m]

theorem fixed_expand (U : R⟦X⟧) (ζ : R) (hζ : ζ ^ m = 1) :
    PowerSeries.rescale ζ (PowerSeries.expand m (NeZero.ne m) U) =
      PowerSeries.expand m (NeZero.ne m) U := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  by_cases hn : m ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [pow_mul, hζ, one_pow, one_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, mul_zero]

private lemma rescale_constant (ζ c : R) :
    PowerSeries.rescale ζ (algebraMap R R⟦X⟧ c) = algebraMap R R⟦X⟧ c := by
  rw [PowerSeries.algebraMap_apply]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

private lemma rescale_eval (U : R⟦X⟧) (ζ : R) (hζ : ζ ^ m = 1) (p : R[X]) :
    PowerSeries.rescale ζ (Polynomial.aeval (PowerSeries.expand m (NeZero.ne m) U) p) =
      Polynomial.aeval (PowerSeries.expand m (NeZero.ne m) U) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, fixed_expand U ζ hζ, rescale_constant]

theorem rotation [IsDomain R] (U : R⟦X⟧) (F : I → R⟦X⟧) (hF : Function.Injective F)
    (P : R[X][Y])
    (hp : P.map (Polynomial.aeval (R := R) (PowerSeries.expand m (NeZero.ne m) U)).toRingHom =
      ∏ i, (Polynomial.X - Polynomial.C (F i)))
    (ζ : R) (hζ : ζ ^ m = 1) :
    ∃ τ : Equiv.Perm I, ∀ i, PowerSeries.rescale ζ (F i) = F (τ i) := by
  let f := (Polynomial.aeval (R := R) (PowerSeries.expand m (NeZero.ne m) U)).toRingHom
  have hm : (P.map f).map (PowerSeries.rescale ζ) = P.map f := by
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_map]
    exact rescale_eval U ζ hζ _
  have he : P.map f = ∏ i, (Polynomial.X - Polynomial.C (PowerSeries.rescale ζ (F i))) := by
    rw [← hm, show P.map f = _ from hp]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hx (i : I) : ∃ j : I, PowerSeries.rescale ζ (F i) = F j := by
    let y := PowerSeries.rescale ζ (F i)
    have hy : (P.map f).eval y = 0 := by
      rw [he, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    rw [show P.map f = _ from hp, Polynomial.eval_prod] at hy
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hy
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj
    exact ⟨j,sub_eq_zero.mp hj⟩
  choose t ht using hx
  have hn : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne m)] at hζ
    exact zero_ne_one hζ
  have hi : Function.Injective t := by
    intro i j e
    have h := (ht i).trans ((congrArg F e).trans (ht j).symm)
    apply hF
    apply PowerSeries.ext
    intro n
    have h' := congrArg (PowerSeries.coeff (R := R) n) h
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale] at h'
    exact mul_left_cancel₀ (pow_ne_zero n hn) h'
  exact ⟨Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩), ht⟩

end Rotation

/-!
# A monic equation over the coefficient ring

Each coefficient of the scaled equation is a Laurent polynomial in U.
Its evaluation is a power series, so there is no negative exponent.
Since U starts with T^m, the polynomial coefficients descend to every
domain containing the branch coefficients. This applies in particular
to each valuation ring away from m.
-/

section Regular

variable {R K : Type} [CommRing R] [Field K] {U targetSeries : R⟦X⟧}

private lemma constant_poly (hU : PowerSeries.constantCoeff U = 0) (p : R[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval U p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, PowerSeries.algebraMap_apply,
      PowerSeries.constantCoeff_C, Polynomial.coeff_monomial]
    cases n <;> simp

private lemma inc_aeval (T : K⟦X⟧) (p : K[X]) :
    inc K (Polynomial.aeval T p) = Polynomial.aeval (inc K T) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
      IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K) c]

private lemma inc_reflect {T : K⟦X⟧} (ht : T ≠ 0) (p : K[X]) (n : ℕ)
    (hn : p.natDegree ≤ n) :
    inc K (Polynomial.aeval T (p.reflect n)) = atBase T p * inc K T ^ n := by
  letI : Invertible (inc K T)⁻¹ := invertibleOfNonzero (inv_ne_zero (inc_ne ht))
  have h := Polynomial.eval₂_reflect_mul_pow (algebraMap K (Frac K)) (inc K T)⁻¹ n p hn
  rw [invOf_eq_inv, inv_inv, inv_pow] at h
  rw [inc_aeval]
  change Polynomial.aeval (inc K T) (p.reflect n) =
    Polynomial.aeval (inc K T)⁻¹ p * inc K T ^ n
  rw [Polynomial.aeval_def, Polynomial.aeval_def, ← h, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (inc_ne ht)), mul_one]

private lemma inc_reverse {T : K⟦X⟧} (ht : T ≠ 0) (p : K[X]) :
    inc K (Polynomial.aeval T p.reverse) = atBase T p * inc K T ^ p.natDegree := by
  exact inc_reflect ht p p.natDegree le_rfl

private lemma coefficient_bound {T B : K⟦X⟧}
    (ht : T ≠ 0) (h₀ : PowerSeries.constantCoeff T = 0) (k : ℕ) (p : K[X])
    (he : inc K B = atBase T p * inc K T ^ k) : p.natDegree ≤ k := by
  by_cases hp : p = 0
  · simp [hp]
  by_contra! hk
  have h : Polynomial.aeval T p.reverse = B * T ^ (p.natDegree - k) := by
    apply IsFractionRing.injective K⟦X⟧ (Frac K)
    change inc K _ = inc K _
    rw [inc_reverse ht, map_mul, map_pow, he, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hk.le]
  have hc := constant_poly h₀ p.reverse
  rw [h, map_mul, map_pow, h₀, zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero,
    Polynomial.coeff_zero_reverse] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp) hc.symm

private lemma clear_laurent {T B : K⟦X⟧}
    (ht : T ≠ 0) (h₀ : PowerSeries.constantCoeff T = 0) (k : ℕ) (p : K[X])
    (he : inc K B = atBase T p * inc K T ^ k) :
    ∃ q : K[X], B = Polynomial.aeval T q := by
  refine ⟨p.reflect k,?_⟩
  apply IsFractionRing.injective K⟦X⟧ (Frac K)
  exact he.trans (inc_reflect ht p k (coefficient_bound ht h₀ k p he)).symm

private lemma descend_multiple (σ : R →+* K) (hσ : Function.Injective σ)
    (hu : U ≠ 0) (hU : ∃ u, U = PowerSeries.X ^ m * u ∧ PowerSeries.constantCoeff u = 1)
    {Z : K⟦X⟧} (he : PowerSeries.map σ targetSeries = Z * PowerSeries.map σ U) :
    ∃ y : R⟦X⟧, targetSeries = y * U ∧ PowerSeries.map σ y = Z := by
  obtain ⟨u,hu',hu₀⟩ := hU
  have hv : (PowerSeries.X : K⟦X⟧) ^ m ∣ PowerSeries.map σ targetSeries := by
    rw [he, hu', map_mul, map_pow, PowerSeries.map_X]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h : (PowerSeries.X : R⟦X⟧) ^ m ∣ targetSeries := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    have he' := PowerSeries.X_pow_dvd_iff.mp hv n hn
    rw [PowerSeries.coeff_map] at he'
    exact hσ (he'.trans (map_zero _).symm)
  obtain ⟨y,hy⟩ := h
  obtain ⟨v,hv⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff u) by rw [hu₀]; exact isUnit_one)).exists_right_inv
  have h' : targetSeries = y * v * U := by
    rw [hy,hu']
    calc
      _ = PowerSeries.X ^ m * y * (u * v) := by rw [hv,mul_one]
      _ = _ := by ring
  refine ⟨y*v, h', ?_⟩
  have hn : PowerSeries.map σ U ≠ 0 :=
    fun e => hu (PowerSeries.map_injective σ hσ (e.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  rw [← map_mul, ← h', he]

private lemma descend_polynomial (σ : R →+* K) (hσ : Function.Injective σ)
    (hu : U ≠ 0) (h₀ : PowerSeries.constantCoeff U = 0)
    (hU : ∃ u, U = PowerSeries.X ^ m * u ∧ PowerSeries.constantCoeff u = 1)
    (p : K[X]) (he : PowerSeries.map σ targetSeries = Polynomial.aeval (PowerSeries.map σ U) p) :
    ∃ q : R[X], Polynomial.aeval U q = targetSeries := by
  have hπ : PowerSeries.constantCoeff (PowerSeries.map σ U) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
  induction p using Polynomial.recOnHorner generalizing targetSeries with
  | M0 =>
    refine ⟨0, ?_⟩
    apply PowerSeries.map_injective σ hσ
    rw [he, map_zero, map_zero, map_zero]
  | MC p c hp _ ih =>
    let a := PowerSeries.constantCoeff targetSeries
    have ha : σ a = c := by
      have hh := congrArg PowerSeries.constantCoeff he
      rw [constant_poly hπ, Polynomial.coeff_add, hp, zero_add, Polynomial.coeff_C_zero,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
      exact hh
    have hh : PowerSeries.map σ (targetSeries - PowerSeries.C a) =
        Polynomial.aeval (PowerSeries.map σ U) p := by
      rw [map_sub, he, map_add, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
        PowerSeries.map_C, ha, show algebraMap K K c = c from rfl, add_sub_cancel_right]
    obtain ⟨q,hq⟩ := ih hh
    refine ⟨q + Polynomial.C a, ?_⟩
    rw [map_add, Polynomial.aeval_C, PowerSeries.algebraMap_apply, hq, show algebraMap R R a = a from rfl, sub_add_cancel]
  | MX p _ ih =>
    rw [map_mul, Polynomial.aeval_X] at he
    obtain ⟨y,hy,hy'⟩ := descend_multiple σ hσ hu hU he
    obtain ⟨q,hq⟩ := ih hy'
    refine ⟨q * Polynomial.X, ?_⟩
    rw [map_mul, Polynomial.aeval_X, hq, hy]

end Regular

section Equation

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Fintype (Cusps m)]
variable {ι : K →+* ℂ} {ζ ν : R} {p : K[X][Y]}

def sheetPolynomial (m : ℕ) [NeZero m] [Fintype (Cusps m)]
    (δ ε : ℤ⟦X⟧) (ζ ν : R) : Polynomial R⟦X⟧ :=
  ∏ x : Cusps m, (Polynomial.X - Polynomial.C (sheet δ ε ζ ν x))

theorem sheet_monic : (sheetPolynomial m δ ε ζ ν).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem sheet_degree :
    (sheetPolynomial m δ ε ζ ν).natDegree = Fintype.card (Cusps m) := by
  rw [sheetPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]

theorem Coefficients.map_sheet_polynomial (h : Coefficients δ ε) (σ : R →+* K)
    (hζ : ι (σ ζ) = phase m) (hν : (m : R) * ν = 1)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m)) :
    (sheetPolynomial m δ ε ζ ν).map ((inc K).comp (PowerSeries.map σ)) =
      (p.map (atBase (baseSeries m K δ ε))).scaleRoots (inc K (baseSeries m K δ ε)) := by
  have he : σ ν = (m : K)⁻¹ := by
    apply mul_left_cancel₀ (cast_invertible (m := m) ι)
    rw [mul_inv_cancel₀ (cast_invertible ι)]
    simpa only [map_mul, map_natCast, map_one] using congrArg σ hν
  rw [h.split hζ hp hm hd]
  simp only [sheetPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, RingHom.comp_apply, map_sheet, he]

theorem Coefficients.descend (h : Coefficients δ ε) (σ : R →+* K)
    (hσ : Function.Injective σ) (hζ : ι (σ ζ) = phase m) (hν : (m : R) * ν = 1)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m)) :
    ∃ P : R[X][Y], P.Monic ∧ P.natDegree = Fintype.card (Cusps m) ∧
      P.map (Polynomial.aeval (R := R) (baseSeries m R δ ε)).toRingHom =
        sheetPolynomial m δ ε ζ ν := by
  let B := sheetPolynomial m δ ε ζ ν
  let φ := (Polynomial.aeval (R := R) (baseSeries m R δ ε)).toRingHom
  have hl : B ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    have he := congrArg (fun q : Polynomial (Frac K) => q.coeff j)
      (h.map_sheet_polynomial σ hζ hν hp hm hd)
    change (B.map ((inc K).comp (PowerSeries.map σ))).coeff j =
      ((p.map (atBase (baseSeries m K δ ε))).scaleRoots (inc K (baseSeries m K δ ε))).coeff j at he
    rw [Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coeff_scaleRoots,
      Polynomial.coeff_map, hm.natDegree_map] at he
    obtain ⟨q,hq⟩ := clear_laurent (h.base_ne m K) (h.base_zero m K) _ _ he
    have hq' : PowerSeries.map σ (B.coeff j) =
        Polynomial.aeval (PowerSeries.map σ (baseSeries m R δ ε)) q := by
      rwa [map_base]
    exact descend_polynomial σ hσ (h.base_ne m R) (h.base_zero m R) (h.base_factor m R) q hq'
  obtain ⟨P,hP,hdeg,hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl sheet_monic
  exact ⟨P,hmon,hdeg.trans sheet_degree,hP⟩

variable {S : Type} [CommRing S]

private lemma map_aeval (π : R →+* S) (T : R⟦X⟧) (q : R[X]) :
    PowerSeries.map π (Polynomial.aeval T q) =
      Polynomial.aeval (PowerSeries.map π T) (q.map π) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      map_mul, map_pow, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      PowerSeries.map_C]
    rfl

end Equation

section Reflection

variable {K R : Type} [Field K] [CommRing R] [IsDomain R]

/-- A nonzero series vanishing at the origin is transcendental over the constants. -/
theorem parameter_injective {T : R⟦X⟧} (ht : T ≠ 0)
    (h₀ : PowerSeries.constantCoeff T = 0) :
    Function.Injective (Polynomial.aeval (R := R) T) := by
  have hk (q : R[X]) (hq : Polynomial.aeval T q = 0) : q = 0 := by
    induction q using Polynomial.recOnHorner with
    | M0 => rfl
    | MC p c hp hc _ =>
      have he := constant_poly h₀ (p + Polynomial.C c)
      rw [hq, map_zero, Polynomial.coeff_add, hp, zero_add, Polynomial.coeff_C_zero] at he
      exact (hc he.symm).elim
    | MX p _ ih =>
      rw [map_mul, Polynomial.aeval_X] at hq
      rw [ih ((mul_eq_zero.mp hq).resolve_right ht), zero_mul]
  intro p q e
  exact sub_eq_zero.mp (hk (p-q) (by rw [map_sub, e, sub_self]))

variable [Fintype (Cusps m)] {ι : K →+* ℂ} {ζ ν : R} {p : K[X][Y]} {P : R[X][Y]}

theorem Coefficients.reflect (h : Coefficients δ ε) (σ : R →+* K)
    (hζ : ι (σ ζ) = phase m) (hν : (m : R) * ν = 1)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m))
    (hP : P.map (Polynomial.aeval (R := R) (baseSeries m R δ ε)).toRingHom =
      sheetPolynomial m δ ε ζ ν) (i : ℕ) :
    (p.coeff i).natDegree ≤ p.natDegree - i ∧
      (P.coeff i).map σ = (p.coeff i).reflect (p.natDegree-i) := by
  have he := congrArg (fun q : Polynomial (Frac K) => q.coeff i)
    (h.map_sheet_polynomial σ hζ hν hp hm hd)
  rw [Polynomial.coeff_map, RingHom.comp_apply, Polynomial.coeff_scaleRoots,
    Polynomial.coeff_map, hm.natDegree_map] at he
  have hi := coefficient_bound (h.base_ne m K) (h.base_zero m K) _ _ he
  refine ⟨hi, ?_⟩
  apply parameter_injective (h.base_ne m K) (h.base_zero m K)
  apply IsFractionRing.injective K⟦X⟧ (Frac K)
  change inc K _ = inc K _
  rw [inc_reflect (h.base_ne m K) _ _ hi, ← he, ← hP, Polynomial.coeff_map,
    evalRing_apply, map_aeval, map_base]

theorem Coefficients.chart_coefficients (h : Coefficients δ ε) (σ : R →+* K)
    (hζ : ι (σ ζ) = phase m) (hν : (m : R) * ν = 1)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m))
    (hP : P.map (Polynomial.aeval (R := R) (baseSeries m R δ ε)).toRingHom =
      sheetPolynomial m δ ε ζ ν) :
    (∀ i, (p.coeff i).natDegree ≤ p.natDegree - i) ∧
    (∀ i j, σ ((P.coeff i).coeff j) =
      if j ≤ p.natDegree - i then (p.coeff i).coeff (p.natDegree - i - j) else 0) ∧
    (∀ i j, ∃ c : R, σ c = (p.coeff i).coeff j) := by
  have hr := h.reflect σ hζ hν hp hm hd hP
  refine ⟨fun i => (hr i).1, ?_, ?_⟩
  · intro i j
    rw [← Polynomial.coeff_map, (hr i).2, Polynomial.coeff_reflect]
    by_cases hj : j ≤ p.natDegree - i
    · rw [if_pos hj, Polynomial.revAt_le hj]
    · rw [if_neg hj, Polynomial.revAt_eq_self_of_lt (lt_of_not_ge hj),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hr i).1.trans_lt (lt_of_not_ge hj))]
  · intro i j
    refine ⟨(P.coeff i).coeff (Polynomial.revAt (p.natDegree-i) j), ?_⟩
    rw [← Polynomial.coeff_map, (hr i).2, Polynomial.coeff_reflect, Polynomial.revAt_invol]

theorem Coefficients.original_over_ring (h : Coefficients δ ε) (σ : R →+* K)
    (hσ : Function.Injective σ) (hζ : ι (σ ζ) = phase m) (hν : (m : R) * ν = 1)
    (hp : Orbit m ι p) (hm : p.Monic) (hd : p.natDegree = Fintype.card (Cusps m)) :
    ∃ q : R[X][Y], q.map (Polynomial.mapRingHom σ) = p ∧ q.Monic ∧
      q.natDegree = p.natDegree ∧ ∀ i, (q.coeff i).natDegree ≤ q.natDegree - i := by
  obtain ⟨P,_,_,hP⟩ := h.descend σ hσ hζ hν hp hm hd
  obtain ⟨hle,_,hcoeff⟩ := h.chart_coefficients σ hζ hν hp hm hd hP
  have hl : p ∈ Polynomial.lifts (Polynomial.mapRingHom σ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact (Polynomial.mem_lifts _).mp
      ((Polynomial.lifts_iff_coeff_lifts (f := σ) (p.coeff i)).mpr (hcoeff i))
  obtain ⟨q,hq,hdeg,hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨q,hq,hmon,hdeg,?_⟩
  intro i
  have he := hle i
  rw [← hq, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.natDegree_map_eq_of_injective hσ, hmon.natDegree_map] at he
  exact he

end Reflection

section Local

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The valuation ring at a finite prime of K. -/
abbrev LocalRingAt (Q : Ideal (𝓞 K)) [Q.IsPrime] := Localization.AtPrime Q

variable (Q : Ideal (𝓞 K)) [Q.IsPrime]

theorem local_maps (hQ : Q ≠ ⊥) :
    ∃ (σ : LocalRingAt Q →+* K) (π : LocalRingAt Q →+* (𝓞 K ⧸ Q)),
      Function.Injective σ ∧ Function.Surjective π ∧
      (∀ a : 𝓞 K, σ (algebraMap (𝓞 K) (LocalRingAt Q) a) = a) ∧
      ∀ a : 𝓞 K, π (algebraMap (𝓞 K) (LocalRingAt Q) a) = Ideal.Quotient.mk Q a := by
  have hi : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have hs : ∀ y : Q.primeCompl, IsUnit (algebraMap (𝓞 K) K y.val) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro e
    have h := hi (e.trans (map_zero _).symm)
    exact y.property (h.symm ▸ Q.zero_mem)
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  have ht : ∀ y : Q.primeCompl, IsUnit (Ideal.Quotient.mk Q y.val) := by
    let _ := Ideal.Quotient.field Q
    intro y
    exact isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr y.property)
  let σ : LocalRingAt Q →+* K := IsLocalization.lift hs
  let π : LocalRingAt Q →+* (𝓞 K ⧸ Q) := IsLocalization.lift ht
  refine ⟨σ,π,?_,?_,fun a => IsLocalization.lift_eq hs a,fun a => IsLocalization.lift_eq ht a⟩
  · apply (IsLocalization.lift_injective_iff hs).mpr
    intro x y
    rw [(IsLocalization.injective (LocalRingAt Q) Q.primeCompl_le_nonZeroDivisors).eq_iff,
      hi.eq_iff]
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap (𝓞 K) (LocalRingAt Q) x, IsLocalization.lift_eq ht x⟩

/-- Integral cusp data compatible with the original and reduced equations. -/
structure LocalChart (m : ℕ) [NeZero m] [Fintype (Cusps m)] (ι : K →+* ℂ)
    (δ ε : ℤ⟦X⟧) where
  dvr : IsDiscreteValuationRing (LocalRingAt Q)
  embedding : LocalRingAt Q →+* K
  residue : LocalRingAt Q →+* (𝓞 K ⧸ Q)
  inj : Function.Injective embedding
  surj : Function.Surjective residue
  int_embedding : ∀ a : 𝓞 K, embedding (algebraMap (𝓞 K) (LocalRingAt Q) a) = a
  root : LocalRingAt Q
  invLevel : LocalRingAt Q
  prim : IsPrimitiveRoot root m
  prim_residue : IsPrimitiveRoot (residue root) m
  level_unit : (m : LocalRingAt Q) * invLevel = 1
  series : ℤ⟦X⟧
  series_exp : AtInfinity (D m) (PowerSeries.map (Int.castRingHom ℂ) series)
  original : Polynomial (Polynomial (LocalRingAt Q))
  transformed : Polynomial (Polynomial (LocalRingAt Q))
  monic : original.Monic
  degree : original.natDegree = Fintype.card (Cusps m)
  bound : ∀ i, (original.coeff i).natDegree ≤ original.natDegree - i
  analytic : Orbit m ι (original.map (Polynomial.mapRingHom embedding))
  annihilates : (original.map (Polynomial.mapRingHom embedding)).aevalAeval
    (inc K (PowerSeries.map (Int.castRingHom K) (δ * ε)))⁻¹
    (inc K (PowerSeries.map (Int.castRingHom K) series)) = 0
  regular_monic : transformed.Monic
  regular_degree : transformed.natDegree = Fintype.card (Cusps m)
  reflection : ∀ i, transformed.coeff i =
    (original.coeff i).reflect (original.natDegree - i)
  splits : transformed.map (Polynomial.aeval (R := LocalRingAt Q)
      (baseSeries m (LocalRingAt Q) δ ε)).toRingHom =
    sheetPolynomial m δ ε root invLevel
  separated : Function.Injective
    (fun x : Cusps m => PowerSeries.map residue (sheet δ ε root invLevel x))

private lemma local_level (hm : (m : 𝓞 K ⧸ Q) ≠ 0) :
    ∃ v : LocalRingAt Q, (m : LocalRingAt Q) * v = 1 := by
  have h : (m : 𝓞 K) ∈ Q.primeCompl := by
    intro he
    exact hm (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr he :
      Ideal.Quotient.mk Q (m : 𝓞 K) = 0))
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (LocalRingAt Q) Q (m : 𝓞 K)).mpr h
  rw [map_natCast] at hu
  exact hu.exists_right_inv

variable [Fintype (Cusps m)]

set_option maxHeartbeats 1600000 in
theorem Coefficients.good_chart (h : Coefficients δ ε) (hQ : Q ≠ ⊥)
    (ι : K →+* ℂ) {«η» : K} (hη : IsPrimitiveRoot «η» m) (hm : (m : 𝓞 K ⧸ Q) ≠ 0) :
    Nonempty (LocalChart Q m ι δ ε) := by
  obtain ⟨ζ,hζ,hι⟩ := choose_phase m ι hη
  obtain ⟨σ,π,hσ,hπ,hσ₀,_⟩ := local_maps Q hQ
  let z := algebraMap (𝓞 K) (LocalRingAt Q) hζ.toInteger
  have hz : σ z = ζ := hσ₀ hζ.toInteger
  have hp : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (by rw [hz]; exact hζ) hσ
  have hr : IsPrimitiveRoot (π z) m := primitive_specialises π hp hm
  have he : ι (σ z) = phase m := by rw [hz,hι]
  obtain ⟨v,hv⟩ := local_level Q hm
  obtain ⟨F,p,hF,hpmon,_,hd,horb,hann⟩ := h.primitive (m := m) ι
  obtain ⟨q,hq,hmon,hdeg,hb⟩ := h.original_over_ring σ hσ he hv horb hpmon hd
  obtain ⟨P,hPmon,hPdeg,hP⟩ := h.descend σ hσ he hv horb hpmon hd
  have href (i : ℕ) : P.coeff i = (q.coeff i).reflect (q.natDegree-i) := by
    have hqi : (q.coeff i).map σ = p.coeff i := by
      rw [← hq, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    apply Polynomial.map_injective σ hσ
    rw [(h.reflect σ he hv horb hpmon hd hP i).2, ← Polynomial.reflect_map, hqi, hdeg]
  refine ⟨{
    dvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hQ _
    embedding := σ
    residue := π
    inj := hσ
    surj := hπ
    int_embedding := hσ₀
    root := z
    invLevel := v
    prim := hp
    prim_residue := hr
    level_unit := hv
    series := F
    series_exp := hF
    original := q
    transformed := P
    monic := hmon
    degree := hdeg.trans hd
    bound := hb
    analytic := by rw [hq]; exact horb
    annihilates := by rw [hq]; exact hann
    regular_monic := hPmon
    regular_degree := hPdeg
    reflection := href
    splits := hP
    separated := h.reduce_injective π hp hv }⟩

end Local

end KummerBranches
end

namespace KummerBranches

open NumberField ModularForm UpperHalfPlane Filter EisensteinSeries
open scoped ModularForm PowerSeries

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m] [Fintype (Cusps m)]
  {Q : Ideal (𝓞 K)} [Q.IsPrime] {ι : K →+* ℂ} {δ ε : ℤ⟦X⟧}

theorem LocalChart.expansion_eq (C : LocalChart Q m ι δ ε) :
    PowerSeries.map (Int.castRingHom ℂ) C.series * qExpansion 1 discriminant =
      PowerSeries.expand m (NeZero.ne m) (qExpansion 1 discriminant) := by
  have hf := expansion_iff.mpr C.series_exp
  apply (hf.mul delta_expansion).unique
  refine Eventually.of_forall fun z => ?_
  apply (sums_expand _ _ _ _ _).mpr
  rw [← qParam_dilate, Pi.mul_apply, D, div_mul_cancel₀ _ (discriminant_ne_zero _)]
  exact ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (dilate m z)

theorem LocalChart.coordinates_unique (C : LocalChart Q m ι δ ε) (h : Coefficients δ ε)
    (U F : ℤ⟦X⟧)
    (hU : PowerSeries.map (Int.castRingHom ℂ) U * qExpansion 1 E₄ ^ 3 =
      qExpansion 1 discriminant)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F * qExpansion 1 discriminant =
      PowerSeries.expand m (NeZero.ne m) (qExpansion 1 discriminant)) :
    U = δ*ε ∧ F = C.series := by
  have hδ : qExpansion 1 discriminant ≠ 0 := by
    intro hz
    have hn := discriminant_qExpansion_coeff_one
    rw [hz, map_zero] at hn
    exact zero_ne_one hn
  have he : qExpansion 1 E₄ ^ 3 ≠ 0 := by
    intro hz
    have hn := h.inv
    rw [hz, mul_zero] at hn
    exact zero_ne_one hn
  constructor
  · apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    exact mul_right_cancel₀ he (hU.trans h.base.symm)
  · apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    exact mul_right_cancel₀ hδ (hF.trans C.expansion_eq.symm)

end KummerBranches

/-! Normalisation at the vertical prime through a chosen cusp. -/

noncomputable section

namespace KummerVertical

open IsLocalRing
open scoped PowerSeries

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]

abbrev red (R : Type) [CommRing R] [IsLocalRing R] :
    R⟦X⟧ →+* (ResidueField R)⟦X⟧ := PowerSeries.map (residue R)

/-- Divide an actual integral series by a coefficient of least valuation. -/
theorem primitive {F : R⟦X⟧} (hF : F ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ H : R⟦X⟧, red R H ≠ 0 ∧ F = PowerSeries.C c * H := by
  classical
  let w := fun n : ℕ => IsDiscreteValuationRing.addVal R (PowerSeries.coeff n F)
  let n := Function.argmin w
  let c := PowerSeries.coeff n F
  have hdiv (m : ℕ) : c ∣ PowerSeries.coeff m F :=
    IsDiscreteValuationRing.addVal_le_iff_dvd.mp (Function.argmin_le w m)
  have hc : c ≠ 0 := by
    intro h
    apply hF
    apply PowerSeries.ext
    intro m
    simpa only [h,zero_dvd_iff,map_zero] using hdiv m
  choose d hd using hdiv
  have hd1 : d n = 1 := by
    apply mul_left_cancel₀ hc
    rw [mul_one, ← hd n]
  refine ⟨c,hc,PowerSeries.mk d,?_,?_⟩
  · intro e
    have he := congrArg (PowerSeries.coeff n) e
    rw [red, PowerSeries.coeff_map, PowerSeries.coeff_mk, hd1, map_one, map_zero] at he
    exact one_ne_zero he
  · apply PowerSeries.ext
    intro m
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
    exact hd m

abbrev SeriesField (K : Type) [Field K] := FractionRing K⟦X⟧

abbrev inc (K : Type) [Field K] : K⟦X⟧ →+* SeriesField K :=
  algebraMap K⟦X⟧ (SeriesField K)

def raw (e : R →+* K) : R⟦X⟧ →+* SeriesField K :=
  (inc K).comp (PowerSeries.map e)

theorem raw_injective {e : R →+* K} (he : Function.Injective e) :
    Function.Injective (raw e) :=
  (IsFractionRing.injective K⟦X⟧ (SeriesField K)).comp (PowerSeries.map_injective e he)

theorem raw_ne {e : R →+* K} (he : Function.Injective e) {a : R⟦X⟧} (ha : a ≠ 0) :
    raw e a ≠ 0 := (map_ne_zero_iff _ (raw_injective he)).mpr ha

theorem raw_C (e : R →+* K) (a : R) :
    raw e (PowerSeries.C a) = algebraMap K (SeriesField K) (e a) := by
  change inc K (PowerSeries.map e (PowerSeries.C a)) = _
  rw [PowerSeries.map_C, IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K)]
  rfl

/-- Fractions of integral series inside the larger fraction field over K. -/
def Represented (e : R →+* K) (x : SeriesField K) : Prop :=
  ∃ a b : R⟦X⟧, b ≠ 0 ∧ raw e a / raw e b = x

theorem represented_raw (e : R →+* K) (a : R⟦X⟧) : Represented e (raw e a) :=
  ⟨a,1,one_ne_zero,by rw [map_one,div_one]⟩

variable {e : R →+* K}

theorem Represented.inv {x : SeriesField K} (hx : Represented e x) :
    Represented e x⁻¹ := by
  obtain ⟨a,b,_,rfl⟩ := hx
  by_cases ha : a = 0
  · refine ⟨0,1,one_ne_zero,?_⟩
    simp [ha]
  · exact ⟨b,a,ha,by rw [inv_div]⟩

theorem Represented.add (he : Function.Injective e) {x y : SeriesField K}
    (hx : Represented e x) (hy : Represented e y) : Represented e (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := hx
  obtain ⟨c,d,hd,rfl⟩ := hy
  refine ⟨a*d+b*c,b*d,mul_ne_zero hb hd,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (raw_ne he hb) (raw_ne he hd)]

theorem Represented.mul {x y : SeriesField K} (hx : Represented e x)
    (hy : Represented e y) : Represented e (x*y) := by
  obtain ⟨a,b,hb,rfl⟩ := hx
  obtain ⟨c,d,hd,rfl⟩ := hy
  exact ⟨a*c,b*d,mul_ne_zero hb hd,by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem represented_constant (hf : ∀ c : K, ∃ a b : R, b ≠ 0 ∧ e a / e b = c) (c : K) :
    Represented e (algebraMap K (SeriesField K) c) := by
  obtain ⟨a,b,hb,rfl⟩ := hf c
  refine ⟨PowerSeries.C a,PowerSeries.C b,?_,?_⟩
  · exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hb
  · rw [raw_C,raw_C,map_div₀]

/-- This is the same intermediate field generated by J and D as in the label comparison. -/
def chart (U D : K⟦X⟧) : IntermediateField K (SeriesField K) :=
  IntermediateField.adjoin K ({(inc K U)⁻¹, inc K D} : Set (SeriesField K))

theorem represented_on_chart (he : Function.Injective e)
    (hf : ∀ c : K, ∃ a b : R, b ≠ 0 ∧ e a / e b = c)
    {U D : K⟦X⟧} (hU : ∃ u, PowerSeries.map e u = U)
    (hD : ∃ d, PowerSeries.map e d = D) {x : SeriesField K} (hx : x ∈ chart U D) :
    Represented e x := by
  obtain ⟨u,rfl⟩ := hU
  obtain ⟨d,rfl⟩ := hD
  unfold chart at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    change x = (raw e u)⁻¹ ∨ x = raw e d at hx
    rcases hx with rfl | rfl
    · exact (represented_raw e u).inv
    · exact represented_raw e d
  | algebraMap c => exact represented_constant hf c
  | add x y _ _ h h' => exact Represented.add he h h'
  | inv x _ h => exact h.inv
  | mul x y _ _ h h' => exact h.mul h'

theorem ne_of_red_ne {a : R⟦X⟧} (ha : red R a ≠ 0) : a ≠ 0 := by
  intro h
  exact ha (by rw [h,map_zero])

theorem factor (he : Function.Injective e) {x : SeriesField K} (hx : x ≠ 0)
    (h : Represented e x) :
    ∃ r : K, r ≠ 0 ∧ ∃ a b : R⟦X⟧, red R a ≠ 0 ∧ red R b ≠ 0 ∧
      x = algebraMap K (SeriesField K) r * (raw e a / raw e b) := by
  obtain ⟨f,g,hg,rfl⟩ := h
  have hfn : f ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_div] at hx
    exact hx rfl
  obtain ⟨c,hc,a,ha,ef⟩ := primitive hfn
  obtain ⟨d,hd,b,hb,eg⟩ := primitive hg
  refine ⟨e c / e d,div_ne_zero ((map_ne_zero_iff e he).mpr hc)
    ((map_ne_zero_iff e he).mpr hd),a,b,ha,hb,?_⟩
  rw [ef,eg,map_mul,map_mul,raw_C,raw_C,map_div₀,div_mul_div_comm]

/-- The conjugation is algebraic, with no topological condition on the constants. -/
def extend (σ : K →+* K) : SeriesField K →+* SeriesField K :=
  IsFractionRing.map (PowerSeries.map_injective σ σ.injective)

theorem extend_inc (σ : K →+* K) (F : K⟦X⟧) :
    extend σ (inc K F) = inc K (PowerSeries.map σ F) := by
  unfold extend IsFractionRing.map inc
  rw [IsLocalization.map_eq]

theorem extend_constant (σ : K →+* K) (r : K) :
    extend σ (algebraMap K (SeriesField K) r) =
      algebraMap K (SeriesField K) (σ r) := by
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K),
    IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K) (σ r)]
  change extend σ (inc K (PowerSeries.C r)) = inc K (PowerSeries.C (σ r))
  rw [extend_inc, PowerSeries.map_C]

variable {σ : K →+* K} {ρ : R →+* R}

theorem extend_raw (hc : ∀ r, σ (e r) = e (ρ r)) (a : R⟦X⟧) :
    extend σ (raw e a) = raw e (PowerSeries.map ρ a) := by
  change extend σ (inc K (PowerSeries.map e a)) =
    inc K (PowerSeries.map e (PowerSeries.map ρ a))
  rw [extend_inc]
  apply congrArg (inc K)
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map,hc]

theorem fixed_red (hr : ∀ r, residue R (ρ r) = residue R r) (a : R⟦X⟧) :
    red R (PowerSeries.map ρ a) = red R a := by
  apply PowerSeries.ext
  intro n
  simp only [red,PowerSeries.coeff_map,hr]

theorem conjugate (he : Function.Injective e) (hc : ∀ r, σ (e r) = e (ρ r))
    (hr : ∀ r, residue R (ρ r) = residue R r)
    {x : SeriesField K} (hx : x ≠ 0) (h : Represented e x) :
    ∃ c : K, c ≠ 0 ∧ ∃ a b : R⟦X⟧, red R a = red R b ∧ red R b ≠ 0 ∧
      algebraMap K (SeriesField K) c * (extend σ x / x) = raw e a / raw e b := by
  obtain ⟨r,hn,a,b,ha,hb,eq⟩ := factor he hx h
  have hs := (map_ne_zero_iff σ σ.injective).mpr hn
  refine ⟨r / σ r,div_ne_zero hn hs,PowerSeries.map ρ a * b,
    PowerSeries.map ρ b * a,?_,?_,?_⟩
  · rw [map_mul,map_mul,fixed_red hr,fixed_red hr,mul_comm]
  · rw [map_mul,fixed_red hr]
    exact mul_ne_zero hb ha
  · have er : algebraMap K (SeriesField K) r ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (SeriesField K)).injective).mpr hn
    have es : algebraMap K (SeriesField K) (σ r) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (SeriesField K)).injective).mpr hs
    have ea := raw_ne he (ne_of_red_ne ha)
    have eb := raw_ne he (ne_of_red_ne hb)
    have eb' := raw_ne he (ne_of_red_ne
      (show red R (PowerSeries.map ρ b) ≠ 0 by rw [fixed_red hr]; exact hb))
    rw [eq,map_div₀ (algebraMap K (SeriesField K)),map_mul (extend σ),
      map_div₀ (extend σ),extend_constant,extend_raw hc,extend_raw hc,
      map_mul (raw e),map_mul (raw e)]
    field_simp <;> ring

section Vertical

variable {T S O B W Ω : Type}
    [CommRing T] [IsDomain T] [ValuationRing T]
    [CommRing S] [IsLocalRing S] [CommRing O] [IsLocalRing O]
    [Field B] [Algebra T B] [IsFractionRing T B] [Field W] [Field Ω]

/-- A local map out of a valuation ring detects integrality in its field of fractions. -/
theorem reflect_integral (α : T →+* S) [IsLocalHom α] («η» : S →+* Ω)
    (hη : Function.Injective «η») (γ : B →+* Ω)
    (ha : ∀ t : T, «η» (α t) = γ (algebraMap T B t))
    {z : B} {s : S} (hs : γ z = «η» s) :
    ∃ t : T, algebraMap T B t = z ∧ α t = s := by
  suffices h : IsLocalization.IsInteger T z by
    obtain ⟨t,ht⟩ := h
    exact ⟨t,ht,hη ((ha t).trans ((congrArg γ ht).trans hs))⟩
  by_cases hz : z = 0
  · exact ⟨0,(map_zero _).trans hz.symm⟩
  rcases ValuationRing.isInteger_or_isInteger T z with h | ⟨b,hb⟩
  · exact h
  have hu : IsUnit (α b) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨s,hη ?_⟩
    rw [map_mul,ha,← hs,hb,← map_mul,inv_mul_cancel₀ hz,map_one,map_one]
  obtain ⟨a,he⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit α b hu)
  have h := congrArg (algebraMap T B) he
  rw [map_mul,map_one,hb] at h
  exact ⟨a,mul_left_cancel₀ (inv_ne_zero hz) (h.trans (inv_mul_cancel₀ hz).symm)⟩

theorem move_principal_unit (α : T →+* S) [IsLocalHom α] («η» : S →+* Ω)
    (hη : Function.Injective «η») (γ : B →+* Ω)
    (ha : ∀ t : T, «η» (α t) = γ (algebraMap T B t))
    (j : T →+* O) [IsLocalHom j] (i : O →+* W) (β : B →+* W)
    (hj : ∀ t : T, i (j t) = β (algebraMap T B t))
    {z : B} {s : S} (hs : γ z = «η» s) (hu : residue S s = 1) :
    ∃ x : O, i x = β z ∧ residue O x = 1 := by
  obtain ⟨t,ht,hα⟩ := reflect_integral α «η» hη γ ha hs
  refine ⟨j t,(hj t).trans (congrArg β ht),?_⟩
  by_contra hn
  have hunit : IsUnit (j (t-1)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,map_sub,map_one]
    exact sub_ne_zero.mpr hn
  have hbad := (isUnit_of_map_unit j (t-1) hunit).map α
  rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,map_sub,map_one,hα,hu,sub_self] at hbad
  exact hbad rfl

/-- A ratio of two series with the same nonzero reduction is a principal unit. -/
theorem ratio (φ : R⟦X⟧ →+* S) (hφ : ∀ a, IsUnit (φ a) ↔ red R a ≠ 0)
    («η» : S →+* Ω) {a b : R⟦X⟧} (h : red R a = red R b) (hb : red R b ≠ 0) :
    ∃ s : S, «η» (φ a) / «η» (φ b) = «η» s ∧ residue S s = 1 := by
  have hub := (hφ b).mpr hb
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp hub
  have hab : residue S (φ a) = residue S (φ b) := by
    by_contra hn
    have hunit : IsUnit (φ (a-b)) := by
      rw [← residue_ne_zero_iff_isUnit,map_sub,map_sub]
      exact sub_ne_zero.mpr hn
    exact (hφ (a-b)).mp hunit (by rw [map_sub,h,sub_self])
  refine ⟨φ a * u,?_,?_⟩
  · rw [div_eq_iff (hub.map «η»).ne_zero,← map_mul,mul_assoc,hu,mul_one]
  · rw [map_mul,hab,← map_mul,mul_comm,hu,map_one]

end Vertical

section Comparison

variable {A B T S O W Ω : Type} [Field A] [Algebra K A] [Field B] [Algebra A B]
    [CommRing T] [IsDomain T] [ValuationRing T] [Algebra T B] [IsFractionRing T B]
    [CommRing S] [IsLocalRing S] [CommRing O] [IsLocalRing O] [Field W] [Field Ω]

set_option maxHeartbeats 900000 in
/-- Transport the normalised quotient from the cusp to the completion of
the generic vertical valuation. The auxiliary cover may enlarge the cusp
parameter, provided the residue series map is injective. -/
theorem comparison (he : Function.Injective e) (hc : ∀ r, σ (e r) = e (ρ r))
    (hr : ∀ r, residue R (ρ r) = residue R r)
    (θ : A →ₐ[K] SeriesField K) {F G : A} (hF : F ≠ 0)
    (h : Represented e (θ F)) (hG : θ G = extend σ (θ F))
    (φ : R⟦X⟧ →+* S) (hφ : ∀ a, IsUnit (φ a) ↔ red R a ≠ 0)
    (τ : SeriesField K →+* Ω) («η» : S →+* Ω) (hη : Function.Injective «η»)
    (hp : ∀ a, «η» (φ a) = τ (raw e a))
    (γ : B →+* Ω) (hγ : ∀ a : A, γ (algebraMap A B a) = τ (θ a))
    (α : T →+* S) [IsLocalHom α] (ha : ∀ t : T, «η» (α t) = γ (algebraMap T B t))
    (j : T →+* O) [IsLocalHom j] (i : O →+* W) (β : B →+* W)
    (hj : ∀ t : T, i (j t) = β (algebraMap T B t)) :
    ∃ c : K, c ≠ 0 ∧ ∃ x : O,
      i x = β (algebraMap A B (algebraMap K A c * (G/F))) ∧ residue O x = 1 := by
  obtain ⟨c,hn,a,b,hab,hb,hq⟩ :=
    conjugate he hc hr ((map_ne_zero_iff θ θ.injective).mpr hF) h
  obtain ⟨s,hs,hu⟩ := ratio φ hφ «η» hab hb
  refine ⟨c,hn,move_principal_unit α «η» hη γ ha j i β hj ?_ hu⟩
  rw [hγ,map_mul θ,map_div₀ θ,θ.commutes,hG,hq,map_div₀ τ,← hp,← hp]
  exact hs

end Comparison

section Cusp

def verticalPrime (R : Type) [CommRing R] [IsLocalRing R] : Ideal R⟦X⟧ :=
  RingHom.ker (red R)

instance (R : Type) [CommRing R] [IsLocalRing R] : (verticalPrime R).IsPrime :=
  RingHom.ker_isPrime (red R)

abbrev CuspRing (R : Type) [CommRing R] [IsLocalRing R] :=
  Localization.AtPrime (verticalPrime R)

theorem cusp_unit (a : R⟦X⟧) :
    IsUnit (algebraMap R⟦X⟧ (CuspRing R) a) ↔ red R a ≠ 0 :=
  IsLocalization.AtPrime.isUnit_to_map_iff (CuspRing R) (verticalPrime R) a

theorem raw_units (he : Function.Injective e) (y : (verticalPrime R).primeCompl) :
    IsUnit (raw e y.val) := by
  apply isUnit_iff_ne_zero.mpr
  apply raw_ne he
  exact ne_of_red_ne y.property

def cuspMap (he : Function.Injective e) : CuspRing R →+* SeriesField K :=
  IsLocalization.lift (raw_units he)

theorem cuspMap_injective (he : Function.Injective e) : Function.Injective (cuspMap he) := by
  apply (IsLocalization.lift_injective_iff (raw_units he)).mpr
  intro x y
  rw [(IsLocalization.injective (CuspRing R)
    (verticalPrime R).primeCompl_le_nonZeroDivisors).eq_iff,(raw_injective he).eq_iff]

theorem cuspMap_apply (he : Function.Injective e) (a : R⟦X⟧) :
    cuspMap he (algebraMap R⟦X⟧ (CuspRing R) a) = raw e a :=
  IsLocalization.lift_eq (raw_units he) a

end Cusp

/-- An integral element of the fraction field of the integral expansions
has integral coefficients. Mere integrality in the larger series field
would not by itself imply this conclusion. -/
theorem integral_series (he : Function.Injective e) {x : SeriesField K}
    (hx : Represented e x) (hi : (raw e).IsIntegralElem x) :
    ∃ a : R⟦X⟧, raw e a = x := by
  let L := FractionRing R⟦X⟧
  let ι := algebraMap R⟦X⟧ L
  let τ : L →+* SeriesField K := IsFractionRing.lift (raw_injective he)
  have ht (a : R⟦X⟧) : τ (ι a) = raw e a :=
    IsFractionRing.lift_algebraMap (raw_injective he) a
  have hm : τ.comp ι = raw e := RingHom.ext ht
  obtain ⟨a,b,_,h⟩ := hx
  let y := ι a / ι b
  have hy : τ y = x := by
    rw [show y = ι a / ι b from rfl,map_div₀,ht,ht]
    exact h
  have hiy : IsIntegral R⟦X⟧ y := by
    apply RingHom.IsIntegralElem.of_map (f := ι) τ.injective
    rw [hm,hy]
    exact hi
  obtain ⟨f,hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hiy
  exact ⟨f,(ht f).symm.trans ((congrArg τ hf).trans hy)⟩

section Arithmetic

open scoped Polynomial

variable {U : Type} [CommRing U] [Algebra R[X] U] [Module.Finite R[X] U]

/-- Normalising the arithmetic chart preserves integral expansions. -/
theorem arithmetic_branch (he : Function.Injective e) (γ : U →+* SeriesField K)
    (hγ : ∀ u, Represented e (γ u)) (x : R⟦X⟧)
    (hx : ∀ p : R[X], γ (algebraMap R[X] U p) = raw e (Polynomial.aeval x p)) :
    ∃ f : U →+* R⟦X⟧, (∀ u, raw e (f u) = γ u) ∧
      ∀ p : R[X], f (algebraMap R[X] U p) = Polynomial.aeval x p := by
  letI : Algebra R⟦X⟧ (SeriesField K) := (raw e).toAlgebra
  have hs : (algebraMap R⟦X⟧ (SeriesField K)).comp
      (Polynomial.aeval (R := R) x).toRingHom = γ.comp (algebraMap R[X] U) :=
    RingHom.ext fun p => (hx p).symm
  have hi (u : U) : (raw e).IsIntegralElem (γ u) :=
    IsIntegral.map_of_comp_eq _ _ hs (Algebra.IsIntegral.isIntegral u)
  choose g hg using fun u => integral_series he (hγ u) (hi u)
  let f : U →+* R⟦X⟧ :=
    { toFun := g
      map_zero' := raw_injective he (by rw [hg,map_zero,map_zero])
      map_one' := raw_injective he (by rw [hg,map_one,map_one])
      map_add' := fun a b => raw_injective he (by rw [hg,map_add,map_add,hg,hg])
      map_mul' := fun a b => raw_injective he (by rw [hg,map_mul,map_mul,hg,hg]) }
  exact ⟨f,hg,fun p => raw_injective he ((hg _).trans (hx p))⟩

theorem reduce_aeval (x : R⟦X⟧) (p : R[X]) :
    red R (Polynomial.aeval x p) =
      Polynomial.aeval (red R x) (p.map (residue R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add]
  | monomial n c =>
    rw [Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
      map_mul,map_pow,PowerSeries.algebraMap_eq,PowerSeries.algebraMap_eq,
      red,PowerSeries.map_C]

/-- Incomparability identifies the centre on the arithmetic chart. -/
theorem centre (P : Ideal U) [P.IsPrime] (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hP : P = Ideal.span {algebraMap R[X] U (Polynomial.C t)})
    (f : U →+* R⟦X⟧) (x : R⟦X⟧)
    (hx : ∀ p : R[X], f (algebraMap R[X] U p) = Polynomial.aeval x p)
    (hi : Function.Injective (Polynomial.aeval (R := ResidueField R) (red R x))) :
    P = (verticalPrime R).comap f := by
  have hz : residue R t = 0 := (residue_eq_zero_iff t).mpr
    (by rw [ht]; exact Ideal.mem_span_singleton_self _)
  have hle : P ≤ (verticalPrime R).comap f := by
    rw [hP,Ideal.span_singleton_le_iff_mem]
    change red R (f (algebraMap R[X] U (Polynomial.C t))) = 0
    rw [hx,Polynomial.aeval_C,PowerSeries.algebraMap_eq,red,PowerSeries.map_C,hz,map_zero]
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R[X]) _ _ hle
  apply le_antisymm
  · intro p hp
    exact hle hp
  · intro p hp
    change red R (f (algebraMap R[X] U p)) = 0 at hp
    rw [hx,reduce_aeval] at hp
    have he : p.map (residue R) = 0 := hi (hp.trans (map_zero _).symm)
    rw [Ideal.mem_under,hP,Ideal.mem_span_singleton]
    apply map_dvd
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    rw [← Ideal.mem_span_singleton,← ht,← residue_eq_zero_iff,
      ← Polynomial.coeff_map,he,Polynomial.coeff_zero]

variable {B : Type} [Field B] [Algebra U B]

/-- The field embedding drives the local map. An arbitrary choice of
a different residual component would not justify this comparison. -/
theorem local_map (he : Function.Injective e)
    (P : Ideal U) [P.IsPrime] [Algebra (Localization.AtPrime P) B]
    [IsScalarTower U (Localization.AtPrime P) B]
    (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hP : P = Ideal.span {algebraMap R[X] U (Polynomial.C t)})
    (γ : B →+* SeriesField K)
    (hγ : ∀ u, Represented e (γ (algebraMap U B u))) (x : R⟦X⟧)
    (hx : ∀ p : R[X], γ (algebraMap U B (algebraMap R[X] U p)) =
      raw e (Polynomial.aeval x p))
    (hi : Function.Injective (Polynomial.aeval (R := ResidueField R) (red R x))) :
    ∃ α : Localization.AtPrime P →+* CuspRing R, IsLocalHom α ∧
      ∀ z, cuspMap he (α z) = γ (algebraMap (Localization.AtPrime P) B z) := by
  obtain ⟨f,hf,hp⟩ := arithmetic_branch he (γ.comp (algebraMap U B)) hγ x hx
  have hc := centre P t ht hP f x hp hi
  let α := Localization.localRingHom P (verticalPrime R) f hc
  refine ⟨α,by unfold α; infer_instance,?_⟩
  have H : (cuspMap he).comp α =
      γ.comp (algebraMap (Localization.AtPrime P) B) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext
    intro u
    simp only [RingHom.comp_apply,α,Localization.localRingHom_to_map,cuspMap_apply,
      ← IsScalarTower.algebraMap_apply U (Localization.AtPrime P) B]
    exact hf u
  exact fun z => RingHom.congr_fun H z

end Arithmetic

end KummerVertical

end

/-!
# Tame substitution at an auxiliary cusp

A local equation for the inverse j-coordinate has the form x^n b(x),
where b(0) is a unit. First invert U over the coefficient ring, then
extract the m-th root of the remaining unit using a second reversion.
Only m must be invertible. Thus the construction itself also applies
for inseparable changes of parameter on the special fibre.
-/

noncomputable section

namespace TameParameter

open PowerSeries
open scoped PowerSeries Polynomial Polynomial.Bivariate

variable {R S : Type} [CommRing R] [CommRing S]

def plug {P : R⟦X⟧} (h : constantCoeff P = 0) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (HasSubst.of_constantCoeff_zero' h)

theorem plug_apply {P : R⟦X⟧} (hp : constantCoeff P = 0) (f : R⟦X⟧) :
    plug hp f = PowerSeries.subst P f := by
  unfold plug
  rw [PowerSeries.coe_substAlgHom]

theorem plug_X {P : R⟦X⟧} (h : constantCoeff P = 0) : plug h X = P :=
  substAlgHom_X (HasSubst.of_constantCoeff_zero' h)

theorem plug_C {P : R⟦X⟧} (h : constantCoeff P = 0) (a : R) :
    plug h (C a) = C a := (plug h).commutes a

theorem plug_constant {P : R⟦X⟧} (h : constantCoeff P = 0) (F : R⟦X⟧) :
    constantCoeff (plug h F) = constantCoeff F := by
  obtain ⟨G,hG⟩ : X ∣ F - C (constantCoeff F) := X_dvd_iff.mpr (by simp)
  have he := congrArg (fun f : R⟦X⟧ => constantCoeff (plug h f)) hG
  simp only [map_sub, map_mul, plug_C, plug_X, constantCoeff_C, h, zero_mul] at he
  exact sub_eq_zero.mp he

theorem plug_plug {P Q K : R⟦X⟧} (hp : constantCoeff P = 0)
    (hq : constantCoeff Q = 0) (hk : constantCoeff K = 0)
    (he : plug hq P = K) (f : R⟦X⟧) : plug hq (plug hp f) = plug hk f := by
  subst K
  simp only [plug_apply]
  exact subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hp)
    (HasSubst.of_constantCoeff_zero' hq) f

theorem plug_map {P : R⟦X⟧} (hp : constantCoeff P = 0)
    (π : R →+* S) (hπ : constantCoeff (map π P) = 0) (f : R⟦X⟧) :
    map π (plug hp f) = plug hπ (map π f) := by
  rw [plug_apply, plug_apply]
  exact PowerSeries.map_subst (h := π) (HasSubst.of_constantCoeff_zero' hp) f

theorem plug_injective [IsDomain R] {P : R⟦X⟧} (h : constantCoeff P = 0)
    (hP : P ≠ 0) : Function.Injective (plug h) := by
  apply (injective_iff_map_eq_zero (plug h)).mpr
  intro f hf
  by_contra h0
  have hc : constantCoeff (divXPowOrder f) ≠ 0 :=
    mt constantCoeff_divXPowOrder_eq_zero_iff.mp h0
  have hd : plug h (divXPowOrder f) ≠ 0 := by
    intro he
    exact hc (by rw [← plug_constant h, he, map_zero])
  have he := congrArg (plug h) (X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul, map_pow, plug_X, hf] at he
  exact mul_ne_zero (pow_ne_zero _ hP) hd he

/-- Solve f(y) = h for series f with invertible linear term. -/
theorem reversion (F H : R⟦X⟧) (hF : constantCoeff F = 0)
    (h1 : IsUnit (coeff 1 F)) (hH : constantCoeff H = 0) :
    ∃ (Q : R⟦X⟧) (hQ : constantCoeff Q = 0), plug hQ F = H := by
  let V := F.substInvOfIsUnit h1
  have hv : constantCoeff V = 0 := constantCoeff_substInvOfIsUnit F h1
  have hi : plug hv F = X := by
    rw [plug_apply]
    exact F.subst_substInvOfIsUnit_right hF h1
  refine ⟨plug hH V, (plug_constant hH V).trans hv, ?_⟩
  rw [← plug_plug hv hH _ rfl, hi, plug_X]

/-- Take m-th roots of units with specified leading coefficient. -/
theorem tame_root {m : ℕ} (hm : IsUnit (m : R)) {a : R} (ha : IsUnit a)
    (H : R⟦X⟧) (hH : constantCoeff H = a ^ m) :
    ∃ W : R⟦X⟧, constantCoeff W = a ∧ W ^ m = H := by
  let P : R⟦X⟧ := (C a + X) ^ m - C (a ^ m)
  have hp : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by
    simpa [P, coeff_one_pow, coeff_C] using hm.mul (ha.pow (m - 1))
  have hk : constantCoeff (H - C (a ^ m)) = 0 := by simp [hH]
  obtain ⟨Q,hQ,hq⟩ := reversion P _ hp h1 hk
  refine ⟨C a + Q, by simp [hQ], ?_⟩
  simp only [P, map_sub, map_pow, map_add, plug_C, plug_X] at hq
  exact sub_left_inj.mp hq

variable {m n : ℕ}

/-- When U starts with q, the desired change of parameter is x^n times
a unit series in x^m. Its m-th power has U-value x^(mn) b(x^m). -/
theorem parameter (hm : m ≠ 0) (hn : n ≠ 0) (hu : IsUnit (m : R))
    (U b : R⟦X⟧) (hU : constantCoeff U = 0) (h1 : coeff 1 U = 1)
    {a : R} (ha : IsUnit a) (hb : constantCoeff b = a ^ m) :
    ∃ (W : R⟦X⟧) (_ : constantCoeff W = a)
      (hT : constantCoeff (X ^ n * expand m hm W) = 0),
      plug hT (expand m hm U) = expand m hm (X ^ n * b) := by
  have hunit : IsUnit (coeff 1 U) := by rw [h1]; exact isUnit_one
  let V := U.substInvOfIsUnit hunit
  have hv : constantCoeff V = 0 := constantCoeff_substInvOfIsUnit U hunit
  have hi : plug hv U = X := by
    rw [plug_apply]
    exact U.subst_substInvOfIsUnit_right hU hunit
  obtain ⟨A,hA⟩ := X_dvd_iff.mpr hv
  have hA0 : constantCoeff A = 1 := by
    have h : coeff 1 V = 1 := by
      dsimp only [V]
      rw [coeff_one_substInvOfIsUnit]
      have hu1 : hunit.unit = (1 : Rˣ) := Units.ext h1
      rw [hu1, inv_one, Units.val_one]
    simpa [hA, coeff_one_mul] using h
  let H := X ^ n * b
  have hH : constantCoeff H = 0 := by simp [H, hn]
  let B := b * plug hH A
  have hB : constantCoeff B = a ^ m := by
    dsimp only [B]
    rw [map_mul, hb, plug_constant, hA0, mul_one]
  obtain ⟨W,hW,hpow⟩ := tame_root hu ha B hB
  let T := X ^ n * expand m hm W
  have hT : constantCoeff T = 0 := by simp [T, hn]
  have ht : T ^ m = expand m hm (plug hH V) := by
    dsimp only [T]
    rw [mul_pow, ← map_pow, hpow, hA, map_mul (plug hH), plug_X]
    dsimp only [H, B]
    simp only [map_mul, map_pow, expand_X, mul_assoc]
    rw [← pow_mul, ← pow_mul, mul_comm n m]
  have hx : constantCoeff ((X : R⟦X⟧) ^ m) = 0 := by simp [hm]
  have ex (f : R⟦X⟧) : plug hx f = expand m hm f := by
    rw [expand_apply, plug_apply]
  have hq : constantCoeff (plug hH V) = 0 := (plug_constant hH V).trans hv
  have htm : constantCoeff (T ^ m) = 0 := by rw [map_pow, hT, zero_pow hm]
  refine ⟨W,hW,hT,?_⟩
  calc
    plug hT (expand m hm U) = plug htm U := by
      rw [← ex]
      exact plug_plug hx hT htm (by rw [map_pow, plug_X]) _
    _ = plug hx (plug hq U) := (plug_plug hq hx htm ((ex _).trans ht.symm) _).symm
    _ = expand m hm H := by rw [← plug_plug hv hH hq rfl, hi, plug_X, ex]

theorem map_zero_constant (π : R →+* S) {F : R⟦X⟧}
    (hF : constantCoeff F = 0) : constantCoeff (map π F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    hF, map_zero]

/-- Transport an entire splitting and retain pairwise separation after
every change of coefficients for which the old branches remain distinct. -/
theorem pullback {I : Type} [Fintype I] (hm : m ≠ 0) (hn : n ≠ 0) (hu : IsUnit (m : R))
    (U b : R⟦X⟧) (hU : constantCoeff U = 0) (h1 : coeff 1 U = 1)
    {a : R} (ha : IsUnit a) (hb : constantCoeff b = a ^ m)
    (F : I → R⟦X⟧) (P : R[X][Y])
    (hp : P.map (Polynomial.aeval (R := R) (expand m hm U)).toRingHom =
      ∏ i, (Polynomial.X - Polynomial.C (F i))) :
    ∃ G : I → R⟦X⟧,
      P.map (Polynomial.aeval (R := R) (expand m hm (X ^ n * b))).toRingHom =
        ∏ i, (Polynomial.X - Polynomial.C (G i)) ∧
      ∀ (k : Type) [CommRing k] [IsDomain k] (π : R →+* k),
        Function.Injective (fun i => map π (F i)) →
        Function.Injective (fun i => map π (G i)) := by
  obtain ⟨W,hW,hT,he⟩ := parameter hm hn hu U b hU h1 ha hb
  refine ⟨fun i => plug hT (F i), ?_, ?_⟩
  · have h := congrArg (Polynomial.map (plug hT).toRingHom) hp
    simp only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at h
    rw [← he, Polynomial.aeval_algHom]
    exact h
  intro k _ _ π h i j hij
  have ht := map_zero_constant π hT
  have hw : map π W ≠ 0 := by
    intro e
    have hx := congrArg constantCoeff e
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hW, map_zero] at hx
    exact (ha.map π).ne_zero hx
  have hnz : map π (X ^ n * expand m hm W) ≠ 0 := by
    rw [map_mul, map_pow, map_X, map_expand]
    apply mul_ne_zero (pow_ne_zero _ X_ne_zero)
    intro e
    apply hw
    apply PowerSeries.ext
    intro r
    have h' := congrArg (coeff (m * r)) e
    rwa [coeff_expand_mul, map_zero] at h'
  apply h
  apply plug_injective ht hnz
  exact (plug_map hT π ht (F i)).symm.trans (hij.trans (plug_map hT π ht (F j)))

end TameParameter

end

noncomputable section

namespace KummerVertical

open IsLocalRing TameParameter
open scoped PowerSeries Polynomial

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {e : R →+* K} {q : R⟦X⟧}

/-- Inject the generic expansion into the Puiseux chart, by the chosen change of parameter. -/
def changeParameter {Q : K⟦X⟧} (h₀ : PowerSeries.constantCoeff Q = 0) (hQ : Q ≠ 0) :
    SeriesField K →+* SeriesField K :=
  IsFractionRing.map (j := (plug h₀).toRingHom) (plug_injective h₀ hQ)

theorem changeParameter_apply {Q : K⟦X⟧}
    (h₀ : PowerSeries.constantCoeff Q = 0) (hQ : Q ≠ 0) (F : K⟦X⟧) :
    changeParameter h₀ hQ (inc K F) = inc K (plug h₀ F) := by
  unfold changeParameter IsFractionRing.map inc
  rw [IsLocalization.map_eq] <;> rfl

theorem changeParameter_constant {Q : K⟦X⟧}
    (h₀ : PowerSeries.constantCoeff Q = 0) (hQ : Q ≠ 0) (r : K) :
    changeParameter h₀ hQ (algebraMap K (SeriesField K) r) =
      algebraMap K (SeriesField K) r := by
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K)]
  change changeParameter h₀ hQ (inc K (PowerSeries.C r)) = inc K (PowerSeries.C r)
  rw [changeParameter_apply,plug_C]

theorem parameter_ne (he : Function.Injective e) (hq : red R q ≠ 0) :
    PowerSeries.map e q ≠ 0 :=
  (map_ne_zero_iff _ (PowerSeries.map_injective e he)).mpr (ne_of_red_ne hq)

def auxiliary (he : Function.Injective e) (h₀ : PowerSeries.constantCoeff q = 0)
    (hq : red R q ≠ 0) : SeriesField K →+* SeriesField K :=
  changeParameter (map_zero_constant e h₀) (parameter_ne he hq)

def plugCusp (h₀ : PowerSeries.constantCoeff q = 0) : R⟦X⟧ →+* CuspRing R :=
  (algebraMap R⟦X⟧ (CuspRing R)).comp (plug h₀).toRingHom

theorem plugCusp_unit (h₀ : PowerSeries.constantCoeff q = 0) (hq : red R q ≠ 0)
    (a : R⟦X⟧) : IsUnit (plugCusp h₀ a) ↔ red R a ≠ 0 := by
  have h := map_zero_constant (residue R) h₀
  change IsUnit (algebraMap R⟦X⟧ (CuspRing R) (plug h₀ a)) ↔ _
  rw [cusp_unit,red,plug_map h₀ (residue R) h a]
  exact map_ne_zero_iff _ (plug_injective h hq)

theorem auxiliary_raw (he : Function.Injective e) (h₀ : PowerSeries.constantCoeff q = 0)
    (hq : red R q ≠ 0) (a : R⟦X⟧) :
    auxiliary he h₀ hq (raw e a) = raw e (plug h₀ a) := by
  change changeParameter (map_zero_constant e h₀) (parameter_ne he hq)
    (inc K (PowerSeries.map e a)) = inc K (PowerSeries.map e (plug h₀ a))
  rw [changeParameter_apply,plug_map h₀ e (map_zero_constant e h₀) a]

theorem auxiliary_compatible (he : Function.Injective e) (h₀ : PowerSeries.constantCoeff q = 0)
    (hq : red R q ≠ 0) (a : R⟦X⟧) :
    cuspMap he (plugCusp h₀ a) = auxiliary he h₀ hq (raw e a) :=
  (cuspMap_apply he (plug h₀ a)).trans (auxiliary_raw he h₀ hq a).symm

theorem Represented.auxiliary (he : Function.Injective e) (h₀ : PowerSeries.constantCoeff q = 0)
    (hq : red R q ≠ 0) {x : SeriesField K} (hx : Represented e x) :
    Represented e (KummerVertical.auxiliary he h₀ hq x) := by
  obtain ⟨a,b,hb,rfl⟩ := hx
  have hn := plug_injective h₀ (ne_of_red_ne hq)
  exact ⟨plug h₀ a,plug h₀ b,(map_ne_zero_iff _ hn).mpr hb,
    by rw [map_div₀,auxiliary_raw he h₀ hq,auxiliary_raw he h₀ hq]⟩

section Generated

variable {A B : Type} [Field A] [Field B] [Algebra A B]

/-- The auxiliary field is generated by its chosen coordinate over the original field. -/
theorem represented_adjoin (he : Function.Injective e) (γ : B →+* SeriesField K)
    (hγ : ∀ a : A, Represented e (γ (algebraMap A B a))) (x : B)
    (hx : Represented e (γ x)) (hg : IntermediateField.adjoin A ({x} : Set B) = ⊤)
    (b : B) : Represented e (γ b) := by
  have hb : b ∈ IntermediateField.adjoin A ({x} : Set B) := by simp [hg]
  induction hb using IntermediateField.adjoin_induction with
  | mem y hy =>
    change y = x at hy
    rw [hy]
    exact hx
  | algebraMap a => exact hγ a
  | add y z _ _ h h' => rw [map_add]; exact Represented.add he h h'
  | inv y _ h => rw [map_inv₀]; exact h.inv
  | mul y z _ _ h h' => rw [map_mul]; exact h.mul h'

end Generated

section Residual

variable {k : Type} [CommRing k] [IsDomain k]

theorem nonconstant_parameter {x : k⟦X⟧}
    (hx : x ≠ PowerSeries.C (PowerSeries.constantCoeff x)) :
    Function.Injective (Polynomial.aeval (R := k) x) := by
  let a := PowerSeries.constantCoeff x
  let y := x - PowerSeries.C a
  have h₀ : PowerSeries.constantCoeff y = 0 := by
    rw [show y = x - PowerSeries.C a from rfl,map_sub,PowerSeries.constantCoeff_C]
    exact sub_self a
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have he : (Polynomial.aeval (R := k) y).toRingHom =
      (plug h₀).toRingHom.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [KummerBranches.evalRing_apply,Polynomial.aeval_C,PowerSeries.algebraMap_eq,
        RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,plug_C]
    · simp only [KummerBranches.evalRing_apply,Polynomial.aeval_X,RingHom.comp_apply,
        Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,plug_X]
  have hi : Function.Injective (Polynomial.aeval (R := k) y) := by
    change Function.Injective (Polynomial.aeval (R := k) y).toRingHom
    rw [he]
    exact (plug_injective h₀ hy).comp (Polynomial.coe_injective k)
  have hr (p : k[X]) : Polynomial.aeval y (Polynomial.taylor a p) =
      Polynomial.aeval x p := by
    rw [Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
      Polynomial.aeval_C,PowerSeries.algebraMap_eq]
    simp only [y,sub_add_cancel]
  intro p r eq
  apply Polynomial.taylor_injective a
  apply hi
  rw [hr,hr,eq]

end Residual

section ArithmeticBranch

variable {A B U : Type} [Field A] [Algebra K A] [Field B] [Algebra A B]
    [CommRing U] [Algebra R[X] U] [Algebra U B]

def coordinate (R U B : Type) [CommRing R] [CommRing U] [Algebra R[X] U]
    [Field B] [Algebra U B] : B :=
  algebraMap U B (algebraMap R[X] U Polynomial.X)

def compatible (R K A B U : Type) [CommRing R] [Field K] [Field A] [Field B] [CommRing U]
    [Algebra K A] [Algebra A B] [Algebra R[X] U] [Algebra U B] (e : R →+* K) : Prop :=
  ∀ r : R, algebraMap U B (algebraMap R[X] U (Polynomial.C r)) =
    algebraMap A B (algebraMap K A (e r))

theorem arithmetic_parameter (he : Function.Injective e)
    (h₀ : PowerSeries.constantCoeff q = 0) (hq : red R q ≠ 0)
    (θ : A →ₐ[K] SeriesField K) (γ : B →+* SeriesField K)
    (hγ : ∀ a : A, γ (algebraMap A B a) = auxiliary he h₀ hq (θ a))
    (hbase : compatible R K A B U e) (x : R⟦X⟧)
    (hx : γ (coordinate R U B) = raw e x) (p : R[X]) :
    γ (algebraMap U B (algebraMap R[X] U p)) = raw e (Polynomial.aeval x p) := by
  have H : (γ.comp (algebraMap U B)).comp (algebraMap R[X] U) =
      (raw e).comp (Polynomial.aeval (R := R) x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,KummerBranches.evalRing_apply,Polynomial.aeval_C,
        PowerSeries.algebraMap_eq,raw_C]
      rw [hbase r,hγ,θ.commutes]
      exact changeParameter_constant (map_zero_constant e h₀) (parameter_ne he hq) (e r)
    · simp only [RingHom.comp_apply,KummerBranches.evalRing_apply,Polynomial.aeval_X]
      exact hx
  exact RingHom.congr_fun H p

variable [IsDomain U] [Module.Finite R[X] U]

set_option maxHeartbeats 1000000 in
theorem arithmetic_comparison (he : Function.Injective e) {σ : K →+* K} {ρ : R →+* R}
    (hc : ∀ r, σ (e r) = e (ρ r)) (hr : ∀ r, residue R (ρ r) = residue R r)
    (θ : A →ₐ[K] SeriesField K) (ha : ∀ a : A, Represented e (θ a))
    {F G : A} (hF : F ≠ 0) (hG : θ G = extend σ (θ F))
    (h₀ : PowerSeries.constantCoeff q = 0) (hq : red R q ≠ 0)
    (γ : B →+* SeriesField K)
    (hγ : ∀ a : A, γ (algebraMap A B a) = auxiliary he h₀ hq (θ a))
    (hbase : compatible R K A B U e)
    (hg : IntermediateField.adjoin A ({coordinate R U B} : Set B) = ⊤)
    (x : R⟦X⟧) (hx : γ (coordinate R U B) = raw e x)
    (hn : red R x ≠ PowerSeries.C (PowerSeries.constantCoeff (red R x)))
    (P : Ideal U) [P.IsPrime] [Algebra (Localization.AtPrime P) B]
    [IsScalarTower U (Localization.AtPrime P) B]
    [IsFractionRing (Localization.AtPrime P) B] [ValuationRing (Localization.AtPrime P)]
    (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hP : P = Ideal.span {algebraMap R[X] U (Polynomial.C t)})
    {O W : Type} [CommRing O] [IsLocalRing O] [Field W]
    (j : Localization.AtPrime P →+* O) [IsLocalHom j] (i : O →+* W) (β : B →+* W)
    (hj : ∀ z, i (j z) = β (algebraMap (Localization.AtPrime P) B z)) :
    ∃ c : K, c ≠ 0 ∧ ∃ u : O,
      i u = β (algebraMap A B (algebraMap K A c * (G/F))) ∧ residue O u = 1 := by
  have hA (a : A) : Represented e (γ (algebraMap A B a)) := by
    rw [hγ]
    exact (ha a).auxiliary he h₀ hq
  have hX : Represented e (γ (coordinate R U B)) := by
    rw [hx]
    exact represented_raw e x
  have hB := represented_adjoin he γ hA _ hX hg
  obtain ⟨α,hα,hcusp⟩ := local_map he P t ht hP γ (fun u => hB _)
    x (arithmetic_parameter he h₀ hq θ γ hγ hbase x hx) (nonconstant_parameter hn)
  letI := hα
  exact comparison he hc hr θ hF (ha F) hG (plugCusp h₀) (plugCusp_unit h₀ hq)
    (auxiliary he h₀ hq) (cuspMap he) (cuspMap_injective he) (auxiliary_compatible he h₀ hq)
    γ hγ α hcusp j i β hj

end ArithmeticBranch

section Inertia

open NumberField

variable [NumberField K]

theorem local_fractions {Q : Ideal (𝓞 K)} [Q.IsPrime]
    (ι : Localization.AtPrime Q →+* K)
    (hι : ∀ a : 𝓞 K, ι (algebraMap (𝓞 K) (Localization.AtPrime Q) a) = a)
    (c : K) : ∃ a b : Localization.AtPrime Q, b ≠ 0 ∧ ι a / ι b = c := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) c
  refine ⟨algebraMap _ _ a,algebraMap _ _ b,?_,?_⟩
  · exact (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime Q)
      Q.primeCompl_le_nonZeroDivisors)).mpr (nonZeroDivisors.ne_zero hb)
  · rw [hι,hι]
    exact hab

/-- Inertia acts trivially on the residue field of the localised coefficient ring. -/
theorem local_inertia {Q : Ideal (𝓞 K)} [Q.IsPrime]
    (ι : Localization.AtPrime Q →+* K)
    (hι : ∀ a : 𝓞 K, ι (algebraMap (𝓞 K) (Localization.AtPrime Q) a) = a)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K)) :
    ∃ ρ : Localization.AtPrime Q →+* Localization.AtPrime Q,
      (∀ a, σ.toRingHom (ι a) = ι (ρ a)) ∧
      ∀ a, residue (Localization.AtPrime Q) (ρ a) = residue (Localization.AtPrime Q) a := by
  let F := MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) σ
  have hF : Q = Q.comap F := by
    apply Ideal.ext
    intro a
    change a ∈ Q ↔ σ • a ∈ Q
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq.mpr (hσ a)]
  let ρ := Localization.localRingHom Q Q F hF
  have he : σ.toRingHom.comp ι = ι.comp ρ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,ρ,Localization.localRingHom_to_map,hι] <;> rfl
  have hr : (residue (Localization.AtPrime Q)).comp ρ = residue (Localization.AtPrime Q) := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply,ρ,Localization.localRingHom_to_map]
    rw [← sub_eq_zero,← map_sub,← map_sub,residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q]
    exact hσ a
  exact ⟨ρ,RingHom.congr_fun he,RingHom.congr_fun hr⟩

end Inertia

theorem lift_integer_series (e : R →+* K) (F : ℤ⟦X⟧) :
    PowerSeries.map e (PowerSeries.map (Int.castRingHom R) F) =
      PowerSeries.map (Int.castRingHom K) F := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map,Int.coe_castRingHom,map_intCast]

theorem represented_integer_chart (he : Function.Injective e)
    (hf : ∀ c : K, ∃ a b : R, b ≠ 0 ∧ e a / e b = c) (U D : ℤ⟦X⟧)
    (a : chart (PowerSeries.map (Int.castRingHom K) U)
      (PowerSeries.map (Int.castRingHom K) D)) : Represented e a.val :=
  represented_on_chart he hf ⟨_,lift_integer_series e U⟩ ⟨_,lift_integer_series e D⟩ a.property

section VerticalConclusion

open NumberField

abbrev Local (K : Type) [Field K] [NumberField K] (Q : Ideal (𝓞 K)) [Q.IsPrime] :=
  Localization.AtPrime Q

abbrev Curve (K : Type) [Field K] (V D : ℤ⟦X⟧) : IntermediateField K (SeriesField K) :=
  chart (PowerSeries.map (Int.castRingHom K) V) (PowerSeries.map (Int.castRingHom K) D)

set_option maxHeartbeats 1400000 in
/-- Normalise a conjugate quotient in the arithmetic function field. The generic
vertical ring is taken at the prime generated by the coefficient uniformiser. -/
theorem vertical_unit [NumberField K] (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [IsDiscreteValuationRing (Local K Q)]
    (e : Local K Q →+* K) (he : Function.Injective e)
    (hι : ∀ a : 𝓞 K, e (algebraMap (𝓞 K) (Local K Q) a) = a)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K))
    (V D : ℤ⟦X⟧) (F G : Curve K V D)
    (hF : F ≠ 0) (hG : G.val = extend σ.toRingHom F.val)
    {B U : Type} [Field B] [Algebra (Curve K V D) B]
    [CommRing U] [IsDomain U] [Algebra (Local K Q)[X] U]
    [Module.Finite (Local K Q)[X] U] [Algebra U B]
    (q : (Local K Q)⟦X⟧) (h₀ : PowerSeries.constantCoeff q = 0)
    (hq : red (Local K Q) q ≠ 0) (γ : B →+* SeriesField K)
    (hγ : ∀ a : Curve K V D, γ (algebraMap (Curve K V D) B a) =
      auxiliary he h₀ hq a.val)
    (hbase : compatible (Local K Q) K (Curve K V D) B U e)
    (hg : IntermediateField.adjoin (Curve K V D) ({coordinate (Local K Q) U B} : Set B) = ⊤)
    (x : (Local K Q)⟦X⟧) (hx : γ (coordinate (Local K Q) U B) = raw e x)
    (hn : red (Local K Q) x ≠
      PowerSeries.C (PowerSeries.constantCoeff (red (Local K Q) x)))
    (P : Ideal U) [P.IsPrime] [Algebra (Localization.AtPrime P) B]
    [IsScalarTower U (Localization.AtPrime P) B]
    [IsFractionRing (Localization.AtPrime P) B] [ValuationRing (Localization.AtPrime P)]
    (t : Local K Q) (ht : maximalIdeal (Local K Q) = Ideal.span {t})
    (hP : P = Ideal.span {algebraMap (Local K Q)[X] U (Polynomial.C t)})
    {O W : Type} [CommRing O] [IsLocalRing O] [Field W]
    (j : Localization.AtPrime P →+* O) [IsLocalHom j] (i : O →+* W) (β : B →+* W)
    (hj : ∀ z, i (j z) = β (algebraMap (Localization.AtPrime P) B z)) :
    ∃ c : K, c ≠ 0 ∧ ∃ u : O,
      i u = β (algebraMap (Curve K V D) B (algebraMap K (Curve K V D) c * (G/F))) ∧
      residue O u = 1 := by
  obtain ⟨ρ,hρ,hr⟩ := local_inertia e hι σ hσ
  exact arithmetic_comparison he hρ hr (Curve K V D).val
    (represented_integer_chart he (local_fractions e hι) V D)
    (F := F) (G := G) hF hG h₀ hq γ hγ hbase hg x hx hn P t ht hP j i β hj

end VerticalConclusion

end KummerVertical

end

/-!
# A single integral equation for the two auxiliary charts

For j=N/D and the monic equation q(j,Z)=0 use Y=D Z globally.
The same equation is obtained from the reflected cusp equation and
Y=N (Z/j). No inversion at a zero or a pole of j occurs in the
coefficient identities.
-/

noncomputable section

namespace AuxiliaryEquation

open Polynomial
open scoped Polynomial.Bivariate Classical

variable {R A S : Type} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S]

def hom (n : ℕ) (p : R[X]) (N D : A) : A :=
  ∑ j ∈ Finset.range (n + 1), algebraMap R A (p.coeff j) * N ^ j * D ^ (n - j)

theorem hom_reflect (n : ℕ) (p : R[X]) (N D : A) :
    hom n (p.reflect n) D N = hom n p N D := by
  dsimp only [hom]
  rw [← Finset.sum_range_reflect
    (fun j => algebraMap R A (p.coeff j) * N ^ j * D ^ (n - j)) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [coeff_reflect, revAt_le h, Nat.add_sub_cancel, Nat.sub_sub_self h, mul_right_comm]

theorem hom_specialise (n : ℕ) (p : R[X]) (hp : p.natDegree ≤ n)
    (N D : A) (f : A →ₐ[R] S) (j : S) (hj : f N = j * f D) :
    f (hom n p N D) = aeval j p * f D ^ n := by
  rw [hom, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, f.commutes, map_pow, map_pow, hj, mul_pow, Algebra.smul_def]
  calc
    _ = algebraMap R S (p.coeff i) * j ^ i * (f D ^ i * f D ^ (n-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]

def pull (q : R[X][Y]) (N D : A) : A[X] :=
  Polynomial.ofFn (q.natDegree + 1)
    (fun i => hom (q.natDegree - i.val) (q.coeff i.val) N D)

theorem coeff_pull (q : R[X][Y]) (N D : A) (i : ℕ) :
    (pull q N D).coeff i = hom (q.natDegree - i) (q.coeff i) N D := by
  rw [pull]
  by_cases h : i < q.natDegree + 1
  · rw [ofFn_coeff_eq_val_of_lt _ h]
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h), coeff_eq_zero_of_natDegree_lt
    (by omega : q.natDegree < i)]
  simp [hom]

theorem monic_pull (q : R[X][Y]) (hq : q.Monic) (N D : A) :
    (pull q N D).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one q.natDegree
  · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)
  rw [coeff_pull,hq.coeff_natDegree]
  simp [hom]

theorem pull_specialise [Nontrivial S]
    (q : R[X][Y]) (hq : q.Monic) (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (N D : A) (f : A →ₐ[R] S) (j : S) (hj : f N = j * f D) :
    (pull q N D).map f.toRingHom =
      (q.map (aeval (R := R) j).toRingHom).scaleRoots (f D) := by
  ext i
  rw [coeff_map, coeff_pull, coeff_scaleRoots, coeff_map, hq.natDegree_map]
  exact hom_specialise _ _ (hb i) N D f j hj

theorem reflected (q P : R[X][Y]) (hd : P.natDegree = q.natDegree)
    (hr : ∀ i, P.coeff i = (q.coeff i).reflect (q.natDegree-i)) (N D : A) :
    pull P D N = pull q N D := by
  ext i
  rw [coeff_pull, coeff_pull, hd, hr, hom_reflect]

theorem reflected_bound (q P : R[X][Y]) (hd : P.natDegree = q.natDegree)
    (hr : ∀ i, P.coeff i = (q.coeff i).reflect (q.natDegree-i))
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i) :
    ∀ i, (P.coeff i).natDegree ≤ P.natDegree-i := by
  intro i
  rw [hd, hr]
  exact natDegree_reflect_le.trans (max_le le_rfl (hb i))

variable {I : Type} [Fintype I] [IsDomain S]

theorem scale_linear_factors (F : I → S) (s : Finset I) (a : S) :
    (∏ i ∈ s, (X - C (F i))).scaleRoots a =
      ∏ i ∈ s, (X - C (a * F i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, one_scaleRoots]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots, mul_comm (F i), ih]

theorem split_chart
    (q : R[X][Y]) (hq : q.Monic) (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (N D : A) (f : A →ₐ[R] S) (j : S) (hj : f N = j * f D)
    (F : I → S) (hF : q.map (aeval (R := R) j).toRingHom = ∏ i, (X - C (F i))) :
    (pull q N D).map f.toRingHom = ∏ i, (X - C (f D * F i)) := by
  rw [pull_specialise q hq hb N D f j hj, hF, scale_linear_factors]

theorem split_at_poles
    (q P : R[X][Y]) (hP : P.Monic) (hd : P.natDegree = q.natDegree)
    (hr : ∀ i, P.coeff i = (q.coeff i).reflect (q.natDegree-i))
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (N D : A) (f : A →ₐ[R] S) (u : S) (hu : f D = u * f N)
    (F : I → S) (hF : P.map (aeval (R := R) u).toRingHom = ∏ i, (X - C (F i))) :
    (pull q N D).map f.toRingHom = ∏ i, (X - C (f N * F i)) := by
  rw [← reflected q P hd hr N D]
  exact split_chart P hP (reflected_bound q P hd hr hb) D N f u hu F hF

end AuxiliaryEquation

end

noncomputable section

namespace KummerComponent

open scoped Polynomial Polynomial.Bivariate

variable {R K A B S : Type} [CommRing R] [IsDomain R] [Field K]
    [Field A] [Algebra K A] [Field B] [Algebra K B] [Field S] [Algebra K S]

/-- Evaluation with explicit map on coefficients. -/
def ev (e : R →+* K) (t : B) : R[X] →+* B :=
  (Polynomial.aeval (R := K) t).toRingHom.comp (Polynomial.mapRingHom e)

theorem ev_apply (e : R →+* K) (t : B) (p : R[X]) :
    ev e t p = Polynomial.aeval t (p.map e) := rfl

theorem ev_C (e : R →+* K) (t : B) (r : R) :
    ev e t (Polynomial.C r) = algebraMap K B (e r) := by
  rw [ev_apply,Polynomial.map_C,Polynomial.aeval_C]

theorem ev_X (e : R →+* K) (t : B) : ev e t Polynomial.X = t := by
  rw [ev_apply,Polynomial.map_X,Polynomial.aeval_X]

theorem ev_natural (e : R →+* K) (t : B) (γ : B →ₐ[K] S) (p : R[X]) :
    γ (ev e t p) = ev e (γ t) p := by
  rw [ev_apply,ev_apply,Polynomial.aeval_algHom_apply]

theorem ev_agrees [Algebra R B] (e : R →+* K)
    (he : (algebraMap K B).comp e = algebraMap R B) (t : B) :
    ev e t = (Polynomial.aeval (R := R) t).toRingHom :=
  RingHom.ext fun p => (Polynomial.aeval_eq_aeval_map he p t).symm

theorem ev_mem (e : R →+* K) {t : B} (E : IntermediateField K B)
    (ht : t ∈ E) (p : R[X]) : ev e t p ∈ E := by
  have h : IntermediateField.adjoin K ({t} : Set B) ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr ht
  apply h
  exact (IntermediateField.mem_adjoin_simple_iff K _).mpr
    ⟨p.map e,1,by rw [map_one,div_one,ev_apply]⟩

/-- Field generators survive the change to the extension coordinate and the
integral homogeneous generator. -/
theorem generators [Algebra A B] [IsScalarTower K A B]
    (e : R →+* K) (j d : A)
    (hA : IntermediateField.adjoin K ({j,d} : Set A) = ⊤)
    (t y : B) (hB : IntermediateField.adjoin A ({t} : Set B) = ⊤)
    (N D : R[X]) (hD : ev e t D ≠ 0)
    (hj : ev e t N = algebraMap A B j * ev e t D)
    (hy : y = ev e t D * algebraMap A B d) :
    IntermediateField.adjoin K ({t,y} : Set B) = ⊤ := by
  let E := IntermediateField.adjoin K ({t,y} : Set B)
  have ht : t ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have hY : y ∈ E := IntermediateField.subset_adjoin K _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hJ : algebraMap A B j ∈ E := by
    rw [← (div_eq_iff hD).mpr hj]
    exact E.div_mem (ev_mem e E ht N) (ev_mem e E ht D)
  have hd : algebraMap A B d ∈ E := by
    have he : y / ev e t D = algebraMap A B d :=
      (div_eq_iff hD).mpr (hy.trans (mul_comm _ _))
    rw [← he]
    exact E.div_mem hY (ev_mem e E ht D)
  have hmap (a : A) : algebraMap A B a ∈ E := by
    have ha : a ∈ IntermediateField.adjoin K ({j,d} : Set A) := by simp [hA]
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      change a = j ∨ a = d at ha
      rcases ha with rfl | rfl
      · exact hJ
      · exact hd
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact E.add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact E.inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact E.mul_mem ha hb
  apply top_unique
  intro b htop
  clear htop
  change b ∈ E
  have hb : b ∈ IntermediateField.adjoin A ({t} : Set B) := by simp [hB]
  induction hb using IntermediateField.adjoin_induction with
  | mem z hz =>
    change z = t at hz
    rw [hz]
    exact ht
  | algebraMap c => exact hmap c
  | add a b _ _ ha hb => exact E.add_mem ha hb
  | inv a _ ha => exact E.inv_mem ha
  | mul a b _ _ ha hb => exact E.mul_mem ha hb

/-- The original equation transported to the component by the scalar tower. -/
theorem mapped_root [Algebra A B] [IsScalarTower K A B]
    (e : R →+* K) (j d : A) (p : R[X][Y])
    (hr : (p.map (ev e j)).eval d = 0) :
    (p.map (ev e (algebraMap A B j))).eval (algebraMap A B d) = 0 := by
  have he : ev e (algebraMap A B j) = (algebraMap A B).comp (ev e j) :=
    RingHom.ext fun q => (ev_natural e j (IsScalarTower.toAlgHom K A B) q).symm
  rw [he,← Polynomial.map_map,Polynomial.eval_map_apply,hr,map_zero]

/-- The root after homogeneous pullback is y=D(t)·d. -/
theorem pulled_root (e : R →+* K) (j d t : B)
    (p : R[X][Y]) (hm : p.Monic)
    (hb : ∀ i, (p.coeff i).natDegree ≤ p.natDegree - i)
    (hr : (p.map (ev e j)).eval d = 0)
    (N D : R[X]) (hj : ev e t N = j * ev e t D) :
    ((AuxiliaryEquation.pull p N D).map (ev e t)).eval (ev e t D * d) = 0 := by
  letI : Algebra R B := ((algebraMap K B).comp e).toAlgebra
  have he : (algebraMap K B).comp e = algebraMap R B := rfl
  rw [ev_agrees e he] at hr hj ⊢
  have h := AuxiliaryEquation.pull_specialise p hm hb N D
    (Polynomial.aeval (R := R) t) j hj
  rw [h,KummerBranches.evalRing_apply,Polynomial.scaleRoots_eval_mul,hr,mul_zero]

section PowerBasis

variable [Algebra R[X] B] [Algebra (FractionRing R[X]) B]
    [IsScalarTower R[X] (FractionRing R[X]) B]

/-- Passing from K to the rational function field makes y a primitive element. -/
theorem simple_over_parameter (e : R →+* K)
    (hf : ∀ c : K, ∃ a b : R, b ≠ 0 ∧ e a / e b = c)
    (t y : B) (h : algebraMap R[X] B = ev e t)
    (hg : IntermediateField.adjoin K ({t,y} : Set B) = ⊤) :
    IntermediateField.adjoin (FractionRing R[X]) ({y} : Set B) = ⊤ := by
  let F := FractionRing R[X]
  let E := IntermediateField.adjoin F ({y} : Set B)
  have hp (p : R[X]) : ev e t p ∈ E := by
    rw [← h,IsScalarTower.algebraMap_apply R[X] F B]
    exact E.algebraMap_mem _
  have hc (c : K) : algebraMap K B c ∈ E := by
    obtain ⟨a,b,_,rfl⟩ := hf c
    rw [map_div₀,← ev_C e t,← ev_C e t]
    exact E.div_mem (hp _) (hp _)
  apply top_unique
  intro x htop
  clear htop
  change x ∈ E
  have hx : x ∈ IntermediateField.adjoin K ({t,y} : Set B) := by simp [hg]
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    change z = t ∨ z = y at hz
    rcases hz with he | he
    · rw [he]
      exact (ev_X e t) ▸ hp Polynomial.X
    · rw [he]
      exact IntermediateField.mem_adjoin_simple_self F y
  | algebraMap c => exact hc c
  | add a b _ _ ha hb => exact E.add_mem ha hb
  | inv a _ ha => exact E.inv_mem ha
  | mul a b _ _ ha hb => exact E.mul_mem ha hb

theorem power_basis (e : R →+* K)
    (hf : ∀ c : K, ∃ a b : R, b ≠ 0 ∧ e a / e b = c)
    (t y : B) (h : algebraMap R[X] B = ev e t)
    (hg : IntermediateField.adjoin K ({t,y} : Set B) = ⊤) (hy : IsIntegral R[X] y) :
    ∃ b : PowerBasis (FractionRing R[X]) B, b.gen = y := by
  have he := simple_over_parameter e hf t y h hg
  have hi := IsIntegral.tower_top (A := FractionRing R[X]) hy
  let γ := (IntermediateField.equivOfEq he).trans IntermediateField.topEquiv
  exact ⟨(IntermediateField.adjoin.powerBasis hi).map γ,rfl⟩

end PowerBasis

section Extension

variable (e : R →+* K) (j : A) (N D : R[X])

def parameterPolynomial : A[X] :=
  (N.map e).map (algebraMap K A) - Polynomial.C j * (D.map e).map (algebraMap K A)

theorem parameter_degree (hN : N.natDegree ≤ 12) (hD : D.natDegree ≤ 12) :
    (parameterPolynomial e j N D).natDegree ≤ 12 := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hN)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hD))

theorem parameter_nonzero (he : Function.Injective e)
    (hN : N.eval 1 ≠ 0) (hD : D.eval 1 = 0) :
    parameterPolynomial e j N D ≠ 0 := by
  let φ := (algebraMap K A).comp e
  have hl : Function.Injective φ := (algebraMap K A).injective.comp he
  intro h
  have h₁ := congrArg (Polynomial.eval (φ 1)) h
  rw [parameterPolynomial,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.map_map,Polynomial.map_map,Polynomial.eval_zero] at h₁
  change (N.map φ).eval (φ 1) - j * (D.map φ).eval (φ 1) = 0 at h₁
  rw [Polynomial.eval_map_apply,Polynomial.eval_map_apply,hD,map_zero,mul_zero,sub_zero] at h₁
  exact (map_ne_zero_iff φ hl).mpr hN h₁

theorem parameter_root [Algebra A S] [IsScalarTower K A S] (z : S)
    (hz : ev e z N = algebraMap A S j * ev e z D) :
    Polynomial.aeval z (parameterPolynomial e j N D) = 0 := by
  have ht : (algebraMap A S).comp (algebraMap K A) = algebraMap K S :=
    RingHom.ext fun a => (IsScalarTower.algebraMap_apply K A S a).symm
  rw [parameterPolynomial,map_sub,map_mul,Polynomial.aeval_C,
    ← Polynomial.aeval_eq_aeval_map ht,← Polynomial.aeval_eq_aeval_map ht]
  exact sub_eq_zero.mpr hz

end Extension

set_option maxHeartbeats 1300000 in
/-- Fix the component, its degree and its generators by the chosen expansion. -/
theorem component (e : R →+* K) (he : Function.Injective e)
    (j d : A) (hA : IntermediateField.adjoin K ({j,d} : Set A) = ⊤)
    (N D : R[X]) (hN : N.natDegree ≤ 12) (hD : D.natDegree ≤ 12)
    (hn : N.eval 1 ≠ 0) (hd : D.eval 1 = 0)
    (θ : A →ₐ[K] S) (z : S) (hi : Function.Injective (ev e z))
    (hz : ev e z N = θ j * ev e z D) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra A E)
      (_ : IsScalarTower K A E) (γ : E →ₐ[K] S) (t y : E),
      (∀ a : A, γ (algebraMap A E a) = θ a) ∧ γ t = z ∧
      FiniteDimensional A E ∧ Module.finrank A E ≤ 12 ∧
      IntermediateField.adjoin A ({t} : Set E) = ⊤ ∧
      IntermediateField.adjoin K ({t,y} : Set E) = ⊤ ∧
      Function.Injective (ev e t) ∧ ev e t D ≠ 0 ∧
      ev e t N = algebraMap A E j * ev e t D ∧
      y = ev e t D * algebraMap A E d := by
  letI : Algebra A S := θ.toRingHom.toAlgebra
  letI : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (θ.commutes c).symm
  have h₀ := parameter_nonzero e j N D he hn hd
  have h₁ := parameter_root e j N D z hz
  have ha : IsAlgebraic A z := ⟨_,h₀,h₁⟩
  have hi' := ha.isIntegral
  let E := IntermediateField.adjoin A ({z} : Set S)
  let t : E := IntermediateField.AdjoinSimple.gen A z
  let y := ev e t D * algebraMap A E d
  let γ : E →ₐ[K] S := E.val.restrictScalars K
  have hγ (a : A) : γ (algebraMap A E a) = θ a := rfl
  have ht : γ t = z := rfl
  have hie : Function.Injective (ev e t) := by
    intro p q eq
    have eq' := congrArg γ eq
    rw [ev_natural,ev_natural,ht] at eq'
    exact hi eq'
  have hj : ev e t N = algebraMap A E j * ev e t D := by
    apply γ.injective
    change γ (ev e t N) = γ (algebraMap A E j * ev e t D)
    rw [map_mul,ev_natural,ev_natural,ht,hγ]
    exact hz
  have hD' : ev e t D ≠ 0 := by
    intro h
    have h' : ev e t N = 0 := by rw [hj,h,mul_zero]
    have hN' : N = 0 := hie (h'.trans (map_zero _).symm)
    exact hn (by rw [hN',Polynomial.eval_zero])
  have hg : IntermediateField.adjoin A ({t} : Set E) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra A ({t} : Set E)
      (IntermediateField.adjoin.powerBasis hi').adjoin_gen_eq_top
  have hty := generators e j d hA t y hg N D hD' hj rfl
  have hd' : Module.finrank A E ≤ 12 := by
    unfold E
    rw [IntermediateField.adjoin.finrank hi']
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd A z h₁) h₀).trans
      (parameter_degree e j N D hN hD)
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,γ,t,y,hγ,ht,
    IntermediateField.adjoin.finiteDimensional hi',hd',hg,hty,hie,hD',hj,rfl⟩

end KummerComponent

end

noncomputable section
namespace NormalChart

open scoped Polynomial Polynomial.Bivariate PowerSeries
open KummerComponent NumberField

abbrev Ω := AlgebraicClosure ℚ

def num (n : ℕ) (R : Type) [CommRing R] : R[X] :=
  if n = 2 then 256*(Polynomial.X^2-Polynomial.X+1)^3
  else 27*Polynomial.X^3*(Polynomial.X^3+8)^3

def den (n : ℕ) (R : Type) [CommRing R] : R[X] :=
  if n = 2 then (Polynomial.X*(Polynomial.X-1))^2
  else (Polynomial.X^3-1)^3

def good {R K B : Type} [CommRing R] [IsDomain R] [Field K] [Field B] [Algebra K B]
    (e : R →+* K) (π : R) (t : B) : Prop :=
  letI : Algebra R[X] B := (ev e t).toAlgebra
  let L := integralClosure R[X] B
  Module.Finite R[X] L ∧ IsFractionRing L B ∧
    IsDedekindDomain (L ⧸ Ideal.span {algebraMap R[X] L (Polynomial.C π)})

end NormalChart

end

noncomputable section
open Matrix
namespace NormalChart
variable {K : Type*} [CommRing K] [IsDomain K] {d : ℕ}
theorem distinct_conjugates {C B : Type*} [CommRing C] [CommRing B] [Algebra C B]
    (σ : C →+* K) (ρ : Fin d → B →+* K)
    (hs : ∀ i a, ρ i (algebraMap C B a) = σ a)
    (g : C) (hg : σ g = 1) (b : Fin d → B)
    (hb : ∀ z : B, ∃ c : Fin d → C, ∑ j, c j • b j = g • z)
    (y : B) (hy : Function.Injective fun i => ρ i y) :
    (Matrix.of fun i j => ρ i (b j)).det ≠ 0 := by
  choose c hc using fun j : Fin d => hb (y ^ j.val)
  let U := Matrix.of fun i j => ρ i (b j)
  let V := Matrix.of fun i j => σ (c j i)
  have h : U * V = vandermonde (fun i => ρ i y) := by
    ext i j
    have he := congrArg (ρ i) (hc j)
    simp only [Algebra.smul_def, map_sum, map_mul, hs, hg, one_mul, map_pow] at he
    rw [Matrix.mul_apply]
    change ∑ r, ρ i (b r) * σ (c j r) = ρ i y ^ j.val
    rw [← he]
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  have hn := det_vandermonde_ne_zero_iff.mpr hy
  rw [← h, det_mul] at hn
  exact left_ne_zero_of_mul hn
end NormalChart
end
noncomputable section
namespace NormalChart
variable {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
theorem bounded_denominator {b x h : B} (hx : x ≠ 0) (hh : h ≠ 0)
    (hp : ∀ n : ℕ, x ^ n ∣ h * b ^ n) : x ∣ b := by
  let L := FractionRing B
  let j := algebraMap B L
  have hj : Function.Injective j := IsFractionRing.injective B L
  have hx' : j x ≠ 0 := by
    intro e
    exact hx (hj (e.trans (map_zero j).symm))
  have hi : IsAlmostIntegral B (j b / j x) := by
    refine ⟨h, mem_nonZeroDivisors_of_ne_zero hh, ?_⟩
    intro n
    obtain ⟨v, hv⟩ := hp n
    refine ⟨v, ?_⟩
    change j v = h • (j b / j x) ^ n
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hx')]
    change j v * j x ^ n = j h * j b ^ n
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hv, mul_comm v]
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi.isIntegral
  change j u = j b / j x at hu
  refine ⟨u, hj ?_⟩
  rw [map_mul, hu, mul_div_cancel₀ _ hx']
variable {A S C : Type*} [CommRing A] [Algebra A B]
    [CommRing S] [IsDomain S] [CommRing C] [Algebra S C]
    {ι : Type*} [Fintype ι]
private theorem reflect_powers (j : A →+* S) {x : A} (hx : j x ≠ 0)
    (hr : ∀ a, j x ∣ j a → x ∣ a) (n : ℕ) (a : A) (h : j x ^ n ∣ j a) :
    x ^ n ∣ a := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨b, rfl⟩ := hr a ((dvd_mul_right _ _).trans h)
    rw [map_mul, mul_dvd_mul_iff_left hx] at h
    rw [pow_succ']
    exact mul_dvd_mul_left x (ih b h)
theorem reflect_division (j : A →+* S) (φ : B →+* C)
    (v : Module.Basis ι A B) (x : A)
    (hx : algebraMap A B x ≠ 0) (hj : j x ≠ 0)
    (hr : ∀ a, j x ∣ j a → x ∣ a)
    (F : (ι → S) →ₗ[S] C) (hi : Function.Injective F)
    (he : ∀ b, F (fun i => j (v.equivFun b i)) = φ b)
    {N : ℕ} (hN : ∀ y : C, ∃ w, F w = j x ^ N • y)
    {b : B} {z : C} (hb : φ b = j x • z) :
    ∃ b' : B, b = x • b' := by
  let X := algebraMap A B x
  have hdiv (n : ℕ) : X ^ n ∣ X ^ N * b ^ n := by
    obtain ⟨w, hw⟩ := hN (z ^ n)
    have eq : (fun i => j (v.equivFun (x ^ N • b ^ n) i)) = j x ^ n • w := by
      apply hi
      rw [map_smul F, hw]
      have hscale : (fun i => j (v.equivFun (x ^ N • b ^ n) i)) =
          j x ^ N • (fun i => j (v.equivFun (b ^ n) i)) := by
        funext i
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_pow] <;> rfl
      rw [hscale, map_smul F, he, map_pow, hb, smul_pow, smul_comm]
    have hcoeff (i : ι) : x ^ n ∣ v.equivFun (x ^ N • b ^ n) i :=
      reflect_powers j hj hr _ _ ⟨w i, congrFun eq i⟩
    choose u hu using hcoeff
    refine ⟨v.equivFun.symm u, ?_⟩
    change (algebraMap A B x) ^ N * b ^ n =
      (algebraMap A B x) ^ n * v.equivFun.symm u
    rw [← map_pow, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    apply v.equivFun.injective
    rw [map_smul, map_smul, v.equivFun.apply_symm_apply]
    funext i
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hu i
  obtain ⟨b', hb'⟩ := bounded_denominator hx (pow_ne_zero N hx) hdiv
  exact ⟨b', by rw [Algebra.smul_def]; exact hb'⟩
theorem branch_surjective [Module.IsTorsionFree S C]
    (j : A →+* S) (φ : B →+* C) (v : Module.Basis ι A B) (x : A)
    (hx : algebraMap A B x ≠ 0) (hj : j x ≠ 0)
    (hr : ∀ a, j x ∣ j a → x ∣ a)
    (hs : ∀ s : S, ∃ a : A, ∃ u : S, s = j a + j x * u)
    (F : (ι → S) →ₗ[S] C) (hi : Function.Injective F)
    (he : ∀ b, F (fun i => j (v.equivFun b i)) = φ b)
    {N : ℕ} (hN : ∀ y : C, ∃ w, F w = j x ^ N • y) :
    Function.Surjective F := by
  have cancel (z : C) (w : ι → S) (hw : F w = j x • z) : ∃ w', F w' = z := by
    choose a u hu using fun i => hs (w i)
    let b := v.equivFun.symm a
    have hw' : w = (fun i => j (v.equivFun b i)) + j x • u := by
      rw [show v.equivFun b = a from v.equivFun.apply_symm_apply a]
      exact funext hu
    rw [hw', map_add, he, map_smul] at hw
    have hb : φ b = j x • (z - F u) := by
      rw [smul_sub]
      exact eq_sub_of_add_eq hw
    obtain ⟨c, hc⟩ := reflect_division j φ v x hx hj hr F hi he hN hb
    have hw'' : w = j x • ((fun i => j (v.equivFun c i)) + u) := by
      rw [hw', hc, map_smul, smul_add]
      congr 1
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    refine ⟨(fun i => j (v.equivFun c i)) + u, ?_⟩
    apply smul_right_injective C hj
    dsimp only; rw [← map_smul F, ← hw'', hw', map_add, he, map_smul, hw]
  have descend (n : ℕ) (z : C) (h : ∃ w, F w = j x ^ n • z) : ∃ w, F w = z := by
    induction n with
    | zero => simpa only [pow_zero, one_smul] using h
    | succ n ih =>
      obtain ⟨w, hw⟩ := h
      rw [pow_succ', mul_smul] at hw
      exact ih (cancel _ w hw)
  exact fun z => descend N z (hN z)
open Matrix
theorem branch_isomorphism [IsDiscreteValuationRing S] [DecidableEq ι]
    (j : A →+* S) (φ : B →+* C)
    (v : Module.Basis ι A B) (w : Module.Basis ι S C) (x : A)
    (hx : algebraMap A B x ≠ 0) (hj : Irreducible (j x))
    (hr : ∀ a, j x ∣ j a → x ∣ a)
    (hs : ∀ s : S, ∃ a : A, ∃ u : S, s = j a + j x * u)
    (M : Matrix ι ι S) (hd : M.det ≠ 0)
    (he : ∀ b, M.mulVec (fun i => j (v.equivFun b i)) = w.equivFun (φ b)) :
    IsUnit M := by
  letI : Module.Free S C := Module.Free.of_basis w
  let F : (ι → S) →ₗ[S] C := w.equivFun.symm.toLinearMap.comp M.mulVecLin
  have hF (a) : w.equivFun (F a) = M.mulVec a := w.equivFun.apply_symm_apply _
  have hi : Function.Injective F := by
    intro a b h
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    rw [← hF, ← hF, h]
  have he' (b : B) : F (fun i => j (v.equivFun b i)) = φ b := by
    apply w.equivFun.injective
    rw [hF, he]
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hd hj
  have hN (y : C) : ∃ a, F a = j x ^ N • y := by
    refine ⟨(u : S) • M.adjugate.mulVec (w.equivFun y), ?_⟩
    apply w.equivFun.injective
    rw [hF, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      map_smul, ← mul_smul, mul_comm (u : S), hu]
  have hsur := branch_surjective j φ v x hx hj.ne_zero hr hs F hi he' hN
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro a
  obtain ⟨b, hb⟩ := hsur (w.equivFun.symm a)
  exact ⟨b, by rw [← hF, hb, w.equivFun.apply_symm_apply]⟩
section Parameter
open scoped PowerSeries Polynomial
variable {k : Type*} [Field k]
def expansion (a : k) : k[X] →+* k⟦X⟧ :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.X + PowerSeries.C a)
theorem expansion_parameter (a : k) :
    expansion a (Polynomial.X - Polynomial.C a) = PowerSeries.X := by
  rw [map_sub]
  change Polynomial.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C a) Polynomial.X -
    Polynomial.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C a) (Polynomial.C a) = _
  rw [Polynomial.eval₂_X, Polynomial.eval₂_C, add_sub_cancel_right]
theorem expansion_const (a : k) (p : k[X]) :
    PowerSeries.constantCoeff (expansion a p) = p.eval a := by
  change PowerSeries.constantCoeff (p.eval₂ PowerSeries.C
    (PowerSeries.X + PowerSeries.C a)) = _
  have h : (PowerSeries.constantCoeff (R := k)).comp PowerSeries.C = RingHom.id k := by
    ext x
    exact PowerSeries.constantCoeff_C x
  rw [Polynomial.hom_eval₂, h, map_add, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, zero_add, Polynomial.eval₂_id]
theorem expansion_reflect (a : k) (p : k[X])
    (h : expansion a (Polynomial.X - Polynomial.C a) ∣ expansion a p) :
    Polynomial.X - Polynomial.C a ∣ p := by
  rw [expansion_parameter, PowerSeries.X_dvd_iff, expansion_const] at h
  exact Polynomial.dvd_iff_isRoot.mpr h
theorem expansion_approx (a : k) (s : k⟦X⟧) :
    ∃ p : k[X], ∃ u : k⟦X⟧,
      s = expansion a p + expansion a (Polynomial.X - Polynomial.C a) * u := by
  let p := Polynomial.C (PowerSeries.constantCoeff s)
  have h : PowerSeries.X ∣ s - expansion a p := by
    rw [PowerSeries.X_dvd_iff, map_sub, expansion_const, Polynomial.eval_C, sub_self]
  obtain ⟨u, hu⟩ := h
  refine ⟨p, u, ?_⟩
  rw [expansion_parameter, ← hu]
  abel
theorem local_discriminant [DecidableEq ι] (a : k) (p : k[X])
    (M H : Matrix ι ι k⟦X⟧) (hm : IsUnit M)
    (hp : expansion a p = (Mᵀ * H * M).det) {n : ℕ}
    {u : k⟦X⟧} (hu : IsUnit u) (hh : H.det = u * PowerSeries.X ^ n) :
    p.rootMultiplicity a = n := by
  have hm' := (Matrix.isUnit_iff_isUnit_det _).mp hm
  rw [det_mul, det_mul, det_transpose, hh] at hp
  let v := M.det * u * M.det
  have hv : IsUnit v := (hm'.mul hu).mul hm'
  have e : expansion a p = v * PowerSeries.X ^ n := by rw [hp]; unfold v; ring
  have hx : Prime (expansion a (Polynomial.X - Polynomial.C a)) := by
    rw [expansion_parameter]
    exact PowerSeries.X_prime
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact (mul_ne_zero hv.ne_zero (pow_ne_zero _ PowerSeries.X_prime.ne_zero)) e.symm
  have hdiv (m : ℕ) : m ≤ p.rootMultiplicity a ↔ m ≤ n := by
    rw [Polynomial.le_rootMultiplicity_iff hp0]
    have e' : (Polynomial.X - Polynomial.C a) ^ m ∣ p ↔
        expansion a (Polynomial.X - Polynomial.C a) ^ m ∣ expansion a p := by
      constructor
      · intro h
        simpa only [map_pow] using map_dvd (expansion a) h
      exact reflect_powers _ hx.ne_zero (expansion_reflect a) _ _
    rw [e', e, hv.dvd_mul_left, expansion_parameter,
      pow_dvd_pow_iff PowerSeries.X_prime.ne_zero PowerSeries.X_prime.not_unit]
  exact le_antisymm ((hdiv _).mp le_rfl) ((hdiv _).mpr le_rfl)
end Parameter
end NormalChart
end
noncomputable section
namespace NormalChart
open Matrix
variable {A B S C : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [CommRing C] [Algebra S C]
    {ι : Type*} [Fintype ι]
theorem comparison_vector (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C) (b : B) :
    (w.toMatrix (φ ∘ v)).mulVec (fun i => j (v.equivFun b i)) = w.equivFun (φ b) := by
  have h : φ b = ∑ i, j (v.equivFun b i) • φ (v i) := by
    conv_lhs => rw [← v.sum_equivFun b]
    simp only [map_sum, Algebra.smul_def, map_mul, hj]
  rw [h, map_sum]
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] <;> rfl
variable [IsDomain S] [DecidableEq ι]
private theorem trace_intertwine (L M N : Matrix ι ι S) (hm : M.det ≠ 0)
    (h : L * M = M * N) : N.trace = L.trace := by
  apply mul_left_cancel₀ hm
  calc
    M.det * N.trace = (M.adjugate * (M * N)).trace := by
      rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        trace_smul, smul_eq_mul]
    _ = (M.adjugate * (L * M)).trace := by rw [h]
    _ = M.det * L.trace := by
      rw [← Matrix.mul_assoc, trace_mul_cycle, mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, trace_smul, smul_eq_mul]
theorem comparison_trace (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C)
    (hd : (w.toMatrix (φ ∘ v)).det ≠ 0) (b : B) :
    j (Algebra.trace A B b) = Algebra.trace S C (φ b) := by
  rw [Algebra.trace_eq_matrix_trace v, Algebra.trace_eq_matrix_trace w,
    AddMonoidHom.map_trace]
  apply trace_intertwine _ _ _ hd
  rw [← Module.Basis.toMatrix_smul]
  ext i r
  rw [Module.Basis.toMatrix_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    ← map_mul, Matrix.mul_apply]
  have he := congrFun (comparison_vector j φ hj v w (b * v r)) i
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.equivFun_apply] using he.symm
theorem comparison_gram (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C)
    (hd : (w.toMatrix (φ ∘ v)).det ≠ 0) :
    let M := w.toMatrix (φ ∘ v)
    j.mapMatrix (Algebra.traceMatrix A v) = Mᵀ * Algebra.traceMatrix S w * M := by
  dsimp only
  rw [← Algebra.traceMatrix_of_matrix_vecMul, w.toMatrix_map_vecMul]
  ext i r
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
    comparison_trace j φ hj v w hd, map_mul] <;> rfl
theorem comparison_discriminant (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C)
    (hd : (w.toMatrix (φ ∘ v)).det ≠ 0) :
    let M := w.toMatrix (φ ∘ v)
    j (Algebra.discr A v) = (Mᵀ * Algebra.traceMatrix S w * M).det := by
  dsimp only
  rw [Algebra.discr_def, RingHom.map_det, comparison_gram j φ hj v w hd]
end NormalChart
end
noncomputable section
namespace NormalChart
open Matrix
variable {S C R : Type*} [CommRing S] [CommRing C] [Algebra S C]
    [Fintype R] [DecidableEq R] (e : R → ℕ) [∀ r, NeZero (e r)]
private def oppositePerm : Equiv.Perm (Σ r, Fin (e r)) where
  toFun i := ⟨i.1, -i.2⟩
  invFun i := ⟨i.1, -i.2⟩
  left_inv := by rintro ⟨r, i⟩; simp
  right_inv := by rintro ⟨r, i⟩; simp
theorem tame_trace (b : Module.Basis (Σ r, Fin (e r)) S C) (x : S)
    (ha : ∀ i j : (Σ r, Fin (e r)), i.1 ≠ j.1 → b i * b j = 0)
    (hm : ∀ r, ∀ i j : Fin (e r), b ⟨r, i⟩ * b ⟨r, j⟩ =
       (if i.val + j.val < e r then 1 else x) • b ⟨r, i + j⟩)
    (r : R) (i : Fin (e r)) :
    Algebra.trace S C (b ⟨r, i⟩) = if i = 0 then (e r : S) else 0 := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · by_cases hi : i = 0
    · subst i
      simp [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hm, Fin.isLt]
    rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hne : i + j ≠ j := fun h => hi (add_right_cancel (h.trans (zero_add j).symm))
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hm, map_smul,
      Finsupp.smul_apply, b.repr_self_apply]
    simp [hne]
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
      ha _ _ (show r ≠ s from Ne.symm hs), map_zero] <;> rfl
theorem tame_discriminant (b : Module.Basis (Σ r, Fin (e r)) S C) (x : S)
    (hu : ∀ r, IsUnit (e r : S))
    (ha : ∀ i j : (Σ r, Fin (e r)), i.1 ≠ j.1 → b i * b j = 0)
    (hm : ∀ r, ∀ i j : Fin (e r), b ⟨r, i⟩ * b ⟨r, j⟩ =
       (if i.val + j.val < e r then 1 else x) • b ⟨r, i + j⟩) :
    ∃ u : S, IsUnit u ∧ (Algebra.traceMatrix S b).det = u * x ^ (∑ r, (e r - 1)) := by
  let d := fun i : (Σ r, Fin (e r)) => if i.2 = 0 then 0 else (1 : ℕ)
  let g := fun i : (Σ r, Fin (e r)) => (e i.1 : S) * x ^ d i
  have hg : Algebra.traceMatrix S b = (diagonal g).submatrix id (oppositePerm e) := by
    ext ⟨r,i⟩ ⟨s,j⟩
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.submatrix_apply, id_eq]
    by_cases hrs : r = s
    · subst s
      rw [hm, map_smul, tame_trace e b x ha hm, smul_eq_mul]
      change _ = diagonal g ⟨r,i⟩ ⟨r,-j⟩
      by_cases h : i + j = 0
      · have h' : i = -j := eq_neg_of_add_eq_zero_left h
        rw [if_pos h, ← h', diagonal_apply_eq]
        by_cases hi : i = 0
        · have hj : j = 0 := by rw [hi, zero_add] at h; exact h
          rw [hi, hj]; simp [g, d, Fin.isLt, NeZero.ne (e r)]
        have hn : ¬ i.val + j.val < e r := by
          intro hlt
          have he := Fin.val_add_eq_of_add_lt hlt
          rw [h, Fin.val_zero] at he
          exact hi (Fin.ext (by rw [Fin.val_zero]; omega))
        rw [if_neg hn]
        simp [g, d, hi, mul_comm]
      · have hne : (⟨r, i⟩ : Σ r, Fin (e r)) ≠ ⟨r, -j⟩ := by
          intro he
          have hi : i = -j := by simpa using he
          exact h (by rw [hi, neg_add_cancel])
        rw [if_neg h, mul_zero, diagonal_apply_ne _ hne]
    · rw [ha _ _ hrs, map_zero]
      exact (diagonal_apply_ne _ (fun h => hrs (congrArg Sigma.fst h))).symm
  have hsum : ∑ i, d i = ∑ r, (e r - 1) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro r _
    change ∑ i : Fin (e r), (if i = 0 then 0 else (1 : ℕ)) = _
    calc
      _ = ∑ i : Fin (e r), if i ≠ 0 then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = 0 <;> simp [hi]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
  let s : S := ((Equiv.Perm.sign (oppositePerm e) : ℤ) : S)
  have hs : IsUnit s := (Equiv.Perm.sign (oppositePerm e)).isUnit.map (Int.castRingHom S)
  refine ⟨s * ∏ i : (Σ r, Fin (e r)), (e i.1 : S),
    hs.mul (IsUnit.prod_univ_iff.mpr fun i => hu _), ?_⟩
  rw [hg, det_permute', det_diagonal]
  dsimp only [g]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, ← mul_assoc] <;> rfl
end NormalChart
end
noncomputable section
namespace NormalChart
open PowerSeries
variable {k : Type*} [CommRing k] {n : ℕ} [NeZero n]
private theorem coefficient_split (a : Fin n → k⟦X⟧) (i : Fin n) (m : ℕ) :
    coeff (n * m + i.val) (∑ j, expand n (NeZero.ne n) (a j) * X ^ j.val) =
      coeff m (a i) := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [coeff_mul_X_pow, coeff_expand_mul]
  intro j _ hj
  rw [coeff_mul_X_pow']
  split_ifs with h
  · apply coeff_expand_of_not_dvd
    rintro ⟨s, hs⟩
    have he : n * m + i.val = n * s + j.val := by omega
    have he' := congrArg (fun a => a % n) he
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at he'
    exact hj (Fin.ext he'.symm)
  · rfl
theorem expansion_basis {D : Type*} [CommRing D] [Algebra k⟦X⟧ D]
    (φ : D ≃+* k⟦X⟧)
    (hφ : ∀ a : k⟦X⟧, φ (algebraMap k⟦X⟧ D a) = expand n (NeZero.ne n) a) :
    ∃ b : Module.Basis (Fin n) k⟦X⟧ D, ∀ i, φ (b i) = X ^ i.val := by
  let v := fun i : Fin n => φ.symm (X ^ i.val)
  have hsum (a : Fin n → k⟦X⟧) (i : Fin n) (m : ℕ) :
      coeff (n * m + i.val) (φ (∑ j, a j • v j)) = coeff m (a i) := by
    rw [map_sum φ]
    simp only [Algebra.smul_def, map_mul, hφ, v, RingEquiv.apply_symm_apply]
    exact coefficient_split a i m
  have hl : LinearIndependent k⟦X⟧ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply PowerSeries.ext
    intro m
    rw [← hsum a i m, ha, map_zero, map_zero, map_zero]
  have hs : ⊤ ≤ Submodule.span k⟦X⟧ (Set.range v) := by
    intro y _
    let a := fun i : Fin n => PowerSeries.mk (fun m => coeff (n * m + i.val) (φ y))
    have h : ∑ j, a j • v j = y := by
      apply φ.injective
      apply PowerSeries.ext
      intro r
      let i := (⟨r % n, Nat.mod_lt r (NeZero.pos n)⟩ : Fin n)
      have he := hsum a i (r / n)
      dsimp only [a, i] at he
      rw [coeff_mk, Nat.div_add_mod] at he
      exact he
    rw [← h]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j)))
  refine ⟨Module.Basis.mk hl hs, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact φ.apply_symm_apply _
variable {R : Type*} [Fintype R] [DecidableEq R] (e : R → ℕ) [∀ r, NeZero (e r)]
theorem product_basis {D : R → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k⟦X⟧ (D i)]
    (φ : ∀ i, D i ≃+* k⟦X⟧)
    (hφ : ∀ i a, φ i (algebraMap k⟦X⟧ (D i) a) = expand (e i) (NeZero.ne _) a) :
    ∃ b : Module.Basis (Σ r, Fin (e r)) k⟦X⟧ (∀ r, D r),
      (∀ r (i : Fin (e r)), φ r (b ⟨r, i⟩ r) = X ^ i.val) ∧
      (∀ i j : (Σ r, Fin (e r)), i.1 ≠ j.1 → b i * b j = 0) ∧
      (∀ r, ∀ i j : Fin (e r), b ⟨r, i⟩ * b ⟨r, j⟩ =
        (if i.val + j.val < e r then 1 else (X : k⟦X⟧)) • b ⟨r, i + j⟩) := by
  choose w hw using fun r => expansion_basis (φ r) (hφ r)
  refine ⟨Pi.basis w, ?_, ?_, ?_⟩
  · intro r i
    simpa only [Pi.basis_apply, Pi.single_eq_same] using hw r i
  · intro i j h
    funext r
    rw [Pi.mul_apply, Pi.basis_apply, Pi.basis_apply, Pi.zero_apply]
    by_cases hr : r = i.1
    · rw [Pi.single_eq_of_ne (show r ≠ j.1 from fun he => h (hr.symm.trans he)), mul_zero]
    · rw [Pi.single_eq_of_ne hr, zero_mul]
  · intro r i j
    funext s
    by_cases hs : s = r
    · subst s
      simp only [Pi.basis_apply, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_same]
      apply (φ r).injective
      rw [map_mul, hw, hw, ← pow_add, Algebra.smul_def, map_mul, hφ, hw]
      by_cases h : i.val + j.val < e r
      · rw [if_pos h, map_one, one_mul, Fin.val_add_eq_of_add_lt h]
      · rw [if_neg h, expand_X, ← pow_add, Fin.val_add_eq_ite, if_pos (le_of_not_gt h),
          Nat.add_sub_of_le (le_of_not_gt h)]
    · simp only [Pi.basis_apply, Pi.mul_apply, Pi.smul_apply, Pi.single_eq_of_ne hs,
        zero_mul, smul_zero]
def Branch (k : Type*) [CommRing k] (_ : ℕ) := PowerSeries k
instance (k : Type*) [CommRing k] (m : ℕ) : CommRing (Branch k m) :=
  inferInstanceAs (CommRing (PowerSeries k))
def raw (k : Type*) [CommRing k] (m : ℕ) : Branch k m ≃+* k⟦X⟧ :=
  RingEquiv.refl _
instance (k : Type*) [CommRing k] (m : ℕ) [NeZero m] : Algebra k⟦X⟧ (Branch k m) :=
  ((raw k m).symm.toRingHom.comp (expand m (NeZero.ne m)).toRingHom).toAlgebra
theorem raw_scalar (m : ℕ) [NeZero m] (a : k⟦X⟧) :
    raw k m (algebraMap k⟦X⟧ (Branch k m) a) = expand m (NeZero.ne m) a :=
  (raw k m).apply_symm_apply _
end NormalChart
end
namespace NormalChart
open Matrix
open scoped Polynomial PowerSeries
theorem separating_matrix {A B S C K ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [CommRing C] [Algebra S C] [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι]
    (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C)
    (σ : S →+* K) (ρ : ι → C →+* K)
    (hs : ∀ i a, ρ i (algebraMap S C a) = σ a)
    (y : B) (hy : Function.Injective fun i => ρ i (φ y)) :
    (w.toMatrix (φ ∘ v)).det ≠ 0 := by
  let V := Matrix.of fun i t => ρ i (φ (v t))
  let M := w.toMatrix (φ ∘ v)
  let P := Matrix.of fun i r => ρ i (w r)
  have hv : V.det ≠ 0 := by
    let e := Fintype.equivFin ι
    let v' := v.reindex e
    have hmat : Matrix.reindex e e V = Matrix.of fun i t => ((ρ (e.symm i)).comp φ) (v' t) := by ext i t; simp only [V, v', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Module.Basis.reindex_apply, RingHom.comp_apply]
    rw [← det_reindex_self e V, hmat]; exact distinct_conjugates (σ.comp j) (fun i => (ρ (e.symm i)).comp φ)
      (by intro i a; simp only [RingHom.comp_apply, hj, hs])
      1 (map_one _) v' (fun z => ⟨fun i => v'.repr z i, by rw [v'.sum_repr, one_smul]⟩)
      y (hy.comp e.symm.injective)
  have he : P * σ.mapMatrix M = V := by
    ext i t
    rw [Matrix.mul_apply]
    change ∑ r, ρ i (w r) * σ (w.repr (φ (v t)) r) = ρ i (φ (v t))
    have h := congrArg (ρ i) (w.sum_repr (φ (v t)))
    simp only [map_sum, Algebra.smul_def, map_mul, hs] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  intro h
  change M.det = 0 at h
  rw [← he, det_mul, ← σ.map_det, h, map_zero, mul_zero] at hv
  exact hv rfl
theorem exact_order {k B R K : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [Algebra k[X] B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    [Fintype R] [DecidableEq R] [CommRing K] [IsDomain K]
    (e : R → ℕ) [∀ r, NeZero (e r)]
    (v : Module.Basis (Σ r, Fin (e r)) k[X] B) (a : k)
    (φ : B →+* (∀ r, Branch k (e r)))
    (hj : ∀ p, φ (algebraMap k[X] B p) =
      algebraMap k⟦X⟧ (∀ r, Branch k (e r)) (expansion a p))
    (σ : k⟦X⟧ →+* K) (ρ : (Σ r, Fin (e r)) → (∀ r, Branch k (e r)) →+* K)
    (hs : ∀ i s, ρ i (algebraMap k⟦X⟧ (∀ r, Branch k (e r)) s) = σ s)
    (y : B) (hy : Function.Injective fun i => ρ i (φ y)) :
    (Algebra.discr k[X] v).rootMultiplicity a = ∑ r, (e r - 1) := by
  obtain ⟨w, _, ha, hm⟩ := product_basis e (fun r => raw k (e r))
    (fun r => raw_scalar (k := k) (e r))
  have hd := separating_matrix (expansion a) φ hj v w σ ρ hs y hy
  haveI : Module.Free k[X] B := Module.Free.of_basis v
  have hx : algebraMap k[X] B (Polynomial.X - Polynomial.C a) ≠ 0 := by
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] B)).mpr
      (Polynomial.X_sub_C_ne_zero a)
  have hunit := branch_isomorphism (expansion a) φ v w _ hx
    (by rw [expansion_parameter]; exact PowerSeries.X_irreducible)
    (expansion_reflect a) (expansion_approx a) _ hd (comparison_vector _ φ hj v w)
  have hu (r : R) : IsUnit (e r : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))
  obtain ⟨u, h, he⟩ := tame_discriminant e w PowerSeries.X hu ha hm
  exact local_discriminant a _ _ _ hunit (comparison_discriminant _ φ hj v w hd) h he
theorem supported_at_cusps {k : Type*} [Field k] [IsAlgClosed k]
    (p : k[X]) (hp : p ≠ 0) (cusps : Finset k) (n : k → ℕ)
    (hgood : ∀ a ∉ cusps, p.rootMultiplicity a = 0)
    (hbad : ∀ a ∈ cusps, p.rootMultiplicity a ≤ n a) :
    p ∣ ∏ a ∈ cusps, (Polynomial.X - Polynomial.C a) ^ n a := by
  classical
  have hn : ∏ a ∈ cusps, (Polynomial.X - Polynomial.C a) ^ n a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a))
  rw [IsAlgClosed.dvd_iff_roots_le_roots hp hn, Multiset.le_iff_count]
  intro a
  rw [Polynomial.count_roots, Polynomial.count_roots]
  by_cases ha : a ∈ cusps
  · rw [Polynomial.le_rootMultiplicity_iff hn]
    exact (pow_dvd_pow _ (hbad a ha)).trans (Finset.dvd_prod_of_mem _ ha)
  rw [hgood a ha]
  exact Nat.zero_le _
end NormalChart
noncomputable section
namespace NormalChart
open Matrix
variable {A B S C : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [CommRing C] [Algebra S C]
    {ι : Type*} [Fintype ι]
def gramNumerator (v : ι → B) (c : B → ι → A) : Matrix ι ι A :=
  of fun i r => (of fun a b => c (v i * v r * v b) a).trace
theorem chart_equation [DecidableEq ι] (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : ι → B) (c : B → ι → A) (g : A)
    (hc : ∀ z, ∑ i, c z i • v i = g • z)
    (w : Module.Basis ι S C) (z : ι → B) :
    w.toMatrix (φ ∘ v) * j.mapMatrix (of fun i r => c (z r) i) =
      j g • w.toMatrix (φ ∘ z) := by
  ext i r
  have he := congrArg (fun x => w.equivFun (φ x) i) (hc (z r))
  simp only [map_sum, Algebra.smul_def, map_mul, hj] at he
  simp only [← Algebra.smul_def, map_smul, Pi.smul_apply, Finset.sum_apply,
    Module.Basis.equivFun_apply] at he
  rw [Matrix.mul_apply]
  change ∑ s, w.repr (φ (v s)) i * j (c (z r) s) = j g * w.repr (φ (z r)) i
  exact (Finset.sum_congr rfl (fun s _ => mul_comm _ _)).trans he
variable [IsDomain S] [DecidableEq ι]
theorem chart_gram (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : ι → B) (c : B → ι → A) (g : A)
    (hc : ∀ z, ∑ i, c z i • v i = g • z)
    (w : Module.Basis ι S C)
    (hd : (w.toMatrix (φ ∘ v)).det ≠ 0) :
    let M := w.toMatrix (φ ∘ v)
    j.mapMatrix (gramNumerator v c) = j g • (Mᵀ * Algebra.traceMatrix S w * M) := by
  dsimp only
  rw [← Algebra.traceMatrix_of_matrix_vecMul, w.toMatrix_map_vecMul]
  ext i r
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, gramNumerator, Matrix.of_apply,
    AddMonoidHom.map_trace, Matrix.smul_apply, smul_eq_mul, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, Function.comp_apply, Function.comp_apply,
    ← map_mul, Algebra.trace_eq_matrix_trace w]; conv_rhs => rw [← smul_eq_mul, ← Matrix.trace_smul]
  apply trace_intertwine _ _ _ hd
  have he : φ (v i * v r) • (φ ∘ v) = φ ∘ (fun b => v i * v r * v b) := by
    funext b
    exact (map_mul φ (v i * v r) (v b)).symm
  rw [Matrix.smul_mul, ← Module.Basis.toMatrix_smul, he]
  exact (chart_equation j φ hj v c g hc w (fun b => v i * v r * v b)).symm
theorem chart_gram_divides (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : ι → B) (c : B → ι → A) (g : A) (hg : j g ≠ 0)
    (hc : ∀ z, ∑ i, c z i • v i = g • z)
    (w : Module.Basis ι S C) (u : S) (hu : IsUnit u)
    (b : ι → B) (hb : ∀ i, φ (b i) = u • w i) :
    j (gramNumerator v c).det ∣ j g ^ (3 * Fintype.card ι) * Algebra.discr S w := by
  let M := w.toMatrix (φ ∘ v)
  have he : w.toMatrix (φ ∘ b) = u • (1 : Matrix ι ι S) := by
    rw [← w.toMatrix_self]
    ext i r
    rw [Module.Basis.toMatrix_apply, Function.comp_apply, hb, map_smul,
      Matrix.smul_apply, Module.Basis.toMatrix_apply] <;> rfl
  have hp := chart_equation j φ hj v c g hc w b
  rw [he, smul_smul] at hp
  have hd := congrArg Matrix.det hp
  rw [det_mul, det_smul, det_one, mul_one, mul_pow] at hd
  have h0 : M.det ≠ 0 := by
    intro hx
    change M.det * _ = _ at hd
    rw [hx, zero_mul] at hd
    exact (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hu.ne_zero)) hd.symm
  have hdiv : M.det ∣ j g ^ Fintype.card ι := by
    apply (hu.pow (Fintype.card ι)).dvd_mul_right.mp
    exact ⟨(j.mapMatrix (of fun i r => c (b r) i)).det, hd.symm⟩
  rw [RingHom.map_det, chart_gram j φ hj v c g hc w h0, det_smul, det_mul, det_mul,
    det_transpose, Algebra.discr_def]
  convert mul_dvd_mul (dvd_refl (j g ^ Fintype.card ι))
    (mul_dvd_mul (mul_dvd_mul hdiv (dvd_refl (Algebra.traceMatrix S w).det)) hdiv) using 1
  ring
end NormalChart
namespace NormalChart
open scoped Polynomial
variable {R k K Ω : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field k]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
theorem reduce_divides (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x)
    (i : K →+* Ω) {D g F : R[X]} (hD : D.map π ≠ 0)
    (hg : g.map π = 1) (n : ℕ)
    (hd : D.map (i.comp (algebraMap R K)) ∣
      g.map (i.comp (algebraMap R K)) ^ n * F.map (i.comp (algebraMap R K))) :
    D.map π ∣ F.map π := by
  have hp : D.IsPrimitive := by
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    rintro x ⟨a, h⟩
    apply hπ
    intro hx
    apply hD
    rw [h, Polynomial.map_mul, Polynomial.map_C, hx, map_zero, zero_mul]
  have he : D ∣ g ^ n * F := by
    rw [hp.dvd_iff_fraction_map_dvd_fraction_map K, ← Polynomial.map_dvd_map' i,
      Polynomial.map_map, Polynomial.map_map, Polynomial.map_mul, Polynomial.map_pow]
    exact hd
  have h := map_dvd (Polynomial.mapRingHom π) he
  change D.map π ∣ (g ^ n * F).map π at h
  rwa [Polynomial.map_mul, Polynomial.map_pow, hg, one_pow, one_mul] at h
theorem branch_unimodular {S : Type*} [CommRing S] [IsDomain S]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M H : Matrix ι ι S) (hH : H.det ≠ 0)
    (hd : (M.transpose * H * M).det ∣ H.det) :
    IsUnit M := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at hd
  have h : M.det * M.det ∣ 1 := by
    apply (mul_dvd_mul_iff_right hH).mp
    rwa [one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_dvd_one ((dvd_mul_right _ _).trans h))
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
def Admissible (B : Type*) [CommRing B] [Algebra A B] (d : A) : Prop :=
  ∀ x : B, ∀ f : B[X], f.Monic →
    (f.scaleRoots (algebraMap A B d)).eval x = 0 → ∃ y : B, d • y = x
theorem admissible_one (B : Type*) [CommRing B] [Algebra A B] :
    Admissible B (1 : A) :=
  fun x _ _ _ => ⟨x, one_smul _ x⟩
variable [IsDomain A] [Module.IsTorsionFree A B]
theorem Admissible.mul {d e : A} (hd : Admissible B d) (he : Admissible B e)
    (hd0 : d ≠ 0) : Admissible B (d * e) := by
  intro x f hf hx
  rw [mul_comm, map_mul, scaleRoots_mul] at hx
  obtain ⟨y,rfl⟩ := hd x _ ((monic_scaleRoots_iff _).mpr hf) hx
  rw [Algebra.smul_def, scaleRoots_eval_mul, ← map_pow, ← Algebra.smul_def] at hx
  obtain ⟨z,hz⟩ := he y f hf ((smul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hd0))
  exact ⟨z, by rw [mul_smul, hz]⟩
theorem Admissible.pow {d : A} (hd : Admissible B d) (hd0 : d ≠ 0)
    (n : ℕ) : Admissible B (d ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact admissible_one _
  | succ n h => rw [pow_succ']; exact hd.mul h hd0
theorem Admissible.dvd {d e : A} (he : Admissible B e)
    (he0 : e ≠ 0) (h : d ∣ e) : Admissible B d := by
  obtain ⟨a,rfl⟩ := h
  intro x f hf hx
  have hz : (f.scaleRoots (algebraMap A B (d*a))).eval (a • x) = 0 := by
    rw [map_mul, scaleRoots_mul, Algebra.smul_def, scaleRoots_eval_mul, hx, mul_zero]
  obtain ⟨y,hy⟩ := he _ _ hf hz
  rw [mul_comm, mul_smul] at hy
  exact ⟨y, smul_right_injective B (right_ne_zero_of_mul he0) hy⟩
theorem Admissible.idempotent [Nontrivial B] {d : A} (hd : Admissible B d)
    {x : B} (hx : x * x = d • x) : ∃ y : B, d • y = x := by
  let f : B[X] := (X - C 0) * (X - C 1)
  have hm : f.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  apply hd x f hm
  dsimp only [f]
  rw [mul_scaleRoots' _ _ _ (by rw [(monic_X_sub_C (0 : B)).leadingCoeff, (monic_X_sub_C (1 : B)).leadingCoeff, one_mul]; exact one_ne_zero), X_sub_C_scaleRoots, X_sub_C_scaleRoots]
  rw [zero_mul, one_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
    sub_zero, mul_sub, hx, Algebra.smul_def, mul_comm x, sub_self]
theorem admissible_branches {I : Type*} {S : I → Type*} [∀ i, CommRing (S i)]
    [∀ i, IsDomain (S i)] [∀ i, IsIntegrallyClosed (S i)]
    (d : A) (φ : ∀ i, B →+* S i)
    (hn : ∀ i, φ i (algebraMap A B d) ≠ 0)
    (hr : ∀ x : B, (∀ i, φ i (algebraMap A B d) ∣ φ i x) → ∃ y : B, d • y = x) :
    Admissible B d := by
  intro x f hf hx
  apply hr
  intro i
  let U := S i
  let K := FractionRing U
  let j := algebraMap U K
  let s := φ i (algebraMap A B d)
  have hs : j s ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr (hn i)
  let z := j (φ i x) / j s
  have he : j s * z = j (φ i x) := mul_div_cancel₀ _ hs
  have hz : IsIntegral U z := by
    refine ⟨f.map (φ i), hf.map _, ?_⟩
    rw [eval₂_map]
    apply (mul_eq_zero_iff_left (pow_ne_zero f.natDegree hs)).mp
    change ((j.comp (φ i)) (algebraMap A B d)) ^ f.natDegree *
      eval₂ (j.comp (φ i)) z f = 0
    rw [← scaleRoots_eval₂_mul,
      show (j.comp (φ i)) (algebraMap A B d) * z = (j.comp (φ i)) x from he,
      eval₂_hom, hx, map_zero]
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  refine ⟨y, (IsFractionRing.injective U K) ?_⟩
  change j (φ i x) = j (s * y)
  change j y = z at hy
  rw [map_mul,hy,he]
end NormalChart
namespace NormalChart
open Matrix Polynomial
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
theorem trace_scaled {x : B} {c : A} (hx : x * x = c • x) (z : B) :
    c ∣ Algebra.trace A B (x * z) := by
  let V := LinearMap.ker (LinearMap.mul A B x - c • LinearMap.id)
  have hv (y : B) : y ∈ V ↔ x * y = c • y := by
    change x * y - c • y = 0 ↔ _
    exact sub_eq_zero
  let f : B →ₗ[A] V := (LinearMap.mul A B x).codRestrict V (by
    intro y
    rw [hv]
    change x * (x * y) = c • (x * y)
    rw [← mul_assoc, hx, smul_mul_assoc])
  let g : V →ₗ[A] B := (LinearMap.mul A B z).comp V.subtype
  let h : V →ₗ[A] V := g.codRestrict V (by
    intro y
    rw [hv]
    change x * (z * y.val) = c • (z * y.val)
    rw [mul_left_comm, (hv _).mp y.property, mul_smul_comm])
  have hg : Algebra.lmul A B (x * z) = g.comp f := by
    apply LinearMap.ext
    intro y
    change x * z * y = z * (x * y)
    rw [mul_comm x, mul_assoc]
  have hf : f.comp g = c • h := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change x * (z * y.val) = c • (z * y.val)
    rw [mul_left_comm, (hv _).mp y.property, mul_smul_comm]
  rw [Algebra.trace_apply, hg, LinearMap.trace_comp_comm', hf, map_smul, smul_eq_mul]
  exact dvd_mul_right _ _
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem trace_clear (b : Module.Basis ι A B) {c : A} {x : B}
    (h : ∀ i, c ∣ Algebra.trace A B (x * b i)) :
    ∃ y : B, c • y = Algebra.discr A b • x := by
  choose t ht using h
  let D := Algebra.traceMatrix A b
  have hv : D *ᵥ b.equivFun x = c • t := by
    rw [show D = Algebra.traceMatrix A b from rfl, Algebra.traceMatrix_of_basis_mulVec]
    exact funext ht
  refine ⟨b.equivFun.symm (D.adjugate *ᵥ t), b.equivFun.injective ?_⟩
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, ← Matrix.mulVec_smul, ← hv,
    mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] <;> rfl
theorem reduced_of_discriminant (b : Module.Basis ι A B)
    (hd : Algebra.discr A b ≠ 0) : IsReduced B := by
  apply (isReduced_iff_pow_one_lt 2 one_lt_two).mpr
  intro x hx
  have he : x * x = (0 : A) • x := by rw [← pow_two, hx, zero_smul]
  obtain ⟨y,hy⟩ := trace_clear b (fun i => trace_scaled he (b i))
  rw [zero_smul] at hy
  exact (smul_eq_zero.mp hy.symm).resolve_left hd
theorem divide_projection [Nontrivial B] (b : Module.Basis ι A B)
    (hd : Algebra.discr A b ≠ 0) (hr : Admissible B (Algebra.discr A b))
    {x : B} {c : A} (hc : c ≠ 0) (hx : x * x = c • x) :
    ∃ e : B, IsIdempotentElem e ∧ c • e = x := by
  let d := Algebra.discr A b
  obtain ⟨v,hv⟩ := trace_clear b (fun i => trace_scaled hx (b i))
  change c • v = d • x at hv
  have hxv : x * v = c • v := by
    apply smul_right_injective B hc
    calc
      c • (x * v) = x * (c • v) := (mul_smul_comm _ _ _).symm
      _ = d • (c • x) := by rw [hv, mul_smul_comm, hx]
      _ = c • (c • v) := by rw [smul_comm, ← hv]
  have hvv : v * v = d • v := by
    apply smul_right_injective B hc
    change c • (v * v) = c • (d • v); rw [← smul_mul_assoc, hv, smul_mul_assoc, hxv, smul_comm c]
  obtain ⟨e,he⟩ := hr.idempotent hvv
  have he' : c • e = x := by
    apply smul_right_injective B hd
    change d • (c • e) = d • x
    rw [smul_comm, he, hv]
  refine ⟨e, ?_, he'⟩
  change e * e = e
  apply smul_right_injective B hc
  change c • (e * e) = c • e; rw [← smul_mul_assoc, he']
  apply smul_right_injective B hc
  change c • (x * e) = c • x; rw [← mul_smul_comm, he', hx]
theorem domain_of_discriminant [Nontrivial B] (b : Module.Basis ι A B)
    (hd : Algebra.discr A b ≠ 0) (hr : Admissible B (Algebra.discr A b))
    (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsDomain B := by
  haveI : IsReduced B := reduced_of_discriminant b hd
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]; refine ⟨⟨?_⟩, inferInstance⟩
  intro a y hay
  obtain ⟨p,hp,hpa⟩ := IsIntegral.of_finite A a
  change aeval a p = 0 at hpa
  obtain ⟨q,hq,hq0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at hq hq0
  let c := q.coeff 0
  have hc : c ≠ 0 := mt X_dvd_iff.mpr hq0
  let x := aeval a q
  have hx : a * x = 0 := by
    rw [hq, map_mul, map_pow, aeval_X] at hpa
    apply IsReduced.eq_zero
    refine ⟨p.rootMultiplicity 0 + 1, ?_⟩
    rw [pow_succ', mul_pow, show x = aeval a q from rfl]
    change a * aeval a q * (a ^ _ * aeval a q ^ _) = 0
    rw [mul_assoc, ← mul_assoc (aeval a q), mul_comm (aeval a q) (a ^ _), hpa,
      zero_mul, mul_zero]
  obtain ⟨t,ht⟩ := (X_dvd_sub_C (p := q))
  have he : x - algebraMap A B c = a * aeval a t := by
    simpa only [x, c, map_sub, aeval_C, map_mul, aeval_X] using congrArg (aeval a) ht
  have hxx : x * x = c • x := by
    rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul, he, mul_right_comm, hx, zero_mul]
  obtain ⟨e,hid,he'⟩ := divide_projection b hd hr hc hxx
  rcases hconn e hid with h | h
  · right
    rw [h, smul_zero] at he'
    apply (smul_eq_zero.mp (show c • y = 0 from ?_)).resolve_left hc
    have hz := congrArg (fun r => r * y) he
    change (x - _) * y = _ * y at hz
    rw [← he', sub_mul, zero_mul, zero_sub, mul_right_comm, hay, zero_mul, neg_eq_zero] at hz
    rw [Algebra.smul_def]
    exact hz
  · left
    rw [h] at he'
    rw [← he', mul_smul_comm, mul_one] at hx
    exact (smul_eq_zero.mp hx).resolve_left hc
end NormalChart
namespace NormalChart
variable {A B T : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Nontrivial B] [Module.IsTorsionFree A B] [CommRing T]
theorem extend_at_cusp (j : B →+* T) (hj : Function.Injective j)
    {d : A} (hd : Admissible B d) (hd0 : d ≠ 0)
    (hu : IsUnit (j (algebraMap A B d))) {e : T} (he : IsIdempotentElem e)
    (h : ∃ n : ℕ, ∃ a : B, j a = j (algebraMap A B d) ^ n * e) :
    ∃ a : B, j a = e := by
  obtain ⟨n,a,ha⟩ := h
  have h2 : a * a = d ^ n • a := by
    apply hj
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, ha,
      mul_mul_mul_comm, he.eq, mul_assoc]
  obtain ⟨b,hb⟩ := (hd.pow hd0 n).idempotent h2
  refine ⟨b, (hu.pow n).mul_left_cancel ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, ← Algebra.smul_def, hb, ha, map_pow, map_pow]
end NormalChart
namespace NormalChart
open Polynomial
open scoped nonZeroDivisors
variable {A B : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
section FractionField
variable [IsDomain B] {L : Type*} [Field L] [Algebra A L] [Algebra B L]
    [IsScalarTower A B L] [IsFractionRing B L]
theorem clear_integral (b : Module.Basis ι A B) (x : L) (hx : IsIntegral B x) :
    ∃ z : B, algebraMap B L z = algebraMap A L (Algebra.discr A b) * x := by
  let K := FractionRing A
  haveI : FaithfulSMul A L := FaithfulSMul.trans A B L
  letI : Algebra K L := FractionRing.liftAlgebra A L
  haveI : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L := inferInstance
  haveI : FiniteDimensional K L := .of_isLocalization A B A⁰
  obtain ⟨⟨a,_,c,hc,rfl⟩,ha⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B A⁰) x
  change x * algebraMap B L (algebraMap A B c) = algebraMap B L a at ha
  rw [← IsScalarTower.algebraMap_apply, mul_comm] at ha
  have h (i : ι) : c ∣ Algebra.trace A B (a * b i) := by
    have hxi : IsIntegral A (x * algebraMap B L (b i)) :=
      isIntegral_trans _ (hx.mul isIntegral_algebraMap)
    have ht : IsIntegral A (Algebra.trace K L (x * algebraMap B L (b i))) :=
      Algebra.isIntegral_trace hxi
    obtain ⟨t,ht'⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
    refine ⟨t, IsFractionRing.injective A K ?_⟩
    rw [← Algebra.trace_localization (Rₘ := K) (Sₘ := L) A A⁰, map_mul (algebraMap B L) a (b i), map_mul (algebraMap A K) c t, ht', ← ha,
      mul_assoc, IsScalarTower.algebraMap_apply A K L c,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  obtain ⟨z,hz⟩ := trace_clear b h
  have hn : algebraMap A L c ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective A L) hc
  refine ⟨z, mul_left_cancel₀ hn ?_⟩
  conv_lhs => rw [IsScalarTower.algebraMap_apply A B L, ← map_mul,
    ← Algebra.smul_def,hz,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
  rw [mul_left_comm (algebraMap A L c),ha]
theorem normal_of_discriminant (b : Module.Basis ι A B)
    (hd : Algebra.discr A b ≠ 0) (hr : Admissible B (Algebra.discr A b)) :
    IsIntegrallyClosed B := by
  let K := FractionRing B
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨z,hz⟩ := clear_integral b x hx
  rw [IsScalarTower.algebraMap_apply A B K] at hz
  obtain ⟨p,hp,hpx⟩ := hx
  have h : (p.scaleRoots (algebraMap A B (Algebra.discr A b))).eval z = 0 := by
    apply IsFractionRing.injective B K
    rw [← eval₂_hom, hz, scaleRoots_eval₂_mul, hpx, mul_zero, map_zero]
  obtain ⟨y,hy⟩ := hr z p hp h
  have hd' := (map_ne_zero_iff (algebraMap A B)
    (FaithfulSMul.algebraMap_injective A B)).mpr hd
  have hd'' := (map_ne_zero_iff (algebraMap B K)
    (IsFractionRing.injective B K)).mpr hd'
  refine ⟨y, mul_left_cancel₀ hd'' ?_⟩
  rw [← map_mul, ← Algebra.smul_def, hy, hz]
end FractionField
theorem dedekind_of_discriminant [Nontrivial B] (b : Module.Basis ι A B)
    (hd : Algebra.discr A b ≠ 0) (hr : Admissible B (Algebra.discr A b))
    (hconn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsDedekindDomain B := by
  haveI : IsDomain B := domain_of_discriminant b hd hr hconn
  exact { IsNoetherianRing.of_finite A B, Ring.DimensionLEOne.of_isIntegral A B,
    normal_of_discriminant b hd hr with }
end NormalChart
end
noncomputable section
namespace NormalChart
open Matrix
open scoped Polynomial PowerSeries
section Reflection
variable {A B S C : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing S] [IsDomain S] [CommRing C] [Algebra S C]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem reflect_parameter (j : A →+* S) (φ : B →+* C)
    (hj : ∀ a, φ (algebraMap A B a) = algebraMap S C (j a))
    (v : Module.Basis ι A B) (w : Module.Basis ι S C)
    (hm : IsUnit (w.toMatrix (φ ∘ v)))
    (d : A) (hr : ∀ a, j d ∣ j a → d ∣ a)
    (x : B) (y : C) (hy : φ x = j d • y) :
    ∃ z : B, d • z = x := by
  let M := w.toMatrix (φ ∘ v)
  obtain ⟨u,hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hm) (w.equivFun y)
  have he := comparison_vector j φ hj v w x
  rw [hy, map_smul, ← hu, ← Matrix.mulVec_smul] at he
  have eq := Matrix.mulVec_injective_of_det_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hm).ne_zero he
  have hd (i : ι) : d ∣ v.equivFun x i := hr _ ⟨u i, congrFun eq i⟩
  choose z hz using hd
  refine ⟨v.equivFun.symm z, v.equivFun.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact (funext hz).symm
end Reflection
section Reduced
variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k[X] B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
def Cusp (k B : Type) [Field k] [CommRing B] [Algebra k[X] B] (a : k) (n : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (e : R → ℕ) (_ : ∀ r, NeZero (e r))
    (φ : B →+* (∀ r, Branch k (e r)))
    (σ : k⟦X⟧ →+* k⟦X⟧)
    (ρ : (Σ r, Fin (e r)) → (∀ r, Branch k (e r)) →+* k⟦X⟧) (y : B),
    Module.finrank k[X] B = Fintype.card (Σ r, Fin (e r)) ∧
    (∀ r, (e r : k) ≠ 0) ∧ n = ∑ r, (e r - 1) ∧
    (∀ p, φ (algebraMap k[X] B p) =
      algebraMap k⟦X⟧ (∀ r, Branch k (e r)) (expansion a p)) ∧
    (∀ i s, ρ i (algebraMap k⟦X⟧ (∀ r, Branch k (e r)) s) = σ s) ∧
    Function.Injective fun i => ρ i (φ y)
theorem Cusp.test {a : k} {n : ℕ} (h : Cusp k B a n) (b : Module.Basis ι k[X] B) :
    Algebra.discr k[X] b ≠ 0 ∧
      (expansion a (Algebra.discr k[X] b) ∣ PowerSeries.X ^ n →
        Admissible B (Polynomial.X - Polynomial.C a)) := by
  classical
  letI : Module.Free k[X] B := Module.Free.of_basis b
  obtain ⟨R,_,e,_,φ,σ,ρ,y,hc,hu,hn,hj,hs,hy⟩ := h
  let E : ι ≃ (Σ r, Fin (e r)) := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hc)
  let v := b.reindex E
  have hv : Algebra.discr k[X] v = Algebra.discr k[X] b := by
    rw [show v = b.reindex E from rfl, Module.Basis.coe_reindex, Algebra.discr_reindex]
  obtain ⟨w,_,ha,hm⟩ := product_basis e (fun r => raw k (e r))
    (fun r => raw_scalar (k := k) (e r))
  have hd := separating_matrix (expansion a) φ hj v w σ ρ hs y hy
  have hi := comparison_discriminant (expansion a) φ hj v w hd
  dsimp only at hi
  rw [hv] at hi
  have hunit (r : R) : IsUnit (e r : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]
    exact isUnit_iff_ne_zero.mpr (hu r)
  obtain ⟨u, hun, he⟩ := tame_discriminant e w PowerSeries.X hunit ha hm
  rw [← hn] at he
  have hne : (Algebra.traceMatrix k⟦X⟧ w).det ≠ 0 := by
    rw [he]
    exact mul_ne_zero hun.ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
  constructor
  · intro h0
    rw [h0, map_zero, det_mul, det_mul, det_transpose] at hi
    exact (mul_ne_zero (mul_ne_zero hd hne) hd) hi.symm
  intro hdiv
  have hi' : IsUnit (w.toMatrix (φ ∘ v)) := by
    apply branch_unimodular _ _ hne
    rw [← hi, he, hun.dvd_mul_left]
    exact hdiv
  let ψ (r : R) := (raw k (e r)).toRingHom.comp
    ((Pi.evalRingHom (fun r => Branch k (e r)) r).comp φ)
  let d := Polynomial.X - Polynomial.C a
  have hp (r) : ψ r (algebraMap k[X] B d) = PowerSeries.X ^ e r := by
    change raw k (e r) (φ (algebraMap k[X] B d) r) = _
    rw [hj, show expansion a d = PowerSeries.X from expansion_parameter a]
    exact (raw_scalar (e r) PowerSeries.X).trans (PowerSeries.expand_X _ _)
  apply admissible_branches (S := fun _ => k⟦X⟧) d ψ
    (fun r => by rw [hp]; exact pow_ne_zero _ PowerSeries.X_ne_zero)
  intro x hx
  choose t ht using hx
  apply reflect_parameter (expansion a) φ hj v w hi' d (expansion_reflect a) x
    (fun r => (raw k (e r)).symm (t r))
  funext r
  apply (raw k (e r)).injective
  rw [Pi.smul_apply, Algebra.smul_def, map_mul, raw_scalar, RingEquiv.apply_symm_apply,
    show expansion a d = PowerSeries.X from expansion_parameter a, PowerSeries.expand_X,
    ← hp]
  exact ht r
theorem cusp_product (s : Finset k) (n : k → ℕ) {a : k} (ha : a ∈ s) :
    expansion a (∏ t ∈ s, (Polynomial.X - Polynomial.C t) ^ n t) ∣ PowerSeries.X ^ n a := by
  classical
  have hu : IsUnit (∏ t ∈ s.erase a,
      expansion a ((Polynomial.X - Polynomial.C t) ^ n t)) := by
    apply IsUnit.prod_iff.mpr
    intro t ht
    rw [map_pow]
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff, expansion_const, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, isUnit_iff_ne_zero, sub_ne_zero]
    exact (Finset.mem_erase.mp ht).1.symm
  rw [map_prod, ← Finset.mul_prod_erase _ _ ha, map_pow, expansion_parameter]
  exact hu.mul_right_dvd.mpr (dvd_refl _)
theorem admissible_product (s : Finset k) (n : k → ℕ)
    [Module.IsTorsionFree k[X] B] (hc : ∀ a ∈ s, Admissible B (Polynomial.X - Polynomial.C a)) :
    Admissible B (∏ t ∈ s, (Polynomial.X - Polynomial.C t) ^ n t) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact admissible_one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hc a (Finset.mem_insert_self _ _)).pow (Polynomial.X_sub_C_ne_zero a) _).mul
      (ih (fun t ht => hc t (Finset.mem_insert_of_mem ht)))
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a))
theorem dedekind_at_cusps [Nontrivial B] (b : Module.Basis ι k[X] B)
    (s : Finset k) (n : k → ℕ) (hs : s.Nonempty) (hc : ∀ a ∈ s, Cusp k B a (n a))
    (hd : Algebra.discr k[X] b ∣ ∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ n a)
    (hconn : ∀ x : B, IsIdempotentElem x → x = 0 ∨ x = 1) :
    IsDedekindDomain B := by
  haveI : Module.Free k[X] B := Module.Free.of_basis b
  haveI : Module.Finite k[X] B := Module.Finite.of_basis b
  obtain ⟨a, ha⟩ := hs
  apply dedekind_of_discriminant b ((hc a ha).test b).1 _ hconn
  apply Admissible.dvd _ _ hd
  · exact admissible_product s n fun t ht => ((hc t ht).test b).2
      ((map_dvd (expansion t) hd).trans (cusp_product s n ht))
  · exact Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t)
end Reduced
end NormalChart
end
noncomputable section
namespace NormalChart
open Matrix
open scoped Polynomial
section TraceTransfer
variable {R k K Ω : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field k]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L A B : Type} [CommRing L] [Algebra R[X] L]
    [CommRing A] [Algebra (Polynomial Ω) A] [CommRing B] [Algebra k[X] B]
theorem transfer_bound
    (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x) (i : K →+* Ω)
    (j : L →+* A) (hj : ∀ p, j (algebraMap R[X] L p) =
      algebraMap (Polynomial Ω) A (p.map (i.comp (algebraMap R K))))
    (r : L →+* B) (hr : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] B (p.map π))
    (w : Module.Basis ι (Polynomial Ω) A) (b : Module.Basis ι k[X] B)
    (u : (Polynomial Ω)) (hu : IsUnit u) (z : ι → L) (hz : ∀ q, j (z q) = u • w q)
    (v : ι → L) (hv : ∀ q, r (v q) = b q)
    (g : R[X]) (hg : g.map π = 1) (hs : ∀ x, ∃ c : ι → R[X], ∑ q, c q • v q = g • x)
    (F : R[X]) (hF : Algebra.discr (Polynomial Ω) w ∣ F.map (i.comp (algebraMap R K)))
    (hd : Algebra.discr k[X] b ≠ 0) :
    Algebra.discr k[X] b ∣ F.map π := by
  choose c hc using hs
  let D := (gramNumerator v c).det
  let ρ := Polynomial.mapRingHom π
  have he : D.map π = Algebra.discr k[X] b := by
    have hm : b.toMatrix (r ∘ v) = 1 := by
      rw [show r ∘ v = b from funext hv, b.toMatrix_self]
    change ρ (gramNumerator v c).det = _
    have h := chart_gram ρ r hr v c g hc b (by rw [hm,det_one]; exact one_ne_zero)
    have hg' : ρ g = 1 := hg
    rw [RingHom.map_det,h,hm,hg',one_smul,transpose_one,one_mul,mul_one, Algebra.discr_def]
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hg
    exact zero_ne_one hg
  let I := i.comp (algebraMap R K)
  have hi : Function.Injective I := i.injective.comp (IsFractionRing.injective R K)
  have hg' : Polynomial.mapRingHom I g ≠ 0 :=
    (map_ne_zero_iff _ (Polynomial.map_injective I hi)).mpr hg0
  rw [← he] at hd ⊢
  apply reduce_divides π hπ i hd hg (3 * Fintype.card ι)
  exact (chart_gram_divides (Polynomial.mapRingHom I) j hj v c g hg' hc w u hu z hz).trans
    (mul_dvd_mul (dvd_refl _) hF)
end TraceTransfer
end NormalChart
end
noncomputable section
namespace NormalChart
open PowerSeries
open scoped PowerSeries Polynomial Classical
section Descent
variable {k B I : Type} [Field k] [CommRing B] {m e : ℕ}
theorem expand_inj (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (expand n hn (R := k)) := by
  intro f g h
  apply PowerSeries.ext
  intro i
  simpa only [coeff_expand_mul] using congrArg (coeff (n*i)) h
theorem contract_series (hm : m ≠ 0) (he : e ≠ 0) (hd : e ∣ m)
    {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (f : B →+* k⟦X⟧) (hf : ∀ x, rescale (ζ ^ e) (f x) = f x) :
    ∃ (hu : m/e ≠ 0) (g : B →+* k⟦X⟧), ∀ x, expand (m/e) hu (g x) = f x := by
  have hu : m/e ≠ 0 := fun h => hm (by rw [← Nat.mul_div_cancel' hd, h, mul_zero])
  let g : B → k⟦X⟧ := fun x => mk fun j => coeff (m/e * j) (f x)
  have hg (x : B) : expand (m/e) hu (g x) = f x := by
    apply PowerSeries.ext
    intro n
    by_cases hn : m/e ∣ n
    · obtain ⟨u,rfl⟩ := hn
      simp only [coeff_expand_mul,g,coeff_mk]
    rw [coeff_expand_of_not_dvd _ _ _ hn]
    by_contra hn'
    have h := congrArg (coeff n) (hf x)
    rw [coeff_rescale, ← pow_mul] at h
    have hpow : ζ ^ (e*n) = 1 := mul_right_cancel₀ (Ne.symm hn') (h.trans (one_mul _).symm)
    obtain ⟨u,hu'⟩ := (hz.pow_eq_one_iff_dvd _).mp hpow
    have hmn : e*n = e*(m/e * u) := by rw [← mul_assoc, Nat.mul_div_cancel' hd, hu']
    exact hn ⟨u, mul_left_cancel₀ he hmn⟩
  let j : B →+* k⟦X⟧ :=
    { toFun := g
      map_one' := by apply expand_inj _ hu; rw [hg,map_one,map_one]
      map_mul' := by intro x y; apply expand_inj _ hu; rw [map_mul,hg,hg,hg,map_mul]
      map_zero' := by apply expand_inj _ hu; rw [hg,map_zero,map_zero]
      map_add' := by intro x y; apply expand_inj _ hu; rw [map_add,hg,hg,hg,map_add] }
  exact ⟨hu,j,hg⟩
theorem iterate_sheet {ζ : k} {τ : Equiv.Perm I} {f : I → B →+* k⟦X⟧}
    (ht : ∀ i x, rescale ζ (f i x) = f (τ i) x) (n : ℕ) (i : I) (x : B) :
    rescale (ζ^n) (f i x) = f ((τ^n) i) x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,rescale_one] <;> rfl
  | succ n ih =>
    rw [pow_succ,pow_succ' τ,Equiv.Perm.mul_apply,← ht,← ih,rescale_rescale]
theorem sheet_period {ζ : k} {τ : Equiv.Perm I} {f : I → B →+* k⟦X⟧}
    (ht : ∀ i x, rescale ζ (f i x) = f (τ i) x)
    (hz : ζ ^ m = 1) (y : B) (hy : Function.Injective fun i => f i y) :
    τ ^ m = 1 := by
  ext i
  apply hy
  change f ((τ^m) i) y = f i y
  rw [← iterate_sheet ht,hz,rescale_one] <;> rfl
theorem expanded_fixed {c : k} (hm : m ≠ 0) (hc : c ^ m = 1) (x : k⟦X⟧) :
    rescale c (expand m hm x) = expand m hm x := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale]
  by_cases h : m ∣ n
  · obtain ⟨b,rfl⟩ := h
    rw [pow_mul,hc,one_pow,one_mul]
  rw [coeff_expand_of_not_dvd _ _ _ h,mul_zero]
theorem expand_tower (hm : m ≠ 0) (he : e ≠ 0) (hd : e ∣ m) (hu : m/e ≠ 0)
    (x : k⟦X⟧) : expand (m/e) hu (expand e he x) = expand m hm x := by
  rw [← expand_mul]
  have h : ∀ {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
      expand u hu x = expand v hv x := by
    rintro _ _ _ _ rfl
    rfl
  exact h _ _ (Nat.div_mul_cancel hd)
end Descent
section Build
variable {k B I R : Type} [Field k] [CommRing B] [Algebra k[X] B]
    [Fintype I] [Fintype R] {a : k} {m : ℕ}
theorem Cusp.of_cycles (hm : m ≠ 0) (hc : (m : k) ≠ 0)
    (hr : Module.finrank k[X] B = Fintype.card I)
    {ζ : k} (hz : IsPrimitiveRoot ζ m)
    (f : I → B →+* k⟦X⟧)
    (hb : ∀ i p, f i (algebraMap k[X] B p) = expand m hm (expansion a p))
    (y : B) (hy : Function.Injective fun i => f i y)
    (τ : Equiv.Perm I) (ht : ∀ i x, rescale ζ (f i x) = f (τ i) x)
    (e : R → ℕ) [∀ r, NeZero (e r)] (σ : (Σ r, Fin (e r)) ≃ I)
    (hd : ∀ r, e r ∣ m)
    (hs : ∀ r (i : Fin (e r)), σ ⟨r,i⟩ = (τ ^ i.val) (σ ⟨r,0⟩))
    (he : ∀ r, (τ ^ e r) (σ ⟨r,0⟩) = σ ⟨r,0⟩) :
    Cusp k B a (∑ r, (e r - 1)) := by
  have hfix (r : R) (x : B) :
      rescale (ζ ^ e r) (f (σ ⟨r,0⟩) x) = f (σ ⟨r,0⟩) x := by
    rw [iterate_sheet ht,he]
  choose u g hg using
    fun r => contract_series hm (NeZero.ne (e r)) (hd r) hz (f (σ ⟨r,0⟩)) (hfix r)
  let φ : B →+* (∀ r, Branch k (e r)) :=
    RingHom.pi fun r => (raw k (e r)).symm.toRingHom.comp (g r)
  let ρ : (Σ r, Fin (e r)) → (∀ r, Branch k (e r)) →+* k⟦X⟧ := fun i =>
    (rescale (ζ ^ i.2.val)).comp ((expand (m/e i.1) (u i.1)).toRingHom.comp
      ((raw k (e i.1)).toRingHom.comp
        (Pi.evalRingHom (fun r => Branch k (e r)) i.1)))
  refine ⟨R, inferInstance, e, inferInstance, φ, (expand m hm).toRingHom, ρ, y,
    hr.trans (Fintype.card_congr σ).symm, ?_, rfl, ?_, ?_, ?_⟩
  · intro r h
    apply hc
    obtain ⟨q,hq⟩ := hd r
    rw [hq,Nat.cast_mul,h,zero_mul]
  · intro p
    funext r
    apply (raw k (e r)).injective
    change raw k (e r) ((raw k (e r)).symm (g r (algebraMap k[X] B p))) =
      raw k (e r) (algebraMap k⟦X⟧ (Branch k (e r)) (expansion a p))
    rw [RingEquiv.apply_symm_apply,raw_scalar]
    apply expand_inj _ (u r)
    rw [hg,hb,expand_tower hm _ (hd r)]
  · rintro ⟨r,i⟩ s
    change rescale (ζ ^ i.val) (expand (m/e r) (u r)
      (raw k (e r) (algebraMap k⟦X⟧ (Branch k (e r)) s))) = expand m hm s
    rw [raw_scalar,expand_tower hm _ (hd r)]
    apply expanded_fixed
    rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · have hj (i : Σ r, Fin (e r)) : ρ i (φ y) = f (σ i) y := by
      obtain ⟨r,j⟩ := i
      change rescale (ζ ^ j.val) (expand (m/e r) (u r)
        (raw k (e r) ((raw k (e r)).symm (g r y)))) = f (σ ⟨r,j⟩) y
      rw [RingEquiv.apply_symm_apply,hg,iterate_sheet ht,← hs r j]
    intro i j h
    change ρ i (φ y) = ρ j (φ y) at h; rw [hj,hj] at h
    exact σ.injective (hy h)
theorem Cusp.unramified
    (hr : Module.finrank k[X] B = Fintype.card I)
    (f : I → B →+* k⟦X⟧)
    (hb : ∀ i p, f i (algebraMap k[X] B p) = expansion a p)
    (y : B) (hy : Function.Injective fun i => f i y) :
    Cusp k B a 0 := by
  let e : I → ℕ := fun _ => 1
  haveI : ∀ i, NeZero (e i) := fun _ => ⟨one_ne_zero⟩
  let σ : (Σ i, Fin (e i)) ≃ I :=
    { toFun := Sigma.fst
      invFun := fun i => ⟨i,0⟩
      left_inv := by rintro ⟨i,j⟩; have : j = 0 := Fin.eq_zero _; subst j; rfl
      right_inv := fun _ => rfl }
  have h := Cusp.of_cycles (a := a) (m := 1) one_ne_zero (by simp) hr
    (IsPrimitiveRoot.one (M := k)) f (by intro i p; rw [expand_one_apply,hb]) y hy
    1 (by intro i x; rw [rescale_one] <;> rfl) e σ (fun _ => dvd_refl _)
    (by intro i j; rw [one_pow] <;> rfl) (by intro i; rw [one_pow] <;> rfl)
  simpa [e] using h
theorem Cusp.discr_order [CharZero k] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] {n : ℕ} (h : Cusp k B a n) [DecidableEq I]
    (b : Module.Basis I k[X] B) :
    (Algebra.discr k[X] b).rootMultiplicity a = n := by
  classical
  obtain ⟨S,_,e,_,φ,σ,ρ,y,hc,_,rfl,hj,hs,hy⟩ := h
  let E : I ≃ (Σ r, Fin (e r)) :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hc)
  have hd := exact_order e (b.reindex E) a φ hj σ ρ hs y hy
  rwa [Module.Basis.coe_reindex,Algebra.discr_reindex] at hd
end Build
end NormalChart
end
noncomputable section
namespace AuxiliaryEquation
open scoped Polynomial Polynomial.Bivariate PowerSeries Classical
variable {R : Type} [CommRing R] [IsDomain R]
    {I : Type} [Fintype I] {m n : ℕ}
theorem clear_cusp (D N b : R⟦X⟧) (hD : D = PowerSeries.X ^ n * b)
    (hN : IsUnit (PowerSeries.constantCoeff N))
    {a : R} (hb : PowerSeries.constantCoeff b = a^m * PowerSeries.constantCoeff N) :
    ∃ B : R⟦X⟧, PowerSeries.constantCoeff B = a^m ∧
      D = PowerSeries.X ^ n * B * N := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp (PowerSeries.isUnit_iff_constantCoeff.mpr hN)
  refine ⟨b * u, ?_, ?_⟩
  · have hv := congrArg PowerSeries.constantCoeff hu
    rw [map_mul, map_one] at hv
    rw [map_mul, hb, mul_assoc, mul_comm (PowerSeries.constantCoeff N), hv, mul_one]
  rw [hD, mul_assoc, mul_assoc, hu, mul_one]
theorem cusp_orbit
    (hm : m ≠ 0) (hn : n ≠ 0) (hu : IsUnit (m : R))
    (q P : R[X][Y]) (hP : P.Monic) (hd : P.natDegree = q.natDegree)
    (hr : ∀ i, P.coeff i = (q.coeff i).reflect (q.natDegree-i))
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (U : R⟦X⟧) (hU : PowerSeries.constantCoeff U = 0) (h1 : PowerSeries.coeff 1 U = 1)
    (F : I → R⟦X⟧) (hp : P.map
      (Polynomial.aeval (R := R) (PowerSeries.expand m hm U)).toRingHom =
      ∏ i, (Polynomial.X - Polynomial.C (F i)))
    (N D : R[X]) (f : R[X] →ₐ[R] R⟦X⟧)
    (b : R⟦X⟧) (hD : f D = PowerSeries.X ^ n * b)
    (hN : IsUnit (PowerSeries.constantCoeff (f N)))
    {a : R} (ha : IsUnit a)
    (hc : PowerSeries.constantCoeff b = a^m * PowerSeries.constantCoeff (f N)) :
    ∃ G : I → R⟦X⟧,
      (pull q N D).map ((PowerSeries.expand m hm).comp f).toRingHom =
        ∏ i, (Polynomial.X - Polynomial.C (G i)) ∧
      ∀ (k : Type) [CommRing k] [IsDomain k] (π : R →+* k),
        Function.Injective (fun i => PowerSeries.map π (F i)) →
        Function.Injective (fun i => PowerSeries.map π (G i)) := by
  obtain ⟨B,hB,hD'⟩ := clear_cusp (f D) (f N) b hD hN hc
  obtain ⟨W,hW,hs⟩ := TameParameter.pullback hm hn hu U B hU h1 ha hB F P hp
  let e := (PowerSeries.expand m hm).comp f
  refine ⟨fun i => e N * W i, ?_, ?_⟩
  · refine split_at_poles q P hP hd hr hb N D e _ ?_ W hW
    change PowerSeries.expand m hm (f D) = _ * PowerSeries.expand m hm (f N)
    rw [hD', map_mul]
  intro k _ _ π h i j h'
  have hn' : PowerSeries.map π (e N) ≠ 0 :=
    (((PowerSeries.isUnit_iff_constantCoeff.mpr hN).map (PowerSeries.expand m hm)).map
      (PowerSeries.map π)).ne_zero
  dsimp only at h'; rw [map_mul, map_mul] at h'
  exact hs k π h (mul_left_cancel₀ hn' h')
def shift (a : R) : R[X] →ₐ[R] R⟦X⟧ :=
  Polynomial.aeval (R := R) (PowerSeries.X + PowerSeries.C a)
omit [IsDomain R] in theorem shift_eq (a : R) (p : R[X]) :
    shift a p = (Polynomial.taylor a p : R⟦X⟧) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Polynomial.coe_add,hp,hq]
  | monomial n c =>
    rw [shift,Polynomial.aeval_monomial,PowerSeries.algebraMap_apply,
      Polynomial.taylor_monomial,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C] <;> rfl
theorem shift_const (a : R) (p : R[X]) :
    PowerSeries.constantCoeff (shift a p) = p.eval a := by
  rw [shift_eq,Polynomial.constantCoeff_coe,Polynomial.taylor_coeff_zero]
theorem simple_zero (a : R) (V : R[X]) (hV : V.eval a = 0) (n : ℕ) :
    ∃ b : R⟦X⟧, shift a (V ^ n) = PowerSeries.X ^ n * b ∧
      PowerSeries.constantCoeff b = (V.derivative.eval a)^n := by
  obtain ⟨v,hv⟩ : Polynomial.X ∣ Polynomial.taylor a V :=
    Polynomial.X_dvd_iff.mpr ((Polynomial.taylor_coeff_zero _ _).trans hV)
  refine ⟨(v : R⟦X⟧)^n,?_,?_⟩
  · rw [map_pow,shift_eq,hv,Polynomial.coe_mul,Polynomial.coe_X,mul_pow]
  rw [map_pow,Polynomial.constantCoeff_coe,← Polynomial.taylor_coeff_one,hv]
  exact congrArg (fun x : R => x^n) (Polynomial.coeff_X_mul v 0).symm
theorem cusp_simple
    (hm : m ≠ 0) (hn : n ≠ 0) (hu : IsUnit (m : R))
    (q P : R[X][Y]) (hP : P.Monic) (hd : P.natDegree = q.natDegree)
    (hr : ∀ i, P.coeff i = (q.coeff i).reflect (q.natDegree-i))
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (U : R⟦X⟧) (hU : PowerSeries.constantCoeff U = 0) (h1 : PowerSeries.coeff 1 U = 1)
    (F : I → R⟦X⟧) (hp : P.map
      (Polynomial.aeval (R := R) (PowerSeries.expand m hm U)).toRingHom =
      ∏ i, (Polynomial.X - Polynomial.C (F i)))
    (N V : R[X]) (a : R) (hV : V.eval a = 0)
    (hN : IsUnit (N.eval a)) (hV' : IsUnit (V.derivative.eval a))
    {c : R} (hc : (V.derivative.eval a)^n = c^m * N.eval a) :
    ∃ G : I → R⟦X⟧,
      (pull q N (V^n)).map ((PowerSeries.expand m hm).comp (shift a)).toRingHom =
        ∏ i, (Polynomial.X - Polynomial.C (G i)) ∧
      ∀ (k : Type) [CommRing k] [IsDomain k] (π : R →+* k),
        Function.Injective (fun i => PowerSeries.map π (F i)) →
        Function.Injective (fun i => PowerSeries.map π (G i)) := by
  obtain ⟨b,hb1,hb2⟩ := simple_zero a V hV n
  have hu' : IsUnit (c^m * N.eval a) := hc ▸ hV'.pow n
  have hc' : IsUnit c := (isUnit_pow_iff hm).mp (isUnit_of_mul_isUnit_left hu')
  exact cusp_orbit hm hn hu q P hP hd hr hb U hU h1 F hp N (V^n)
    (shift a) b hb1 (by rw [shift_const]; exact hN) hc'
    (by rw [hb2,shift_const,hc])
end AuxiliaryEquation
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical nonZeroDivisors
section Restrict
variable {D I : Type} [CommRing D] [IsDomain D] [Fintype I]
theorem split_factor (p : D[X]) (hp : p.Monic) (F : I → D)
    (hi : Function.Injective F) (hd : p ∣ ∏ i, (X - C (F i))) :
    ∃ (J : Type) (_ : Fintype J) (g : J ↪ I),
      p.natDegree = Fintype.card J ∧ p = ∏ j, (X - C (F (g j))) := by
  classical
  let s := Finset.univ.image F
  have hr : (∏ i, (X - C (F i))).roots = s.val := by
    rw [← roots_prod_X_sub_C]
    dsimp only [s]
    rw [Finset.prod_image (fun _ _ _ _ h => hi h)]
  have hle : p.roots ≤ s.val := by
    rw [← hr]
    exact roots.le_of_dvd (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _) hd
  let t : Finset D := ⟨p.roots,Multiset.nodup_of_le hle s.nodup⟩
  have h (x : t) : ∃ i, F i = x.val := by
    have hs : x.val ∈ s := Multiset.mem_of_le hle x.property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
    exact ⟨i,hi⟩
  choose g hg using h
  have hgi : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext ((hg x).symm.trans ((congrArg F hxy).trans (hg y)))
  have hsplit : p.Splits := by
    have hprod : (∏ i, (X - C (F i))).Splits :=
      Polynomial.Splits.prod (fun _ _ => Polynomial.Splits.X_sub_C _)
    exact hprod.of_dvd (Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _) hd
  refine ⟨t,inferInstance,⟨g,hgi⟩,?_,?_⟩
  · rw [hsplit.natDegree_eq_card_roots,Fintype.card_coe] <;> rfl
  change p = ∏ j : t, (X - C (F (g j)))
  simp_rw [hg]
  rw [Finset.prod_coe_sort t (fun x => X - C x)]
  exact hsplit.eq_prod_roots_of_monic hp
end Restrict
section Lift
variable {A L D K B : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing L] [IsDomain L] [Algebra A L] [Algebra.IsIntegral A L]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field B] [Algebra A B] [Algebra K B] [Algebra L B]
    [IsFractionRing L B] [IsScalarTower A K B] [IsScalarTower A L B]
theorem generator_clear (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (z : L) : ∃ c : A, c ≠ 0 ∧ ∃ p : A[X], algebraMap A L c * z = aeval y p := by
  obtain ⟨q,hq⟩ := b.exists_eq_aeval' (algebraMap L B z)
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec A⁰ q
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp hc,IsLocalization.integerNormalization A⁰ q,?_⟩
  apply IsFractionRing.injective L B
  rw [map_mul,← IsScalarTower.algebraMap_apply,← aeval_algebraMap_apply,
    ← hy,← aeval_map_algebraMap K,he,AlgHom.map_smul_of_tower,← hq,Algebra.smul_def]
theorem sheet_ext (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (f : A →+* D) (hf : Function.Injective f) {φ ψ : L →+* D}
    (hφ : ∀ a, φ (algebraMap A L a) = f a)
    (hψ : ∀ a, ψ (algebraMap A L a) = f a) (h : φ y = ψ y) :
    φ = ψ := by
  have h₁ : φ.comp (algebraMap A L) = f := RingHom.ext hφ
  have h₂ : ψ.comp (algebraMap A L) = f := RingHom.ext hψ
  ext x
  obtain ⟨c,hc,p,hp⟩ := generator_clear (A := A) b y hy x
  apply mul_left_cancel₀ ((map_ne_zero_iff _ hf).mpr hc)
  calc
    f c * φ x = φ (algebraMap A L c * x) := by rw [map_mul,hφ]
    _ = ψ (algebraMap A L c * x) := by rw [hp,aeval_def,hom_eval₂,hom_eval₂,h₁,h₂,h]
    _ = _ := by rw [map_mul,hψ]
theorem sheet_lift (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (f : A →+* D) (hf : Function.Injective f) (s : D)
    (hs : ((minpoly A y).map f).eval s = 0) :
    ∃ φ : L →+* D, (∀ a, φ (algebraMap A L a) = f a) ∧ φ y = s := by
  let S := FractionRing D
  let j := algebraMap D S
  have hj : Function.Injective j := IsFractionRing.injective D S
  let i : K →+* S := IsFractionRing.lift (g := j.comp f) (hj.comp hf)
  letI : Algebra K S := i.toAlgebra
  have hi (a : A) : i (algebraMap A K a) = j (f a) :=
    IsFractionRing.lift_algebraMap (g := j.comp f) (hj.comp hf) a
  have hi' : (algebraMap K S).comp (algebraMap A K) = j.comp f := RingHom.ext hi
  have hm : minpoly K b.gen = (minpoly A y).map (algebraMap A K) := by
    rw [hy]
    exact minpoly.isIntegrallyClosed_eq_field_fractions K B (Algebra.IsIntegral.isIntegral y)
  have he : aeval (j s) (minpoly K b.gen) = 0 := by
    rw [hm,aeval_def,eval₂_map,hi',← hom_eval₂,← eval_map,hs,map_zero]
  let γ := b.lift (j s) he
  let τ : L →+* S := γ.toRingHom.comp (algebraMap L B)
  have hτ (a : A) : τ (algebraMap A L a) = j (f a) := by
    change γ (algebraMap L B (algebraMap A L a)) = _
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply A K B,γ.commutes]
    exact hi a
  have hτ' : (algebraMap D S).comp f = τ.comp (algebraMap A L) :=
    (RingHom.ext hτ).symm
  have ht (x : L) : IsIntegral D (τ x) :=
    IsIntegral.map_of_comp_eq f τ hτ' (Algebra.IsIntegral.isIntegral x)
  choose u hu using fun x => IsIntegrallyClosed.algebraMap_eq_of_integral (ht x)
  let φ : L →+* D :=
    { toFun := u
      map_one' := by apply hj; change algebraMap D S _ = algebraMap D S _; rw [hu,map_one,map_one]
      map_zero' := by apply hj; change algebraMap D S _ = algebraMap D S _; rw [hu,map_zero,map_zero]
      map_add' := by
        intro x z
        apply IsFractionRing.injective D S
        rw [map_add,hu,hu,hu,map_add]
      map_mul' := by
        intro x z
        apply IsFractionRing.injective D S
        rw [map_mul,hu,hu,hu,map_mul] }
  refine ⟨φ,fun a => hj ((hu _).trans (hτ a)),hj ((hu y).trans ?_)⟩
  change γ (algebraMap L B y) = j s
  rw [← hy]
  exact b.lift_gen _ _
end Lift
end NormalChart
end
noncomputable section
namespace A1Rotation
open Function
theorem cycles {I : Type} [Fintype I] {m : ℕ} (τ : Equiv.Perm I) (hτ : τ ^ m = 1) :
    ∃ (R : Type) (_ : Fintype R) (e : R → ℕ) (_ : ∀ r, NeZero (e r))
      (σ : (Σ r, Fin (e r)) ≃ I), (∀ r, e r ∣ m) ∧
      (∀ r (i : Fin (e r)), σ ⟨r,i⟩ = (τ ^ i.val) (σ ⟨r,0⟩)) ∧
      ∀ r, (τ ^ e r) (σ ⟨r,0⟩) = σ ⟨r,0⟩ := by
  classical
  let s := Equiv.Perm.SameCycle.setoid τ
  let R := Quotient s
  let q : I → R := Quotient.mk s
  let e (r : R) := minimalPeriod τ r.out
  have hpos (r : R) : 0 < e r :=
    minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts r.out)
  letI : ∀ r, NeZero (e r) := fun r => ⟨(hpos r).ne'⟩
  let f : (Σ r, Fin (e r)) → I := fun p => (τ ^ p.2.val) p.1.out
  have hq (r : R) (i : Fin (e r)) : q (f ⟨r,i⟩) = r := by
    calc
      _ = q r.out := by
        apply Quotient.sound
        change τ.SameCycle ((τ ^ i.val) r.out) r.out
        exact Equiv.Perm.sameCycle_pow_left.mpr Equiv.Perm.SameCycle.rfl
      _ = r := Quotient.out_eq r
  have hinj : Injective f := by
    rintro ⟨r,i⟩ ⟨t,j⟩ h
    have he : r = t := (hq r i).symm.trans ((congrArg q h).trans (hq t j))
    subst t
    have hij : i.val = j.val :=
      (iterate_eq_iterate_iff_of_lt_minimalPeriod
        (f := τ) (x := r.out) i.isLt j.isLt).mp h
    rw [Fin.ext hij]
  have hsurj : Surjective f := by
    intro x
    let r := q x
    have hs : τ.SameCycle r.out x :=
      Quotient.exact (show q r.out = q x from Quotient.out_eq r)
    obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
    refine ⟨⟨r,⟨n % e r,Nat.mod_lt n (hpos r)⟩⟩,?_⟩
    change (τ : I → I)^[n % minimalPeriod τ r.out] r.out = x
    rw [iterate_mod_minimalPeriod_eq]
    exact hn
  let σ := Equiv.ofBijective f ⟨hinj,hsurj⟩
  have hz (r : R) : σ ⟨r,0⟩ = r.out := rfl
  refine ⟨R,Fintype.ofFinite R,e,inferInstance,σ,?_,?_,?_⟩
  · intro r
    apply IsPeriodicPt.minimalPeriod_dvd
    change (τ ^ m) r.out = r.out
    rw [hτ] <;> rfl
  · intro r i
    rw [hz] <;> rfl
  · intro r
    rw [hz]
    exact isPeriodicPt_minimalPeriod τ r.out
end A1Rotation
end
noncomputable section
namespace NormalChart
open scoped Classical Polynomial Polynomial.Bivariate PowerSeries
open AuxiliaryEquation
section Width
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
def width (hm : m ≠ 0) (a : R) : R[X] →+* R⟦X⟧ :=
  ((PowerSeries.expand m hm).comp (shift a)).toRingHom
theorem width_inj (hm : m ≠ 0) (a : R) : Function.Injective (width hm a) := by
  intro p q h
  have hs : shift a p = shift a q := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.expand m hm (shift a p) = PowerSeries.expand m hm (shift a q) at h
    simpa only [PowerSeries.coeff_expand_mul] using
      congrArg (PowerSeries.coeff (m*n)) h
  rw [shift_eq,shift_eq] at hs
  exact Polynomial.taylor_injective a (Polynomial.coe_injective R hs)
theorem width_aeval (hm : m ≠ 0) (a : R) :
    width hm a = (Polynomial.aeval (R := R)
      (PowerSeries.expand m hm (PowerSeries.X + PowerSeries.C a))).toRingHom := by
  apply RingHom.ext
  intro p
  exact (Polynomial.aeval_algHom_apply (PowerSeries.expand m hm)
    (PowerSeries.X + PowerSeries.C a) p).symm
theorem width_map (hm : m ≠ 0) (a : R) (π : R →+* S) (p : R[X]) :
    PowerSeries.map π (width hm a p) = width hm (π a) (p.map π) := by
  change PowerSeries.map π (PowerSeries.expand m hm (shift a p)) =
    PowerSeries.expand m hm (shift (π a) (p.map π))
  rw [PowerSeries.map_expand]
  apply congrArg (PowerSeries.expand m hm)
  change PowerSeries.map π (Polynomial.aeval (R := R)
    (PowerSeries.X + PowerSeries.C a) p) = Polynomial.aeval (R := S)
      (PowerSeries.X + PowerSeries.C (π a)) (p.map π)
  have h : (PowerSeries.map π).comp (algebraMap R R⟦X⟧) =
      (algebraMap S S⟦X⟧).comp π := by
    apply RingHom.ext
    intro c
    exact PowerSeries.map_C _ _
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,h,map_add,PowerSeries.map_X,
    PowerSeries.map_C,Polynomial.aeval_def,Polynomial.eval₂_map]
theorem width_C (hm : m ≠ 0) (a c : R) :
    width hm a (Polynomial.C c) = PowerSeries.C c := by
  change PowerSeries.expand m hm (Polynomial.aeval (R := R)
    (PowerSeries.X + PowerSeries.C a) (Polynomial.C c)) = _
  rw [Polynomial.aeval_C,PowerSeries.algebraMap_apply,PowerSeries.expand_C] <;> rfl
theorem width_apply {k : Type} [Field k] (hm : m ≠ 0) (a : k) (p : k[X]) :
    width hm a p = PowerSeries.expand m hm (expansion a p) := by
  change PowerSeries.expand m hm (Polynomial.aeval (R := k)
    (PowerSeries.X + PowerSeries.C a) p) = _
  rw [Polynomial.aeval_def] <;> rfl
theorem width_fixed (hm : m ≠ 0) (a : R) {ζ : R} (hz : ζ ^ m = 1) (p : R[X]) :
    PowerSeries.rescale ζ (width hm a p) = width hm a p := by
  letI : NeZero m := ⟨hm⟩
  exact KummerBranches.fixed_expand (shift a p) ζ hz
theorem width_change {J : Type} [Fintype J]
    (hm : m ≠ 0) (a : R) (π : R →+* S)
    (p : R[X][Y]) (F : J → R⟦X⟧)
    (h : p.map (width hm a) = ∏ i, (Polynomial.X - Polynomial.C (F i))) :
    (p.map (Polynomial.mapRingHom π)).map (width hm (π a)) =
      ∏ i, (Polynomial.X - Polynomial.C (PowerSeries.map π (F i))) := by
  have hcomp : (width hm (π a)).comp (Polynomial.mapRingHom π) =
      (PowerSeries.map π).comp (width hm a) :=
    RingHom.ext fun x => (width_map hm a π x).symm
  rw [Polynomial.map_map,hcomp,← Polynomial.map_map,h]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
end Width
section Sheets
variable {R L K B I : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R[X]]
    [IsIntegrallyClosed R⟦X⟧] [CommRing L] [IsDomain L]
    [Algebra R[X] L] [Algebra.IsIntegral R[X] L]
    [Field K] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Field B] [Algebra R[X] B] [Algebra K B] [Algebra L B]
    [IsFractionRing L B] [IsScalarTower R[X] K B] [IsScalarTower R[X] L B]
    [Fintype I] {m : ℕ}
theorem lift_all (hm : m ≠ 0) (a : R)
    (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (F : I → R⟦X⟧)
    (h : (minpoly R[X] y).map (width hm a) =
      ∏ i, (Polynomial.X - Polynomial.C (F i)))
    {ζ : R} (hz : ζ ^ m = 1)
    (τ : Equiv.Perm I) (hτ : ∀ i, PowerSeries.rescale ζ (F i) = F (τ i)) :
    ∃ φ : I → L →+* R⟦X⟧,
      (∀ i p, φ i (algebraMap R[X] L p) = width hm a p) ∧
      (∀ i, φ i y = F i) ∧
      (∀ i z, PowerSeries.rescale ζ (φ i z) = φ (τ i) z) := by
  have hr (i : I) : ((minpoly R[X] y).map (width hm a)).eval (F i) = 0 := by
    rw [h,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self]
  choose φ hφ hyφ using fun i => sheet_lift b y hy _ (width_inj hm a) (F i) (hr i)
  refine ⟨φ,hφ,hyφ,?_⟩
  intro i z
  have e : (PowerSeries.rescale ζ).comp (φ i) = φ (τ i) := by
    refine sheet_ext b y hy _ (width_inj hm a) ?_ (hφ _) ?_
    · intro p
      rw [RingHom.comp_apply,hφ,width_fixed hm _ hz]
    rw [RingHom.comp_apply,hyφ,hyφ,hτ]
  exact DFunLike.congr_fun e z
end Sheets
section Reduced
variable {R k L T I : Type} [CommRing R] [Field k] [CommRing L] [Algebra R[X] L]
    [CommRing T] [Algebra k[X] T] {m : ℕ} {a ζ : R}
theorem reduce_sheets (hm : m ≠ 0) (π : R →+* k) (hπ : Function.Surjective π)
    (r : L →+* T) (hr : Function.Surjective r)
    (hk : ∀ x, r x = 0 → ∃ c : R, π c = 0 ∧ algebraMap R[X] L (Polynomial.C c) ∣ x)
    (hc : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (φ : I → L →+* R⟦X⟧)
    (hφ : ∀ i p, φ i (algebraMap R[X] L p) = width hm a p)
    (τ : Equiv.Perm I)
    (ht : ∀ i z, PowerSeries.rescale ζ (φ i z) = φ (τ i) z) :
    ∃ ψ : I → T →+* k⟦X⟧, (∀ i p, ψ i (algebraMap k[X] T p) =
      PowerSeries.expand m hm (expansion (π a) p)) ∧
      (∀ i z, ψ i (r z) = PowerSeries.map π (φ i z)) ∧
      (∀ i z, PowerSeries.rescale (π ζ) (ψ i z) = ψ (τ i) z) := by
  let w := fun i => (PowerSeries.map π).comp (φ i)
  have hw (i : I) : RingHom.ker r ≤ RingHom.ker (w i) := by
    intro x hx
    obtain ⟨c,hc,z,rfl⟩ := hk x (RingHom.mem_ker.mp hx)
    rw [RingHom.mem_ker]
    change PowerSeries.map π (φ i (algebraMap R[X] L (Polynomial.C c) * z)) = _
    rw [map_mul,hφ,width_C,map_mul,PowerSeries.map_C,hc,map_zero,zero_mul]
  let ψ := fun i => r.liftOfSurjective hr ⟨w i,hw i⟩
  have hψ (i : I) (z : L) : ψ i (r z) = PowerSeries.map π (φ i z) :=
    r.liftOfSurjective_comp_apply hr ⟨w i,hw i⟩ z
  refine ⟨ψ,?_,hψ,?_⟩
  · intro i p
    obtain ⟨q,rfl⟩ := Polynomial.map_surjective π hπ p
    rw [← hc,hψ,hφ,width_map,width_apply]
  intro i z
  obtain ⟨x,rfl⟩ := hr z
  rw [hψ,hψ,PowerSeries.rescale_map,ht]
end Reduced
section Pair
variable {R L K B I : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R[X]]
    [IsIntegrallyClosed R⟦X⟧] [CommRing L] [IsDomain L]
    [Algebra R[X] L] [Algebra.IsIntegral R[X] L]
    [Field K] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Field B] [Algebra R[X] B] [Algebra K B] [Algebra L B]
    [IsFractionRing L B] [IsScalarTower R[X] K B] [IsScalarTower R[X] L B]
    {Ω G E H : Type} [Field Ω] [CharZero Ω] [CommRing G] [IsDomain G]
    [Algebra (Polynomial Ω) G] [Algebra.IsIntegral (Polynomial Ω) G]
    [Field E] [Algebra (Polynomial Ω) E] [IsFractionRing (Polynomial Ω) E]
    [Field H] [Algebra (Polynomial Ω) H] [Algebra E H] [Algebra G H]
    [IsFractionRing G H] [IsScalarTower (Polynomial Ω) E H] [IsScalarTower (Polynomial Ω) G H]
    {k T : Type} [Field k] [CommRing T] [Algebra k[X] T]
    [Fintype I] {m : ℕ}
theorem cusp_pair (hm : m ≠ 0) (hm' : (m : k) ≠ 0) (a : R)
    (ι : R →+* Ω) (hi : Function.Injective ι)
    (π : R →+* k) (hπ : Function.Surjective π)
    (ζ : R) (hz : IsPrimitiveRoot ζ m) (hz' : IsPrimitiveRoot (π ζ) m)
    (r : L →+* T) (hr : Function.Surjective r)
    (hk : ∀ x, r x = 0 → ∃ c : R, π c = 0 ∧ algebraMap R[X] L (Polynomial.C c) ∣ x)
    (hc : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (c : PowerBasis E H) (v : G) (hv : c.gen = algebraMap G H v)
    (hmin : (minpoly R[X] y).map (Polynomial.mapRingHom ι) = minpoly (Polynomial Ω) v)
    (hT : Module.finrank k[X] T = (minpoly R[X] y).natDegree)
    (hG : Module.finrank (Polynomial Ω) G = (minpoly R[X] y).natDegree)
    (F : I → R⟦X⟧)
    (hF : Function.Injective fun i => PowerSeries.map π (F i))
    (hdiv : (minpoly R[X] y).map (width hm a) ∣
      ∏ i, (Polynomial.X - Polynomial.C (F i))) :
    ∃ n, Cusp k T (π a) n ∧ Cusp Ω G (ι a) n := by
  letI : NeZero m := ⟨hm⟩
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := R[X]) y)
  have hFi : Function.Injective F := fun i j h => hF (congrArg (PowerSeries.map π) h)
  obtain ⟨J,_,g,hdeg,hs⟩ := split_factor _ (hmon.map _) F hFi hdiv
  rw [hmon.natDegree_map] at hdeg
  let w : J → R⟦X⟧ := fun j => F (g j)
  have hw : Function.Injective w := hFi.comp g.injective
  obtain ⟨τ,hτ⟩ := KummerBranches.rotation (m := m) (PowerSeries.X + PowerSeries.C a)
    w hw (minpoly R[X] y) (by rw [← width_aeval hm]; exact hs) ζ hz.pow_eq_one
  obtain ⟨φ,hφ,hyφ,ht⟩ := lift_all hm a b y hy w hs hz.pow_eq_one τ hτ
  obtain ⟨ψ,hψ,hψ',ht'⟩ := reduce_sheets hm π hπ r hr hk hc φ hφ τ ht
  have hw' : Function.Injective fun i => ψ i (r y) := by
    intro i j h
    dsimp only at h; rw [hψ',hψ',hyφ,hyφ] at h
    exact g.injective (hF h)
  obtain ⟨C,_,e,_,σ,hd,hs',he⟩ := A1Rotation.cycles τ (sheet_period ht' hz'.pow_eq_one (r y) hw')
  refine ⟨_,Cusp.of_cycles hm hm' (hT.trans hdeg) hz' ψ hψ (r y) hw' τ ht' e σ hd hs' he,?_⟩
  have hζ : IsPrimitiveRoot (ι ζ) m := hz.map_of_injective hi
  let u : J → Ω⟦X⟧ := fun j => PowerSeries.map ι (w j)
  have hu : Function.Injective u := (PowerSeries.map_injective ι hi).comp hw
  have hsΩ : (minpoly (Polynomial Ω) v).map (width hm (ι a)) =
      ∏ i, (Polynomial.X - Polynomial.C (u i)) := by
    rw [← hmin]
    exact width_change hm a ι _ w hs
  have huτ (i : J) : PowerSeries.rescale (ι ζ) (u i) = u (τ i) := by
    dsimp only [u]
    rw [PowerSeries.rescale_map,hτ]
  obtain ⟨χ,hχ,hvχ,htχ⟩ := lift_all hm (ι a) c v hv u hsΩ hζ.pow_eq_one τ huτ
  refine Cusp.of_cycles hm (Nat.cast_ne_zero.mpr hm) (hG.trans hdeg) hζ χ ?_ v ?_
    τ htχ e σ hd hs' he
  · intro i p
    rw [hχ,width_apply]
  intro i j h
  dsimp only at h; rw [hvχ,hvχ] at h
  exact hu h
theorem finite_ordinary (a : Ω)
    (c : PowerBasis E H) (v : G) (hv : c.gen = algebraMap G H v)
    (hG : Module.finrank (Polynomial Ω) G = (minpoly (Polynomial Ω) v).natDegree)
    (F : I → Ω⟦X⟧) (hF : Function.Injective F)
    (hdiv : (minpoly (Polynomial Ω) v).map (width (m := 1) one_ne_zero a) ∣
      ∏ i, (Polynomial.X - Polynomial.C (F i))) :
    Cusp Ω G a 0 := by
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := (Polynomial Ω)) v)
  obtain ⟨J,_,g,hdeg,hs⟩ := split_factor _ (hmon.map _) F hF hdiv
  rw [hmon.natDegree_map] at hdeg
  obtain ⟨φ,hφ,hvφ,_⟩ := lift_all (m := 1) one_ne_zero a c v hv
    (fun i => F (g i)) hs (ζ := 1) (pow_one _) 1 (by intro i; rw [PowerSeries.rescale_one] <;> rfl)
  refine Cusp.unramified (hG.trans hdeg) φ ?_ v ?_
  · intro i p
    rw [hφ,width_apply,PowerSeries.expand_one_apply]
  intro i j h
  dsimp only at h; rw [hvφ,hvφ] at h
  exact g.injective (hF h)
end Pair
end NormalChart
end
noncomputable section
open Polynomial
namespace NormalChart
variable {A L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field L] [Algebra A L] [Module.IsTorsionFree A L]
theorem integral_of_two {t x : A} (ht : Prime t) (hx : ¬ t ∣ x) {z : L}
    (ha : IsIntegral A (t • z)) (hb : IsIntegral A (x • z)) :
    IsIntegral A z := by
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ dvd_zero _)
  let f := minpoly A (t • z)
  let g := minpoly A (x • z)
  have hf : f.Monic := minpoly.monic ha
  have e : f.scaleRoots x = g.scaleRoots t := by
    dsimp only [f, g]
    rw [← IsIntegrallyClosed.minpoly_smul hx0 ha,
      ← IsIntegrallyClosed.minpoly_smul ht.ne_zero hb, smul_comm]
  have hn : f.natDegree = g.natDegree := by
    simpa only [natDegree_scaleRoots] using congrArg natDegree e
  have hd (i : ℕ) : t ^ (f.natDegree - i) ∣ f.coeff i := by
    apply ht.pow_dvd_of_dvd_mul_right (b := x ^ (f.natDegree - i)) _
      (fun h => hx (ht.dvd_of_dvd_pow h))
    refine ⟨g.coeff i, ?_⟩
    have hh := congrArg (fun P : A[X] => P.coeff i) e
    simp only [coeff_scaleRoots, ← hn] at hh
    exact hh.trans (mul_comm _ _)
  let j := algebraMap A L
  have hj : Function.Injective j := FaithfulSMul.algebraMap_injective A L
  have ht0 : j t ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors j hj
    (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
  let p := (f.map j).scaleRoots (j t)⁻¹
  have hp : p.Monic := (monic_scaleRoots_iff _).mpr (hf.map _)
  have hl : p ∈ lifts j := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨a, ha'⟩ := hd i
    refine ⟨a, ?_⟩
    dsimp only [p]
    rw [coeff_scaleRoots, hf.natDegree_map, coeff_map, ha', map_mul, map_pow,
      inv_pow, mul_comm _ (j a), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0), mul_one]
  obtain ⟨q, hq, _, hq'⟩ := lifts_and_natDegree_eq_and_monic hl hp
  refine ⟨q, hq', ?_⟩
  have he : (f.map j).eval (j t * z) = 0 := by
    rw [eval_map]
    simpa only [aeval_def, Algebra.smul_def, j, f] using minpoly.aeval A (t • z)
  have hr := scaleRoots_eval_mul (f.map j) (j t * z) (j t)⁻¹
  rw [inv_mul_cancel_left₀ ht0, he, mul_zero] at hr
  rw [eval₂_eq_eval_map]
  change (q.map j).eval z = 0
  rw [hq]
  exact hr
theorem saturated {t x : A} (ht : Prime t) (hx : ¬ t ∣ x)
    {b c : integralClosure A L} (h : x • b = t • c) :
    ∃ d : integralClosure A L, t • d = b := by
  let z := b.val / algebraMap A L t
  have ht0 : algebraMap A L t ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective A L)
      (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
  have htz : t • z = b.val := by
    rw [Algebra.smul_def]
    exact mul_div_cancel₀ _ ht0
  have hxz : x • z = c.val := by
    apply smul_right_injective L ht.ne_zero
    change t • (x • z) = t • c.val; rw [smul_comm, htz]
    exact congrArg Subtype.val h
  have hz : IsIntegral A z := integral_of_two ht hx
    (by rw [htz]; exact b.property) (by rw [hxz]; exact c.property)
  exact ⟨⟨z, hz⟩, Subtype.ext htz⟩
variable {D N : Type*} [CommRing D] [IsDomain D] [AddCommGroup N] [Module D N]
theorem free_reduction [IsPrincipalIdealRing D] [Module.Finite D N]
    {t : A} (ht : Prime t) (π : A →+* D) (hp : Function.Surjective π)
    (hk : ∀ x : A, π x = 0 ↔ t ∣ x)
    (σ : integralClosure A L →+ N) (hs : Function.Surjective σ)
    (hm : ∀ x b, σ (x • b) = π x • σ b)
    (he : ∀ b, σ b = 0 ↔ ∃ c, t • c = b) :
    Module.Free D N := by
  haveI : Module.IsTorsionFree D N := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r n h
    obtain ⟨x, rfl⟩ := hp r
    obtain ⟨b, rfl⟩ := hs n
    by_cases hr : π x = 0
    · exact Or.inl hr
    obtain ⟨c, hc⟩ := (he _).mp ((hm _ _).trans h)
    exact Or.inr ((he _).mpr (saturated ht (fun d => hr ((hk _).mpr d)) hc.symm))
  infer_instance
omit [IsIntegrallyClosed A] in
theorem lift_basis [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.IsTorsionFree A M]
    [Module.Finite A M] {t : A} (ht : Prime t)
    (π : A →+* D) (hp : Function.Surjective π)
    (hk : ∀ x : A, π x = 0 ↔ t ∣ x)
    (σ : M →+ N) (hm : ∀ x : A, ∀ b, σ (x • b) = π x • σ b)
    (he : ∀ b, σ b = 0 ↔ ∃ c, t • c = b)
    {ι : Type*} [Fintype ι] (u : Module.Basis ι D N)
    (v : ι → M) (hv : ∀ i, σ (v i) = u i) :
    LinearIndependent A v ∧
      ∃ g : A, π g = 1 ∧ ∀ b : M, ∃ a : ι → A, ∑ i, a i • v i = g • b := by
  classical
  let I := Ideal.span ({t} : Set A)
  let f := Fintype.linearCombination A v
  have hf (a : ι → A) : σ (f a) = ∑ i, π (a i) • u i := by
    simp only [f, Fintype.linearCombination_apply, map_sum, hm, hv]
  have hg (g : A) (h : g - 1 ∈ I) : π g = 1 := by
    have h0 := (hk _).mpr (Ideal.mem_span_singleton.mp h)
    rwa [map_sub, map_one, sub_eq_zero] at h0
  constructor
  · have hle : LinearMap.ker f ≤ I • LinearMap.ker f := by
      intro a ha
      have ha0 : f a = 0 := ha
      have h0 : ∑ i, π (a i) • u i = 0 := by rw [← hf, ha0, map_zero]
      have hdiv (i : ι) : t ∣ a i := (hk _).mp
        ((Fintype.linearIndependent_iff.mp u.linearIndependent) _ h0 i)
      choose c hc using hdiv
      have heq : a = t • c := funext hc
      rw [heq] at ha0 ⊢
      rw [map_smul] at ha0
      have hc0 : c ∈ LinearMap.ker f := (smul_eq_zero.mp ha0).resolve_left ht.ne_zero
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hc0
    obtain ⟨g, hmem, hkill⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _
        (IsNoetherian.noetherian _) hle
    have hg0 : g ≠ 0 := by
      intro e
      have hh := hg g hmem
      rw [e, map_zero] at hh
      exact zero_ne_one hh
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    exact fun a ha => (smul_eq_zero.mp (hkill a ha)).resolve_left hg0
  · have hle : (⊤ : Submodule A M) ≤ LinearMap.range f ⊔ I • (⊤ : Submodule A M) := by
      intro b _
      choose a ha using fun i => hp (u.repr (σ b) i)
      have hb : σ (b - f a) = 0 := by rw [map_sub, hf]; simp only [ha, u.sum_repr, sub_self]
      obtain ⟨c, hc⟩ := (he _).mp hb
      refine Submodule.mem_sup.mpr ⟨f a, ⟨a, rfl⟩, t • c,
        Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t)
          (show c ∈ (⊤ : Submodule A M) from trivial), ?_⟩
      rw [hc]
      abel
    obtain ⟨g, hmem, hspan⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (Module.Finite.fg_top (R := A) (M := M)) le_rfl hle
    refine ⟨g, hg g hmem, fun b => ?_⟩
    obtain ⟨a, ha⟩ := hspan (Submodule.smul_mem_pointwise_smul b g ⊤ (by trivial))
    exact ⟨a, (Fintype.linearCombination_apply _ _ _).symm.trans ha⟩
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical
section Rank
variable {A L D T : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [AddCommGroup L] [Module A L] [Module.IsTorsionFree A L] [Module.Finite A L]
    [CommRing D] [IsDomain D] [AddCommGroup T] [Module D T]
theorem rank_lift {ι : Type} [Fintype ι] (v : ι → L) (hv : LinearIndependent A v)
    (g : A) (hg : g ≠ 0) (h : ∀ x : L, ∃ a : ι → A, ∑ i, a i • v i = g • x) :
    Module.finrank A L = Fintype.card ι := by
  apply le_antisymm _ hv.fintype_card_le_finrank
  rw [← finrank_top A L,← finrank_span_eq_card hv]
  apply LinearMap.finrank_le_of_isSMulRegular _ _ (smul_right_injective L hg)
  intro x _
  obtain ⟨a,ha⟩ := h x
  rw [← ha]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))
theorem lift_from_reduction {t : A} (ht : Prime t)
    (π : A →+* D) (hp : Function.Surjective π)
    (hk : ∀ x : A, π x = 0 ↔ t ∣ x)
    (σ : L →+ T) (hs : Function.Surjective σ)
    (hm : ∀ x b, σ (x • b) = π x • σ b)
    (he : ∀ b, σ b = 0 ↔ ∃ c, t • c = b)
    {ι : Type} [Fintype ι] (u : Module.Basis ι D T) :
    Module.finrank D T = Module.finrank A L ∧
    ∃ (v : ι → L) (g : A), (∀ i, σ (v i) = u i) ∧ π g = 1 ∧
      ∀ x : L, ∃ c : ι → A, ∑ i, c i • v i = g • x := by
  choose v hv using fun i => hs (u i)
  obtain ⟨hi,g,hg,h⟩ := lift_basis ht π hp hk σ hm he u v hv
  have hg0 : g ≠ 0 := by
    intro e
    rw [e,map_zero] at hg
    exact zero_ne_one hg
  exact ⟨(Module.finrank_eq_card_basis u).trans (rank_lift v hi g hg0 h).symm,v,g,hv,hg,h⟩
end Rank
section Power
variable {A L K B : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing L] [IsDomain L] [Algebra A L] [Algebra.IsIntegral A L]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field B] [Algebra A B] [Algebra K B] [Algebra L B]
    [IsFractionRing L B] [IsScalarTower A K B] [IsScalarTower A L B]
theorem power_rank (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y) :
    Module.finrank A L = (minpoly A y).natDegree := by
  have h := Algebra.IsIntegral.isIntegral (R := A) y
  rw [← IsFractionRing.finrank_eq A K L B,b.finrank,← b.natDegree_minpoly,hy,
    minpoly.isIntegrallyClosed_eq_field_fractions K B h,(minpoly.monic h).natDegree_map]
end Power
section Reduced
variable {R E k L T : Type} [CommRing R] [IsDomain R] [Field k]
    [CommRing L] [Algebra R[X] L] [CommRing T]
theorem coeff_kernel (π : R →+* k) {t : R} (h : ∀ x, π x = 0 ↔ t ∣ x) (p : R[X]) :
    p.map π = 0 ↔ C t ∣ p := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro hp i
    apply (h _).mp
    rw [← coeff_map π,hp,coeff_zero]
  intro hp
  ext i
  rw [coeff_map,coeff_zero]
  exact (h _).mpr (hp i)
theorem reduction_algebra (π : R →+* k) (hp : Function.Surjective π)
    {t : R} (h : ∀ x, π x = 0 ↔ t ∣ x)
    (r : L →+* T) (hr : ∀ x, r x = 0 ↔ algebraMap R[X] L (C t) ∣ x) :
    ∃ _ : Algebra k[X] T,
      ∀ p : R[X], r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π) := by
  let f := Polynomial.mapRingHom π
  let g := r.comp (algebraMap R[X] L)
  have hf : Function.Surjective f := Polynomial.map_surjective π hp
  have hk : RingHom.ker f ≤ RingHom.ker g := by
    intro p h'
    rw [RingHom.mem_ker]
    exact (hr _).mpr (map_dvd _ ((coeff_kernel π h p).mp (RingHom.mem_ker.mp h')))
  let j := f.liftOfSurjective hf ⟨g,hk⟩
  exact ⟨j.toAlgebra,fun p => (f.liftOfSurjective_comp_apply hf ⟨g,hk⟩ p).symm⟩
variable [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field E] [Algebra R[X] E] [Module.IsTorsionFree R[X] E]
    [Module.Finite R[X] (integralClosure R[X] E)] [Algebra k[X] T]
theorem reduction_basis (π : R →+* k) (hp : Function.Surjective π)
    {t : R} (ht : Prime t) (h : ∀ x, π x = 0 ↔ t ∣ x)
    (r : integralClosure R[X] E →+* T) (hs : Function.Surjective r)
    (hr : ∀ x, r x = 0 ↔ algebraMap R[X] (integralClosure R[X] E) (C t) ∣ x)
    (hc : ∀ p, r (algebraMap R[X] (integralClosure R[X] E) p) = algebraMap k[X] T (p.map π)) :
    Module.Finite k[X] T ∧ Module.Free k[X] T ∧
    Module.finrank k[X] T = Module.finrank R[X] (integralClosure R[X] E) ∧
    ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι k[X] T),
      ∃ (v : ι → integralClosure R[X] E) (g : R[X]), (∀ i, r (v i) = b i) ∧ g.map π = 1 ∧
        ∀ x, ∃ c : ι → R[X], ∑ i, c i • v i = g • x := by
  let f := Polynomial.mapRingHom π
  have hf : Function.Surjective f := Polynomial.map_surjective π hp
  have hm (p : R[X]) (x : integralClosure R[X] E) : r (p • x) = f p • r x := by
    rw [Algebra.smul_def,map_mul,hc,Algebra.smul_def] <;> rfl
  have he (x : integralClosure R[X] E) : r x = 0 ↔ ∃ y, C t • y = x := by
    rw [hr,dvd_def]
    simp only [Algebra.smul_def,eq_comm]
  let σ : integralClosure R[X] E →ₛₗ[f] T := { r.toAddMonoidHom with map_smul' := hm }
  haveI : Module.Finite k[X] T := Module.Finite.of_surjective σ hs
  have ht' := Polynomial.prime_C_iff.mpr ht
  haveI : Module.Free k[X] T := free_reduction ht' f hf (coeff_kernel π h)
    r.toAddMonoidHom hs hm he
  have aux {ι : Type} [Fintype ι] (b : Module.Basis ι k[X] T) :=
    lift_from_reduction ht' f hf (coeff_kernel π h) r.toAddMonoidHom hs hm he b
  exact ⟨inferInstance,inferInstance,(aux (Module.finBasis k[X] T)).1,
    fun _ _ b => (aux b).2⟩
end Reduced
end NormalChart
end
noncomputable section
namespace NormalChart
open scoped Classical Polynomial
section Weights
variable {R k : Type} [CommRing R] [Field k]
def weight (s : Finset R) (n : R → ℕ) (π : R →+* k) (x : k) : ℕ :=
  if h : ∃ a ∈ s, π a = x then n h.choose else 0
theorem weight_apply {s : Finset R} (n : R → ℕ) (π : R →+* k)
    (hi : Set.InjOn π (↑s : Set R)) {x : R} (hx : x ∈ s) :
    weight s n π (π x) = n x := by
  have h : ∃ a ∈ s, π a = π x := ⟨x,hx,rfl⟩
  rw [weight,dif_pos h,hi h.choose_spec.1 hx h.choose_spec.2]
theorem weight_map (s : Finset R) (n : R → ℕ) (π : R →+* k)
    (hi : Set.InjOn π (↑s : Set R)) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)^n a).map π =
      ∏ b ∈ s.image π, (Polynomial.X - Polynomial.C b)^weight s n π b := by
  rw [Finset.prod_image hi,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro a ha
  rw [weight_apply n π hi ha,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C]
end Weights
section Criterion
variable {R k K Ω : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field k]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {L G T : Type} [CommRing L] [Algebra R[X] L]
    [CommRing G] [Algebra (Polynomial Ω) G] [IsDomain G] [IsNoetherianRing G] [IsIntegrallyClosed G]
    [CommRing T] [Algebra k[X] T]
theorem compare_fibres
    (π : R →+* k) (hπ : ∀ x, π x ≠ 0 → IsUnit x) (i : K →+* Ω)
    (j : L →+* G) (hj : ∀ p, j (algebraMap R[X] L p) =
      algebraMap (Polynomial Ω) G (p.map (i.comp (algebraMap R K))))
    (r : L →+* T) (hr : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (w : Module.Basis ι (Polynomial Ω) G) (b : Module.Basis ι k[X] T)
    (u : (Polynomial Ω)) (hu : IsUnit u) (z : ι → L) (hz : ∀ q, j (z q) = u • w q)
    (v : ι → L) (hv : ∀ q, r (v q) = b q)
    (g : R[X]) (hg : g.map π = 1) (hs : ∀ x, ∃ c : ι → R[X], ∑ q, c q • v q = g • x)
    (s : Finset R) (hs₀ : s.Nonempty) (hsep : Set.InjOn π (↑s : Set R))
    (hpair : ∀ a ∈ s, ∃ n, Cusp k T (π a) n ∧ Cusp Ω G (i (algebraMap R K a)) n)
    (hord : ∀ a, (∀ c ∈ s, i (algebraMap R K c) ≠ a) → Cusp Ω G a 0) :
    (0 ∈ s → Admissible T (Polynomial.X : k[X])) ∧
    ((∀ x : T, IsIdempotentElem x → x = 0 ∨ x = 1) → IsDedekindDomain T) := by
  classical
  haveI : Module.Free k[X] T := Module.Free.of_basis b
  haveI : Module.Finite k[X] T := Module.Finite.of_basis b
  haveI : Module.Free (Polynomial Ω) G := Module.Free.of_basis w
  haveI : Module.Finite (Polynomial Ω) G := Module.Finite.of_basis w
  have hn : Module.finrank (Polynomial Ω) G = Module.finrank k[X] T :=
    (Module.finrank_eq_card_basis w).trans (Module.finrank_eq_card_basis b).symm
  haveI : Nontrivial T := (Module.finrank_pos_iff_of_free k[X] T).mp
    (hn ▸ (Module.finrank_pos_iff_of_free (Polynomial Ω) G).mpr inferInstance)
  let f := i.comp (algebraMap R K)
  have hf : Function.Injective f := i.injective.comp (IsFractionRing.injective R K)
  have aux (a : R) : ∃ n, a ∈ s → Cusp k T (π a) n ∧ Cusp Ω G (f a) n := by
    by_cases ha : a ∈ s
    · obtain ⟨n,h⟩ := hpair a ha
      exact ⟨n,fun _ => h⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose n hn' using aux
  let F := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)^n a
  have hF : Algebra.discr (Polynomial Ω) w ∣ F.map f := by
    have hfg : Set.InjOn f (↑s : Set R) := hf.injOn
    change Algebra.discr (Polynomial Ω) w ∣ (∏ a ∈ s, (Polynomial.X - Polynomial.C a)^n a).map f
    rw [weight_map s n f hfg]
    apply supported_at_cusps
    · obtain ⟨a,ha⟩ := hs₀
      exact (((hn' a ha).2).test w).1
    · intro a ha
      exact (hord a (fun c hc he => ha (Finset.mem_image.mpr ⟨c,hc,he⟩))).discr_order w
    intro a ha
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    rw [weight_apply n f hfg hc]
    exact ((hn' c hc).2.discr_order w).le
  have hv' : Algebra.discr k[X] b ≠ 0 := by
    obtain ⟨a,ha⟩ := hs₀
    exact (((hn' a ha).1).test b).1
  have hd := transfer_bound π hπ i j hj r hr w b u hu z hz v hv g hg hs F hF hv'
  unfold F at hd
  rw [weight_map s n π hsep] at hd
  have hc (a : k) (ha : a ∈ s.image π) : Cusp k T a (weight s n π a) := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    rw [weight_apply n π hsep hc]
    exact (hn' c hc).1
  refine ⟨?_,dedekind_at_cusps b _ _ (hs₀.image _) hc hd⟩
  intro h0
  have h0' : (0 : k) ∈ s.image π := Finset.mem_image.mpr ⟨0,h0,map_zero _⟩
  have h := ((hc 0 h0').test b).2
    ((map_dvd (expansion 0) hd).trans (cusp_product _ _ h0'))
  rwa [map_zero,sub_zero] at h
end Criterion
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Polynomial.Bivariate
variable {R L L' B : Type} [CommRing R] [CommRing L] [CommRing L'] [CommRing B]
theorem clear_parameter (f : R[X] →+* B) (g : L' →+* B) (x : L')
    (hc : ∀ c : R, ∃ c' : L', g c' = f (C c)) (hx : f X * g x = 1) (p : R[X]) :
    ∃ n : ℕ, ∃ y : L', g y = g x ^ n * f p := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    obtain ⟨d,hd⟩ := hc c
    refine ⟨n,d,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,hd,
      mul_comm (g x ^ n),mul_assoc,← mul_pow,hx,one_pow,mul_one]
  | add p q hp hq =>
    obtain ⟨s,y,hy⟩ := hp
    obtain ⟨t,z,hz⟩ := hq
    refine ⟨s+t, x^t * y + x^s * z, ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hy,hz,map_add,pow_add]
    ring
theorem clear_equation (f : R[X] →+* B) (g : L' →+* B) (x : L')
    (hc : ∀ c : R, ∃ c' : L', g c' = f (C c)) (hx : f X * g x = 1) (p : R[X][Y]) :
    ∃ n : ℕ, ∃ q : L'[X], q.map g = C (g x ^ n) * p.map f := by
  classical
  choose a b hb using fun i => clear_parameter f g x hc hx (p.coeff i)
  let n := p.support.sup a
  refine ⟨n, (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr ?_)⟩
  intro i
  rw [coeff_C_mul,coeff_map]
  by_cases hi : i ∈ p.support
  · have h : a i ≤ n := Finset.le_sup hi
    refine ⟨x^(n - a i) * b i, ?_⟩
    rw [map_mul,map_pow,hb,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  rw [Polynomial.notMem_support_iff.mp hi,map_zero,mul_zero]
  exact ⟨0,map_zero _⟩
variable [Algebra R[X] L] [Algebra R[X] L'] [Algebra L B] [Algebra L' B]
theorem overlap [Algebra.IsIntegral R[X] L]
    [IsDomain L'] [IsDomain B] [IsFractionRing L' B] [IsIntegrallyClosed L']
    (hc : ∀ c : R, algebraMap L B (algebraMap R[X] L (C c)) =
      algebraMap L' B (algebraMap R[X] L' (C c)))
    (hx : algebraMap L B (algebraMap R[X] L X) *
      algebraMap L' B (algebraMap R[X] L' X) = 1) (z : L) :
    ∃ n : ℕ, ∃ w : L', algebraMap L' B (algebraMap R[X] L' X) ^ n *
      algebraMap L B z = algebraMap L' B w := by
  let f := (algebraMap L B).comp (algebraMap R[X] L)
  let g := algebraMap L' B
  let x := algebraMap R[X] L' X
  obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R := R[X]) z
  obtain ⟨n,q,hq⟩ := clear_equation f g x
    (fun c => ⟨algebraMap R[X] L' (C c),(hc c).symm⟩) hx p
  have hz : (p.map f).eval (algebraMap L B z) = 0 := by
    rw [eval_map]
    change p.eval₂ ((algebraMap L B).comp (algebraMap R[X] L)) (algebraMap L B z) = _
    rw [← hom_eval₂,he,map_zero]
  have hz' : aeval (algebraMap L B z) q = 0 := by
    rw [aeval_def,← eval_map]
    change (q.map g).eval (algebraMap L B z) = _
    rw [hq,eval_mul,hz,mul_zero]
  have hin := isIntegral_leadingCoeff_smul q (algebraMap L B z) hz'
  rw [Algebra.smul_def] at hin
  have hm : g q.leadingCoeff = g x ^ n := by
    rw [← leadingCoeff_map_of_injective (IsFractionRing.injective L' B),hq,
      (hp.map f).leadingCoeff_C_mul]
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hin
  exact ⟨n,w,by rw [hw,show algebraMap L' B q.leadingCoeff = _ from hm]⟩
end NormalChart
end
noncomputable section
open scoped Polynomial nonZeroDivisors
namespace KummerLattice
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [Algebra R[X] K] [IsScalarTower R R[X] K] [IsFractionRing R[X] K]
def ray (R : Type*) [CommRing R] [Algebra R K] (x : K) (S : Finset K) : Submodule R K :=
  Submodule.span R {y | ∃ a ∈ S, ∃ n : ℕ, y = x ^ n * a}
private theorem denominator_bound (R : Type*) [CommRing R] [IsDomain R] [Algebra R[X] K]
    [IsFractionRing R[X] K] (S : Finset K) :
    ∃ (g : K) (N : ℕ), g ≠ 0 ∧ ∀ z ∈ S, ∃ p : R[X],
      algebraMap R[X] K p = g * z ∧ p.natDegree ≤ N := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (R[X])⁰ S
  let g := algebraMap R[X] K b.val
  have hg : g ≠ 0 := (IsLocalization.map_units K b).ne_zero
  have h (a : S) : ∃ p : R[X], algebraMap R[X] K p = g * a.val := by
    obtain ⟨p, hp⟩ := hb a a.property
    exact ⟨p, hp.trans (Algebra.smul_def _ _)⟩
  choose p hp using h
  refine ⟨g, Finset.univ.sup fun a : S => (p a).natDegree, hg, fun z hz => ?_⟩
  exact ⟨p ⟨z, hz⟩, hp ⟨z,hz⟩, Finset.le_sup (f := fun a : S => (p a).natDegree)
    (Finset.mem_univ (⟨z, hz⟩ : S))⟩
private theorem scalar (r : R) :
    algebraMap R[X] K (Polynomial.C r) = algebraMap R K r :=
  (IsScalarTower.algebraMap_apply R R[X] K r).symm
private theorem positive {g z : K} {N : ℕ} {S : Finset K}
    (hg : ∀ a ∈ S, ∃ p : R[X], algebraMap R[X] K p = g * a ∧ p.natDegree ≤ N)
    (hz : z ∈ ray R (algebraMap R[X] K Polynomial.X) S) :
    ∃ p : R[X], algebraMap R[X] K p = g * z := by
  unfold ray at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, n, rfl⟩ := hy
    obtain ⟨p, hp, _⟩ := hg _ ha
    exact ⟨Polynomial.X ^ n * p, by rw [map_mul, map_pow, hp, mul_left_comm]⟩
  | zero => exact ⟨0, by rw [map_zero, mul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩
  | smul r a _ ha =>
    obtain ⟨p, hp⟩ := ha
    exact ⟨Polynomial.C r * p, by rw [map_mul, scalar, hp, Algebra.smul_def, mul_left_comm]⟩
private theorem negative {g z : K} {N : ℕ} {S : Finset K}
    (hg : ∀ a ∈ S, ∃ p : R[X], algebraMap R[X] K p = g * a ∧ p.natDegree ≤ N)
    (hz : z ∈ ray R (algebraMap R[X] K Polynomial.X)⁻¹ S) :
    ∃ (n : ℕ) (p : R[X]), algebraMap R[X] K p =
       (algebraMap R[X] K Polynomial.X) ^ n * (g * z) ∧ p.natDegree ≤ N + n := by
  unfold ray at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, n, rfl⟩ := hy
    obtain ⟨p, hp, hd⟩ := hg _ ha
    have hx : algebraMap R[X] K Polynomial.X ≠ 0 := by
      intro h
      exact Polynomial.X_ne_zero (IsFractionRing.injective R[X] K (h.trans (map_zero _).symm))
    refine ⟨n, p, ?_, hd.trans (Nat.le_add_right _ _)⟩
    rw [hp, inv_pow, mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero n hx)]
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, p, hp, dp⟩ := ha
    obtain ⟨m, q, hq, dq⟩ := hb
    refine ⟨n + m, Polynomial.X ^ m * p + Polynomial.X ^ n * q, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hp, hq, pow_add]
      ring
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply Polynomial.natDegree_mul_le.trans
        rw [Polynomial.natDegree_X_pow]
        omega
      · apply Polynomial.natDegree_mul_le.trans
        rw [Polynomial.natDegree_X_pow]
        omega
  | smul r a _ ha =>
    obtain ⟨n, p, hp, dp⟩ := ha
    refine ⟨n, Polynomial.C r * p, ?_, (Polynomial.natDegree_C_mul_le _ _).trans dp⟩
    rw [map_mul, scalar, hp, Algebra.smul_def]
    ring
variable {M ι : Type*} [AddCommGroup M] [Module R M] [Fintype ι]
theorem finite_lattice [IsNoetherianRing R] (A B : Submodule R M)
    (c : (A ⊔ B : Submodule R M) →ₗ[R] (ι → K)) (hc : Function.Injective c)
    (S : Finset K)
    (hpos : ∀ z : (A ⊔ B : Submodule R M), z.val ∈ A → ∀ i,
      c z i ∈ ray R (algebraMap R[X] K Polynomial.X) S)
    (hneg : ∀ z : (A ⊔ B : Submodule R M), z.val ∈ B → ∀ i,
      c z i ∈ ray R (algebraMap R[X] K Polynomial.X)⁻¹ S) :
    (A ⊓ B).FG := by
  obtain ⟨g, N, hg, hS⟩ := denominator_bound R S
  let D := Polynomial.degreeLT R (N + 1)
  haveI : Module.Finite R D := Module.Finite.of_injective
    (Polynomial.degreeLTEquiv R (N + 1)).toLinearMap (Polynomial.degreeLTEquiv R (N + 1)).injective
  let j := (IsScalarTower.toAlgHom R R[X] K).toLinearMap.comp D.subtype
  let V := LinearMap.range j
  haveI : Module.Finite R V := Module.Finite.of_surjective j.rangeRestrict
    j.surjective_rangeRestrict
  let f : (A ⊓ B : Submodule R M) →ₗ[R] (A ⊔ B : Submodule R M) :=
    Submodule.inclusion (inf_le_left.trans le_sup_left)
  have hv (z : (A ⊓ B : Submodule R M)) (i : ι) : g * c (f z) i ∈ V := by
    obtain ⟨p, hp⟩ := positive hS (hpos (f z) z.property.1 i)
    obtain ⟨n, q, hq, dq⟩ := negative hS (hneg (f z) z.property.2 i)
    have he : Polynomial.X ^ n * p = q := by
      apply IsFractionRing.injective R[X] K
      rw [map_mul, map_pow, hp, hq]
    have hd : p.natDegree ≤ N := by
      by_cases h : p = 0
      · simp [h]
      rw [← he, Polynomial.natDegree_X_pow_mul n h] at dq
      omega
    have hm : p ∈ D := Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)))
    exact ⟨⟨p, hm⟩, hp⟩
  let F : (A ⊓ B : Submodule R M) →ₗ[R] (ι → V) := LinearMap.pi fun i =>
    (g • ((LinearMap.proj i).comp (c.comp f))).codRestrict V (fun z => hv z i)
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective F
  intro u v h
  have eq : f u = f v := by
    apply hc
    funext i
    have hh := congrArg Subtype.val (congrFun h i)
    exact mul_left_cancel₀ hg hh
  exact Subtype.ext (congrArg (fun z : (A ⊔ B : Submodule R M) => z.val) eq)
variable [Module K M] [IsScalarTower R K M]
def orbit (R : Type*) [CommRing R] [Module R M] (x : K) (G : Finset M) : Submodule R M :=
  Submodule.span R {y | ∃ a ∈ G, ∃ n : ℕ, y = x ^ n • a}
theorem finite_of_generators [IsNoetherianRing R]
    (A B : Submodule R M) (v : Module.Basis ι K M) (G H : Finset M)
    (ha : A ≤ orbit R (algebraMap R[X] K Polynomial.X) G)
    (hb : B ≤ orbit R (algebraMap R[X] K Polynomial.X)⁻¹ H) : (A ⊓ B).FG := by
  classical
  let U := G ∪ H
  let S := (U.product (Finset.univ : Finset ι)).image
    (fun p => v.equivFun p.1 p.2)
  have hcoord (x : K) (T : Finset M) (ht : T ⊆ U) (i : ι)
      (z : M) (hz : z ∈ orbit R x T) : v.equivFun z i ∈ ray R x S := by
    let p : M →ₗ[R] K := ((LinearMap.proj i).comp v.equivFun.toLinearMap).restrictScalars R
    have hle : orbit R x T ≤ (ray R x S).comap p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, h, n, rfl⟩
      change v.equivFun (x ^ n • a) i ∈ ray R x S
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Submodule.subset_span ⟨v.equivFun a i, Finset.mem_image.mpr
        ⟨(a,i), Finset.mem_product.mpr ⟨ht h, Finset.mem_univ _⟩, rfl⟩, n, rfl⟩
    exact hle hz
  let c := (v.equivFun.toLinearMap.restrictScalars R).comp
    (A ⊔ B : Submodule R M).subtype
  apply finite_lattice A B c (fun _ _ h => Subtype.ext (v.equivFun.injective h)) S
  · exact fun z h i => hcoord _ G Finset.subset_union_left i z.val (ha h)
  · exact fun z h i => hcoord _ H Finset.subset_union_right i z.val (hb h)
private theorem orbit_stable (x : K) (G : Finset M) {z : M}
    (hz : z ∈ orbit R x G) : x • z ∈ orbit R x G := by
  unfold orbit at hz
  induction hz using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a, ha, n, rfl⟩ := h
    exact Submodule.subset_span ⟨a, ha, n+1, by rw [pow_succ', mul_smul]⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [← IsScalarTower.algebraMap_smul K r a, smul_comm, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ ha
theorem orbit_of_finite {N : Type*} [AddCommGroup N] [Module R N] [Module R[X] N]
    [IsScalarTower R R[X] N] [Module.Finite R[X] N] (f : N →ₗ[R] M)
    (x : K) (hf : ∀ z, f ((Polynomial.X : R[X]) • z) = x • f z) :
    ∃ G : Finset M, LinearMap.range f ≤ orbit R x G := by
  classical
  obtain ⟨T, ht⟩ := Module.Finite.fg_top (R := R[X]) (M := N)
  let G := T.image f
  let V := orbit R x G
  have hsc (z : N) (hz : f z ∈ V) (p : R[X]) : f (p • z) ∈ V := by
    induction p using Polynomial.induction_on with
    | C r =>
      change f ((algebraMap R R[X] r) • z) ∈ V
      rw [IsScalarTower.algebraMap_smul, map_smul]
      exact V.smul_mem _ hz
    | add p q hp hq => rw [add_smul, map_add]; exact V.add_mem hp hq
    | monomial n r ih =>
      rw [pow_succ', mul_left_comm, mul_smul, hf]
      exact orbit_stable x G ih
  refine ⟨G, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ Submodule.span R[X] (T : Set N) := by rw [ht]; trivial
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨f y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      0, by rw [pow_zero, one_smul]⟩
  | zero => rw [map_zero]; exact V.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
  | smul p a _ ha => exact hsc a ha p
theorem finite_charts [IsNoetherianRing R]
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    [Module R[X] P] [Module R[X] Q] [IsScalarTower R R[X] P] [IsScalarTower R R[X] Q]
    [Module.Finite R[X] P] [Module.Finite R[X] Q]
    (v : Module.Basis ι K M) (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (hf : ∀ z, f ((Polynomial.X : R[X]) • z) = algebraMap R[X] K Polynomial.X • f z)
    (hg : ∀ z, g ((Polynomial.X : R[X]) • z) = (algebraMap R[X] K Polynomial.X)⁻¹ • g z) :
    (LinearMap.range f ⊓ LinearMap.range g).FG := by
  obtain ⟨G, ha⟩ := orbit_of_finite f _ hf
  obtain ⟨H, hb⟩ := orbit_of_finite g _ hg
  exact finite_of_generators _ _ v G H ha hb
end KummerLattice
end
namespace KummerGood
section BoundedTorsion
variable {R : Type*} [CommRing R]
theorem torsion_bound {M : Type*} [AddCommGroup M] [Module R M] (t : R)
    (V : Submodule R M) (hno : IsNoetherian R (M ⧸ V)) :
    ∃ c : ℕ, ∀ z : M, ∀ n : ℕ, t ^ (n + c) • z ∈ V → t ^ c • z ∈ V := by
  let K : ℕ →o Submodule R (M ⧸ V) := {
    toFun := fun n => LinearMap.ker (LinearMap.lsmul R (M ⧸ V) (t ^ n))
    monotone' := by
      intro n m h z hz
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      change t ^ n • z = 0 at hz
      change t ^ (n + r) • z = 0
      rw [add_comm, pow_add, mul_smul, hz, smul_zero] }
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr hno K
  have hmem (z : M) (k : ℕ) : V.mkQ z ∈ K k ↔ t ^ k • z ∈ V := by
    change t ^ k • V.mkQ z = 0 ↔ _
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨c, fun z n h => ?_⟩
  rw [← hmem, hc (n + c) (Nat.le_add_left _ _), hmem]
  exact h
end BoundedTorsion
section ConnectedFibre
variable {R W K : Type*} [CommRing R] [CommRing W] [Algebra R W] [CommRing K]
theorem lift_common_idempotent (A B : Subalgebra R W)
    (hno : IsNoetherian R (W ⧸ (A.toSubmodule ⊔ B.toSubmodule)))
    (t : R) (π : W →+* K) (hk : ∀ z, π z = 0 ↔ algebraMap R W t ∣ z)
    {e : K} (he : IsIdempotentElem e)
    (ha : ∃ a ∈ A, π a = e) (hb : ∃ b ∈ B, π b = e) :
    ∃ z ∈ A ⊓ B, π z = e := by
  let T := algebraMap R W t
  let f : W → W := fun a => a * a * (3 - 2 * a)
  have hmem (S : Subalgebra R W) (a : W) (h : a ∈ S) : f a ∈ S :=
    S.mul_mem (S.mul_mem h h) (S.sub_mem (by simpa using S.natCast_mem 3)
      (S.mul_mem (by simpa using S.natCast_mem 2) h))
  have heq : e * e = e := he
  have hf (a : W) (h : π a = e) : π (f a) = e := by
    simp only [f, map_mul, map_sub, map_ofNat, h]
    calc
      _ = 3 * (e * e) - 2 * (e * e * e) := by ring
      _ = e := by simp only [heq]; ring
  have hhigh (n : ℕ) : ∃ a ∈ A, π a = e ∧ ∃ b ∈ B, π b = e ∧ T ^ (n + 1) ∣ a - b := by
    induction n with
    | zero =>
      obtain ⟨a, ha', ea⟩ := ha
      obtain ⟨b, hb', eb⟩ := hb
      refine ⟨a, ha', ea, b, hb', eb, ?_⟩
      rw [zero_add, pow_one]
      exact (hk _).mp (by rw [map_sub, ea, eb, sub_self])
    | succ n ih =>
      obtain ⟨a, ha', ea, b, hb', eb, h⟩ := ih
      refine ⟨f a, hmem _ _ ha', hf a ea, f b, hmem _ _ hb', hf b eb, ?_⟩
      let d := 3 * (a + b) - 2 * (a * a + a * b + b * b)
      have hd : T ∣ d := (hk _).mp (by
        simp only [d, map_mul, map_add, map_sub, map_ofNat, ea, eb, heq]
        ring)
      have hid : f a - f b = (a - b) * d := by unfold f d; ring
      rw [hid, pow_succ]
      exact mul_dvd_mul h hd
  obtain ⟨c, hc⟩ := torsion_bound t _ hno
  obtain ⟨a, ha', ea, b, hb', _, z, hz⟩ := hhigh c
  have eq : a - b = t ^ (1 + c) • z := by rw [Algebra.smul_def, map_pow, add_comm]; exact hz
  have hmem' : t ^ c • z ∈ A.toSubmodule ⊔ B.toSubmodule := by
    apply hc z 1
    rw [← eq]
    exact sub_mem (Submodule.mem_sup_left ha') (Submodule.mem_sup_right hb')
  obtain ⟨u, hu, v, hv, hvu⟩ := Submodule.mem_sup.mp hmem'
  rw [pow_add, pow_one, mul_smul, ← hvu, smul_add] at eq
  have hadj : a - t • u = b + t • v := by
    apply sub_eq_zero.mp
    calc
      _ = (a - b) - (t • u + t • v) := by abel
      _ = 0 := sub_eq_zero.mpr eq
  refine ⟨a - t • u, ⟨A.sub_mem ha' (A.toSubmodule.smul_mem t hu), ?_⟩, ?_⟩
  · rw [hadj]
    exact B.add_mem hb' (B.toSubmodule.smul_mem t hv)
  · rw [map_sub, ea, (hk _).mpr (show T ∣ t • u by
      rw [Algebra.smul_def]; exact dvd_mul_right _ _), sub_zero]
end ConnectedFibre
end KummerGood
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical
section Ring
variable {R W L M : Type} [CommRing R] [CommRing W] [Algebra R W]
    [CommRing L] [Algebra R[X] L] [CommRing M] [Algebra R[X] M]
def imageAlgebra (f : L →+* W)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R W c) :
    Subalgebra R W where
  __ := f.range
  algebraMap_mem' c := ⟨_,hf c⟩
theorem quotient_finite [IsNoetherianRing R] (U V : Submodule R W) (hV : V.FG)
    (h : ∀ w : W, w ∈ U ⊔ V) : IsNoetherian R (W ⧸ U) := by
  haveI : IsNoetherian R V := isNoetherian_of_fg_of_noetherian _ hV
  apply isNoetherian_of_surjective (U.mkQ.comp V.subtype)
  apply LinearMap.range_eq_top.mpr
  intro a
  obtain ⟨z,rfl⟩ := U.mkQ_surjective a
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (h z)
  refine ⟨⟨v,hv⟩,?_⟩
  apply (Submodule.Quotient.eq U).mpr
  change v - (u + v) ∈ U
  rw [show v - (u + v) = -u by abel]
  exact U.neg_mem hu
theorem finite_overlap [IsNoetherianRing R] [Module.Finite R[X] L]
    (f : L →+* W) (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R W c)
    (g : M →+* W) (hg : ∀ c : R, g (algebraMap R[X] M (C c)) = algebraMap R W c)
    (hx : f (algebraMap R[X] L X) * g (algebraMap R[X] M X) = 1)
    (ha : ∀ w, ∃ n : ℕ, ∃ z, f (algebraMap R[X] L X)^n * w = f z)
    (hb : ∀ w, ∃ n : ℕ, ∃ z, g (algebraMap R[X] M X)^n * w = g z) :
    IsNoetherian R (W ⧸ ((imageAlgebra f hf).toSubmodule ⊔
      (imageAlgebra g hg).toSubmodule)) := by
  classical
  let x := f (algebraMap R[X] L X)
  let y := g (algebraMap R[X] M X)
  let U := (imageAlgebra f hf).toSubmodule ⊔ (imageAlgebra g hg).toSubmodule
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R[X]) (M := L)
  choose m h hm using fun a : s => hb (f a.val)
  let v : (Σ a : s, Fin (m a)) → W := fun i => y^i.2.val * f i.1.val
  let V := Submodule.span R (Set.range v)
  let D := U ⊔ V
  have hzero (a : L) : f a ∈ D :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (show f a ∈ (imageAlgebra f hf).toSubmodule
      from ⟨a,rfl⟩))
  have hgen (a : s) (n : ℕ) : y^n * f a.val ∈ D := by
    rcases lt_or_ge n (m a) with hlt | hge
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨a,⟨n,hlt⟩⟩,rfl⟩)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [Nat.add_comm,pow_add,mul_assoc,show y^(m a) * f a.val = g (h a) from hm a]
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    exact ⟨(algebraMap R[X] M X)^d * h a,by rw [map_mul,map_pow]⟩
  have hstep (a : L) (h : ∀ n : ℕ, y^n * f a ∈ D) (p : R[X]) :
      ∀ n : ℕ, y^n * f (p • a) ∈ D := by
    induction p using Polynomial.induction_on with
    | C c =>
      intro n
      rw [Algebra.smul_def,map_mul,hf,mul_left_comm,← Algebra.smul_def]
      exact D.smul_mem _ (h n)
    | add p q hp hq =>
      intro n
      rw [add_smul,map_add,mul_add]
      exact D.add_mem (hp n) (hq n)
    | monomial n c ih =>
      intro k
      cases k with
      | zero => rw [pow_zero,one_mul]; exact hzero _
      | succ k =>
        rw [pow_succ' X,mul_left_comm,mul_smul,Algebra.smul_def X,map_mul,pow_succ,
          mul_assoc,← mul_assoc y,show y * f (algebraMap R[X] L X) = 1 from
            (mul_comm _ _).trans hx,one_mul]
        exact ih k
  have hmem (a : L) : ∀ n : ℕ, y^n * f a ∈ D := by
    have ha' : a ∈ Submodule.span R[X] (s : Set L) := by rw [hs]; trivial
    induction ha' using Submodule.span_induction with
    | mem a ha' => exact hgen ⟨a,ha'⟩
    | zero => intro n; rw [map_zero,mul_zero]; exact D.zero_mem
    | add a b _ _ h₁ h₂ =>
      intro n
      rw [map_add,mul_add]
      exact D.add_mem (h₁ n) (h₂ n)
    | smul p a _ h₁ => exact hstep a h₁ p
  apply quotient_finite _ V (Submodule.fg_span (Set.finite_range _))
  intro w
  obtain ⟨n,z,hz⟩ := ha w
  have he := hmem z n
  rw [← hz,← mul_assoc,← mul_pow,show y * f (algebraMap R[X] L X) = 1 from
    (mul_comm _ _).trans hx,one_pow,one_mul] at he
  exact he
end Ring
section Localisation
variable {R k L W T S : Type} [CommRing R] [Field k] [CommRing L] [Algebra R[X] L]
    [CommRing W] [Algebra R W] [CommRing T] [Algebra k[X] T] [Module.IsTorsionFree k[X] T]
    [CommRing S]
theorem reduce_embedding
    (π : R →+* k) (t : R) (f : L →+* W) (hi : Function.Injective f)
    (hf : f (algebraMap R[X] L (C t)) = algebraMap R W t)
    (ha : ∀ w, ∃ n : ℕ, ∃ z, f (algebraMap R[X] L X)^n * w = f z)
    (r : L →+* T) (hs : Function.Surjective r)
    (hr : ∀ x, r x = 0 ↔ algebraMap R[X] L (C t) ∣ x)
    (hc : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (s : W →+* S) (hk : ∀ x, s x = 0 ↔ algebraMap R W t ∣ x) :
    ∃ j : T →+* S, Function.Injective j ∧ ∀ x, j (r x) = s (f x) := by
  have hker : RingHom.ker r ≤ RingHom.ker (s.comp f) := by
    intro x hx
    apply (hk _).mpr
    rw [← hf]
    exact map_dvd f ((hr _).mp (RingHom.mem_ker.mp hx))
  let j := r.liftOfSurjective hs ⟨s.comp f,hker⟩
  have hj (x : L) : j (r x) = s (f x) :=
    r.liftOfSurjective_comp_apply hs ⟨s.comp f,hker⟩ x
  refine ⟨j,?_,hj⟩
  apply (injective_iff_map_eq_zero j).mpr
  intro a h
  obtain ⟨x,rfl⟩ := hs a
  rw [hj,hk] at h
  obtain ⟨w,hw⟩ := h
  obtain ⟨n,z,hz⟩ := ha w
  have he : (algebraMap R[X] L X)^n * x = algebraMap R[X] L (C t) * z := by
    apply hi
    rw [map_mul,map_pow,hw,mul_left_comm,hz,map_mul,hf]
  have h0 := (hr _).mpr ⟨z,he⟩
  rw [map_mul,map_pow,hc,Polynomial.map_X,← map_pow,← Algebra.smul_def] at h0
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
theorem reduced_clear (π : R →+* k) (f : L →+* W)
    (ha : ∀ w, ∃ n : ℕ, ∃ z, f (algebraMap R[X] L X)^n * w = f z)
    (r : L →+* T)
    (hc : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (s : W →+* S) (hs : Function.Surjective s)
    (j : T →+* S) (hj : ∀ x, j (r x) = s (f x)) (e : S) :
    ∃ n : ℕ, ∃ a : T, j a = j (algebraMap k[X] T X)^n * e := by
  obtain ⟨w,rfl⟩ := hs e
  obtain ⟨n,z,hz⟩ := ha w
  refine ⟨n,r z,?_⟩
  have hv := hc X
  rw [Polynomial.map_X] at hv
  rw [hj,← hz,map_mul,map_pow,← hv,hj]
end Localisation
section Connected
variable {R L M W k T T' S : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [CommRing L] [Algebra R[X] L] [Module.Finite R[X] L]
    [CommRing M] [Algebra R[X] M] [CommRing W] [Algebra R W]
    [Field k] [CommRing T] [Algebra k[X] T] [Module.IsTorsionFree k[X] T]
    [CommRing T'] [Algebra k[X] T'] [Module.IsTorsionFree k[X] T'] [Nontrivial T']
    [CommRing S]
theorem domain_clear_idempotent [IsDomain T] (j : T →+* S)
    (hj : Function.Injective j) {u : T} (hu : IsUnit (j u))
    (h : ∀ e : S, ∃ n : ℕ, ∃ a : T, j a = j u ^ n * e)
    (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨n,a,ha⟩ := h e
  have hz : a * (u ^ n - a) = 0 := by
    apply hj
    rw [map_mul,map_sub,map_pow,ha,map_zero]
    calc
      _ = (j u ^ n)^2 * (e - e * e) := by ring
      _ = _ := by rw [he.eq,sub_self,mul_zero]
  rcases mul_eq_zero.mp hz with h | h
  · left
    exact (hu.pow n).mul_left_cancel (by rw [← ha,h,map_zero,mul_zero])
  right
  exact (hu.pow n).mul_left_cancel (by rw [← ha,← sub_eq_zero.mp h,map_pow,mul_one])
theorem local_idempotent (s : R →+* S) (c : R) (h : IsIdempotentElem (s c)) :
    s c = 0 ∨ s c = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show c + (1-c) = 1 by abel) with hc | hc
  · exact Or.inr ((hc.map s).mul_left_cancel (by rw [h.eq,mul_one]))
  left
  apply (hc.map s).mul_left_cancel
  rw [map_sub,map_one,sub_mul,one_mul,h.eq,sub_self,mul_zero]
theorem gluing
    (π : R →+* k) (t : R)
    (f : L →+* W) (fi : Function.Injective f)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R W c)
    (g : M →+* W) (gi : Function.Injective g)
    (hg : ∀ c : R, g (algebraMap R[X] M (C c)) = algebraMap R W c)
    (hx : f (algebraMap R[X] L X) * g (algebraMap R[X] M X) = 1)
    (ha : ∀ w, ∃ n : ℕ, ∃ z, f (algebraMap R[X] L X)^n * w = f z)
    (hb : ∀ w, ∃ n : ℕ, ∃ z, g (algebraMap R[X] M X)^n * w = g z)
    (hconst : ∀ a b, f a = g b → ∃ c : R, f a = algebraMap R W c)
    (r : L →+* T) (hrs : Function.Surjective r)
    (hr : ∀ x, r x = 0 ↔ algebraMap R[X] L (C t) ∣ x)
    (hc : ∀ p, r (algebraMap R[X] L p) = algebraMap k[X] T (p.map π))
    (r' : M →+* T') (hrs' : Function.Surjective r')
    (hr' : ∀ x, r' x = 0 ↔ algebraMap R[X] M (C t) ∣ x)
    (hc' : ∀ p, r' (algebraMap R[X] M p) = algebraMap k[X] T' (p.map π))
    (h₀ : Admissible T' (X : k[X]))
    (ht : (∀ x : T, IsIdempotentElem x → x = 0 ∨ x = 1) → IsDedekindDomain T)
    (ht' : (∀ x : T', IsIdempotentElem x → x = 0 ∨ x = 1) → IsDedekindDomain T') :
    IsDedekindDomain T ∧ IsDedekindDomain T' := by
  let I := Ideal.span ({algebraMap R W t} : Set W)
  let s := Ideal.Quotient.mk I
  have hk (x : W) : s x = 0 ↔ algebraMap R W t ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hs : Function.Surjective s := Ideal.Quotient.mk_surjective
  obtain ⟨j,hj,hj'⟩ := reduce_embedding π t f fi (hf t) ha r hrs hr hc s hk
  obtain ⟨l,hl,hl'⟩ := reduce_embedding π t g gi (hg t) hb r' hrs' hr' hc' s hk
  have he : j (algebraMap k[X] T X) * l (algebraMap k[X] T' X) = 1 := by
    have h := hc X
    have h' := hc' X
    rw [Polynomial.map_X] at h h'
    rw [← h,← h',hj',hl',← map_mul,hx,map_one]
  have hu := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans he)
  haveI : IsDedekindDomain T := by
    apply ht
    intro e hie
    have hje : IsIdempotentElem (j e) := by rw [IsIdempotentElem,← map_mul,hie.eq]
    obtain ⟨z,hz⟩ := extend_at_cusp l hl h₀ Polynomial.X_ne_zero hu hje
      (reduced_clear π g hb r' hc' s hs l hl' (j e))
    obtain ⟨a,ha'⟩ := hrs e
    obtain ⟨b,hb'⟩ := hrs' z
    have hno := finite_overlap f hf g hg hx ha hb
    obtain ⟨w,hw,hwe⟩ := KummerGood.lift_common_idempotent (imageAlgebra f hf)
      (imageAlgebra g hg) hno t s hk hje
      ⟨f a,⟨a,rfl⟩,by rw [← hj',ha']⟩
      ⟨g b,⟨b,rfl⟩,by rw [← hl',hb',hz]⟩
    obtain ⟨a',ha''⟩ : ∃ a, f a = w := hw.1
    obtain ⟨b',hb''⟩ : ∃ b, g b = w := hw.2
    obtain ⟨c,hc''⟩ := hconst a' b' (ha''.trans hb''.symm)
    have hc0 : s (algebraMap R W c) = j e := by rw [← hc'',ha'',hwe]
    rcases local_idempotent (s.comp (algebraMap R W)) c
      (show IsIdempotentElem (s (algebraMap R W c)) by rw [hc0]; exact hje) with h | h
    · exact Or.inl (hj ((hc0.symm.trans h).trans (map_zero j).symm))
    exact Or.inr (hj ((hc0.symm.trans h).trans (map_one j).symm))
  refine ⟨inferInstance,ht' ?_⟩
  intro e hie
  have hle : IsIdempotentElem (l e) := by rw [IsIdempotentElem,← map_mul,hie.eq]
  rcases domain_clear_idempotent j hj (IsUnit.of_mul_eq_one _ he)
    (reduced_clear π f ha r hc s hs j hj') (l e) hle with h | h
  · exact Or.inl (hl (h.trans (map_zero l).symm))
  exact Or.inr (hl (h.trans (map_one l).symm))
end Connected
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical
section Cover
variable {R L M B : Type} [CommRing R] [CommRing L] [Algebra R[X] L]
    [CommRing M] [Algebra R[X] M] [CommRing B] [Algebra R B]
def overlapRing (f : L →+* B)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R B c) :
    Subalgebra R B where
  carrier := {z | ∃ n : ℕ, ∃ w, f (algebraMap R[X] L X)^n * z = f w}
  algebraMap_mem' c := ⟨0,algebraMap R[X] L (C c),by rw [pow_zero,one_mul,hf]⟩
  zero_mem' := ⟨0,0,by rw [mul_zero,map_zero]⟩
  one_mem' := ⟨0,1,by rw [pow_zero,mul_one,map_one]⟩
  add_mem' := by
    rintro x y ⟨n,a,ha⟩ ⟨m,b,hb⟩
    refine ⟨n+m,(algebraMap R[X] L X)^m * a + (algebraMap R[X] L X)^n * b,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨n,a,ha⟩ ⟨m,b,hb⟩
    refine ⟨n+m,a*b,?_⟩
    rw [pow_add,map_mul,← ha,← hb,mul_mul_mul_comm]
theorem overlap_maps
    (f : L →+* B) (fi : Function.Injective f)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R B c)
    (g : M →+* B) (gi : Function.Injective g)
    (hg : ∀ c : R, g (algebraMap R[X] M (C c)) = algebraMap R B c)
    (hx : f (algebraMap R[X] L X) * g (algebraMap R[X] M X) = 1)
    (ha : ∀ b, ∃ n : ℕ, ∃ z, f (algebraMap R[X] L X)^n * g b = f z)
    (hb : ∀ a, ∃ n : ℕ, ∃ z, g (algebraMap R[X] M X)^n * f a = g z)
    (hconst : ∀ a b, f a = g b → ∃ c : R, f a = algebraMap R B c) :
    let W := overlapRing f hf
    ∃ (i : L →+* W) (j : M →+* W),
      Function.Injective i ∧ Function.Injective j ∧
      (∀ c : R, i (algebraMap R[X] L (C c)) = algebraMap R W c) ∧
      (∀ c : R, j (algebraMap R[X] M (C c)) = algebraMap R W c) ∧
      i (algebraMap R[X] L X) * j (algebraMap R[X] M X) = 1 ∧
      (∀ w, ∃ n : ℕ, ∃ z, i (algebraMap R[X] L X)^n * w = i z) ∧
      (∀ w, ∃ n : ℕ, ∃ z, j (algebraMap R[X] M X)^n * w = j z) ∧
      ∀ a b, i a = j b → ∃ c : R, i a = algebraMap R W c := by
  let W := overlapRing f hf
  let i : L →+* W := f.codRestrict W fun a => ⟨0,a,by rw [pow_zero,one_mul]⟩
  let j : M →+* W := g.codRestrict W ha
  refine ⟨i,j,fun _ _ h => fi (congrArg Subtype.val h),fun _ _ h => gi (congrArg Subtype.val h),
    fun c => Subtype.ext (hf c),fun c => Subtype.ext (hg c),Subtype.ext hx,?_,?_,?_⟩
  · intro w
    obtain ⟨n,z,hz⟩ := w.property
    refine ⟨n,z,Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow]
    exact hz
  · intro w
    obtain ⟨n,z,hz⟩ := w.property
    obtain ⟨m,b,hb'⟩ := hb z
    refine ⟨m,(algebraMap R[X] M X)^n * b,Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow]
    change g (algebraMap R[X] M X)^m * w.val = g _
    rw [map_mul,map_pow,← hb',← hz,mul_left_comm,← mul_assoc (g (algebraMap R[X] M X)^n),← mul_pow,
      (mul_comm _ _).trans hx,one_pow,one_mul]
  intro a b h
  obtain ⟨c,hc⟩ := hconst a b (congrArg Subtype.val h)
  exact ⟨c,Subtype.ext hc⟩
end Cover
section Constant
variable {R L M B K : Type} [CommRing R] [IsDomain R] [CommRing L] [Algebra R[X] L]
    [CommRing M] [Algebra R[X] M] [Field B] [Algebra R B]
theorem integral_constant (f : L →+* B) (fi : Function.Injective f)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R B c)
    (ψ : L →+* R) (hψ : ∀ c : R, ψ (algebraMap R[X] L (C c)) = c)
    (z : L) (hz : IsIntegral R (f z)) : f z = algebraMap R B (ψ z) := by
  let i := (algebraMap R[X] L).comp (Polynomial.C : R →+* R[X])
  have h₁ : f.comp i = algebraMap R B := RingHom.ext hf
  have h₂ : ψ.comp i = RingHom.id R := RingHom.ext hψ
  have h : (minpoly R (f z)).eval₂ i z = 0 := by
    apply fi
    rw [hom_eval₂,h₁,← aeval_def,minpoly.aeval,map_zero]
  have hroot : Polynomial.IsRoot (minpoly R (f z)) (ψ z) := by
    have h' := congrArg ψ h
    rw [hom_eval₂,h₂,map_zero] at h'
    exact h'
  have hd := Polynomial.dvd_iff_isRoot.mpr hroot
  have he : minpoly R (f z) = X - C (ψ z) :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hz) (monic_X_sub_C _)
      (associated_of_dvd_dvd ((irreducible_X_sub_C _).dvd_symm (minpoly.irreducible hz) hd) hd)
  have e := minpoly.aeval R (f z)
  rwa [he,map_sub,aeval_X,aeval_C,sub_eq_zero] at e
variable [IsNoetherianRing R] [Module.Finite R[X] L] [Module.Finite R[X] M]
    [Field K] [Algebra R K] [Algebra R[X] K] [IsScalarTower R R[X] K]
    [IsFractionRing R[X] K] [Algebra K B] [IsScalarTower R K B]
theorem global_constants {ι : Type} [Fintype ι] (v : Module.Basis ι K B)
    (f : L →+* B) (fi : Function.Injective f)
    (hf : ∀ c : R, f (algebraMap R[X] L (C c)) = algebraMap R B c)
    (g : M →+* B) (hg : ∀ c : R, g (algebraMap R[X] M (C c)) = algebraMap R B c)
    (hx : f (algebraMap R[X] L X) = algebraMap K B (algebraMap R[X] K X))
    (hxy : f (algebraMap R[X] L X) * g (algebraMap R[X] M X) = 1)
    (ψ : L →+* R) (hψ : ∀ c : R, ψ (algebraMap R[X] L (C c)) = c)
    (a : L) (b : M) (hab : f a = g b) : ∃ c : R, f a = algebraMap R B c := by
  letI : Algebra R L := ((algebraMap R[X] L).comp (algebraMap R R[X])).toAlgebra
  letI : Algebra R M := ((algebraMap R[X] M).comp (algebraMap R R[X])).toAlgebra
  haveI : IsScalarTower R R[X] L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_eq' rfl
  let F : L →ₐ[R] B := { f with commutes' := hf }
  let G : M →ₐ[R] B := { g with commutes' := hg }
  let D := F.range ⊓ G.range
  have hy : g (algebraMap R[X] M X) = algebraMap K B (algebraMap R[X] K X)⁻¹ := by
    rw [map_inv₀,← hx]
    have hn := left_ne_zero_of_mul_eq_one hxy
    exact mul_left_cancel₀ hn (hxy.trans (mul_inv_cancel₀ hn).symm)
  have hd : D.toSubmodule.FG := by
    apply KummerLattice.finite_charts v F.toLinearMap G.toLinearMap
    · intro z
      change f (_ • z) = _ • f z
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,hx]
    intro z
    change g (_ • z) = _ • g z
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,hy]
  have hi : IsIntegral R (f a) := IsIntegral.of_mem_of_fg D hd _
    ⟨⟨a,rfl⟩,⟨b,hab.symm⟩⟩
  exact ⟨ψ a,integral_constant f fi hf ψ hψ a hi⟩
end Constant
section Point
open scoped PowerSeries
variable {R L K B I : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R[X]]
    [IsIntegrallyClosed R⟦X⟧] [CommRing L] [IsDomain L]
    [Algebra R[X] L] [Algebra.IsIntegral R[X] L]
    [Field K] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Field B] [Algebra R[X] B] [Algebra K B] [Algebra L B]
    [IsFractionRing L B] [IsScalarTower R[X] K B] [IsScalarTower R[X] L B]
    [Fintype I] {m : ℕ}
theorem point_at_cusp (hm : m ≠ 0) (a : R)
    (b : PowerBasis K B) (y : L) (hy : b.gen = algebraMap L B y)
    (F : I → R⟦X⟧) (hF : Function.Injective F)
    (hdiv : (minpoly R[X] y).map (width hm a) ∣ ∏ i, (Polynomial.X - Polynomial.C (F i))) :
    ∃ ψ : L →+* R, ∀ c : R, ψ (algebraMap R[X] L (C c)) = c := by
  have h := Algebra.IsIntegral.isIntegral (R := R[X]) y
  have hmon := minpoly.monic h
  obtain ⟨J,_,g,hdeg,hs⟩ := split_factor _ (hmon.map _) F hF hdiv
  rw [hmon.natDegree_map] at hdeg
  have hj : 0 < Fintype.card J := hdeg ▸ minpoly.natDegree_pos h
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hj
  have he : ((minpoly R[X] y).map (width hm a)).eval (F (g j)) = 0 := by
    rw [hs,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [eval_sub,eval_X,eval_C,sub_self]
  obtain ⟨φ,hφ,_⟩ := sheet_lift b y hy _ (width_inj hm a) _ he
  exact ⟨PowerSeries.constantCoeff.comp φ,fun c => by
    rw [RingHom.comp_apply,hφ,width_C,PowerSeries.constantCoeff_C]⟩
end Point
end NormalChart
end
noncomputable section
namespace NormalChart
section Coefficients
open IntermediateField
variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]
theorem finite_constants {s : Set F} {z : F} (hz : z ∈ adjoin Ω s) :
    ∃ t : Finset Ω, ∀ E : Subfield F, s ⊆ E →
      (∀ a ∈ t, algebraMap Ω F a ∈ E) → z ∈ E := by
  classical
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨∅, fun _ h _ => h hx⟩
  | algebraMap a => exact ⟨{a}, fun _ _ h => h a (Finset.mem_singleton_self _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨u,hu⟩ := hy
    refine ⟨t ∪ u, fun E h f => add_mem (ht E h ?_) (hu E h ?_)⟩
    · exact fun a ha => f a (Finset.mem_union_left _ ha)
    · exact fun a ha => f a (Finset.mem_union_right _ ha)
  | inv x _ hx =>
    obtain ⟨t,ht⟩ := hx
    exact ⟨t, fun E h f => inv_mem (ht E h f)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨u,hu⟩ := hy
    refine ⟨t ∪ u, fun E h f => mul_mem (ht E h ?_) (hu E h ?_)⟩
    · exact fun a ha => f a (Finset.mem_union_left _ ha)
    · exact fun a ha => f a (Finset.mem_union_right _ ha)
end Coefficients
section Normalisation
variable {A E B F : Type*} [CommRing A] [CommRing E] [CommRing B] [CommRing F]
    [Algebra A E] [Algebra A F] [Algebra B F] [Algebra A B] [IsScalarTower A B F]
def chartMap (f : E →ₐ[A] F) : integralClosure A E →+* integralClosure B F :=
  (f.comp (integralClosure A E).val).toRingHom.codRestrict (integralClosure B F) fun x =>
    IsIntegral.tower_top (IsIntegral.map f x.property)
theorem chartMap_commutes (f : E →ₐ[A] F) (a : A) :
    chartMap f (algebraMap A (integralClosure A E) a) =
      algebraMap B (integralClosure B F) (algebraMap A B a) := by
  apply Subtype.ext
  change f (algebraMap A E a) = algebraMap B F (algebraMap A B a)
  rw [f.commutes, IsScalarTower.algebraMap_apply A B F]
variable {S : Type*} [CommRing S] [Algebra A S] [Algebra S F]
    [Algebra S B] [IsScalarTower A S B] [IsScalarTower A S F]
    [IsScalarTower S B F] [Algebra.IsIntegral S B]
theorem basis_multiples (M : Submonoid A) [IsLocalization M S]
    (f : E →ₐ[A] F) (hf : Function.Injective f)
    {ι : Type*} [Fintype ι] (w : ι → integralClosure B F)
    (hw : ∀ i, (w i).val ∈ Set.range f) :
    ∃ (u : B) (b : ι → integralClosure A E), IsUnit u ∧
      ∀ i, chartMap f (b i) = u • w i := by
  classical
  choose x hx using hw
  have h (i : ι) : IsIntegral S (f (x i)) := by
    rw [hx]
    exact isIntegral_trans _ (w i).property
  choose m hm using fun i => (h i).exists_multiple_integral_of_isLocalization M _
  let d : M := ∏ i, m i
  have hd (i : ι) : IsIntegral A (d.val • x i) := by
    apply (isIntegral_algHom_iff f hf).mp
    rw [map_smul]
    obtain ⟨a,ha⟩ : m i ∣ d := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [ha, mul_comm, Submonoid.coe_mul, mul_smul]
    exact (hm i).smul a.val
  refine ⟨algebraMap A B d.val, fun i => ⟨d.val • x i, hd i⟩, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply A S B]
    exact (IsLocalization.map_units S d).map (algebraMap S B)
  intro i
  apply Subtype.ext
  change f (d.val • x i) = algebraMap A B d.val • (w i).val
  rw [map_smul, hx, algebraMap_smul]
end Normalisation
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical Polynomial.Bivariate
section Polynomial
variable {Ω : Type} [Field Ω]
theorem polynomial_constants (q : Polynomial (Polynomial Ω)) :
    ∃ s : Set Ω, s.Finite ∧
      ∀ (K : Type) [Field K] (i : K →+* Ω), s ⊆ Set.range i →
        ∃ p : K[X][Y], p.map (Polynomial.mapRingHom i) = q := by
  let s := ⋃ p : Polynomial Ω, ⋃ _ : p ∈ Set.range q.coeff, Set.range p.coeff
  have hs : s.Finite := q.finite_range_coeff.biUnion (fun p _ => p.finite_range_coeff)
  refine ⟨s,hs,?_⟩
  intro K _ i hi
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  change q.coeff n ∈ Set.range (Polynomial.map i)
  apply (lifts_iff_set_range _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro j
  exact hi (Set.mem_iUnion₂.mpr ⟨q.coeff n,Set.mem_range_self n,Set.mem_range_self j⟩)
variable {A S T L G : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [Algebra A S] [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra S T] [Algebra A T] [IsScalarTower A S T]
    [CommRing L] [IsDomain L] [Algebra A L] [Module.IsTorsionFree A L]
    [CommRing G] [IsDomain G] [Algebra T G] [Module.IsTorsionFree T G]
theorem clear_minpoly (M : Submonoid A) [IsLocalization M S]
    (j : L →+* G) (hi : Function.Injective j)
    (hj : ∀ a, j (algebraMap A L a) = algebraMap T G (algebraMap A T a))
    (y : L) (hy : IsIntegral A y) (v : G) (hv : IsIntegral T v) (he : j y = v)
    (q : S[X]) (hq : q.map (algebraMap S T) = minpoly T v) :
    (minpoly A y).map (algebraMap A T) = minpoly T v := by
  have hcomp : (algebraMap T G).comp (algebraMap A T) = j.comp (algebraMap A L) :=
    RingHom.ext fun a => (hj a).symm
  have hmap (p : A[X]) : j (aeval y p) = aeval v (p.map (algebraMap A T)) := by
    rw [map_aeval_eq_aeval_map hcomp,he]
  obtain ⟨b,hb,hp⟩ := IsLocalization.integerNormalization_spec M q
  let p := IsLocalization.integerNormalization M q
  have hl : p.map (algebraMap A T) =
      C (algebraMap A T b) * minpoly T v := by
    rw [IsScalarTower.algebraMap_eq A S T,← Polynomial.map_map]
    change (p.map (algebraMap A S)).map (algebraMap S T) =
      C (algebraMap S T (algebraMap A S b)) * minpoly T v
    unfold p
    rw [hp,← IsScalarTower.algebraMap_smul S b q,Polynomial.smul_eq_C_mul,
      Polynomial.map_mul,Polynomial.map_C,hq]
  have hr : aeval y p = 0 := by
    apply hi
    rw [hmap,hl,map_mul,minpoly.aeval,mul_zero,map_zero]
  have hu : IsUnit (algebraMap A T b) := by
    rw [IsScalarTower.algebraMap_apply A S T]
    exact (IsLocalization.map_units S (⟨b,hb⟩ : M)).map _
  apply eq_of_monic_of_associated ((minpoly.monic hy).map _) (minpoly.monic hv)
  apply associated_of_dvd_dvd
  · have h := Polynomial.map_dvd (algebraMap A T) (minpoly.isIntegrallyClosed_dvd hy hr)
    rw [hl] at h
    exact (hu.map Polynomial.C).dvd_mul_left.mp h
  apply minpoly.isIntegrallyClosed_dvd hv
  rw [← hmap,minpoly.aeval,map_zero]
end Polynomial
section Coefficients
variable {Ω H : Type} [Field Ω] [CharZero Ω]
    [Field H] [Algebra Ω H] {ι : Type} [Fintype ι]
theorem finite_descent (u y : H)
    (hgen : IntermediateField.adjoin Ω ({u,y} : Set H) = ⊤)
    (w : ι → H) (q : Polynomial (Polynomial Ω)) :
    ∃ s : Set Ω, s.Finite ∧
      ∀ (K : IntermediateField ℚ Ω), s ⊆ K →
        (∃ p : K[X][Y], p.map (Polynomial.mapRingHom K.val.toRingHom) = q) ∧
        ∀ (B : Type) [Field B] [Algebra K B] (γ : B →+* H),
        (∀ x : K, γ (algebraMap K B x) = algebraMap Ω H (x : Ω)) →
        u ∈ Set.range γ → y ∈ Set.range γ → ∀ i, w i ∈ Set.range γ := by
  obtain ⟨s,hs,hq⟩ := polynomial_constants q
  choose t ht using fun i => finite_constants
    (show w i ∈ IntermediateField.adjoin Ω ({u,y} : Set H) by simp [hgen])
  let U := ⋃ i, (↑(t i) : Set Ω)
  have hu : U.Finite := Set.finite_iUnion fun i => (t i).finite_toSet
  refine ⟨s ∪ U,hs.union hu,?_⟩
  intro K hK
  refine ⟨hq K K.val.toRingHom (fun x hx => ⟨⟨x,hK (Or.inl hx)⟩,rfl⟩),?_⟩
  intro B _ _ γ hγ h₁ h₂ i
  apply ht i γ.fieldRange
  · exact Set.insert_subset h₁ (Set.singleton_subset_iff.mpr h₂)
  intro a ha
  let c : K := ⟨a,hK (Or.inr (Set.mem_iUnion.mpr ⟨i,ha⟩))⟩
  exact ⟨algebraMap K B c,hγ c⟩
end Coefficients
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical Polynomial.Bivariate nonZeroDivisors
section ArithmeticBasis
variable {R K Ω B H ι : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra.IsIntegral K Ω]
    [Field B] [Algebra R[X] B] [Module.IsTorsionFree R[X] B]
    [Field H] [Algebra (Polynomial Ω) H] [Module.IsTorsionFree (Polynomial Ω) H]
    [Fintype ι]
theorem basis_descent
    (γ : B →+* H)
    (hγ : ∀ p, γ (algebraMap R[X] B p) =
      algebraMap (Polynomial Ω) H (p.map ((algebraMap K Ω).comp (algebraMap R K))))
    (y : integralClosure R[X] B) (v : integralClosure (Polynomial Ω) H) (hy : γ y.val = v.val)
    (w : ι → integralClosure (Polynomial Ω) H)
    (hw : ∀ a, (w a).val ∈ Set.range γ)
    (hq : ∃ q : K[X][Y], q.map (Polynomial.mapRingHom (algebraMap K Ω)) = minpoly (Polynomial Ω) v) :
    ∃ j : integralClosure R[X] B →+* integralClosure (Polynomial Ω) H,
      (∀ p, j (algebraMap R[X] (integralClosure R[X] B) p) =
        algebraMap (Polynomial Ω) (integralClosure (Polynomial Ω) H) (p.map ((algebraMap K Ω).comp (algebraMap R K)))) ∧
      (minpoly R[X] y).map (Polynomial.mapRingHom ((algebraMap K Ω).comp (algebraMap R K))) =
        minpoly (Polynomial Ω) v ∧
      ∃ (u : (Polynomial Ω)) (z : ι → integralClosure R[X] B), IsUnit u ∧ ∀ a, j (z a) = u • w a := by
  letI : Algebra R Ω := ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
  haveI : IsScalarTower R K Ω := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R[X] K[X] := Polynomial.algebra R K
  letI : Algebra K[X] (Polynomial Ω) := Polynomial.algebra K Ω
  letI : Algebra R[X] (Polynomial Ω) := Polynomial.algebra R Ω
  letI : Algebra R[X] H := ((algebraMap (Polynomial Ω) H).comp (algebraMap R[X] (Polynomial Ω))).toAlgebra
  letI : Algebra K[X] H := ((algebraMap (Polynomial Ω) H).comp (algebraMap K[X] (Polynomial Ω))).toAlgebra
  haveI : IsScalarTower R[X] (Polynomial Ω) H := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower K[X] (Polynomial Ω) H := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R[X] K[X] H := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply R[X] (Polynomial Ω) H,
      IsScalarTower.algebraMap_apply K[X] (Polynomial Ω) H,← IsScalarTower.algebraMap_apply R[X] K[X] (Polynomial Ω)]
  let M := R⁰.map (C : R →+* R[X])
  haveI : IsLocalization M K[X] := Polynomial.isLocalization R⁰ K
  let f : B →ₐ[R[X]] H := { γ with commutes' := hγ }
  let j := chartMap (B := (Polynomial Ω)) f
  have hi : Function.Injective j :=
    fun _ _ he => Subtype.ext (γ.injective (congrArg Subtype.val he))
  obtain ⟨q,hq⟩ := hq
  refine ⟨j,chartMap_commutes f,?_,basis_multiples (S := K[X]) M f γ.injective w hw⟩
  exact clear_minpoly (S := K[X]) M j hi (chartMap_commutes f) y
    (Algebra.IsIntegral.isIntegral y) v (Algebra.IsIntegral.isIntegral v) (Subtype.ext hy) q hq
end ArithmeticBasis
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial
open scoped Classical Polynomial.Bivariate PowerSeries
section Certificates
variable {R k Ω : Type} [CommRing R] [IsDomain R] [Field k] [Field Ω]
    {m : ℕ}
def Splitting (π : R →+* k) (i : R →+* Ω) (hm : m ≠ 0) (o : Prop) (P : R[X][Y]) : Prop :=
  ∃ s : Finset R, s.Nonempty ∧ (o → 0 ∈ s) ∧ Set.InjOn π (↑s : Set R) ∧
    (∀ a ∈ s, ∃ (I : Type) (_ : Fintype I) (F : I → R⟦X⟧),
      Function.Injective (fun j => PowerSeries.map π (F j)) ∧
        P.map (width hm a) = ∏ j, (X - C (F j))) ∧
    ∀ a : Ω, (∀ c ∈ s, i c ≠ a) →
      ∃ (I : Type) (_ : Fintype I) (F : I → Ω⟦X⟧),
        Function.Injective F ∧
        (P.map (Polynomial.mapRingHom i)).map (width (m := 1) one_ne_zero a) =
          ∏ j, (X - C (F j))
abbrev fibre (R L : Type) [CommRing R] [CommRing L] [Algebra R[X] L] (t : R) :=
  L ⧸ Ideal.span {algebraMap R[X] L (C t)}
abbrev fibreMap (R L : Type) [CommRing R] [CommRing L] [Algebra R[X] L] (t : R) :
    L →+* fibre R L t := Ideal.Quotient.mk _
theorem fibre_zero (L : Type) [CommRing L] [Algebra R[X] L] (t : R) (x : L) :
    fibreMap R L t x = 0 ↔ algebraMap R[X] L (C t) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def Prepared (π : R →+* k) (t : R) (o : Prop) (L : Type) [CommRing L] [Algebra R[X] L] :
    Prop :=
  (∃ ψ : L →+* R, ∀ c, ψ (algebraMap R[X] L (C c)) = c) ∧
  ∃ (_ : Algebra k[X] (fibre R L t)),
    Module.IsTorsionFree k[X] (fibre R L t) ∧ Nontrivial (fibre R L t) ∧
    (∀ p : R[X], fibreMap R L t (algebraMap R[X] L p) =
      algebraMap k[X] (fibre R L t) (p.map π)) ∧
    (o → Admissible (fibre R L t) (X : k[X])) ∧
    ((∀ x : fibre R L t, IsIdempotentElem x → x = 0 ∨ x = 1) →
      IsDedekindDomain (fibre R L t))
end Certificates
section Preparation
variable {R k Ω K B H : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [IsIntegrallyClosed R⟦X⟧] [IsGCDMonoid R]
    [Field k] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra.IsIntegral K Ω]
    [Field B] [Algebra R[X] B] [Module.IsTorsionFree R[X] B]
    [Algebra (FractionRing R[X]) B] [IsScalarTower R[X] (FractionRing R[X]) B]
    [Module.Finite R[X] (integralClosure R[X] B)]
    [IsFractionRing (integralClosure R[X] B) B]
    [Field H] [Algebra (Polynomial Ω) H] [Module.IsTorsionFree (Polynomial Ω) H]
    [Algebra (FractionRing (Polynomial Ω)) H] [IsScalarTower (Polynomial Ω) (FractionRing (Polynomial Ω)) H]
    [IsFractionRing (integralClosure (Polynomial Ω) H) H]
    [IsNoetherianRing (integralClosure (Polynomial Ω) H)] [IsIntegrallyClosed (integralClosure (Polynomial Ω) H)]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
theorem prepare
    (π : R →+* k) (hp : Function.Surjective π) (hπ : ∀ x, π x ≠ 0 → IsUnit x)
    (t : R) (ht : Prime t) (hker : ∀ x, π x = 0 ↔ t ∣ x)
    (hm : m ≠ 0) (hm' : (m : k) ≠ 0) (ζ : R)
    (hz : IsPrimitiveRoot ζ m) (hz' : IsPrimitiveRoot (π ζ) m)
    (γ : B →+* H)
    (hγ : ∀ p, γ (algebraMap R[X] B p) =
      algebraMap (Polynomial Ω) H (p.map ((algebraMap K Ω).comp (algebraMap R K))))
    (br : PowerBasis (FractionRing R[X]) B) (y : integralClosure R[X] B) (hy : br.gen = y.val)
    (bg : PowerBasis (FractionRing (Polynomial Ω)) H) (v : integralClosure (Polynomial Ω) H) (hv : bg.gen = v.val)
    (he : γ y.val = v.val)
    (w : Module.Basis ι (Polynomial Ω) (integralClosure (Polynomial Ω) H))
    (hw : ∀ a, (w a).val ∈ Set.range γ)
    (hq : ∃ q : K[X][Y], q.map (Polynomial.mapRingHom (algebraMap K Ω)) = minpoly (Polynomial Ω) v)
    (P : R[X][Y]) (hP : aeval y P = 0) (o : Prop)
    (hd : Splitting π ((algebraMap K Ω).comp (algebraMap R K)) hm o P) :
    Prepared π t o (integralClosure R[X] B) := by
  let L := integralClosure R[X] B
  let G := integralClosure (Polynomial Ω) H
  let T := fibre R L t
  let r := fibreMap R L t
  let i := (algebraMap K Ω).comp (algebraMap R K)
  obtain ⟨j,hj,hmin,u,z,hu,hz₀⟩ := basis_descent γ hγ y v he w hw hq
  have hy' : br.gen = algebraMap L B y := hy
  have hv' : bg.gen = algebraMap G H v := hv
  have hG : Module.finrank (Polynomial Ω) G = (minpoly R[X] y).natDegree := by
    rw [power_rank bg v hv',← hmin,(minpoly.monic (Algebra.IsIntegral.isIntegral y)).natDegree_map]
  have hdiv := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := R[X]) y) hP
  obtain ⟨s,hs,ho,hsep,hcusps,hfinite⟩ := hd
  constructor
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨I,_,F,hF,h⟩ := hcusps a ha
    apply point_at_cusp hm a br y hy' F (fun _ _ e => hF (congrArg (PowerSeries.map π) e))
    rw [← h]
    exact Polynomial.map_dvd _ hdiv
  have hrs : Function.Surjective r := Ideal.Quotient.mk_surjective
  obtain ⟨alg,hc⟩ := reduction_algebra π hp hker r (fibre_zero L t)
  obtain ⟨ft,fr,hrank,hbasis⟩ := reduction_basis π hp ht hker r hrs (fibre_zero L t) hc
  have hT : Module.finrank k[X] T = (minpoly R[X] y).natDegree :=
    hrank.trans (power_rank br y hy')
  haveI : Nontrivial T := (Module.finrank_pos_iff_of_free k[X] T).mp (by
    rw [hT]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y))
  let ρ : Fin (Module.finrank k[X] T) ≃ ι :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans
      ((hT.trans hG.symm).trans (Module.finrank_eq_card_basis w)))
  let b := (Module.finBasis k[X] T).reindex ρ
  obtain ⟨a,g,ha,hg,hspan⟩ := hbasis ι b
  have hbad (x : R) (hx : x ∈ s) : ∃ n, Cusp k T (π x) n ∧ Cusp Ω G (i x) n := by
    obtain ⟨I,_,F,hF,h⟩ := hcusps x hx
    refine cusp_pair hm hm' x i ((algebraMap K Ω).injective.comp (IsFractionRing.injective R K))
      π hp ζ hz hz' r hrs ?_ hc br y hy' bg v hv' hmin hT hG F hF ?_
    · intro z' hz''
      exact ⟨t,(hker _).mpr dvd_rfl,(fibre_zero L t _).mp hz''⟩
    rw [← h]
    exact Polynomial.map_dvd _ hdiv
  have hgood (x : Ω) (hx : ∀ c ∈ s, i c ≠ x) : Cusp Ω G x 0 := by
    obtain ⟨I,_,F,hF,h⟩ := hfinite x hx
    refine finite_ordinary x bg v hv' ?_ F hF ?_
    · rw [hG,← hmin,(minpoly.monic (Algebra.IsIntegral.isIntegral y)).natDegree_map]
    rw [← h,← hmin]
    exact Polynomial.map_dvd _ (Polynomial.map_dvd _ hdiv)
  obtain ⟨h₀,hconn⟩ := compare_fibres π hπ (algebraMap K Ω) j hj r hc w b
    u hu z hz₀ a ha g hg hspan s hs hsep hbad hgood
  exact ⟨alg,b.isTorsionFree,inferInstanceAs (Nontrivial T),hc,fun h => h₀ (ho h),hconn⟩
end Preparation
section Both
variable {R k L M K B : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Field k] [CommRing L] [IsDomain L] [Algebra R[X] L] [Module.Finite R[X] L]
    [IsIntegrallyClosed L] [CommRing M] [IsDomain M] [Algebra R[X] M]
    [Module.Finite R[X] M] [IsIntegrallyClosed M]
    [Field B] [Algebra R B] [Algebra L B] [Algebra M B] [IsFractionRing L B] [IsFractionRing M B]
    [Field K] [Algebra R K] [Algebra R[X] K] [IsFractionRing R[X] K]
    [IsScalarTower R R[X] K] [Algebra K B] [IsScalarTower R K B]
theorem glue_prepared {ι : Type} [Fintype ι] (v : Module.Basis ι K B)
    (π : R →+* k) (t : R)
    (hf : ∀ c : R, algebraMap L B (algebraMap R[X] L (C c)) = algebraMap R B c)
    (hg : ∀ c : R, algebraMap M B (algebraMap R[X] M (C c)) = algebraMap R B c)
    (hx : algebraMap L B (algebraMap R[X] L X) = algebraMap K B (algebraMap R[X] K X))
    (hxy : algebraMap L B (algebraMap R[X] L X) * algebraMap M B (algebraMap R[X] M X) = 1)
    (hL : Prepared π t False L) (hM : Prepared π t True M) :
    IsDedekindDomain (fibre R L t) ∧ IsDedekindDomain (fibre R M t) := by
  obtain ⟨⟨ψ,hψ⟩,_,_,_,hc,_,hcL⟩ := hL
  obtain ⟨_,_,_,_,hc',ho,hcM⟩ := hM
  have hi := IsFractionRing.injective L B
  have hi' := IsFractionRing.injective M B
  have he (c : R) : algebraMap L B (algebraMap R[X] L (C c)) =
      algebraMap M B (algebraMap R[X] M (C c)) := (hf c).trans (hg c).symm
  have hh := global_constants v (algebraMap L B) hi hf (algebraMap M B) hg hx hxy ψ hψ
  obtain ⟨f,g,fi,gi,hf',hg',hxy',ha,hb,h⟩ :=
    overlap_maps (algebraMap L B) hi hf (algebraMap M B) hi' hg hxy
      (overlap (fun c => (he c).symm) ((mul_comm _ _).trans hxy)) (overlap he hxy) hh
  exact gluing π t f fi hf' g gi hg' hxy' ha hb h (fibreMap R L t)
    Ideal.Quotient.mk_surjective (fibre_zero L t) hc (fibreMap R M t)
    Ideal.Quotient.mk_surjective (fibre_zero M t) hc' (ho trivial) hcL hcM
end Both
end NormalChart
end
noncomputable section
namespace A1Branch
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set ModularForm
open scoped MatrixGroups Manifold ModularForm
open KummerBranches (delta_move delta_holo J Sums sums_one zero_series)
private def j : ℂ → ℂ := KummerBranches.J ∘ ofComplex
private lemma j_analytic (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ j z :=
  (UpperHalfPlane.mdifferentiable_iff.mp A1Orbit.J_holo).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)
section Wronskian
private abbrev κ : ℂ := 2 * Real.pi * Complex.I
private lemma κ_ne : κ ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero
private lemma qderiv (z : ℂ) :
    HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z * κ) z := by
  unfold Periodic.qParam
  simpa only [Complex.ofReal_one,div_one,mul_one,κ] using ((hasDerivAt_id' z).const_mul κ).cexp
private lemma normalized_at_q {k : ℤ} (F : ModularForm 𝒮ℒ k) (z : ℍ) :
    Derivative.normalizedDerivOfComplex F z =
      deriv (cuspFunction 1 F) (Periodic.qParam 1 z) * Periodic.qParam 1 z := by
  have ha : DifferentiableAt ℂ (cuspFunction 1 F) (Periodic.qParam 1 z) :=
    ModularFormClass.differentiableAt_cuspFunction F one_pos one_mem_strictPeriods_SL
      (Periodic.norm_qParam_lt_one one_pos z.im_pos)
  have hc : (F ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] (cuspFunction 1 F ∘ Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    change F (ofComplex t) = cuspFunction 1 F (Periodic.qParam 1 t)
    have he := SlashInvariantFormClass.eq_cuspFunction F (ofComplex t)
      one_mem_strictPeriods_SL one_ne_zero
    rw [ofComplex_apply_of_im_pos ht] at he ⊢
    exact he.symm
  change κ⁻¹ * deriv (F ∘ ofComplex) z = _
  rw [((ha.hasDerivAt.comp (z : ℂ) (qderiv z)).congr_of_eventuallyEq hc).deriv]
  have hn := κ_ne
  field_simp <;> ring
private lemma derivative_limit {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    Tendsto (fun z : ℍ => Derivative.normalizedDerivOfComplex F z / discriminant z)
      atImInfty (𝓝 ((qExpansion 1 F).coeff 1)) := by
  obtain ⟨e,he,heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ha := ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL
  have hd := (ha.deriv.continuousAt.tendsto.comp hq).div he one_ne_zero
  rw [div_one] at hd
  have ht : (qExpansion 1 F).coeff 1 = deriv (cuspFunction 1 F) 0 := by
    simp [qExpansion_coeff]
  rw [ht]
  refine hd.congr fun z => ?_
  rw [normalized_at_q, heq, mul_comm (Periodic.qParam 1 z) (e z),
    mul_div_mul_right _ _ (Periodic.qParam_ne_zero _)] <;> rfl
private lemma constant_limit {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    Tendsto (F : ℍ → ℂ) atImInfty (𝓝 ((qExpansion 1 F).coeff 0)) := by
  have hq : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ha := ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL
  have ht : (qExpansion 1 F).coeff 0 = cuspFunction 1 F 0 := by simp [qExpansion_coeff]
  rw [ht]
  refine (ha.continuousAt.tendsto.comp hq).congr fun z => ?_
  exact SlashInvariantFormClass.eq_cuspFunction F z one_mem_strictPeriods_SL one_ne_zero
private def wr (z : ℍ) : ℂ :=
  3 * E₆ z * Derivative.normalizedDerivOfComplex E₄ z -
  2 * E₄ z * Derivative.normalizedDerivOfComplex E₆ z
private lemma wr_holo : MDiff wr := by
  have h4 : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
  have h6 : MDiff (E₆ : ℍ → ℂ) := E₆.holo'
  have d4 := Derivative.normalizedDerivOfComplex_mdifferentiable h4
  have d6 := Derivative.normalizedDerivOfComplex_mdifferentiable h6
  rw [UpperHalfPlane.mdifferentiable_iff] at h4 h6 d4 d6 ⊢
  exact ((h6.const_mul 3).mul d4).sub ((h4.const_mul 2).mul d6)
private lemma wr_limit :
    Tendsto (fun z : ℍ => wr z / discriminant z) atImInfty (𝓝 1728) := by
  have h4 := constant_limit E₄
  have h6 := constant_limit E₆
  have d4 := derivative_limit E₄
  have d6 := derivative_limit E₆
  rw [EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2,rfl⟩] at h4
  rw [EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3,rfl⟩] at h6
  rw [ModularForm.E₄_qExpansion_coeff_one] at d4
  rw [ModularForm.E₆_qExpansion_coeff_one] at d6
  have h := ((h6.const_mul 3).mul d4).sub ((h4.const_mul 2).mul d6)
  rw [show (3 : ℂ) * 1 * 240 - 2 * 1 * (-504) = 1728 by norm_num] at h
  refine h.congr fun z => ?_
  rw [wr, sub_div, mul_div_assoc, mul_div_assoc] <;> rfl
private lemma serre_move {k : ℤ} (F : ModularForm 𝒮ℒ k) (A : SL(2, ℤ)) (z : ℍ) :
    Derivative.serreDerivative (k : ℂ) F (A • z) =
      denom A z ^ (k+2) * Derivative.serreDerivative (k : ℂ) F z := by
  have hi : (F : ℍ → ℂ) ∣[k] A = F :=
    SlashInvariantForm.slash_action_eqn (Γ := 𝒮ℒ) F (A : GL (Fin 2) ℝ) ⟨A,rfl⟩
  have h := congrFun (Derivative.serreDerivative_slash_invariant F.holo' hi) z
  rw [SL_slash_apply, zpow_neg, ← div_eq_mul_inv] at h
  exact ((div_eq_iff (zpow_ne_zero _ (denom_ne_zero _ _))).mp h).trans (mul_comm _ _)
private lemma wr_serre (z : ℍ) :
    wr z = 3 * E₆ z * Derivative.serreDerivative ((4 : ℤ) : ℂ) E₄ z -
      2 * E₄ z * Derivative.serreDerivative ((6 : ℤ) : ℂ) E₆ z := by
  rw [wr, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply]
  norm_num <;> ring
private lemma wr_move (A : SL(2, ℤ)) (z : ℍ) :
    wr (A • z) = denom A z ^ (12 : ℤ) * wr z := by
  have h4 : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄
      (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  have h6 : E₆ (A • z) = denom A z ^ (6 : ℤ) * E₆ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₆
      (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  rw [wr_serre,wr_serre,serre_move E₄,serre_move E₆,h4,h6]
  norm_num <;> ring
open OnePoint in
private lemma wr_value (z : ℍ) : wr z / discriminant z = 1728 := by
  let F := fun t : ℍ => wr t / discriminant t
  have hh : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp wr_holo).div
      (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
      (fun t _ => discriminant_ne_zero (ofComplex t))
  have hs (A : SL(2, ℤ)) : F ∣[(0 : ℤ)] A = F := by
    funext t
    rw [SL_slash_apply]
    simp only [F, wr_move, delta_move, neg_zero, zpow_zero, mul_one]
    exact mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero _ _))
  let H : ModularForm 𝒮ℒ 0 :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact hs A
      holo' := hh
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [isBoundedAt_iff_forall_SL2Z ha]
        intro A _
        rw [hs]
        exact wr_limit.isBigO_one ℝ }
  obtain ⟨b, he⟩ := ModularFormClass.levelOne_weight_zero_const H
  change F = Function.const _ b at he
  have hfb : Tendsto F atImInfty (𝓝 b) := by rw [he]; exact tendsto_const_nhds
  exact (congrFun he z).trans (tendsto_nhds_unique hfb wr_limit)
private abbrev e4 : ℂ → ℂ := (E₄ : ℍ → ℂ) ∘ ofComplex
private abbrev e6 : ℂ → ℂ := (E₆ : ℍ → ℂ) ∘ ofComplex
private abbrev δ : ℂ → ℂ := discriminant ∘ ofComplex
private lemma wronskian (t : ℂ) (ht : 0 < t.im) :
    3 * e6 t * deriv e4 t - 2 * e4 t * deriv e6 t ≠ 0 := by
  intro hz
  have hw : wr ⟨t,ht⟩ = 0 := by
    rw [wr, Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex]
    change 3 * E₆ ⟨t,ht⟩ * (κ⁻¹ * deriv e4 t) -
      2 * E₄ ⟨t,ht⟩ * (κ⁻¹ * deriv e6 t) = 0
    have h4 : e4 t = E₄ ⟨t,ht⟩ := congrArg E₄ (ofComplex_apply_of_im_pos ht)
    have h6 : e6 t = E₆ ⟨t,ht⟩ := congrArg E₆ (ofComplex_apply_of_im_pos ht)
    rw [← h4, ← h6]
    linear_combination κ⁻¹ * hz
  have hr := wr_value ⟨t,ht⟩
  norm_num [hw] at hr
end Wronskian
section Critical
private lemma e4_analytic (t : ℂ) (ht : 0 < t.im) : AnalyticAt ℂ e4 t :=
  (UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from E₄.holo')).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ht)
private lemma e6_analytic (t : ℂ) (ht : 0 < t.im) : AnalyticAt ℂ e6 t :=
  (UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₆ : ℍ → ℂ) from E₆.holo')).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ht)
private lemma delta_analytic (t : ℂ) (ht : 0 < t.im) : AnalyticAt ℂ δ t :=
  (UpperHalfPlane.mdifferentiable_iff.mp delta_holo).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ht)
private lemma delta_ne (t : ℂ) : δ t ≠ 0 := discriminant_ne_zero (ofComplex t)
private lemma j_eq (t : ℂ) : j t = e4 t ^ 3 / δ t := rfl
private lemma j_shift (t : ℂ) : j t - 1728 = e6 t ^ 2 / δ t := by
  have h : δ t = (e4 t ^ 3 - e6 t ^ 2) / 1728 :=
    discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex t)
  have he := ((eq_div_iff (by norm_num : (1728 : ℂ) ≠ 0)).mp h).symm
  apply sub_eq_iff_eq_add.mpr
  rw [j_eq]
  rw [div_eq_iff (delta_ne t), add_mul, div_mul_cancel₀ _ (delta_ne t)]
  linear_combination he
private lemma j_regular (t : ℂ) (ht : 0 < t.im) (h0 : j t ≠ 0) (h1 : j t ≠ 1728) :
    deriv j t ≠ 0 := by
  have h4 : e4 t ≠ 0 := by
    intro h
    apply h0
    rw [j_eq, h, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div]
  have h6 : e6 t ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr h1
    rw [j_shift, h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have he : j * e6 ^ 2 = (fun z => j z - 1728) * e4 ^ 3 := by
    funext z
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [j_shift, j_eq]
    ring
  have dj := (j_analytic t ht).differentiableAt.hasDerivAt
  have d4 := (e4_analytic t ht).differentiableAt.hasDerivAt
  have d6 := (e6_analytic t ht).differentiableAt.hasDerivAt
  have dl := dj.mul (d6.pow 2)
  rw [he] at dl
  have h := dl.unique ((dj.sub_const 1728).mul (d4.pow 3))
  intro hz
  simp only [hz, zero_mul, zero_add] at h
  rw [j_shift, j_eq] at h
  simp only [div_mul_eq_mul_div, div_left_inj' (delta_ne t)] at h
  apply wronskian t ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h4) h6)
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, pow_one] at h
  linear_combination -h
end Critical
section LocalInverse
private lemma inverse_at {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hd : deriv g z ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r (g z) ∧ r (g z) = z ∧
      ∀ᶠ t in 𝓝 (g z), g (r t) = t := by
  let r := hg.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (g z) := hg.analyticAt_localInverse hd
  have hr0 : r (g z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have hri : ∀ᶠ t in 𝓝 (g z), g (r t) = t := HasStrictDerivAt.eventually_right_inverse ..
  exact ⟨r,hr,hr0,hri⟩
private lemma analytic_root {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hz : g z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z ∧ r z ≠ 0 ∧ ∀ᶠ t in 𝓝 z, r t ^ n = g t := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (g z) hn
  have hs0 : s ≠ 0 := by
    intro h
    apply hz
    rw [← hs, h, zero_pow hn.ne']
  have ha : AnalyticAt ℂ (fun t : ℂ => t ^ n) s := analyticAt_id.pow n
  have hd : deriv (fun t : ℂ => t ^ n) s ≠ 0 := by
    rw [(hasDerivAt_pow n s).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hs0)
  obtain ⟨r,hr,hr0,hri⟩ := inverse_at ha hd
  change AnalyticAt ℂ r (s ^ n) at hr
  change r (s ^ n) = s at hr0
  change ∀ᶠ t in 𝓝 (s ^ n), r t ^ n = t at hri
  rw [hs] at hr hr0 hri
  exact ⟨r ∘ g, hr.comp hg, fun h => hs0 (hr0.symm.trans h), hg.continuousAt.tendsto.eventually hri⟩
private lemma local_power {g d : ℂ → ℂ} {z a : ℂ} {n : ℕ} (hn : 0 < n)
    (hz : 0 < z.im) (hg : AnalyticAt ℂ g z) (hd : AnalyticAt ℂ d z)
    (hg0 : g z = 0) (hd0 : d z ≠ 0) (hder : deriv g z ≠ 0)
    (he : ∀ t : ℂ, j t - a = g t ^ n / d t) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), 0 < (f x).im ∧ j (f x) = a + x ^ n := by
  obtain ⟨r,hr,hr0,hri⟩ := analytic_root hd hd0 hn
  let p := g / r
  have hp : AnalyticAt ℂ p z := hg.div hr hr0
  have hp0 : p z = 0 := by simp [p,hg0]
  have hpd : deriv p z ≠ 0 := by
    rw [show p = g / r from rfl, deriv_div hg.differentiableAt hr.differentiableAt hr0,
      hg0, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero hder hr0) (pow_ne_zero _ hr0)
  obtain ⟨f,hf,hf0,hfi⟩ := inverse_at hp hpd
  rw [hp0] at hf hf0 hfi
  have ht : Tendsto f (𝓝 0) (𝓝 z) := by rw [← hf0]; exact hf.continuousAt.tendsto
  refine ⟨f,hf,hf0,?_⟩
  filter_upwards [ht.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz), ht.eventually hri, hfi]
    with x hx hrx hpx
  refine ⟨hx, ?_⟩
  have hv := he (f x)
  rw [← hrx, ← div_pow] at hv
  change j (f x) - a = p (f x) ^ n at hv
  rw [hpx] at hv
  exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)
theorem local_inverse_at (z : ℍ) (a : ℂ) (h : KummerBranches.J z = a) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = (z : ℂ) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), 0 < (f x).im ∧ KummerBranches.J (ofComplex (f x)) =
        a + x ^ (if a = 0 then 3 else if a = 1728 then 2 else 1 : ℕ) := by
  have ha : j z = a := by simpa [j] using h
  have hw := wronskian z z.im_pos
  by_cases h0 : a = 0
  · rw [if_pos h0]
    have he : e4 z = 0 := by
      by_contra hne
      exact div_ne_zero (pow_ne_zero 3 hne) (delta_ne z) (ha.trans h0)
    have hd : deriv e4 z ≠ 0 := by
      intro hz
      apply hw
      simp only [he, hz, mul_zero, zero_mul, sub_zero]
    exact local_power (by decide : 0 < 3) z.im_pos (e4_analytic z z.im_pos)
      (delta_analytic z z.im_pos) he (delta_ne z) hd (a := a)
      (fun t => by rw [h0, sub_zero, j_eq])
  rw [if_neg h0]
  by_cases h1 : a = 1728
  · rw [if_pos h1]
    have he : e6 z = 0 := by
      by_contra hne
      apply div_ne_zero (pow_ne_zero 2 hne) (delta_ne z)
      rw [← j_shift, ha, h1, sub_self]
    have hd : deriv e6 z ≠ 0 := by
      intro hz
      apply hw
      simp only [he, hz, mul_zero, zero_mul, sub_zero]
    exact local_power (by decide : 0 < 2) z.im_pos (e6_analytic z z.im_pos)
      (delta_analytic z z.im_pos) he (delta_ne z) hd (a := a)
      (fun t => by rw [h1, j_shift])
  rw [if_neg h1]
  have hd : deriv (fun t => j t - a) (z : ℂ) ≠ 0 := by
    rw [deriv_sub_const]
    exact j_regular z z.im_pos (by rwa [ha]) (by rwa [ha])
  exact local_power (by decide : 0 < 1) z.im_pos
    (g := fun t => j t - a) (d := fun _ => 1) (a := a)
    ((j_analytic z z.im_pos).sub analyticAt_const) analyticAt_const
    (sub_eq_zero.mpr ha) one_ne_zero hd (fun _ => by rw [pow_one, div_one])
theorem local_inverse (a : ℂ) :
    ∃ (z : ℍ) (f : ℂ → ℂ), KummerBranches.J z = a ∧ AnalyticAt ℂ f 0 ∧ f 0 = (z : ℂ) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), 0 < (f x).im ∧ KummerBranches.J (ofComplex (f x)) =
        a + x ^ (if a = 0 then 3 else if a = 1728 then 2 else 1 : ℕ) := by
  obtain ⟨z,hz⟩ := A1Orbit.J_surj a
  obtain ⟨f,hf⟩ := local_inverse_at z a hz
  exact ⟨z,f,hz,hf⟩
open scoped PowerSeries
theorem expansion {f : ℂ → ℂ} {z : ℍ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = (z : ℂ))
    {h : ℍ → ℂ} (hh : MDiff h) :
    ∃ F : ℂ⟦X⟧, ∀ᶠ x in 𝓝 (0 : ℂ),
      HasSum (fun n => PowerSeries.coeff n F * x ^ n) (h (ofComplex (f x))) := by
  let g := h ∘ ofComplex ∘ f
  have hg : AnalyticAt ℂ g 0 := by
    have hh' : AnalyticAt ℂ (h ∘ ofComplex) (f 0) := by
      rw [hf0]
      exact (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    exact hh'.comp hf
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    fun x hx => (hs hx : AnalyticAt ℂ g x).differentiableAt.differentiableWithinAt
  let F := PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  refine ⟨F, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with x hx
  change HasSum (fun n => PowerSeries.coeff n F * x ^ n) (g x)
  convert! Complex.hasSum_taylorSeries_on_ball hd hx using 2 with n
  dsimp only [F]
  rw [PowerSeries.coeff_mk, smul_eq_mul, smul_eq_mul, sub_zero]
  ring
end LocalInverse
section Split
open scoped PowerSeries Polynomial Polynomial.Bivariate
private lemma sums_C (t c : ℂ) : Sums t (PowerSeries.C c) c := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * t ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C, hn])
  simpa [Sums] using h
private def Represents (g : ℂ → ℂ) (G : ℂ⟦X⟧) :=
  ∀ᶠ x in 𝓝 (0 : ℂ), Sums x G (g x)
variable {g h : ℂ → ℂ} {G H : ℂ⟦X⟧}
private lemma Represents.unique (hg : Represents g G) (hh : Represents h H)
    (he : g =ᶠ[𝓝 (0 : ℂ)] h) : G = H := by
  apply PowerSeries.ext
  have ht : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty zero_lt_one
  have hz : ∀ n, PowerSeries.coeff n G - PowerSeries.coeff n H = 0 := by
    apply zero_series
    filter_upwards [ht.eventually hg, ht.eventually hh, ht.eventually he] with z hz₁ hz₂ hez
    unfold Sums at hz₁ hz₂
    simpa only [sub_mul, hez, sub_self] using hz₁.sub hz₂
  exact fun n => sub_eq_zero.mp (hz n)
private lemma Represents.add (hg : Represents g G) (hh : Represents h H) :
    Represents (g + h) (G + H) := by
  filter_upwards [hg,hh] with t ht hs
  unfold Sums at ht hs ⊢
  simpa only [Pi.add_apply, map_add, add_mul] using ht.add hs
private lemma Represents.sub (hg : Represents g G) (hh : Represents h H) :
    Represents (g - h) (G - H) := by
  filter_upwards [hg,hh] with t ht hs
  unfold Sums at ht hs ⊢
  simpa only [Pi.sub_apply, map_sub, sub_mul] using ht.sub hs
private lemma Represents.mul (hg : Represents g G) (hh : Represents h H) :
    Represents (g * h) (G * H) := by
  filter_upwards [hg,hh] with t ht hs using ht.mul hs
private lemma Represents.pow (hg : Represents g G) (n : ℕ) :
    Represents (g ^ n) (G ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hg
private lemma represents_C (c : ℂ) : Represents (fun _ => c) (PowerSeries.C c) :=
  Eventually.of_forall fun t => sums_C t c
private lemma represents_X : Represents (fun t => t) PowerSeries.X := by
  refine Eventually.of_forall fun t => ?_
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n PowerSeries.X * t ^ n)
    1 (fun n hn => by simp [PowerSeries.coeff_X, hn])
  simpa [Sums] using h
private lemma represents_prod {I : Type*} (s : Finset I) (u : I → ℂ → ℂ) (v : I → ℂ⟦X⟧)
    (h : ∀ i, Represents (u i) (v i)) :
    Represents (fun t => ∏ i ∈ s, u i t) (∏ i ∈ s, v i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty]
    exact Eventually.of_forall fun _ => sums_one _
  · intro i s hi ih
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih
private lemma Represents.poly (hg : Represents g G) (p : ℂ[X]) :
    Represents (fun z => p.eval (g z)) (Polynomial.aeval G p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    exact (represents_C c).mul (hg.pow n)
private lemma Represents.bipoly (hg : Represents g G) (hh : Represents h H)
    (p : ℂ[X][Y]) :
    Represents (fun z => p.evalEval (g z) (h z))
      ((p.map (Polynomial.aeval G).toRingHom).eval H) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [← Polynomial.map_evalRingHom_eval, Polynomial.map_add,
      Polynomial.eval_add] at hp hq ⊢
    exact hp.add hq
  | monomial n a =>
    simp only [← Polynomial.map_evalRingHom_eval, Polynomial.map_monomial,
      Polynomial.eval_monomial, AlgHom.coe_toRingHom]
    exact (hg.poly a).mul (hh.pow n)
private lemma germs_separate {I : Type*} {B : I → ℍ → ℂ}
    (hb : ∀ i, MDiff (B i)) (hi : Injective B)
    {f : ℂ → ℂ} {z : ℍ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = (z : ℂ))
    (hn : ∀ᶠ x in 𝓝[≠] (0 : ℂ), f x ≠ (z : ℂ))
    {G : I → ℂ⟦X⟧} (hG : ∀ i, Represents (fun x => B i (ofComplex (f x))) (G i)) :
    Injective G := by
  have ht : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝[≠] (z : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hn⟩
    rw [← hf0]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha (i : I) : AnalyticOnNhd ℂ (B i ∘ ofComplex) {t : ℂ | 0 < t.im} :=
    fun _ ht => (UpperHalfPlane.mdifferentiable_iff.mp (hb i)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds ht)
  intro i k he
  have hx : ∃ᶠ t in 𝓝[≠] (z : ℂ), (B i ∘ ofComplex) t = (B k ∘ ofComplex) t := by
    apply ht.frequently
    apply Eventually.frequently
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hG i, hG k] with t hi' hk'
    rw [he] at hi'
    exact HasSum.unique hi' hk'
  have heq := (ha i).eqOn_of_preconnected_of_frequently_eq (ha k)
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
    (show (z : ℂ) ∈ {t : ℂ | 0 < t.im} from z.im_pos) hx
  apply hi
  funext w
  simpa using heq (show (w : ℂ) ∈ {t : ℂ | 0 < t.im} from w.im_pos)
theorem simultaneous_split {I : Type*} [Fintype I] (p : ℂ[X][Y])
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Injective B)
    (he : ∀ (z : ℍ) (t : ℂ), p.evalEval (KummerBranches.J z) t = ∏ i, (t - B i z)) (a : ℂ) :
    ∃ G : I → ℂ⟦X⟧, Injective G ∧
      p.map (Polynomial.aeval (PowerSeries.C a +
        PowerSeries.X ^ (if a = 0 then 3 else if a = 1728 then 2 else 1 : ℕ))).toRingHom =
        ∏ i, (Polynomial.X - Polynomial.C (G i)) := by
  let e : ℕ := if a = 0 then 3 else if a = 1728 then 2 else 1
  let T := PowerSeries.C a + PowerSeries.X ^ e
  obtain ⟨z,f,hz,hf,hf0,hfi⟩ := local_inverse a
  have hn : ∀ᶠ x in 𝓝[≠] (0 : ℂ), f x ≠ (z : ℂ) := by
    filter_upwards [hfi.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx'
    intro h
    have h1 : KummerBranches.J (ofComplex (f x)) = a + x ^ e := hx.2
    have h2 : KummerBranches.J (ofComplex (f x)) = a := by simpa [h] using hz
    have h3 := add_left_cancel (h1.symm.trans (h2.trans (add_zero a).symm))
    exact pow_ne_zero e (show x ≠ 0 from hx') h3
  choose G hG using fun i => expansion hf hf0 (hh i)
  have hg : ∀ i, Represents (fun x => B i (ofComplex (f x))) (G i) := hG
  refine ⟨G, germs_separate hh hi hf hf0 hn hg, ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (PowerSeries.C_injective (R := ℂ))).mono ?_
  rintro _ ⟨c,rfl⟩
  change (p.map (Polynomial.aeval T).toRingHom).eval (PowerSeries.C c) =
    (∏ i, (Polynomial.X - Polynomial.C (G i))).eval (PowerSeries.C c)
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hT : Represents (fun x => a + x ^ e) T :=
    (represents_C a).add (represents_X.pow e)
  have hP := hT.bipoly (represents_C c) p
  have hQ := represents_prod Finset.univ
    (fun i x => c - B i (ofComplex (f x))) (fun i => PowerSeries.C c - G i)
    (fun i => (represents_C c).sub (hg i))
  apply hP.unique hQ
  filter_upwards [hfi] with x hx
  change p.evalEval (a + x ^ e) c = _
  rw [← show KummerBranches.J (ofComplex (f x)) = a + x ^ e from hx.2]
  exact he _ _
end Split
section Subfield
open scoped PowerSeries Polynomial Polynomial.Bivariate
variable {K L : Type*} [Field K] [Field L]
private lemma remove_content (p : (K⟦X⟧)[X]) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : (K⟦X⟧)[X]), p = Polynomial.C (PowerSeries.X ^ n) * q ∧
      q.map PowerSeries.constantCoeff ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ i : ℕ, PowerSeries.coeff n (p.coeff i) ≠ 0 := by
    by_contra! h
    apply hp
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    apply PowerSeries.ext
    intro n
    rw [h, map_zero]
  let n := Nat.find hex
  have hd : Polynomial.C (PowerSeries.X ^ n) ∣ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    refine PowerSeries.X_pow_dvd_iff.mpr ?_
    intro k hk
    by_contra h
    exact Nat.find_min hex hk ⟨i,h⟩
  obtain ⟨q,hq⟩ := hd
  refine ⟨n,q,hq,?_⟩
  intro hq0
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  change PowerSeries.coeff n (p.coeff i) ≠ 0 at hi
  have hc := congrArg (fun s : K[X] => s.coeff i) hq0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  apply hi
  rw [hq, Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
variable [IsAlgClosed K] (σ : K →+* L)
private lemma constant_in_subfield (F : L⟦X⟧) (p : (K⟦X⟧)[X]) (hp : p ≠ 0)
    (hF : (p.map (PowerSeries.map σ)).eval F = 0) :
    ∃ c : K, σ c = PowerSeries.constantCoeff F := by
  obtain ⟨n,q,hq,hq0⟩ := remove_content p hp
  rw [hq, Polynomial.map_mul, Polynomial.map_C, map_pow, PowerSeries.map_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hF
  have hz := (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  have he :
      (PowerSeries.constantCoeff (R := L)).comp (PowerSeries.map σ) =
      σ.comp PowerSeries.constantCoeff := by
    apply RingHom.ext
    intro f
    simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  refine (IsAlgClosed.splits _).mem_range_of_isRoot hq0 (i := σ)
    (x := PowerSeries.constantCoeff F) ?_
  rw [Polynomial.IsRoot.def, Polynomial.map_map, ← he, ← Polynomial.map_map,
    Polynomial.eval_map_apply, hz, map_zero]
private lemma coefficients_in_subfield (n : ℕ) (F : L⟦X⟧) (p : (K⟦X⟧)[X]) (hp : p ≠ 0)
    (hF : (p.map (PowerSeries.map σ)).eval F = 0) :
    ∃ c : K, σ c = PowerSeries.coeff n F := by
  induction n generalizing F p with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constant_in_subfield σ F p hp hF
  | succ n ih =>
    obtain ⟨c,hc⟩ := constant_in_subfield σ F p hp hF
    let T : (K⟦X⟧)[X] := Polynomial.C PowerSeries.X * Polynomial.X +
      Polynomial.C (PowerSeries.C c)
    let G := PowerSeries.mk fun i => PowerSeries.coeff (i+1) F
    have hT : p.comp T ≠ 0 := by
      intro h
      have he := ((Polynomial.comp_eq_zero_iff.mp h).resolve_left hp).2
      have hs := congrArg (fun q : (K⟦X⟧)[X] => q.coeff 1) he
      simp only [T, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        if_pos rfl, Polynomial.coeff_C, one_ne_zero, if_false, add_zero] at hs
      exact PowerSeries.X_ne_zero hs
    have hG : ((p.comp T).map (PowerSeries.map σ)).eval G = 0 := by
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      have ht : (T.map (PowerSeries.map σ)).eval G = F := by
        simp only [T, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, PowerSeries.map_X, PowerSeries.map_C, hc,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact (PowerSeries.eq_X_mul_shift_add_const F).symm
      rw [ht]
      exact hF
    simpa only [G, PowerSeries.coeff_mk] using ih G (p.comp T) hT hG
theorem root_descent (F : L⟦X⟧) (p : (K⟦X⟧)[X]) (hp : p ≠ 0)
    (hF : (p.map (PowerSeries.map σ)).eval F = 0) :
    ∃ G : K⟦X⟧, PowerSeries.map σ G = F := by
  choose c hc using fun n => coefficients_in_subfield σ n F p hp hF
  refine ⟨PowerSeries.mk c, ?_⟩
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hc]
theorem split_descent {I : Type*} [Fintype I] (q : (K⟦X⟧)[X])
    (G : I → L⟦X⟧) (hi : Injective G)
    (he : q.map (PowerSeries.map σ) = ∏ i, (Polynomial.X - Polynomial.C (G i))) :
    ∃ H : I → K⟦X⟧, Injective H ∧ (∀ i, PowerSeries.map σ (H i) = G i) ∧
      q = ∏ i, (Polynomial.X - Polynomial.C (H i)) := by
  have hq : q ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at he
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (G i)) he.symm
  have hr (i : I) : (q.map (PowerSeries.map σ)).eval (G i) = 0 := by
    rw [he, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  choose H hH using fun i => root_descent σ (G i) q hq (hr i)
  refine ⟨H,?_,hH,?_⟩
  · intro i j h
    apply hi
    rw [← hH, ← hH, h]
  · apply Polynomial.map_injective (PowerSeries.map σ)
      (PowerSeries.map_injective σ σ.injective)
    rw [he, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hH]
end Subfield
section Geometric
open scoped Classical PowerSeries Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K] [IsAlgClosed K]
private lemma formal_change (σ : K →+* ℂ) (a : K) (e : ℕ) (p : K[X][Y]) :
    (p.map (Polynomial.aeval (PowerSeries.C a + PowerSeries.X ^ e)).toRingHom).map
      (PowerSeries.map σ) =
    (p.map (Polynomial.mapRingHom σ)).map
      (Polynomial.aeval (PowerSeries.C (σ a) + PowerSeries.X ^ e)).toRingHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C, PowerSeries.algebraMap_eq, PowerSeries.map_C]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
      Polynomial.coe_mapRingHom, Polynomial.map_X, map_add, map_pow,
      PowerSeries.map_C, PowerSeries.map_X]
theorem simultaneous_split_over {I : Type*} [Fintype I] (σ : K →+* ℂ)
    (p : K[X][Y]) (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (p.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z)) (a : K) :
    ∃ G : I → K⟦X⟧, Injective G ∧
      p.map (Polynomial.aeval (PowerSeries.C a +
        PowerSeries.X ^ (if a = 0 then 3 else if a = 1728 then 2 else 1 : ℕ))).toRingHom =
        ∏ i, (Polynomial.X - Polynomial.C (G i)) := by
  obtain ⟨G,hG,hq⟩ := simultaneous_split _ B hh hi he (σ a)
  have hz : σ a = 0 ↔ a = 0 := by rw [← map_zero σ, σ.injective.eq_iff]
  have hv : σ a = 1728 ↔ a = 1728 := by
    rw [← show σ 1728 = (1728 : ℂ) by rw [_root_.map_ofNat], σ.injective.eq_iff]
  simp only [hz, hv] at hq
  rw [← formal_change] at hq
  obtain ⟨H,hH,_,hh⟩ := split_descent σ _ G hG hq
  exact ⟨H,hH,hh⟩
end Geometric
end A1Branch
namespace A1Branch
section AuxParameter
open UpperHalfPlane
open scoped Classical Manifold PowerSeries Polynomial Polynomial.Bivariate
variable {K : Type} [Field K]
private lemma centre (a : K) (p : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) p) =
      p.eval a := by
  change PowerSeries.constantCoeff
    (p.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X)) = _
  have h : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K := by
    apply RingHom.ext
    intro x
    exact PowerSeries.constantCoeff_C x
  rw [Polynomial.hom_eval₂, h, map_add, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, add_zero, Polynomial.eval₂_id]
private lemma centre_injective (a : K) :
    Function.Injective (Polynomial.aeval (R := K) (PowerSeries.C a + PowerSeries.X)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra h
  obtain ⟨q,hq,hq0⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h a
  rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    PowerSeries.algebraMap_eq, add_sub_cancel_left] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  apply hq0
  apply Polynomial.dvd_iff_isRoot.mpr
  rw [Polynomial.IsRoot.def, ← centre, hz, map_zero]
private lemma ramified_numerator (N D : K[X])
    (h0 : ∃ (A : K[X]) (c : K), N = Polynomial.C c * A ^ 3)
    (h1728 : ∃ (A : K[X]) (c : K),
      N - Polynomial.C 1728 * D = Polynomial.C c * A ^ 2) (b : K) :
    ∃ (A : K[X]) (c : K), N - Polynomial.C b * D =
      Polynomial.C c * A ^ (if b = 0 then 3 else if b = 1728 then 2 else 1 : ℕ) := by
  by_cases h : b = 0
  · rw [if_pos h, h, map_zero, zero_mul, sub_zero]
    exact h0
  rw [if_neg h]
  by_cases h' : b = 1728
  · rw [if_pos h', h']
    exact h1728
  rw [if_neg h']
  exact ⟨N - Polynomial.C b * D, 1, by rw [map_one, one_mul, pow_one]⟩
variable [IsAlgClosed K] [CharZero K]
private lemma extract_parameter {m : ℕ} (hm : 0 < m) (D G H : K⟦X⟧)
    (c : K) (hd : IsUnit D) (h0 : PowerSeries.constantCoeff H = 0) (hn : H ≠ 0)
    (he : H * D = PowerSeries.C c * G ^ m) :
    ∃ param : K⟦X⟧, PowerSeries.constantCoeff param = 0 ∧ param ≠ 0 ∧ param ^ m = H := by
  have hc : c ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at he
    exact mul_ne_zero hn hd.ne_zero he
  obtain ⟨d,hD⟩ := isUnit_iff_exists_inv.mp hd
  have hu : IsUnit d := isUnit_iff_exists_inv'.mpr ⟨D,hD⟩
  let V := PowerSeries.C c * d
  have hv : IsUnit V := ((isUnit_iff_ne_zero.mpr hc).map PowerSeries.C).mul hu
  have hv0 := (PowerSeries.isUnit_iff_constantCoeff.mp hv).ne_zero
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff V) hm
  have ha0 : a ≠ 0 := by
    intro h
    apply hv0
    rw [← ha, h, zero_pow hm.ne']
  obtain ⟨W,_,hW⟩ := TameParameter.tame_root
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne') : IsUnit (m : K))
    (isUnit_iff_ne_zero.mpr ha0) V ha.symm
  have hy : (W * G) ^ m = H := by
    rw [mul_pow, hW]
    calc
      V * G ^ m = (PowerSeries.C c * G ^ m) * d := by dsimp [V]; ring
      _ = H := by rw [← he, mul_assoc, hD, mul_one]
  refine ⟨W * G,?_,?_,hy⟩
  · exact eq_zero_of_pow_eq_zero
      (show PowerSeries.constantCoeff (W * G) ^ m = 0 by rw [← map_pow, hy, h0])
  · intro h
    apply hn
    rw [← hy, h, zero_pow hm.ne']
private lemma finite_parameter (N D : K[X]) (a : K) (hd : D.eval a ≠ 0)
    (h0 : ∃ (A : K[X]) (c : K), N = Polynomial.C c * A ^ 3)
    (h1728 : ∃ (A : K[X]) (c : K),
      N - Polynomial.C 1728 * D = Polynomial.C c * A ^ 2)
    (hij : ∀ b : K, N ≠ Polynomial.C b * D) :
    ∃ (j : K⟦X⟧) (b : K) (param : K⟦X⟧) (hY : PowerSeries.constantCoeff param = 0),
      param ≠ 0 ∧ j * Polynomial.aeval (PowerSeries.C a + PowerSeries.X) D =
        Polynomial.aeval (PowerSeries.C a + PowerSeries.X) N ∧
      TameParameter.plug hY (PowerSeries.C b +
        PowerSeries.X ^ (if b = 0 then 3 else if b = 1728 then 2 else 1 : ℕ)) = j := by
  let T := PowerSeries.C a + PowerSeries.X
  let E := Polynomial.aeval (R := K) T
  have hd' : IsUnit (E D) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) D))
    rw [centre]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨d,hD⟩ := isUnit_iff_exists_inv'.mp hd'
  let j := E N * d
  have hj : j * E D = E N := by rw [show j = E N * d from rfl, mul_assoc, hD, mul_one]
  let b := PowerSeries.constantCoeff j
  let m : ℕ := if b = 0 then 3 else if b = 1728 then 2 else 1
  have hm : 0 < m := by unfold m; split_ifs <;> decide
  have hec (c : K) : E (Polynomial.C c) = PowerSeries.C c := Polynomial.aeval_C _ _
  have hn : j - PowerSeries.C b ≠ 0 := by
    intro he
    apply hij b
    apply centre_injective a
    change E N = E (Polynomial.C b * D)
    rw [← hj, sub_eq_zero.mp he, map_mul, hec]
  have hz : PowerSeries.constantCoeff (j - PowerSeries.C b) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C]
    exact sub_self _
  obtain ⟨A,c,hA⟩ := ramified_numerator N D h0 h1728 b
  have hp : (j - PowerSeries.C b) * E D = PowerSeries.C c * E A ^ m := by
    rw [sub_mul, hj, ← hec, ← map_mul, ← map_sub, hA, map_mul, map_pow, hec]
  obtain ⟨param,hY,hYn,hYp⟩ := extract_parameter hm (E D) (E A) _ c hd' hz hn hp
  refine ⟨j,b,param,hY,hYn,hj,?_⟩
  change TameParameter.plug hY (PowerSeries.C b + PowerSeries.X ^ m) = j
  rw [map_add, TameParameter.plug_C, map_pow, TameParameter.plug_X, hYp]
  ring
theorem finite_auxiliary {I : Type*} [Fintype I] (σ : K →+* ℂ)
    (p : K[X][Y]) (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (p.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (N D : K[X]) (a : K) (hd : D.eval a ≠ 0)
    (h0 : ∃ (A : K[X]) (c : K), N = Polynomial.C c * A ^ 3)
    (h1728 : ∃ (A : K[X]) (c : K),
      N - Polynomial.C 1728 * D = Polynomial.C c * A ^ 2)
    (hij : ∀ b : K, N ≠ Polynomial.C b * D) :
    ∃ j : K⟦X⟧, j * Polynomial.aeval (PowerSeries.C a + PowerSeries.X) D =
        Polynomial.aeval (PowerSeries.C a + PowerSeries.X) N ∧
      ∃ G : I → K⟦X⟧, Function.Injective G ∧
        p.map (Polynomial.aeval j).toRingHom = ∏ i, (Polynomial.X - Polynomial.C (G i)) := by
  obtain ⟨j,b,param,hY,hYn,hj,hp⟩ := finite_parameter N D a hd h0 h1728 hij
  obtain ⟨G,hG,hq⟩ := simultaneous_split_over σ p B hh hi he b
  refine ⟨j,hj,fun i => TameParameter.plug hY (G i),?_,?_⟩
  · exact (TameParameter.plug_injective hY hYn).comp hG
  have h := congrArg (Polynomial.map (TameParameter.plug hY).toRingHom) hq
  simp only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C] at h
  rw [← hp, Polynomial.aeval_algHom]
  exact h
end AuxParameter
end A1Branch
end
namespace NormalChart
open UpperHalfPlane AuxiliaryEquation
open scoped Manifold Polynomial Polynomial.Bivariate PowerSeries
theorem ordinary_split {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Fintype I]
    (σ : Ω →+* ℂ) (q : Polynomial (Polynomial Ω)) (hq : q.Monic)
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (q.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (N D : Polynomial Ω) (a : Ω) (hd : D.eval a ≠ 0)
    (h0 : ∃ (A : Polynomial Ω) (c : Ω), N = Polynomial.C c * A ^ 3)
    (h1728 : ∃ (A : Polynomial Ω) (c : Ω),
      N - Polynomial.C 1728 * D = Polynomial.C c * A ^ 2)
    (hij : ∀ b : Ω, N ≠ Polynomial.C b * D) :
    ∃ F : I → Ω⟦X⟧, Function.Injective F ∧
      (pull q N D).map (width (m := 1) one_ne_zero a) =
        ∏ i, (Polynomial.X - Polynomial.C (F i)) := by
  obtain ⟨j,hj,F,hF,heq⟩ := A1Branch.finite_auxiliary σ q B hh hi he N D a hd h0 h1728 hij
  let f : Polynomial Ω →ₐ[Ω] Ω⟦X⟧ := Polynomial.aeval (PowerSeries.C a + PowerSeries.X)
  have hw : width (m := 1) one_ne_zero a = f.toRingHom := by
    rw [width_aeval,PowerSeries.expand_one_apply,add_comm]
  have hf : Function.Injective f := by
    have ht := width_inj (m := 1) one_ne_zero a
    rw [hw] at ht
    exact ht
  have hD : f D ≠ 0 := by
    intro hz
    have h := hf (hz.trans (map_zero f).symm)
    exact hd (by rw [h,Polynomial.eval_zero])
  refine ⟨fun i => f D * F i,fun i j e => hF (mul_left_cancel₀ hD e),?_⟩
  rw [hw]
  exact split_chart q hq hb N D f j hj.symm F heq
open Polynomial
theorem ordinary_lambda {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Fintype I]
    (σ : Ω →+* ℂ) (q : Polynomial (Polynomial Ω)) (hq : q.Monic)
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (q.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (a : Ω) (hd : Polynomial.eval a ((X * (X - 1)) ^ 2 : Polynomial Ω) ≠ 0) :
    ∃ F : I → Ω⟦X⟧, Function.Injective F ∧
      (pull q (256 * (X ^ 2 - X + 1) ^ 3 : Polynomial Ω) ((X * (X - 1)) ^ 2 : Polynomial Ω)).map
        (width (m := 1) one_ne_zero a) = ∏ i, (X - C (F i)) := by
  let N : Polynomial Ω := 256 * (X ^ 2 - X + 1) ^ 3
  let D : Polynomial Ω := (X * (X - 1)) ^ 2
  refine ordinary_split σ q hq hb B hh hi he N D a hd ?_ ?_ ?_
  · exact ⟨X ^ 2 - X + 1, 256, by rw [C_ofNat]⟩
  · refine ⟨(2 * X - 1) * (X + 1) * (X - 2), 64, ?_⟩
    dsimp only [N,D]
    rw [C_ofNat, C_ofNat]
    ring
  · intro b h
    have hx := congrArg (eval (0 : Ω)) h
    norm_num [N,D] at hx
theorem ordinary_hesse {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Fintype I]
    (σ : Ω →+* ℂ) (q : Polynomial (Polynomial Ω)) (hq : q.Monic)
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (q.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (a : Ω) (hd : Polynomial.eval a ((X ^ 3 - 1) ^ 3 : Polynomial Ω) ≠ 0) :
    ∃ F : I → Ω⟦X⟧, Function.Injective F ∧
      (pull q (27 * X ^ 3 * (X ^ 3 + 8) ^ 3 : Polynomial Ω) ((X ^ 3 - 1) ^ 3 : Polynomial Ω)).map
        (width (m := 1) one_ne_zero a) = ∏ i, (X - C (F i)) := by
  let N : Polynomial Ω := 27 * X ^ 3 * (X ^ 3 + 8) ^ 3
  let D : Polynomial Ω := (X ^ 3 - 1) ^ 3
  refine ordinary_split σ q hq hb B hh hi he N D a hd ?_ ?_ ?_
  · refine ⟨X * (X ^ 3 + 8), 27, ?_⟩
    dsimp only [N]
    rw [C_ofNat, mul_pow, mul_assoc]
  · refine ⟨X ^ 6 - 20 * X ^ 3 - 8, 27, ?_⟩
    dsimp only [N,D]
    rw [C_ofNat, C_ofNat]
    ring
  · intro b h
    have hx := congrArg (eval (1 : Ω)) h
    norm_num [N,D] at hx
theorem ordinary_hesse_inverse {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Fintype I]
    (σ : Ω →+* ℂ) (q : Polynomial (Polynomial Ω)) (hq : q.Monic)
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (q.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (a : Ω) (hd : Polynomial.eval a ((X * (1 - X ^ 3)) ^ 3 : Polynomial Ω) ≠ 0) :
    ∃ F : I → Ω⟦X⟧, Function.Injective F ∧
      (pull q (27 * (1 + 8 * X ^ 3) ^ 3 : Polynomial Ω) ((X * (1 - X ^ 3)) ^ 3 : Polynomial Ω)).map
        (width (m := 1) one_ne_zero a) = ∏ i, (X - C (F i)) := by
  let N : Polynomial Ω := 27 * (1 + 8 * X ^ 3) ^ 3
  let D : Polynomial Ω := (X * (1 - X ^ 3)) ^ 3
  refine ordinary_split σ q hq hb B hh hi he N D a hd ?_ ?_ ?_
  · exact ⟨1 + 8 * X ^ 3, 27, by rw [C_ofNat]⟩
  · refine ⟨1 - 20 * X ^ 3 - 8 * X ^ 6, 27, ?_⟩
    dsimp only [N,D]
    rw [C_ofNat, C_ofNat]
    ring
  · intro b h
    have hx := congrArg (eval (0 : Ω)) h
    norm_num [N,D] at hx
end NormalChart
noncomputable section
namespace A1Cusps
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R] [IsDomain R]
structure Data (V N : R[X]) (s : Finset R) : Prop where
  vanishes : ∀ a ∈ s, V.eval a = 0
  numerator_unit : ∀ a ∈ s, IsUnit (N.eval a)
  derivative_unit : ∀ a ∈ s, IsUnit (V.derivative.eval a)
  split : ∀ {S : Type} [CommRing S] [IsDomain S] (f : R →+* S) (a : S),
    (V.map f).eval a = 0 ↔ ∃ b ∈ s, f b = a
  separated : ∀ {S : Type} [CommRing S] [IsDomain S] (f : R →+* S),
    Set.InjOn f (↑s : Set R)
theorem lambda (h : IsUnit (2 : R)) :
    ∃ s : Finset R, Data (X * (X - 1)) (256 * (X ^ 2 - X + 1) ^ 3) s := by
  have hu : IsUnit (256 : R) := by
    rw [show (256 : R) = 2 ^ 8 by ring]
    exact h.pow 8
  refine ⟨{0,1},?_,?_,?_,?_,?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa using hu
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [derivative_mul]
  · intro S _ _ f a
    simp [mul_eq_zero, sub_eq_zero] <;> grind
  · intro S _ _ f a ha b hb he
    change a ∈ ({0,1} : Finset R) at ha
    change b ∈ ({0,1} : Finset R) at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
private lemma roots (h : IsUnit (3 : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ s : Finset R, (∀ a : R, a ∈ s ↔ a ^ 3 = 1) ∧
    (∀ {S : Type} [CommRing S] [IsDomain S] (f : R →+* S) (a : S),
      a ^ 3 = 1 ↔ ∃ b ∈ s, f b = a) ∧
    (∀ {S : Type} [CommRing S] [IsDomain S] (f : R →+* S), Set.InjOn f (↑s : Set R)) := by
  let s : Finset R := (Finset.range 3).image fun i => ζ ^ i
  have mem (a : R) : a ∈ s ↔ a ^ 3 = 1 := by
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro ha
      obtain ⟨i,hi,he⟩ := hζ.eq_pow_of_pow_eq_one ha
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩
  have prim {S : Type} [CommRing S] [IsDomain S] (f : R →+* S) :
      IsPrimitiveRoot (f ζ) 3 := by
    have hn : (3 : S) ≠ 0 := by simpa only [_root_.map_ofNat] using (h.map f).ne_zero
    letI : NeZero ((3 : ℕ) : S) := ⟨by simpa using hn⟩
    apply Polynomial.isRoot_cyclotomic_iff.mp
    have hp := (hζ.isRoot_cyclotomic (by decide : 0 < 3)).map (f := f)
    rwa [Polynomial.map_cyclotomic] at hp
  refine ⟨s,mem,?_,?_⟩
  · intro S _ _ f a
    constructor
    · intro ha
      obtain ⟨i,hi,he⟩ := (prim f).eq_pow_of_pow_eq_one ha
      exact ⟨ζ ^ i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,
        (map_pow f ζ i).trans he⟩
    · rintro ⟨b,hb,rfl⟩
      rw [← map_pow,(mem b).mp hb,map_one]
  · intro S _ _ f a ha b hb he
    obtain ⟨i,hi,ei⟩ := hζ.eq_pow_of_pow_eq_one ((mem a).mp ha)
    obtain ⟨j,hj,ej⟩ := hζ.eq_pow_of_pow_eq_one ((mem b).mp hb)
    have hp : f ζ ^ i = f ζ ^ j := by rw [← map_pow, ← map_pow, ei, ej,he]
    rw [← ei, (prim f).pow_inj hi hj hp, ej]
theorem hesse (h : IsUnit (3 : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ s : Finset R, Data (X ^ 3 - 1) (27 * X ^ 3 * (X ^ 3 + 8) ^ 3) s := by
  obtain ⟨s,hs,hsp,hsep⟩ := roots h hζ
  refine ⟨s,?_,?_,?_,?_,hsep⟩
  · intro a ha
    simp [(hs a).mp ha]
  · intro a ha
    have he : eval a (27 * X ^ 3 * (X ^ 3 + 8) ^ 3) = (3 : R) ^ 9 := by
      norm_num [(hs a).mp ha]
    rw [he]
    exact h.pow 9
  · intro a ha
    have he : eval a (derivative (X ^ 3 - 1)) = (3 : R) * a ^ 2 := by
      norm_num [derivative_X_pow]
    rw [he]
    exact h.mul (IsUnit.of_mul_eq_one a (by rw [← pow_succ]; exact (hs a).mp ha))
  · intro S _ _ f a
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_one,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] using hsp f a
theorem hesse_inverse (h : IsUnit (3 : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ s : Finset R, Data (X * (1 - X ^ 3)) (27 * (1 + 8 * X ^ 3) ^ 3) s := by
  obtain ⟨s,hs,hsp,hsep⟩ := roots h hζ
  refine ⟨insert 0 s,?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · simp [(hs a).mp ha]
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have he : eval (0 : R) (27 * (1 + 8 * X ^ 3) ^ 3) = (3 : R) ^ 3 := by norm_num
      rw [he]
      exact h.pow 3
    · have he : eval a (27 * (1 + 8 * X ^ 3) ^ 3) = (3 : R) ^ 9 := by
        norm_num [(hs a).mp ha]
      rw [he]
      exact h.pow 9
  · intro a ha
    have he : eval a (derivative (X * (1 - X ^ 3))) = 1 - 4 * a ^ 3 := by
      norm_num [derivative_mul, derivative_X_pow] <;> ring
    rw [he]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · rw [(hs a).mp ha,show (1 : R) - 4 * 1 = -3 by ring]
      exact h.neg
  · intro S _ _ f a
    simp only [Polynomial.map_mul,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one,
      Polynomial.map_pow,eval_mul,eval_X,eval_sub,eval_pow,eval_one,mul_eq_zero,sub_eq_zero]
    rw [show (1 : S) = a ^ 3 ↔ a ^ 3 = 1 from eq_comm,hsp f a]
    constructor
    · rintro (rfl | ⟨b,hb,he⟩)
      · exact ⟨0,Finset.mem_insert_self _ _,map_zero f⟩
      · exact ⟨b,Finset.mem_insert_of_mem hb,he⟩
    · rintro ⟨b,hb,he⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inl (he.symm.trans (map_zero f))
      · exact Or.inr ⟨b,hb,he⟩
  · intro S _ _ f a ha b hb he
    have hn (x : R) (hx : x ∈ s) : f x ≠ 0 := by
      intro hz
      have hp := (hsp f (f x)).mpr ⟨x,hx,rfl⟩
      rw [hz,zero_pow (by decide : (3 : ℕ) ≠ 0)] at hp
      exact zero_ne_one hp
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact (hn b hb (he.symm.trans (map_zero f))).elim
    · exact (hn a ha (he.trans (map_zero f))).elim
    · exact hsep f ha hb he
end A1Cusps
end
noncomputable section
namespace A1Cusps
open scoped Polynomial Classical
private lemma lift_root {m : ℕ} (hm : m ≠ 0) {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (d u : R) (hu : IsUnit u) (z : K)
    (hz : algebraMap R K d = z ^ m * algebraMap R K u) :
    ∃ c : R, d = c ^ m * u := by
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hi : IsIntegral R (z ^ m) := by
    apply IsIntegrallyClosed.isIntegral_iff.mpr
    refine ⟨d * b,?_⟩
    rw [map_mul,hz,mul_assoc,← map_mul,hb,map_one,mul_one]
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (Nat.pos_of_ne_zero hm) hi
  refine ⟨c,IsFractionRing.injective R K ?_⟩
  rw [map_mul,map_pow,hc,hz]
private lemma eval_base {R Ω : Type} [CommRing R] [CommRing Ω]
    (f : R →+* Ω) (a : R) (P : ℤ[X]) :
    (P.map (Int.castRingHom Ω)).eval (f a) = f ((P.map (Int.castRingHom R)).eval a) := by
  have he : f.comp (Int.castRingHom R) = Int.castRingHom Ω := Subsingleton.elim _ _
  rw [← he, ← Polynomial.map_map, Polynomial.eval_map_apply]
theorem finite_constants (m n : ℕ) (hm : m ≠ 0) (N V : ℤ[X]) (hV : V ≠ 0) :
    ∃ S : Set (AlgebraicClosure ℚ), S.Finite ∧
      ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K], S ⊆ K →
      ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
        [Algebra R K] [IsFractionRing R K], ∀ a : R,
        let N' := N.map (Int.castRingHom R)
        let V' := V.map (Int.castRingHom R)
        V'.eval a = 0 → IsUnit (N'.eval a) →
          ∃ c : R, V'.derivative.eval a ^ n = c ^ m * N'.eval a := by
  let Ω := AlgebraicClosure ℚ
  let p := V.map (Int.castRingHom Ω)
  let d := V.derivative.map (Int.castRingHom Ω)
  let u := N.map (Int.castRingHom Ω)
  have hp : p ≠ 0 := by
    intro hz
    apply hV
    apply Polynomial.map_injective (Int.castRingHom Ω) Int.cast_injective
    rw [Polynomial.map_zero]
    exact hz
  choose r hr using fun x : Ω =>
    IsAlgClosed.exists_pow_nat_eq (d.eval x ^ n / u.eval x) (Nat.pos_of_ne_zero hm)
  refine ⟨r '' (p.roots.toFinset : Set Ω),p.roots.toFinset.finite_toSet.image r,?_⟩
  intro K _ hK R _ _ _ _ _ a N' V' ha hu
  let f : R →+* Ω := K.val.toRingHom.comp (algebraMap R K)
  have hx : f a ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change (V.map (Int.castRingHom Ω)).eval (f a) = 0
    rw [eval_base,show (V.map (Int.castRingHom R)).eval a = 0 from ha,map_zero]
  let z : K := ⟨r (f a),hK ⟨f a,hx,rfl⟩⟩
  have hd : d.eval (f a) = f (V'.derivative.eval a) := by
    dsimp only [d,V']
    rw [Polynomial.derivative_map]
    exact eval_base f a V.derivative
  have hn : u.eval (f a) = f (N'.eval a) := eval_base f a N
  have h := hr (f a)
  rw [hd,hn,← map_pow] at h
  refine lift_root hm _ _ hu z ?_
  apply K.val.injective
  rw [map_mul K.val.toRingHom, map_pow K.val.toRingHom]
  change f (V'.derivative.eval a ^ n) = r (f a) ^ m * f (N'.eval a)
  exact ((eq_div_iff (hu.map f).ne_zero).mp h).symm
end A1Cusps
end
noncomputable section
namespace NormalChart
open KummerComponent Polynomial
def xN (n : ℕ) (o : Bool) (R : Type) [CommRing R] : R[X] :=
  if n = 2 then 256 * (X^2 - X + 1)^3
  else if o then 27 * (1 + 8 * X^3)^3 else 27 * X^3 * (X^3 + 8)^3
def xV (n : ℕ) (o : Bool) (R : Type) [CommRing R] : R[X] :=
  if n = 2 then X * (X - 1)
  else if o then X * (1 - X^3) else X^3 - 1
variable {R K B : Type} [CommRing R] [IsDomain R] [Field K] [Field B] [Algebra K B]
private theorem opposite_nonzero (e : R →+* K) (t : B)
    (hi : Function.Injective (ev e t)) : t ≠ 0 := by
  intro hz
  exact Polynomial.X_ne_zero (hi ((ev_X e t).trans (hz.trans (map_zero (ev e t)).symm)))
private theorem opposite_forms (n : ℕ) (hn : n = 2 ∨ n = 3) (e : R →+* K) (t : B)
    (ht : t ≠ 0) :
    ev e t (num n R) = t ^ (if n = 2 then 6 else 12 : ℕ) * ev e t⁻¹ (xN n true R) ∧
    ev e t (den n R) = t ^ (if n = 2 then 6 else 12 : ℕ) * ev e t⁻¹ (xV n true R ^ n) := by
  rcases hn with rfl | rfl <;>
    constructor <;> simp only [num, den, xN, xV, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, map_mul, map_pow, map_add, map_sub, _root_.map_ofNat] <;>
    norm_num [num,den,xN,xV,ev_X] <;>
    field_simp <;> ring
theorem opposite_gen (n : ℕ) (hn : n = 2 ∨ n = 3) (e : R →+* K) (t d : B)
    (hi : Function.Injective (ev e t))
    (hg : IntermediateField.adjoin K ({t,ev e t (den n R) * d} : Set B) = ⊤) :
    IntermediateField.adjoin K ({t⁻¹,ev e t⁻¹ (xV n true R ^ n) * d} : Set B) = ⊤ := by
  let E := IntermediateField.adjoin K ({t⁻¹,ev e t⁻¹ (xV n true R ^ n) * d} : Set B)
  have hu : t⁻¹ ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have ht : t ∈ E := by simpa using E.inv_mem hu
  have hY : ev e t⁻¹ (xV n true R ^ n) * d ∈ E :=
    IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have he := (opposite_forms n hn e t (opposite_nonzero e t hi)).2
  apply top_le_iff.mp
  rw [← hg, IntermediateField.adjoin_le_iff]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ht
  · obtain rfl := Set.mem_singleton_iff.mp hx
    rw [he,mul_assoc]
    exact E.mul_mem (pow_mem ht (if n = 2 then 6 else 12 : ℕ)) hY
theorem opposite_j (n : ℕ) (hn : n = 2 ∨ n = 3) (e : R →+* K) (t j : B)
    (hi : Function.Injective (ev e t))
    (hj : ev e t (num n R) = j * ev e t (den n R)) :
    ev e t⁻¹ (xN n true R) = j * ev e t⁻¹ (xV n true R ^ n) := by
  have ht := opposite_nonzero e t hi
  obtain ⟨hN,hD⟩ := opposite_forms n hn e t ht
  apply mul_left_cancel₀ (pow_ne_zero (if n = 2 then 6 else 12 : ℕ) ht)
  rw [← hN,hj,hD,mul_left_comm j]
theorem opposite_inj (t : B) (hi : Function.Injective (ev (RingHom.id K) t)) :
    Function.Injective (ev (RingHom.id K) t⁻¹) := by
  have h (b : B) :
      Function.Injective (ev (RingHom.id K) b) ↔ Transcendental K b := by
    rw [transcendental_iff_injective]
    simp only [Function.Injective, ev_apply, Polynomial.map_id]
  exact (h _).mpr fun halg => (h _).mp hi (IsAlgebraic.inv_iff.mp halg)
end NormalChart
namespace NormalChart
open KummerBranches NumberField
open scoped Polynomial Polynomial.Bivariate PowerSeries
theorem local_properties {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K)) [P.IsPrime]
    (hP : P ≠ ⊥) {m : ℕ} [NeZero m] [Fintype (Cusps m)] {ι : K →+* ℂ} {δ ε : ℤ⟦X⟧}
    (C : LocalChart P m ι δ ε) (t : LocalRingAt P)
    (ht : IsLocalRing.maximalIdeal (LocalRingAt P) = Ideal.span {t}) :
    let R := LocalRingAt P
    letI : Algebra R K := C.embedding.toAlgebra
    IsFractionRing R K ∧ IsIntegrallyClosed R⟦X⟧ ∧ Prime t ∧
      (∀ x, C.residue x = 0 ↔ t ∣ x) ∧ (∀ x, C.residue x ≠ 0 → IsUnit x) ∧
      (m : 𝓞 K ⧸ P) ≠ 0 := by
  intro R
  letI : Algebra R K := C.embedding.toAlgebra
  haveI : IsDiscreteValuationRing R := C.dvr
  haveI : IsScalarTower (𝓞 K) R K :=
    IsScalarTower.of_algebraMap_eq (fun a => (C.int_embedding a).symm)
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  letI := Ideal.Quotient.field P
  have hker : RingHom.ker C.residue = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ C.surj)
  refine ⟨IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl R K,
    inferInstance, ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht).prime,
    ?_,?_,?_⟩
  · intro x
    rw [← RingHom.mem_ker,hker,ht,Ideal.mem_span_singleton]
  · intro x hx
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← hker,RingHom.mem_ker]
    exact hx
  · intro hm
    have he := congrArg C.residue C.level_unit
    rw [map_mul,map_natCast,hm,zero_mul,map_one] at he
    exact zero_ne_one he
end NormalChart
end
noncomputable section
namespace NormalChart
open KummerComponent Polynomial
open scoped Classical Polynomial.Bivariate PowerSeries
section Closure
variable {A R K B H k : Type} [Field A] [CommRing R] [IsDomain R] [Field K] [Field B]
    [Algebra K B] [Field H] [Algebra A H] [Field k]
theorem ev_naturality (e : R →+* K) (i : K →+* A) (t : B) (u : H) (γ : B →+* H)
    (hγ : ∀ x, γ (algebraMap K B x) = algebraMap A H (i x)) (ht : γ t = u) (p : R[X]) :
    γ (ev e t p) = ev (RingHom.id A) u (p.map (i.comp e)) := by
  have h : (algebraMap A H).comp i = γ.comp (algebraMap K B) :=
    RingHom.ext fun x => (hγ x).symm
  rw [ev_apply,ev_apply,Polynomial.map_id,map_aeval_eq_aeval_map h,ht,Polynomial.map_map]
def Ready (π : R →+* k) (p : R) (o : Prop) (e : R →+* K) (t : B) : Prop :=
  letI : Algebra R[X] B := (ev e t).toAlgebra
  let L := integralClosure R[X] B
  Module.Finite R[X] L ∧ IsFractionRing L B ∧ Prepared π p o L ∧
    ∃ (_ : Algebra (FractionRing R[X]) B) (_ : IsScalarTower R[X] (FractionRing R[X]) B),
      Module.Finite (FractionRing R[X]) B
theorem glue_ready [IsNoetherianRing R] [IsLocalRing R] (π : R →+* k) (p : R)
    (e : R →+* K) (t : B) (ht : Function.Injective (ev e t))
    (h : Ready π p False e t) (h' : Ready π p True e t⁻¹) :
    good e p t ∧ good e p t⁻¹ := by
  let L := letI : Algebra R[X] B := (ev e t).toAlgebra
           integralClosure R[X] B
  let M := letI : Algebra R[X] B := (ev e t⁻¹).toAlgebra
           integralClosure R[X] B
  let F := FractionRing R[X]
  obtain ⟨fl,il,hl,al,tl,fb⟩ := h
  obtain ⟨fm,im,hm,_⟩ := h'
  haveI : Module.Finite R[X] L := fl
  haveI : Module.Finite R[X] M := fm
  haveI : IsFractionRing L B := il
  haveI : IsFractionRing M B := im
  haveI : IsIntegrallyClosed L := (isIntegrallyClosed_iff_isIntegrallyClosedIn B).mpr inferInstance
  haveI : IsIntegrallyClosed M := (isIntegrallyClosed_iff_isIntegrallyClosedIn B).mpr inferInstance
  letI : Algebra R[X] B := (ev e t).toAlgebra
  letI : Algebra F B := al
  haveI : IsScalarTower R[X] F B := tl
  haveI : Module.Finite F B := fb
  letI : Algebra R B := ((algebraMap K B).comp e).toAlgebra
  haveI : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun c => (ev_C e t c).symm
  haveI : IsScalarTower R F B := IsScalarTower.to₁₃₄ _ R[X] _ _
  have hxy : algebraMap L B (algebraMap R[X] L X) *
      algebraMap M B (algebraMap R[X] M X) = 1 := by
    change ev e t X * ev e t⁻¹ X = 1
    rw [ev_X,ev_X]
    have hn : t ≠ 0 := by
      intro hz
      exact Polynomial.X_ne_zero (ht ((ev_X e t).trans (hz.trans (map_zero _).symm)))
    exact mul_inv_cancel₀ hn
  obtain ⟨el,em⟩ := glue_prepared (L := L) (M := M) (Module.finBasis F B) π p (ev_C e t)
    (ev_C e t⁻¹) (IsScalarTower.algebraMap_apply R[X] F B X) hxy hl hm
  exact ⟨⟨fl,il,el⟩,⟨fm,im,em⟩⟩
end Closure
section Realisation
variable {A H : Type} [Field A] [IsAlgClosed A] [CharZero A] [Field H] [Algebra A H]
    {m : ℕ}
set_option maxHeartbeats 1200000 in
theorem finite_one (hm : m ≠ 0) (o : Prop) (u v : H)
    (hu : Function.Injective (ev (RingHom.id A) u))
    (hg : IntermediateField.adjoin A ({u,v} : Set H) = ⊤) :
    ∃ S : Set A, S.Finite ∧
      ∀ (K : IntermediateField ℚ A) [Algebra.IsIntegral K A], S ⊆ K →
      ∀ (R k : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [IsIntegrallyClosed R⟦X⟧] [Field k] [Algebra R K] [IsFractionRing R K]
        (π : R →+* k), Function.Surjective π → (∀ x, π x ≠ 0 → IsUnit x) →
      ∀ p : R, Prime p → (∀ x, π x = 0 ↔ p ∣ x) → (m : k) ≠ 0 →
      ∀ ζ : R, IsPrimitiveRoot ζ m → IsPrimitiveRoot (π ζ) m →
      ∀ (B : Type) [Field B] [Algebra K B] (t y : B) (γ : B →+* H),
      (∀ x : K, γ (algebraMap K B x) = algebraMap A H (x : A)) →
      γ t = u → γ y = v → Function.Injective (ev (algebraMap R K) t) →
      IntermediateField.adjoin K ({t,y} : Set B) = ⊤ →
      ∀ P : R[X][Y], P.Monic → (P.map (ev (algebraMap R K) t)).eval y = 0 →
      Splitting π (K.val.toRingHom.comp (algebraMap R K)) hm o P →
      Ready π p o (algebraMap R K) t := by
  letI : Algebra A[X] H := (ev (RingHom.id A) u).toAlgebra
  by_cases hv : IsIntegral A[X] v
  case neg =>
    refine ⟨∅,Set.finite_empty,?_⟩
    intro K _ _ R k _ _ _ _ _ _ _ π _ _ p _ _ _ ζ _ _ B _ _ t y γ hγ ht hy _ _ P hP hzero _
    letI : Algebra R[X] B := (ev (algebraMap R K) t).toAlgebra
    let f := Polynomial.mapRingHom (K.val.toRingHom.comp (algebraMap R K))
    have hcomp : (algebraMap A[X] H).comp f = γ.comp (algebraMap R[X] B) :=
      RingHom.ext fun q => (ev_naturality (algebraMap R K) K.val.toRingHom t u γ hγ ht q).symm
    have h : aeval y P = 0 := by rw [← eval_map_algebraMap]; exact hzero
    exfalso
    apply hv
    refine ⟨P.map f,hP.map _,?_⟩
    change aeval v (P.map f) = 0
    rw [← hy,← map_aeval_eq_aeval_map hcomp,h,map_zero]
  let U := FractionRing A[X]
  letI : Algebra U H := (IsFractionRing.lift hu : U →+* H).toAlgebra
  haveI : IsScalarTower A[X] U H := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hu x).symm
  haveI : Module.IsTorsionFree A[X] H := Module.isTorsionFree_iff_algebraMap_injective.mpr hu
  obtain ⟨bg,hbg⟩ := power_basis (RingHom.id A)
    (fun a => ⟨a,1,one_ne_zero,div_one _⟩) u v rfl hg hv
  haveI : Module.Finite U H := bg.finite
  let G := integralClosure A[X] H
  haveI : IsFractionRing G H := IsIntegralClosure.isFractionRing_of_finite_extension A[X] U H G
  haveI : IsDedekindDomain G := IsIntegralClosure.isDedekindDomain A[X] U H G
  haveI : Module.Finite A[X] G := IsIntegralClosure.finite A[X] U H G
  haveI : Module.Free A[X] G := IsIntegralClosure.module_free A[X] U H G
  let w := Module.finBasis A[X] G
  let v₀ : G := ⟨v,hv⟩
  obtain ⟨S,hS,hdesc⟩ := finite_descent u v hg (fun a => (w a).val) (minpoly A[X] v₀)
  refine ⟨S,hS,?_⟩
  intro K _ hK R k _ _ _ _ _ _ _ π hr hπ p hp hker hm' ζ hz hz' B _ _ t y γ hγ ht hy
    hi hgen P hP hzero hs
  obtain ⟨hq,hw⟩ := hdesc K hK
  haveI : CharZero R := ⟨fun a b hab => Nat.cast_injective (R := K)
    (by simpa only [map_natCast] using congrArg (algebraMap R K) hab)⟩
  letI : Algebra R[X] B := (ev (algebraMap R K) t).toAlgebra
  let F := FractionRing R[X]
  letI : Algebra F B := (IsFractionRing.lift hi : F →+* B).toAlgebra
  haveI : IsScalarTower R[X] F B := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  haveI : Module.IsTorsionFree R[X] B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have hf (c : K) : ∃ a b : R, b ≠ 0 ∧ algebraMap R K a / algebraMap R K b = c := by
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R c
    exact ⟨a,b,nonZeroDivisors.ne_zero hb,he⟩
  have hyP : aeval y P = 0 := by rw [← eval_map_algebraMap]; exact hzero
  have hiy : IsIntegral R[X] y := ⟨P,hP,hyP⟩
  obtain ⟨br,hbr⟩ := power_basis (algebraMap R K) hf t y rfl hgen hiy
  haveI : Module.Finite F B := br.finite
  let L := integralClosure R[X] B
  haveI : IsFractionRing L B := IsIntegralClosure.isFractionRing_of_finite_extension R[X] F B L
  haveI : Module.Finite R[X] L := IsIntegralClosure.finite R[X] F B L
  let y₀ : L := ⟨y,hiy⟩
  have he : aeval y₀ P = 0 := by
    apply Subtype.ext
    change L.val (aeval y₀ P) = L.val 0
    rw [← aeval_algHom_apply,map_zero]
    exact hyP
  exact ⟨inferInstance,inferInstance,prepare (K := K) π hr hπ p hp hker hm hm' ζ hz hz' γ
    (ev_naturality (algebraMap R K) K.val.toRingHom t u γ hγ ht)
    br y₀ hbr bg v₀ hbg hy w (hw B γ hγ ⟨t,ht⟩ ⟨y,hy⟩) hq P he o hs,
    inferInstance,inferInstance,inferInstance⟩
end Realisation
end NormalChart
end
noncomputable section
namespace NormalChart
open Polynomial AuxiliaryEquation
open scoped Classical Polynomial.Bivariate PowerSeries
def opposite : Bool → Prop
  | true => True
  | false => False
section Lines
variable {R A : Type} [CommRing R] [CommRing A]
theorem xN_map (n : ℕ) (o : Bool) (i : R →+* A) : (xN n o R).map i = xN n o A := by
  by_cases h : n = 2 <;> cases o <;> simp [xN,h]
theorem xV_map (n : ℕ) (o : Bool) (i : R →+* A) : (xV n o R).map i = xV n o A := by
  by_cases h : n = 2 <;> cases o <;> simp [xV,h]
theorem xN_front (n : ℕ) (R : Type) [CommRing R] : xN n false R = num n R := by
  simp [xN,num]
theorem xD_front (n : ℕ) (hn : n = 2 ∨ n = 3) (R : Type) [CommRing R] :
    xV n false R ^ n = den n R := by
  rcases hn with rfl | rfl <;> rfl
theorem map_pull (i : R →+* A) (q : R[X][Y]) (hq : q.Monic) (N D : R[X]) :
    (pull q N D).map (mapRingHom i) =
      pull (q.map (mapRingHom i)) (N.map i) (D.map i) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  apply Polynomial.ext
  intro a
  simp only [coeff_map,coeff_pull,hq.natDegree_map,coe_mapRingHom,AuxiliaryEquation.hom,
    Polynomial.algebraMap_eq,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C]
theorem finite_leads (m n : ℕ) (hm : m ≠ 0) (o : Bool) :
    ∃ S : Set Ω, S.Finite ∧
      ∀ (K : IntermediateField ℚ Ω) [NumberField K], S ⊆ K →
      ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
        [Algebra R K] [IsFractionRing R K], ∀ a : R,
        (xV n o R).eval a = 0 → IsUnit ((xN n o R).eval a) →
          ∃ c : R, (xV n o R).derivative.eval a ^ n = c ^ m * (xN n o R).eval a := by
  have hv : xV n o ℤ ≠ 0 := by
    intro h
    have e := congrArg (Polynomial.eval (2 : ℤ)) h
    by_cases hn : n = 2 <;> cases o <;> norm_num [xV,hn] at e
  obtain ⟨S,hS,h⟩ := A1Cusps.finite_constants m n hm (xN n o ℤ) (xV n o ℤ) hv
  refine ⟨S,hS,?_⟩
  intro K _ hK R _ _ _ _ _ a
  simpa only [xN_map,xV_map] using h K hK R a
theorem pole_data [IsDomain R] (n : ℕ) (hn : n = 2 ∨ n = 3) (o : Bool)
    (hu : IsUnit (n : R)) (hr : n = 3 → ∃ ξ : R, IsPrimitiveRoot ξ 3) :
    ∃ s : Finset R, A1Cusps.Data (xV n o R) (xN n o R) s ∧ s.Nonempty ∧
      (opposite o → 0 ∈ s) := by
  have h : ∃ s : Finset R, A1Cusps.Data (xV n o R) (xN n o R) s := by
    rcases hn with rfl | rfl
    · exact A1Cusps.lambda (by simpa using hu : IsUnit (2 : R))
    obtain ⟨ξ,hξ⟩ := hr rfl
    cases o
    · exact A1Cusps.hesse (by simpa using hu : IsUnit (3 : R)) hξ
    exact A1Cusps.hesse_inverse (by simpa using hu : IsUnit (3 : R)) hξ
  obtain ⟨s,hs⟩ := h
  have mem (a : R) (ha : (xV n o R).eval a = 0) : a ∈ s := by
    obtain ⟨b,hb,he⟩ := (hs.split (RingHom.id R) a).mp (by rw [Polynomial.map_id,ha])
    exact (show b = a from he) ▸ hb
  refine ⟨s,hs,⟨1,mem 1 ?_⟩,fun ho => mem 0 ?_⟩
  · rcases hn with rfl | rfl <;> cases o <;> simp [xV]
  cases o
  · exact False.elim ho
  rcases hn with rfl | rfl <;> simp [xV]
end Lines
section Ordinary
open UpperHalfPlane
open scoped Manifold
variable {A I : Type} [Field A] [CharZero A] [IsAlgClosed A] [Fintype I]
theorem ordinary_line (n : ℕ) (hn : n = 2 ∨ n = 3) (o : Bool)
    (σ : A →+* ℂ) (q : A[X][Y]) (hq : q.Monic)
    (hb : ∀ i, (q.coeff i).natDegree ≤ q.natDegree-i)
    (B : I → ℍ → ℂ) (hh : ∀ i, MDiff (B i)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      (q.map (Polynomial.mapRingHom σ)).evalEval (KummerBranches.J z) t = ∏ i, (t - B i z))
    (a : A) (hd : (xV n o A).eval a ≠ 0) :
    ∃ F : I → A⟦X⟧, Function.Injective F ∧
      (pull q (xN n o A) (xV n o A ^ n)).map
        (width (m := 1) one_ne_zero a) = ∏ i, (X - C (F i)) := by
  have hnz : (xV n o A ^ n).eval a ≠ 0 := by rw [eval_pow]; exact pow_ne_zero n hd
  rcases hn with rfl | rfl
  · exact ordinary_lambda σ q hq hb B hh hi he a hnz
  cases o
  · exact ordinary_hesse σ q hq hb B hh hi he a hnz
  exact ordinary_hesse_inverse σ q hq hb B hh hi he a hnz
end Ordinary
section Splits
open UpperHalfPlane
open scoped Manifold
variable {R k A I : Type} [CommRing R] [IsDomain R] [Field k] [Field A] [IsAlgClosed A]
    [CharZero A] [Fintype I] {m : ℕ}
theorem split_line (π : R →+* k) (i : R →+* A) (hm : m ≠ 0) (hu : IsUnit (m : R))
    (n : ℕ) (hn : n = 2 ∨ n = 3) (o : Bool)
    (hunit : IsUnit (n : R)) (hroot : n = 3 → ∃ ξ : R, IsPrimitiveRoot ξ 3)
    (hlead : ∀ a : R, (xV n o R).eval a = 0 → IsUnit ((xN n o R).eval a) →
      ∃ c : R, (xV n o R).derivative.eval a ^ n = c ^ m * (xN n o R).eval a)
    (q P : R[X][Y]) (hq : q.Monic) (hP : P.Monic) (hd : P.natDegree = q.natDegree)
    (hr : ∀ j, P.coeff j = (q.coeff j).reflect (q.natDegree-j))
    (hb : ∀ j, (q.coeff j).natDegree ≤ q.natDegree-j)
    (U : R⟦X⟧) (hU : PowerSeries.constantCoeff U = 0) (h1 : PowerSeries.coeff 1 U = 1)
    (F : I → R⟦X⟧) (hp : P.map (aeval (R := R) (PowerSeries.expand m hm U)).toRingHom =
      ∏ j, (X - C (F j))) (hsep : Function.Injective (fun j => PowerSeries.map π (F j)))
    (σ : A →+* ℂ) (B : I → ℍ → ℂ) (hh : ∀ j, MDiff (B j)) (hi : Function.Injective B)
    (he : ∀ (z : ℍ) (t : ℂ),
      ((q.map (mapRingHom i)).map (mapRingHom σ)).evalEval (KummerBranches.J z) t =
        ∏ j, (t - B j z)) :
    Splitting π i hm (opposite o) (pull q (xN n o R) (xV n o R ^ n)) := by
  obtain ⟨s,hs,hs',ho⟩ := pole_data n hn o hunit hroot
  refine ⟨s,hs',ho,hs.separated π,?_,?_⟩
  · intro a ha
    have hv := hs.vanishes a ha
    have hN := hs.numerator_unit a ha
    obtain ⟨c,hc⟩ := hlead a hv hN
    obtain ⟨G,hG,hinj⟩ := cusp_simple hm (by omega : n ≠ 0) hu q P hP hd hr hb
      U hU h1 F hp (xN n o R) (xV n o R) a hv hN (hs.derivative_unit a ha) hc
    exact ⟨I,inferInstance,G,hinj k π hsep,hG⟩
  intro a ha
  have hV : (xV n o A).eval a ≠ 0 := by
    intro hz
    obtain ⟨c,hc,heq⟩ := (hs.split i a).mp (by rw [xV_map,hz])
    exact ha c hc heq
  have hbound (j : ℕ) : ((q.map (mapRingHom i)).coeff j).natDegree ≤
      (q.map (mapRingHom i)).natDegree - j := by
    rw [coeff_map,coe_mapRingHom,hq.natDegree_map]
    exact natDegree_map_le.trans (hb j)
  obtain ⟨G,hG,heq⟩ := ordinary_line n hn o σ _ (hq.map (mapRingHom i)) hbound B hh hi he a hV
  refine ⟨I,inferInstance,G,hG,?_⟩
  rw [map_pull i q hq,xN_map,Polynomial.map_pow,xV_map,heq]
end Splits
section Local
open KummerBranches NumberField Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Manifold
variable {m : ℕ} [NeZero m] [Fintype (Cusps m)] {K : IntermediateField ℚ Ω} [NumberField K]
    {P : Ideal (𝓞 K)} [P.IsPrime] [P.IsMaximal] {δ ε : ℤ⟦X⟧}
theorem chart_splitting (ι : Ω →+* ℂ) (h : Coefficients δ ε)
    (C : LocalChart P m (ι.comp K.val.toRingHom) δ ε)
    (n : ℕ) (hn : n = 2 ∨ n = 3) (o : Bool)
    (hu : IsUnit (n : LocalRingAt P)) (hr : n = 3 → ∃ ξ : LocalRingAt P, IsPrimitiveRoot ξ 3)
    (hlead : ∀ a : LocalRingAt P, (xV n o (LocalRingAt P)).eval a = 0 →
      IsUnit ((xN n o (LocalRingAt P)).eval a) →
      ∃ c : LocalRingAt P, (xV n o (LocalRingAt P)).derivative.eval a ^ n =
        c ^ m * (xN n o (LocalRingAt P)).eval a) :
    letI := Ideal.Quotient.field P
    Splitting C.residue (K.val.toRingHom.comp C.embedding) (NeZero.ne m) (opposite o)
      (pull C.original (xN n o (LocalRingAt P)) (xV n o (LocalRingAt P) ^ n)) := by
  letI := Ideal.Quotient.field P
  let R := LocalRingAt P
  let i := K.val.toRingHom.comp C.embedding
  let U := PowerSeries.map (Int.castRingHom R) (δ * ε)
  have h₀ : PowerSeries.constantCoeff U = 0 := by
    unfold U
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,h.base_leading.1,map_zero]
  have h₁ : PowerSeries.coeff 1 U = 1 := by
    unfold U
    rw [PowerSeries.coeff_map,h.base_leading.2,map_one]
  let B := fun x : Cusps m => fun z : ℍ => D m (x.out⁻¹ • z)
  have hh (x : Cusps m) : MDiff (B x) :=
    (D_holo m).comp (mdifferentiable_smul (g := ((x.out⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) (by simp))
  have he : (mapRingHom ι).comp (mapRingHom i) =
      (mapRingHom (ι.comp K.val.toRingHom)).comp (mapRingHom C.embedding) := by
    apply RingHom.ext
    intro q
    simp only [RingHom.comp_apply,coe_mapRingHom,Polynomial.map_map] <;> rfl
  refine split_line C.residue i (NeZero.ne m) (IsUnit.of_mul_eq_one _ C.level_unit)
    n hn o hu hr hlead C.original C.transformed C.monic C.regular_monic
    (C.regular_degree.trans C.degree.symm) C.reflection C.bound U h₀ h₁
    (sheet (m := m) δ ε C.root C.invLevel) C.splits C.separated ι B hh (D_injective m) ?_
  intro z t
  rw [Polynomial.map_map,he,← Polynomial.map_map]
  exact C.analytic z t
end Local
end NormalChart
end
noncomputable section
namespace NormalChart
open scoped Polynomial Polynomial.Bivariate PowerSeries
open KummerBranches KummerComponent NumberField
set_option maxHeartbeats 1800000 in
theorem finite_models (m : ℕ) [NeZero m] [Fintype (Cusps m)]
    (n : ℕ) (hn : n = 2 ∨ n = 3)
    (H : Type) [Field H] [Algebra Ω H] (u d₀ : H)
    (hu : Function.Injective (ev (RingHom.id Ω) u))
    (hg : IntermediateField.adjoin Ω ({u,ev (RingHom.id Ω) u (den n Ω) * d₀} : Set H) = ⊤) :
    ∃ S : Set Ω, S.Finite ∧
      ∀ (K : IntermediateField ℚ Ω) [NumberField K], S ⊆ K →
      ∀ (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ →
      ∀ (ι : Ω →+* ℂ) (δ ε : ℤ⟦X⟧), Coefficients δ ε →
      ∀ (C : LocalChart P m (ι.comp K.val.toRingHom) δ ε),
      let R := LocalRingAt P
      ∀ (π : R), IsLocalRing.maximalIdeal R = Ideal.span {π} →
      IsUnit (n : R) → (n = 3 → ∃ ξ : R, IsPrimitiveRoot ξ 3) →
      ∀ (B : Type) [Field B] [Algebra K B] (j d t : B) (γ : B →+* H),
      (∀ x : K, γ (algebraMap K B x) = algebraMap Ω H (x : Ω)) →
      γ t = u → γ d = d₀ →
      Function.Injective (ev C.embedding t) → Function.Injective (ev C.embedding t⁻¹) →
      IntermediateField.adjoin K ({t, ev C.embedding t (den n R) * d} : Set B) = ⊤ →
      ev C.embedding t (num n R) = j * ev C.embedding t (den n R) →
      (C.original.map (ev C.embedding j)).eval d = 0 →
      good C.embedding π t ∧ good C.embedding π t⁻¹ := by
  have hm := NeZero.ne m
  have hg' := opposite_gen n hn (RingHom.id Ω) u d₀ hu hg
  obtain ⟨S,hS,f⟩ := finite_one hm (opposite false) u _ hu hg
  obtain ⟨T,hT,g⟩ := finite_one hm (opposite true) u⁻¹ _ (opposite_inj u hu) hg'
  obtain ⟨V,hV,v⟩ := finite_leads m n hm false
  obtain ⟨W,hW,w⟩ := finite_leads m n hm true
  refine ⟨(S ∪ T) ∪ (V ∪ W),(hS.union hT).union (hV.union hW),?_⟩
  intro K _ hK P _ hP ι δ ε h C R π hπ hunit hroot B _ _ j d t γ hγ htu hd hi hi' hgen hj hq
  haveI : IsAlgClosure ℚ Ω := by
    have h : @IsAlgClosure ℚ Ω _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  haveI : Algebra.IsIntegral K Ω :=
    ⟨fun x => IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := ℚ) x)⟩
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  letI := Ideal.Quotient.field P
  letI : Algebra R K := C.embedding.toAlgebra
  haveI : IsDiscreteValuationRing R := C.dvr
  obtain ⟨hf,hiP,hprime,hker,hur,hm'⟩ := local_properties P hP C π hπ
  haveI : IsFractionRing R K := hf
  haveI : IsIntegrallyClosed R⟦X⟧ := hiP
  have hv := v K (fun _ ha => hK (Or.inr (Or.inl ha))) R
  have hw := w K (fun _ ha => hK (Or.inr (Or.inr ha))) R
  have sh := chart_splitting ι h C n hn false hunit hroot hv
  have sh' := chart_splitting ι h C n hn true hunit hroot hw
  rw [xN_front,xD_front n hn] at sh
  have hγy (o : Bool) (x : B) (b : H) (he : γ x = b) :
      γ (ev C.embedding x (xV n o R ^ n) * d) =
        ev (RingHom.id Ω) b (xV n o Ω ^ n) * d₀ := by
    rw [map_mul,hd,ev_naturality C.embedding K.val.toRingHom x b γ hγ he,
      Polynomial.map_pow,xV_map]
  have hy := hγy false t u htu
  rw [xD_front n hn R,xD_front n hn Ω] at hy
  have htu' : γ t⁻¹ = u⁻¹ := by rw [map_inv₀,htu]
  have hy' := hγy true t⁻¹ u⁻¹ htu'
  have hgen' := opposite_gen n hn C.embedding t d hi hgen
  have hj' := opposite_j n hn C.embedding t j hi hj
  apply glue_ready C.residue π C.embedding t hi
  · exact f K (fun _ ha => hK (Or.inl (Or.inl ha))) R (𝓞 K ⧸ P) C.residue C.surj hur
      π hprime hker hm' C.root C.prim C.prim_residue B t _ γ hγ htu hy hi hgen _
      (AuxiliaryEquation.monic_pull C.original C.monic _ _)
      (pulled_root C.embedding j d t C.original C.monic C.bound hq _ _ hj) sh
  · exact g K (fun _ ha => hK (Or.inl (Or.inr ha))) R (𝓞 K ⧸ P) C.residue C.surj hur
      π hprime hker hm' C.root C.prim C.prim_residue B t⁻¹ _ γ hγ htu' hy' hi' hgen' _
      (AuxiliaryEquation.monic_pull C.original C.monic _ _)
      (pulled_root C.embedding j d t⁻¹ C.original C.monic C.bound hq _ _ hj') sh'
end NormalChart
end

noncomputable section

namespace KummerParameter

open KummerComponent KummerVertical TameParameter NormalChart
open scoped PowerSeries Polynomial Polynomial.Bivariate

variable {R S K : Type} [CommRing R] [CommRing S] [Field K] {m n : ℕ}

theorem num_map (n : ℕ) (e : R →+* S) : (num n R).map e = num n S := by
  unfold num
  split <;> simp

theorem den_map (n : ℕ) (e : R →+* S) : (den n R).map e = den n S := by
  unfold den
  split <;> simp

theorem num_degree (n : ℕ) (R : Type) [CommRing R] : (num n R).natDegree ≤ 12 := by
  unfold num
  split <;> compute_degree <;> norm_num

theorem den_degree (n : ℕ) (R : Type) [CommRing R] : (den n R).natDegree ≤ 12 := by
  unfold den
  split <;> compute_degree <;> norm_num

theorem num_unit (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : R)) :
    IsUnit ((num n R).eval 1) := by
  rcases hn with rfl | rfl
  · norm_num [num] at hu ⊢
    rw [show (256 : R) = 2^8 by norm_num]
    exact hu.pow 8
  · norm_num [num] at hu ⊢
    rw [show (19683 : R) = 3^9 by norm_num]
    exact hu.pow 9

theorem den_zero (n : ℕ) (R : Type) [CommRing R] :
    (den n R).eval 1 = 0 := by
  unfold den
  split <;> simp

theorem den_ne (n : ℕ) (R : Type) [CommRing R] [IsDomain R] : den n R ≠ 0 := by
  unfold den
  split
  · have h : (Polynomial.X : R[X]) - 1 ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : R)
    exact pow_ne_zero _ (mul_ne_zero Polynomial.X_ne_zero h)
  · apply pow_ne_zero
    intro h
    have he := congrArg (Polynomial.eval (0 : R)) h
    simpa using he

/-- Use the same distinguished cusp for both auxiliary maps. -/
def input (m : ℕ) (R : Type) [CommRing R] : R⟦X⟧ :=
  PowerSeries.C 1 + PowerSeries.X ^ m

theorem input_map (m : ℕ) (e : R →+* S) : PowerSeries.map e (input m R) = input m S := by
  rw [input,input,map_add,map_pow,PowerSeries.map_X,PowerSeries.map_C,map_one]

theorem input_constant (hm : m ≠ 0) (R : Type) [CommRing R] :
    PowerSeries.constantCoeff (input m R) = 1 := by
  simp [input,hm]

theorem input_nonconstant (hm : m ≠ 0) (R : Type) [CommRing R] [Nontrivial R] :
    input m R ≠ PowerSeries.C (PowerSeries.constantCoeff (input m R)) := by
  intro eq
  have h := congrArg (PowerSeries.coeff m) eq
  simp only [input,map_add,PowerSeries.coeff_C_of_ne_zero hm,
    PowerSeries.coeff_X_pow_self,zero_add] at h
  exact one_ne_zero h

theorem input_injective (hm : m ≠ 0) (R : Type) [CommRing R] [IsDomain R] :
    Function.Injective (Polynomial.aeval (R := R) (input m R)) :=
  nonconstant_parameter (input_nonconstant hm R)

theorem eval_constant (hm : m ≠ 0) (p : R[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval (input m R) p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial,map_mul,map_pow,PowerSeries.algebraMap_eq,
      PowerSeries.constantCoeff_C,input_constant hm,Polynomial.eval_monomial]

theorem eval_map (e : R →+* S) (m : ℕ) (p : R[X]) :
    PowerSeries.map e (Polynomial.aeval (input m R) p) =
      Polynomial.aeval (input m S) (p.map e) := by
  have h : (algebraMap S S⟦X⟧).comp e = (PowerSeries.map e).comp (algebraMap R R⟦X⟧) := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply,PowerSeries.algebraMap_eq,PowerSeries.map_C]
  rw [Polynomial.map_aeval_eq_aeval_map h,input_map]

abbrev integral (R : Type) [CommRing R] (F : ℤ⟦X⟧) :=
  PowerSeries.map (Int.castRingHom R) F

theorem integral_map (e : R →+* S) (F : ℤ⟦X⟧) :
    PowerSeries.map e (integral R F) = integral S F := by
  apply PowerSeries.ext
  intro i
  simp only [integral,PowerSeries.coeff_map,Int.coe_castRingHom,map_intCast]

theorem integral_leading {U : ℤ⟦X⟧} (h : PowerSeries.constantCoeff U = 0 ∧
    PowerSeries.coeff 1 U = 1) (R : Type) [CommRing R] :
    PowerSeries.constantCoeff (integral R U) = 0 ∧ PowerSeries.coeff 1 (integral R U) = 1 :=
  ⟨map_zero_constant _ h.1, by rw [integral,PowerSeries.coeff_map,h.2,map_one]⟩

/-- At the chosen branch, the inverse j-coordinate is the substituted U. -/
structure Parameter (m n : ℕ) (U : ℤ⟦X⟧) (R : Type) [CommRing R] where
  q : R⟦X⟧
  zero : PowerSeries.constantCoeff q = 0
  relation : plug zero (integral R U) * Polynomial.aeval (input m R) (num n R) =
    Polynomial.aeval (input m R) (den n R)

variable {U : ℤ⟦X⟧}

theorem Parameter.make (hm : m ≠ 0) (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : R))
    (h : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1) :
    Nonempty (Parameter m n U R) := by
  let N := Polynomial.aeval (input m R) (num n R)
  let D := Polynomial.aeval (input m R) (den n R)
  have hN : IsUnit N := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by unfold N; rw [eval_constant hm]; exact num_unit hn hu)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv'.mp hN
  have hD : PowerSeries.constantCoeff (D * w) = 0 := by
    unfold D
    rw [map_mul,eval_constant hm,den_zero,zero_mul]
  obtain ⟨q,h₀,he⟩ := reversion (integral R U) (D*w)
    (integral_leading h R).1 (by rw [(integral_leading h R).2]; exact isUnit_one) hD
  exact ⟨⟨q,h₀,by change plug h₀ (integral R U) * N = D; rw [he,mul_assoc,hw,mul_one]⟩⟩

def Parameter.map (P : Parameter m n U R) (e : R →+* S) : Parameter m n U S where
  q := PowerSeries.map e P.q
  zero := map_zero_constant e P.zero
  relation := by
    have he := congrArg (PowerSeries.map e) P.relation
    rw [map_mul,plug_map P.zero e (map_zero_constant e P.zero),
      integral_map,eval_map,eval_map,num_map,den_map] at he
    exact he

theorem Parameter.plug_ne [IsDomain R] (P : Parameter m n U R) (hm : m ≠ 0) :
    plug P.zero (integral R U) ≠ 0 := by
  intro h
  have he := P.relation
  rw [h,zero_mul] at he
  exact (map_ne_zero_iff _ (input_injective hm R)).mpr (den_ne n R) he.symm

theorem Parameter.ne [IsDomain R] (P : Parameter m n U R) (hm : m ≠ 0)
    (h : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1) : P.q ≠ 0 := by
  obtain ⟨f,hf⟩ := PowerSeries.X_dvd_iff.mpr (integral_leading h R).1
  intro eq
  apply P.plug_ne hm
  rw [hf,map_mul,plug_X]
  exact mul_eq_zero_of_left eq _

theorem Parameter.reduced_ne [IsDomain R] [IsDiscreteValuationRing R]
    (P : Parameter m n U R) (hm : m ≠ 0)
    (h : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1) :
    red R P.q ≠ 0 := (P.map (IsLocalRing.residue R)).ne hm h

theorem Parameter.unique [IsDomain R] (P Q : Parameter m n U R)
    (hm : m ≠ 0) (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : R))
    (h : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1) :
    P.q = Q.q := by
  have hN : IsUnit (Polynomial.aeval (input m R) (num n R)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [eval_constant hm]; exact num_unit hn hu)
  have he : plug P.zero (integral R U) = plug Q.zero (integral R U) :=
    mul_right_cancel₀ hN.ne_zero (P.relation.trans Q.relation.symm)
  have h₀ := (integral_leading h R).1
  have h₁ : IsUnit (PowerSeries.coeff 1 (integral R U)) := by
    rw [(integral_leading h R).2]
    exact isUnit_one
  let V := (integral R U).substInvOfIsUnit h₁
  have hv : plug h₀ V = PowerSeries.X := by
    rw [TameParameter.plug_apply]
    exact (integral R U).subst_substInvOfIsUnit_left h₀ h₁
  have hz : PowerSeries.constantCoeff (plug Q.zero (integral R U)) = 0 :=
    (plug_constant Q.zero _).trans h₀
  have he' := (plug_plug h₀ P.zero hz he V).trans (plug_plug h₀ Q.zero hz rfl V).symm
  rw [hv,plug_X,plug_X] at he'
  exact he'

/-- Evaluation of the coordinate under the chosen coefficient embedding. -/
theorem raw_input (e : R →+* K) (m : ℕ) :
    raw e (input m R) = inc K (input m K) :=
  congrArg (inc K) (input_map m e)

theorem at_input (p : K[X]) (m : ℕ) :
    Polynomial.aeval (inc K (input m K)) p =
      inc K (Polynomial.aeval (input m K) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,map_mul,map_pow,
      IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K) a]

theorem parameter_injective (hm : m ≠ 0) (e : R →+* K) (he : Function.Injective e) :
    Function.Injective (ev e (inc K (input m K))) := by
  intro p q h
  haveI : IsDomain R := Function.Injective.isDomain e he
  rw [ev_apply,ev_apply,at_input,at_input] at h
  exact Polynomial.map_injective e he
    (input_injective hm K (IsFractionRing.injective K⟦X⟧ (SeriesField K) h))

def j (K : Type) [Field K] (U D : ℤ⟦X⟧) : Curve K U D :=
  ⟨(inc K (integral K U))⁻¹,IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)⟩

def d (K : Type) [Field K] (U D : ℤ⟦X⟧) : Curve K U D :=
  ⟨inc K (integral K D),IntermediateField.subset_adjoin K _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

theorem curve_generated (K : Type) [Field K] (U D : ℤ⟦X⟧) :
    IntermediateField.adjoin K ({j K U D,d K U D} : Set (Curve K U D)) = ⊤ := by
  apply IntermediateField.map_injective (Curve K U D).val
  rw [IntermediateField.adjoin_map,Set.image_insert_eq,Set.image_singleton,
    ← AlgHom.fieldRange_eq_map,IntermediateField.fieldRange_val] <;> rfl

theorem bieval (p : K[X][Y]) (x y : SeriesField K) :
    p.aevalAeval x y = (p.map (Polynomial.aeval (R := K) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

theorem curve_root (U D : ℤ⟦X⟧) (e : R →+* K) (p : R[X][Y])
    (h : (p.map (Polynomial.mapRingHom e)).aevalAeval (inc K (integral K U))⁻¹
      (inc K (integral K D)) = 0) :
    (p.map (ev e (j K U D))).eval (d K U D) = 0 := by
  let γ := (Curve K U D).val
  have he : γ.toRingHom.comp (ev e (j K U D)) = ev e (γ (j K U D)) :=
    RingHom.ext fun r => by
      change γ (Polynomial.aeval (j K U D) (r.map e)) = Polynomial.aeval (γ (j K U D)) (r.map e)
      rw [Polynomial.aeval_algHom_apply]
  apply γ.injective
  change γ.toRingHom _ = γ.toRingHom 0
  rw [map_zero,← Polynomial.eval_map_apply,Polynomial.map_map,he]
  rw [bieval,Polynomial.map_map] at h
  exact h

variable [IsDomain R]

def Parameter.embed (P : Parameter m n U K) (hm : m ≠ 0)
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (D : ℤ⟦X⟧) : Curve K U D →ₐ[K] SeriesField K :=
  { (changeParameter P.zero (P.ne hm hU)).comp (Curve K U D).val.toRingHom with
    commutes' := fun c => changeParameter_constant P.zero (P.ne hm hU) c }

theorem Parameter.embed_j (P : Parameter m n U K) (hm : m ≠ 0)
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (D : ℤ⟦X⟧) :
    P.embed hm hU D (j K U D) = (inc K (plug P.zero (integral K U)))⁻¹ := by
  change changeParameter P.zero (P.ne hm hU) ((inc K (integral K U))⁻¹) = _
  rw [map_inv₀,changeParameter_apply]

theorem Parameter.embed_d (P : Parameter m n U K) (hm : m ≠ 0)
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (D : ℤ⟦X⟧) :
    P.embed hm hU D (d K U D) = inc K (plug P.zero (integral K D)) :=
  changeParameter_apply P.zero (P.ne hm hU) _

theorem Parameter.rational_map (P : Parameter m n U K) (hm : m ≠ 0)
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (D : ℤ⟦X⟧) (e : R →+* K) :
    ev e (inc K (input m K)) (num n R) =
      P.embed hm hU D (j K U D) * ev e (inc K (input m K)) (den n R) := by
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective K⟦X⟧ (SeriesField K))).mpr
    (P.plug_ne hm)
  rw [ev_apply,ev_apply,num_map,den_map,at_input,at_input,P.embed_j,← P.relation,
    map_mul,inv_mul_cancel_left₀ hn]

theorem Parameter.model (P : Parameter m n U K) (hm : m ≠ 0)
    (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : R))
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (D : ℤ⟦X⟧) (e : R →+* K) (he : Function.Injective e) :
    let A := Curve K U D
    ∃ (B : Type) (_ : Field B) (_ : Algebra K B) (_ : Algebra A B)
      (_ : IsScalarTower K A B) (γ : B →ₐ[K] SeriesField K) (t : B),
      (∀ a : A, γ (algebraMap A B a) = P.embed hm hU D a) ∧
      γ t = inc K (input m K) ∧ FiniteDimensional A B ∧ Module.finrank A B ≤ 12 ∧
      IntermediateField.adjoin A ({t} : Set B) = ⊤ ∧
      IntermediateField.adjoin K
        ({t,ev e t (den n R) * algebraMap A B (d K U D)} : Set B) = ⊤ ∧
      Function.Injective (ev e t) ∧ ev e t (den n R) ≠ 0 ∧
      ev e t (num n R) = algebraMap A B (j K U D) * ev e t (den n R) := by
  intro A
  obtain ⟨B,hB,hK,hA,hs,γ,t,y,hγ,ht,hfin,hdeg,hg,hg',hι,hd,hj,hy⟩ :=
    component e he (j K U D) (d K U D) (curve_generated K U D)
      (num n R) (den n R)
      (num_degree n R) (den_degree n R) (num_unit hn hu).ne_zero (den_zero n R)
      (P.embed hm hU D) (inc K (input m K)) (parameter_injective hm e he)
      (P.rational_map hm hU D e)
  subst y
  exact ⟨B,hB,hK,hA,hs,γ,t,hγ,ht,hfin,hdeg,hg,hg',hι,hd,hj⟩

end KummerParameter

end

noncomputable section

namespace KummerTransition

open KummerComponent KummerParameter KummerVertical NormalChart TameParameter
open scoped Polynomial Polynomial.Bivariate PowerSeries

variable {K L B H : Type} [Field K] [Field L] [Field B] [Field H]
    [Algebra K B] [Algebra L H]

def liftSeries (e : K →+* L) : SeriesField K →+* SeriesField L :=
  IsFractionRing.map (PowerSeries.map_injective e e.injective)

theorem liftSeries_inc (e : K →+* L) (F : K⟦X⟧) :
    liftSeries e (inc K F) = inc L (PowerSeries.map e F) := by
  unfold liftSeries IsFractionRing.map inc
  rw [IsLocalization.map_eq]

theorem liftSeries_constant (e : K →+* L) (r : K) :
    liftSeries e (algebraMap K (SeriesField K) r) =
      algebraMap L (SeriesField L) (e r) := by
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (SeriesField K),
    IsScalarTower.algebraMap_apply L L⟦X⟧ (SeriesField L)]
  change liftSeries e (inc K (PowerSeries.C r)) = inc L (PowerSeries.C (e r))
  rw [liftSeries_inc, PowerSeries.map_C]

/-- Descend a coefficient-extension map to the chosen geometric component
using generation in the arithmetic source. -/
theorem factor {S : Type} [Field S] (e : K →+* L)
    (φ : B →+* S) (χ : H →+* S) (t y : B) (u v : H)
    (hg : IntermediateField.adjoin K ({t,y} : Set B) = ⊤)
    (hc : ∀ c : K, φ (algebraMap K B c) = χ (algebraMap L H (e c)))
    (ht : φ t = χ u) (hy : φ y = χ v) :
    ∃ ρ : B →+* H, ∀ b, χ (ρ b) = φ b := by
  have image (b : B) : ∃ h : H, χ h = φ b := by
    have hb : b ∈ IntermediateField.adjoin K ({t,y} : Set B) := by simp [hg]
    induction hb using IntermediateField.adjoin_induction with
    | mem b h =>
      change b = t ∨ b = y at h
      rcases h with rfl | rfl
      · exact ⟨u,ht.symm⟩
      · exact ⟨v,hy.symm⟩
    | algebraMap c => exact ⟨_,(hc c).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy'⟩ := hb
      exact ⟨x+y,by rw [map_add,hx,hy',map_add]⟩
    | inv a _ ha =>
      obtain ⟨x,hx⟩ := ha
      exact ⟨x⁻¹,by rw [map_inv₀,hx,map_inv₀]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy'⟩ := hb
      exact ⟨x*y,by rw [map_mul,hx,hy',map_mul]⟩
  choose r hr using image
  let ρ : B →+* H :=
    { toFun := r
      map_zero' := χ.injective (by rw [hr,map_zero,map_zero])
      map_one' := χ.injective (by rw [hr,map_one,map_one])
      map_add' := fun a b => χ.injective (by rw [hr,map_add,map_add,hr,hr])
      map_mul' := fun a b => χ.injective (by rw [hr,map_mul,map_mul,hr,hr]) }
  exact ⟨ρ,hr⟩

variable {m n : ℕ} {U : ℤ⟦X⟧} {R : Type} [CommRing R] [IsDomain R]

set_option maxHeartbeats 800000 in
theorem compatible_substitution (hm : m ≠ 0)
    (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : L))
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (e : K →+* L) (P : Parameter m n U K) (Q : Parameter m n U L) (D : ℤ⟦X⟧) :
    PowerSeries.map e (plug P.zero (integral K D)) = plug Q.zero (integral L D) := by
  have h : P.map e = Q := by
    have hh := (P.map e).unique Q hm hn hu hU
    generalize P.map e = T at hh ⊢
    cases T with
    | mk t ht _ =>
      cases Q with
      | mk q hq _ =>
        change t = q at hh
        subst q
        rfl
  subst Q
  rw [plug_map P.zero e (map_zero_constant e P.zero),integral_map] <;> rfl

/-- Uniqueness of the formal parameter makes the arithmetic and geometric
components agree over any enlargement of the constant field. -/
theorem compare (hm : m ≠ 0) (hn : n = 2 ∨ n = 3) (hu : IsUnit (n : L))
    (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (e : K →+* L) (a : R →+* K) (D : ℤ⟦X⟧)
    (P : Parameter m n U K) (Q : Parameter m n U L)
    (γ : B →ₐ[K] SeriesField K) (μ : H →ₐ[L] SeriesField L)
    (t d : B) (u d₀ : H)
    (hg : IntermediateField.adjoin K ({t,ev a t (den n R) * d} : Set B) = ⊤)
    (ht : γ t = inc K (input m K)) (hu' : μ u = inc L (input m L))
    (hd : γ d = inc K (plug P.zero (integral K D)))
    (hd₀ : μ d₀ = inc L (plug Q.zero (integral L D))) :
    ∃ ρ : B →+* H, (∀ c : K, ρ (algebraMap K B c) = algebraMap L H (e c)) ∧
      ρ t = u ∧ ρ d = d₀ := by
  let φ := (liftSeries e).comp γ.toRingHom
  have hc (c : K) : φ (algebraMap K B c) = μ (algebraMap L H (e c)) := by
    change liftSeries e (γ (algebraMap K B c)) = _
    rw [γ.commutes,liftSeries_constant,μ.commutes]
  have hx : φ t = μ u := by
    change liftSeries e (γ t) = _
    rw [ht,hu',liftSeries_inc,input_map]
  have hz : φ d = μ d₀ := by
    change liftSeries e (γ d) = _
    rw [hd,hd₀,liftSeries_inc,compatible_substitution hm hn hu hU e P Q D]
  have hy : φ (ev a t (den n R) * d) = μ (ev (RingHom.id L) u (den n L) * d₀) := by
    by_cases h₂ : n = 2
    · simp only [den,if_pos h₂,map_mul,map_sub,map_one,map_pow,ev_X,hx,hz]
    · simp only [den,if_neg h₂,map_mul,map_sub,map_one,map_pow,ev_X,hx,hz]
  obtain ⟨ρ,hρ⟩ := factor e φ μ.toRingHom _ _ u (ev (RingHom.id L) u (den n L) * d₀)
    hg hc hx hy
  exact ⟨ρ,fun c => μ.injective ((hρ _).trans (hc c)), μ.injective ((hρ _).trans hx),
    μ.injective ((hρ _).trans hz)⟩

end KummerTransition

end

noncomputable section

namespace KummerOrientation

open KummerComponent NormalChart
open scoped Polynomial Polynomial.Bivariate

variable {R K B : Type} [CommRing R] [IsDomain R] [Field K] [Field B] [Algebra K B]

theorem orientation_injective (e : R →+* K) (t : B)
    (h : Function.Injective (ev e t)) : Function.Injective (ev e t⁻¹) := by
  letI : Algebra R B := ((algebraMap K B).comp e).toAlgebra
  rw [ev_agrees e rfl] at h ⊢
  have ht : Transcendental R t := transcendental_iff_injective.mpr h
  apply transcendental_iff_injective.mp
  intro h'
  exact ht (IsAlgebraic.inv_iff.mp h')

theorem orientation_nonzero (e : R →+* K) (t : B)
    (h : Function.Injective (ev e t)) : t ≠ 0 := by
  rw [← ev_X e t]
  exact (map_ne_zero_iff _ h).mpr Polynomial.X_ne_zero

/-- Both finite normalisations have the same arithmetic fraction field. -/
theorem normalisation (e : R →+* K) (x : B)
    (hi : Function.Injective (ev e x)) (π : R) (hg' : good e π x) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R[X] L) (_ : Algebra L B),
      IsDomain L ∧ IsIntegrallyClosed L ∧ IsFractionRing L B ∧ Module.Finite R[X] L ∧
      Function.Injective (algebraMap R[X] L) ∧
      IsDedekindDomain (L ⧸ Ideal.span {algebraMap R[X] L (Polynomial.C π)}) ∧
      ∀ p, algebraMap L B (algebraMap R[X] L p) = ev e x p := by
  letI : Algebra R[X] B := (ev e x).toAlgebra
  let L := integralClosure R[X] B
  obtain ⟨hfinite,hfrac,hspecial⟩ := hg'
  haveI : IsFractionRing L B := hfrac
  have hc : IsIntegrallyClosed L :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn B).mpr inferInstance
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,hc,inferInstance,hfinite,
    fun _ _ h => hi (congrArg (algebraMap L B) h),hspecial,fun _ => rfl⟩

end KummerOrientation

end

noncomputable section

namespace KummerVerticalArithmetic

section ChartLocalisation

open IsLocalRing
open scoped nonZeroDivisors

theorem at_prime_fraction {L : Type} [CommRing L] [IsDomain L]
    (P : Ideal L) [P.IsPrime] (B : Type) [Field B] [Algebra L B] [IsFractionRing L B] :
    let D := Localization.AtPrime P
    ∃ (_ : Algebra D B) (_ : IsScalarTower L D B), IsFractionRing D B := by
  let D := Localization.AtPrime P
  letI : Algebra D B := IsLocalization.localizationAlgebraOfSubmonoidLe D B
    P.primeCompl L⁰ P.primeCompl_le_nonZeroDivisors
  haveI : IsScalarTower L D B := IsLocalization.localization_isScalarTower_of_submonoid_le
    D B P.primeCompl L⁰ P.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance,inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl D B⟩

theorem chart_local {L : Type} [CommRing L] [IsDomain L] [IsNoetherianRing L]
    (P : Ideal L) [P.IsPrime] (p : L) (hP : P = Ideal.span {p}) (hp : p ≠ 0) :
    let D := Localization.AtPrime P
    maximalIdeal D = Ideal.span {algebraMap L D p} ∧ IsDiscreteValuationRing D := by
  let D := Localization.AtPrime P
  have hm : maximalIdeal D = Ideal.span {algebraMap L D p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    exact (congrArg (Ideal.map (algebraMap L D)) hP).trans (by
      rw [Ideal.map_span,Set.image_singleton])
  have hpr : (maximalIdeal D).IsPrincipal := ⟨_,hm⟩
  haveI : IsPrincipalIdealRing D :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain D).out 0 4).mpr hpr
  refine ⟨hm,{ not_a_field' := ?_ }⟩
  rw [hm, Ne, Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff _ (IsLocalization.injective D P.primeCompl_le_nonZeroDivisors)).mpr hp

end ChartLocalisation

open KummerComponent KummerParameter KummerVertical NumberField IsLocalRing
open scoped PowerSeries Polynomial

/-- Clear the denominator of the unit congruence in the vertical local ring. -/
theorem clear_residue {L B : Type} [CommRing L] [IsDomain L] [Field B] [Algebra L B]
    (p : L) (P : Ideal L) [P.IsPrime] (hP : P = Ideal.span {p})
    [Algebra (Localization.AtPrime P) B] [IsScalarTower L (Localization.AtPrime P) B]
    (h : maximalIdeal (Localization.AtPrime P) =
      Ideal.span {algebraMap L (Localization.AtPrime P) p})
    (u : Localization.AtPrime P) (hu : residue _ u = 1) :
    ∃ (b d : L), ¬ (p ∣ b) ∧
      algebraMap L B b * (algebraMap (Localization.AtPrime P) B u - 1) =
        algebraMap L B (p * d) := by
  let T := Localization.AtPrime P
  have hm : u - 1 ∈ maximalIdeal T :=
    (residue_eq_zero_iff _).mp (by rw [map_sub,hu,map_one,sub_self])
  rw [h,Ideal.mem_span_singleton] at hm
  obtain ⟨z,hz⟩ := hm
  obtain ⟨⟨d,b⟩,hb⟩ := IsLocalization.surj P.primeCompl z
  change z * algebraMap L T b.val = algebraMap L T d at hb
  have hn : ¬ (p ∣ b.val) := fun hdiv => b.property
    ((congrArg (fun I : Ideal L => b.val ∈ I) hP).mpr (Ideal.mem_span_singleton.mpr hdiv))
  have he : algebraMap L T b * (u-1) = algebraMap L T (p*d) := by
    rw [hz,mul_left_comm,mul_comm _ z,hb,map_mul]
  refine ⟨b,d,hn,?_⟩
  have he' := congrArg (algebraMap T B) he
  rw [map_mul,map_sub,map_one,← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at he'
  exact he'

variable {K : Type} [Field K] [NumberField K] {m n : ℕ}

set_option maxHeartbeats 1800000 in
/-- On the actual arithmetic model, obtain a residue-one representative
with an explicit numerator and denominator in its first normal chart. -/
theorem denominator (Q : Ideal (𝓞 K)) [Q.IsPrime] [IsDiscreteValuationRing (Local K Q)]
    (e : Local K Q →+* K) (he : Function.Injective e)
    (hι : ∀ a : 𝓞 K, e (algebraMap (𝓞 K) (Local K Q) a) = a)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K))
    (U D : ℤ⟦X⟧) (F G : Curve K U D)
    (hF : F ≠ 0) (hG : G.val = extend σ.toRingHom F.val)
    {B L : Type} [Field B] [Algebra K B] [Algebra (Curve K U D) B]
    [IsScalarTower K (Curve K U D) B] [CommRing L] [IsDomain L]
    [Algebra (Local K Q)[X] L] [Module.Finite (Local K Q)[X] L]
    [Algebra L B] [IsFractionRing L B]
    (π : Local K Q) (hπ : maximalIdeal (Local K Q) = Ideal.span {π})
    (hj : Function.Injective (algebraMap (Local K Q)[X] L))
    (hD : IsDedekindDomain (L ⧸ Ideal.span {algebraMap (Local K Q)[X] L (Polynomial.C π)}))
    (hm : m ≠ 0) (hU : PowerSeries.constantCoeff U = 0 ∧ PowerSeries.coeff 1 U = 1)
    (q : Parameter m n U (Local K Q)) (γ : B →ₐ[K] SeriesField K) (t : B)
    (hγ : ∀ a, γ (algebraMap (Curve K U D) B a) = (q.map e).embed hm hU D a)
    (ht : γ t = inc K (input m K))
    (hg : IntermediateField.adjoin (Curve K U D) ({t} : Set B) = ⊤)
    (hL : ∀ p, algebraMap L B (algebraMap (Local K Q)[X] L p) = ev e t p) :
    let A := Curve K U D
    let p := algebraMap (Local K Q)[X] L (Polynomial.C π)
    ∃ (c : K) (b d : L), c ≠ 0 ∧ ¬ (p ∣ b) ∧
      algebraMap L B b * (algebraMap A B (algebraMap K A c) * algebraMap A B (G/F) - 1) =
        algebraMap L B (p * d) := by
  intro A p
  let R := Local K Q
  let P := Ideal.span {p}
  haveI : IsNoetherianRing L := IsNoetherianRing.of_finite R[X] L
  haveI : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp
    (show IsDomain (L ⧸ P) from hD.toIsDomain)
  have hp : p ≠ 0 := by
    have hn : π ≠ 0 := by
      intro h
      exact IsDiscreteValuationRing.not_a_field R
        (hπ.trans (Ideal.span_singleton_eq_bot.mpr h))
    exact (map_ne_zero_iff _ hj).mpr ((map_ne_zero_iff _ Polynomial.C_injective).mpr hn)
  let T := Localization.AtPrime P
  obtain ⟨hT,hdr⟩ := chart_local P p rfl hp
  obtain ⟨hTB,hLTB,hfrac⟩ := at_prime_fraction P B
  have hc : compatible R K A B L e := by
    intro r
    rw [hL,ev_C,← IsScalarTower.algebraMap_apply]
  have hx : coordinate R L B = t := (hL _).trans (ev_X e t)
  have hg' : IntermediateField.adjoin A ({coordinate R L B} : Set B) = ⊤ := by
    rw [hx]
    exact hg
  have hx' : γ (coordinate R L B) = raw e (input m R) := by
    rw [hx,ht,raw_input]
  have hn : red R (input m R) ≠ PowerSeries.C (PowerSeries.constantCoeff
      (red R (input m R))) := by
    rw [red,input_map]
    exact input_nonconstant hm _
  obtain ⟨c,hc',u,hu,hu'⟩ := vertical_unit Q e he hι σ hσ U D F G hF hG
    q.q q.zero (q.reduced_ne hm hU) γ.toRingHom hγ hc hg' (input m R) hx' hn
    P π hπ rfl (RingHom.id T) (algebraMap T B) (RingHom.id B) (fun _ => rfl)
  have he : algebraMap T B u =
      algebraMap A B (algebraMap K A c) * algebraMap A B (G/F) :=
    hu.trans (map_mul (algebraMap A B) _ _)
  obtain ⟨b,d,hb,hd⟩ := clear_residue (B := B) p P rfl hT u hu'
  rw [he] at hd
  exact ⟨c,b,d,hc',hb,hd⟩

end KummerVerticalArithmetic

end

namespace KummerTower

open Polynomial IntermediateField

private lemma small (n : ℕ) (hp : 0 < n) (hb : n ≤ 4) : n ∣ 12 := by
  interval_cases n <;> decide

variable {A B : Type*} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B]

private lemma simple (t : B) (P : A[X]) (h : aeval t P = 0)
    (hp : 0 < P.natDegree) (hb : P.natDegree ≤ 4) :
    Module.finrank A (IntermediateField.adjoin A ({t} : Set B)) ∣ 12 := by
  apply small _ Module.finrank_pos
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite A t)]
  have hn : P ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hp
    exact Nat.lt_irrefl 0 hp
  exact (natDegree_le_of_dvd (minpoly.dvd A t h) hn).trans hb

private lemma top_degree (t : B) (hg : IntermediateField.adjoin A ({t} : Set B) = ⊤)
    (P : A[X]) (h : aeval t P = 0) (hp : 0 < P.natDegree) (hb : P.natDegree ≤ 4) :
    Module.finrank A B ∣ 12 := by
  have hd := simple t P h hp hb
  rwa [hg,IntermediateField.finrank_top'] at hd

variable [CharZero A]

set_option maxHeartbeats 780000 in
/-- The Legendre chart factors through u = t(t−1) with degrees at most
three and two. The Hesse chart factors through u = t³ with degrees at
most four and three. These bounds work on every connected component. -/
theorem divides (j : A) (t : B) (hg : IntermediateField.adjoin A ({t} : Set B) = ⊤)
    (hj : 256 * (t^2 - t + 1)^3 = algebraMap A B j * (t * (t-1))^2 ∨
      27 * t^3 * (t^3 + 8)^3 = algebraMap A B j * (t^3 - 1)^3) :
    Module.finrank A B ∣ 144 := by
  rcases hj with h|h
  · let u := t * (t-1)
    let E := IntermediateField.adjoin A ({u} : Set B)
    let P : A[X] := 256 * (X + 1)^3 - C j * X^2
    have hp : P.natDegree = 3 := by unfold P; compute_degree! <;> norm_num
    have hP : aeval u P = 0 := by
      simp only [P,_root_.map_sub,_root_.map_mul,_root_.map_pow,_root_.map_add,_root_.map_one,aeval_X,aeval_C,
        _root_.map_ofNat,sub_eq_zero]
      unfold u
      rw [show t*(t-1) = t^2-t by ring] at h ⊢
      exact h
    have he : Module.finrank A E ∣ 12 := simple u P hP (by omega) (by omega)
    let z : E := ⟨u,IntermediateField.mem_adjoin_simple_self A u⟩
    let Q : E[X] := X*(X-1) - C z
    have hq : Q.natDegree = 2 := by unfold Q; compute_degree! <;> norm_num
    have hQ : aeval t Q = 0 := by
      simp only [Q,_root_.map_sub,_root_.map_mul,_root_.map_one,aeval_X,aeval_C,sub_eq_zero]
      <;> rfl
    have he' : Module.finrank E B ∣ 12 :=
      top_degree t (IntermediateField.adjoin_eq_top_of_adjoin_eq_top A hg) Q hQ (by omega) (by omega)
    rw [← Module.finrank_mul_finrank A E B]
    exact Nat.mul_dvd_mul he he'
  · let u := t^3
    let E := IntermediateField.adjoin A ({u} : Set B)
    let P : A[X] := 27 * X * (X + 8)^3 - C j * (X-1)^3
    have hp : P.natDegree = 4 := by unfold P; compute_degree! <;> norm_num
    have hP : aeval u P = 0 := by
      simp only [P,_root_.map_sub,_root_.map_mul,_root_.map_pow,_root_.map_add,_root_.map_one,aeval_X,aeval_C,
        _root_.map_ofNat,sub_eq_zero]
      exact h
    have he : Module.finrank A E ∣ 12 := simple u P hP (by omega) (by omega)
    let z : E := ⟨u,IntermediateField.mem_adjoin_simple_self A u⟩
    let Q : E[X] := X^3 - C z
    have hq : Q.natDegree = 3 := by unfold Q; compute_degree! <;> norm_num
    have hQ : aeval t Q = 0 := by
      simp only [Q,_root_.map_sub,_root_.map_pow,aeval_X,aeval_C,sub_eq_zero]
      <;> rfl
    have he' : Module.finrank E B ∣ 12 :=
      top_degree t (IntermediateField.adjoin_eq_top_of_adjoin_eq_top A hg) Q hQ (by omega) (by omega)
    rw [← Module.finrank_mul_finrank A E B]
    exact Nat.mul_dvd_mul he he'

end KummerTower

noncomputable section

namespace KummerModels

open KummerComponent KummerParameter KummerVertical NormalChart NumberField IsLocalRing
open scoped PowerSeries Polynomial Polynomial.Bivariate

variable {m n : ℕ} [NeZero m] [Fintype (KummerBranches.Cusps m)] {δ ε : ℤ⟦X⟧}

/-- Uniform non-singularity for the particular formal component picked out
at the cusp, including its opposite chart. -/
def Uniform (m n : ℕ) [NeZero m] [Fintype (KummerBranches.Cusps m)]
    (ι : Ω →+* ℂ) (δ ε : ℤ⟦X⟧) (S : Set Ω) : Prop :=
  ∀ (K : IntermediateField ℚ Ω) [NumberField K], S ⊆ K →
  ∀ (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ →
  ∀ C : KummerBranches.LocalChart P m (ι.comp K.val.toRingHom) δ ε,
  let R := Local K P
  ∀ (π : R), maximalIdeal R = Ideal.span {π} →
    IsUnit (n : R) → (n = 3 → ∃ ξ : R, IsPrimitiveRoot ξ 3) →
  ∀ (B : Type) [Field B] [Algebra K B] (j d t : B)
    (q : Parameter m n (δ * ε) K) (γ : B →ₐ[K] SeriesField K),
    γ t = inc K (input m K) →
    γ d = inc K (TameParameter.plug q.zero (integral K C.series)) →
    Function.Injective (ev C.embedding t) → Function.Injective (ev C.embedding t⁻¹) →
    IntermediateField.adjoin K ({t,ev C.embedding t (den n R) * d} : Set B) = ⊤ →
    ev C.embedding t (num n R) = j * ev C.embedding t (den n R) →
    (C.original.map (ev C.embedding j)).eval d = 0 →
    good C.embedding π t ∧ good C.embedding π t⁻¹

set_option maxHeartbeats 2200000 in
theorem uniform
    (h : KummerBranches.Coefficients δ ε) (ι : Ω →+* ℂ) (hn : n = 2 ∨ n = 3) :
    ∃ S : Set Ω, S.Finite ∧ Uniform m n ι δ ε S := by
  classical
  have hm := NeZero.ne m
  have hu : IsUnit (n : Ω) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨D,hD⟩ := KummerBranches.D_expansion m
  obtain ⟨Q⟩ := Parameter.make hm hn hu h.base_leading
  let A := Curve Ω (δ * ε) D
  obtain ⟨H,hH,hΩ,hA,htower,μ,u,hμ,hu',_,_,_,hg,hι,_,_⟩ :=
    Q.model hm hn hu h.base_leading D (RingHom.id Ω) (fun _ _ e => e)
  let d₀ := algebraMap A H (d Ω (δ*ε) D)
  have hd₀ : μ d₀ = inc Ω (TameParameter.plug Q.zero (integral Ω D)) := by
    unfold d₀
    rw [hμ,Parameter.embed_d]
  obtain ⟨S,hS,hmodel⟩ := NormalChart.finite_models m n hn H u d₀ hι hg
  refine ⟨S,hS,?_⟩
  intro K _ hK P _ hP C R π hπ hunit hξ B _ _ j d' t q γ ht hd' hti ht' hg' hj hy'
  have he : C.series = D := by
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    exact (KummerBranches.expansion_iff.mpr C.series_exp).unique
      (KummerBranches.expansion_iff.mpr hD)
  rw [he] at hd'
  obtain ⟨ρ,hρ,hrt,hrd⟩ := KummerTransition.compare hm hn hu h.base_leading K.val.toRingHom
    C.embedding D q Q γ μ t d' u d₀ hg' ht hu' hd' hd₀
  exact hmodel K hK P hP ι δ ε h C π hπ hunit hξ B j d' t ρ hρ hrt hrd hti ht' hg' hj hy'

theorem both
    (h : KummerBranches.Coefficients δ ε) (ι : Ω →+* ℂ) :
    ∃ S : Set Ω, S.Finite ∧ ∀ n : ℕ, n = 2 ∨ n = 3 → Uniform m n ι δ ε S := by
  obtain ⟨S,hS,hs⟩ := uniform (m := m) (n := 2) h ι (Or.inl rfl)
  obtain ⟨T,hT,ht⟩ := uniform (m := m) (n := 3) h ι (Or.inr rfl)
  refine ⟨S ∪ T,hS.union hT,?_⟩
  intro n hn K hK hU
  rcases hn with rfl | rfl
  · exact hs K (fun _ ha => hU (Or.inl ha))
  · exact ht K (fun _ ha => hU (Or.inr ha))

theorem local_degree (R : Type) [CommRing R] [IsLocalRing R] :
    ∃ n : ℕ, (n = 2 ∨ n = 3) ∧ IsUnit (n : R) := by
  rcases isUnit_or_isUnit_of_add_one (show -(2 : R) + 3 = 1 by ring) with h | h
  · exact ⟨2,Or.inl rfl,by simpa using h.neg⟩
  · exact ⟨3,Or.inr rfl,by simpa using h⟩

theorem third_root {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K)) [P.IsPrime]
    (e : Local K P →+* K) (he : Function.Injective e)
    (hι : ∀ a : 𝓞 K, e (algebraMap (𝓞 K) (Local K P) a) = a)
    (hξ : ∃ ξ : K, IsPrimitiveRoot ξ 3) :
    ∃ ξ : Local K P, IsPrimitiveRoot ξ 3 := by
  obtain ⟨ξ,hξ⟩ := hξ
  let z := algebraMap (𝓞 K) (Local K P) hξ.toInteger
  have hz : e z = ξ := hι hξ.toInteger
  exact ⟨z,IsPrimitiveRoot.of_map_of_injective (by rw [hz]; exact hξ) he⟩

theorem cover_degree {R K A B : Type} [CommRing R] [IsDomain R] [Field K]
    [Field A] [CharZero A] [Field B] [Algebra K B] [Algebra A B] [Module.Finite A B]
    (e : R →+* K) (n : ℕ) (j : A) (t : B)
    (hg : IntermediateField.adjoin A ({t} : Set B) = ⊤)
    (hj : ev e t (num n R) = algebraMap A B j * ev e t (den n R)) :
    Module.finrank A B ∣ 144 := by
  apply KummerTower.divides j t hg
  by_cases hn : n = 2
  · left
    simpa only [num,den,if_pos hn,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,ev_X]
      using hj
  · right
    simpa only [num,den,if_neg hn,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,ev_X]
      using hj

theorem constants {K A B L : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
    [Field B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [CommRing L]
    (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Algebra (Local K Q)[X] L] [Algebra L B]
    (e : Local K Q →+* K)
    (hι : ∀ a : 𝓞 K, e (algebraMap (𝓞 K) (Local K Q) a) = a)
    (x : B) (hL : ∀ p, algebraMap L B (algebraMap (Local K Q)[X] L p) = ev e x p)
    (c : 𝓞 K) :
    algebraMap L B (algebraMap (Local K Q)[X] L
      (Polynomial.C (algebraMap (𝓞 K) (Local K Q) c))) =
      algebraMap A B (algebraMap K A (c : K)) := by
  rw [hL,ev_C,hι]
  exact IsScalarTower.algebraMap_apply K A B (c : K)

end KummerModels

end

noncomputable section

open KummerComponent KummerParameter KummerVertical KummerModels NormalChart
open IsLocalRing NumberField ModularForm EisensteinSeries
open scoped PowerSeries Polynomial ModularForm Classical

set_option maxHeartbeats 3600000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  classical
  intro m hm
  letI : NeZero m := ⟨hm.ne'⟩
  letI : Fintype (KummerBranches.Cusps m) := Fintype.ofFinite _
  haveI : IsAlgClosure ℚ Ω := by
    have h : @IsAlgClosure ℚ Ω _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  let ι : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨δ,ε,h⟩ := KummerBranches.coefficients_exist
  obtain ⟨S,hS,huniform⟩ := both (m := m) h ι
  refine ⟨S,hS,?_⟩
  intro K _ _ hK hζ hξ P _ hP hpm σ hσ U D Δ hu hd'
  obtain ⟨«η»,hη⟩ := hζ
  obtain ⟨C⟩ := KummerBranches.Coefficients.good_chart P h hP
    (ι.comp K.val.toRingHom) hη hpm
  obtain ⟨rfl,rfl⟩ := C.coordinates_unique h U D hu hd'
  intro a b A F f g hf hg hgf R
  haveI : IsDiscreteValuationRing R := C.dvr
  obtain ⟨π,hπ⟩ := (IsPrincipalIdealRing.principal (maximalIdeal R)).principal
  obtain ⟨n,hn,hunit⟩ := local_degree R
  obtain ⟨q⟩ := Parameter.make hm.ne' hn hunit h.base_leading
  let Q := q.map C.embedding
  obtain ⟨B,hB,hKB,hAB,hKAB,γ,t,hγ,ht,hfin,_,hgen,hgen',hi,_,hj⟩ :=
    Q.model hm.ne' hn hunit h.base_leading C.series C.embedding C.inj
  let D := d K (δ*ε) C.series
  let J := j K (δ*ε) C.series
  let d₁ := algebraMap (Curve K (δ*ε) C.series) B D
  let j₁ := algebraMap (Curve K (δ*ε) C.series) B J
  have hi' := KummerOrientation.orientation_injective C.embedding t hi
  have he : γ d₁ = inc K (TameParameter.plug Q.zero (integral K C.series)) := by
    unfold d₁
    rw [hγ]
    exact Q.embed_d hm.ne' h.base_leading C.series
  have hr : (C.original.map (ev C.embedding j₁)).eval d₁ = 0 :=
    mapped_root (B := B) C.embedding J D C.original
      (curve_root (δ*ε) C.series C.embedding C.original C.annihilates)
  obtain ⟨hL,hM⟩ := huniform n hn K hK P hP C π hπ hunit
    (fun _ => third_root P C.embedding C.inj C.int_embedding hξ) B j₁ d₁ t Q γ
    ht he hi hi' hgen' hj hr
  obtain ⟨L,hL₀,hL₁,hL₂,hLd,hLi,hLf,hLm,hLj,hLs,hLe⟩ :=
    KummerOrientation.normalisation C.embedding t hi π hL
  obtain ⟨M,hM₀,hM₁,hM₂,hMd,hMi,hMf,hMm,hMj,hMs,hMe⟩ :=
    KummerOrientation.normalisation C.embedding t⁻¹ hi' π hM
  have hf' : f ≠ 0 := fun h0 => hgf (by rw [h0,div_zero])
  have hg' : g.val = extend σ.toRingHom f.val := by
    rw [hf,hg]
    exact (extend_inc σ.toRingHom F).symm
  have hdeg : Module.finrank (Curve K (δ*ε) C.series) B ∣ 144 :=
    cover_degree C.embedding n J t hgen hj
  refine ⟨B,hB,hAB,hfin,π,hπ,hdeg,?_⟩
  intro i good
  refine ⟨L,M,hL₀,hM₀,hL₁,hM₁,hL₂,hM₂,?_,?_,?_,?_⟩
  · exact ⟨hLd,hLi,hLf,hLm,hLj,hLs,constants (A := ↥(Curve K (δ*ε) C.series)) P C.embedding C.int_embedding t hLe⟩
  · exact ⟨hMd,hMi,hMf,hMm,hMj,hMs,constants (A := ↥(Curve K (δ*ε) C.series)) P C.embedding C.int_embedding t⁻¹ hMe⟩
  · rw [hLe,hMe,ev_X,ev_X]
    exact mul_inv_cancel₀ (KummerOrientation.orientation_nonzero C.embedding t hi)
  · exact KummerVerticalArithmetic.denominator P C.embedding C.inj C.int_embedding
      σ hσ (δ*ε) C.series f g hf' hg' π hπ hLj hLs hm.ne' h.base_leading q γ t
      hγ ht hgen hLe

end
