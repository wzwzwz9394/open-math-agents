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

/-- Distinct m-th roots remain distinct under any specialisation
that keeps m nonzero. -/
lemma root_separation [IsDomain R] [IsDomain S] (π : R →+* S)
    (hζ : IsPrimitiveRoot ζ m) (hm : (m : S) ≠ 0) {x : R} (hx : x ^ m = 1)
    (he : π x = π ζ) : x = ζ := by
  obtain ⟨i,hi,ei⟩ := hζ.eq_pow_of_pow_eq_one hx
  obtain ⟨j,hj,ej⟩ := hζ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hp : π ζ ^ i = π ζ ^ j := by
    rw [← map_pow, ← map_pow, ei, ej, he]
  rw [← ei, (primitive_specialises π hζ hm).pow_inj hi hj hp, ej]

end Series

section Inertia

open NumberField

variable {K : Type} [Field K] [NumberField K] {ζ : K}

theorem inertia_root (hζ : IsPrimitiveRoot ζ m) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    (hm : (m : 𝓞 K ⧸ Q) ≠ 0) (σ : K ≃ₐ[ℚ] K)
    (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K)) : σ ζ = ζ := by
  let x := σ • hζ.toInteger
  have hx : x ^ m = 1 := by
    apply RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (x ^ m) = algebraMap (𝓞 K) K 1
    rw [map_pow, map_one]
    change σ ζ ^ m = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have he : Ideal.Quotient.mk Q x = Ideal.Quotient.mk Q hζ.toInteger :=
    Ideal.Quotient.eq.mpr (hσ hζ.toInteger)
  have h := root_separation (Ideal.Quotient.mk Q) hζ.toInteger_isPrimitiveRoot hm hx he
  exact congrArg (algebraMap (𝓞 K) K) h

theorem inertia_branch (D E : ℤ⟦X⟧) (hζ : IsPrimitiveRoot ζ m)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] (hm : (m : 𝓞 K ⧸ Q) ≠ 0)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K)) (i : Index m) :
    PowerSeries.map σ.toRingHom (branch D E ζ (m : K)⁻¹ i) =
      branch D E ζ (m : K)⁻¹ i := by
  rw [map_branch, map_inv₀, map_natCast, show σ.toRingHom ζ = ζ from inertia_root hζ Q hm σ hσ]

end Inertia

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
    rw [SemigroupAction.mul_smul, inv_smul_smul]
    exact hB
  | hT P ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B * ModularGroup.T⁻¹, ?_⟩
    rw [SemigroupAction.mul_smul, inv_smul_smul]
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

private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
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

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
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

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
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

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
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

private lemma Expansion.mul (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

private lemma Expansion.pow (hf : Expansion f F) (n : ℕ) :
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

private lemma zero_series (a : ℕ → ℂ)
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

private lemma expansion_iff : Expansion f F ↔ AtInfinity f F := by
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

private lemma delta_expansion : Expansion discriminant (qExpansion 1 discriminant) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

private lemma four_expansion : Expansion (E₄ : ℍ → ℂ) (qExpansion 1 E₄) :=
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
  PowerSeries.coeff_mk n (fun k => r.eval (PowerSeries.coeff k F))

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

variable {m : ℕ}


def Invariant (m : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Gamma0 m, ∀ z : ℍ, f (g.val • z) = f z


private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'


section Algebraic

open ModularForm
open scoped ModularForm

/-- The two functions used as affine coordinates. -/
def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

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

private def removeConstant {k : ℤ} (F E : ModularForm 𝒮ℒ k)
    (hE : (qExpansion 1 E).coeff 0 = 1) : CuspForm 𝒮ℒ k :=
  ModularForm.toCuspForm (F - (qExpansion 1 F).coeff 0 • E)
    ((ModularForm.isCuspForm_iff_coeffZero_eq_zero (F - (qExpansion 1 F).coeff 0 • E)).mp
      (ModularForm.sub_smul_isCuspForm F E hE))

set_option maxHeartbeats 1200000 in
private lemma divide_level_one {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) (n : ℕ)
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
    let G : ModularForm 𝒮ℒ ((n : ℤ) * 12) := ModularForm.mcast (by push_cast; ring)
      (CuspForm.discriminantEquiv (removeConstant F E hE))
    have hg (z : ℍ) : G z = (F z - c * E z) / discriminant z := rfl
    have eq : (fun z => F z / discriminant z ^ (n+1)) =
        (fun z => G z / discriminant z ^ n) +
          algebraMap ℂ (ℍ → ℂ) c * J ^ (n+1) := by
      funext z
      change F z / discriminant z ^ (n+1) =
        G z / discriminant z ^ n + c * J z ^ (n+1)
      rw [hg, he, J, div_pow, ← pow_mul, pow_succ (discriminant z)]
      have hd := discriminant_ne_zero z
      field_simp
      <;> ring
    rw [eq]
    exact B.add_mem (ih G) (B.mul_mem (B.algebraMap_mem c) (B.pow_mem hJ _))

open OnePoint in
private lemma full_mem {B : Subalgebra ℂ (ℍ → ℂ)} (hJ : J ∈ B) {F : ℍ → ℂ}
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

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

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

private lemma branch_eq {F : ℍ → ℂ} (hF : Invariant m F) :
    branch m F (QuotientGroup.mk 1) = F := by
  rw [branch_mk hF, inv_one]
  funext z
  change F ((1 : SL(2, ℤ)) • z) = F z
  rw [one_smul]

private lemma rotate_branch {F : ℍ → ℂ} (hF : Invariant m F)
    (A : SL(2, ℤ)) (i : Cosets m) :
    rotate A (branch m F i) = branch m F (A⁻¹ • i) := by
  induction i using QuotientGroup.induction_on with
  | _ B =>
    change rotate A (branch m F (QuotientGroup.mk B)) =
      branch m F (QuotientGroup.mk (A⁻¹ * B))
    rw [branch_mk hF, branch_mk hF, _root_.mul_inv_rev, inv_inv]
    funext z
    change F (B⁻¹ • A • z) = F ((B⁻¹ * A) • z)
    rw [mul_smul]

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

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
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

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

def Expansion (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∀ᶠ z : ℍ in atImInfty, Sums (Periodic.qParam 1 z) F (f z)

section Expansions

variable {f g : ℍ → ℂ} {F G : ℂ⟦X⟧}

private lemma Expansion.mul (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f * g) (F * G) := by
  filter_upwards [hf,hg] with z h k using Sums.mul h k

private lemma Expansion.add (hf : Expansion f F) (hg : Expansion g G) :
    Expansion (f + g) (F + G) := by
  filter_upwards [hf,hg] with z h k
  unfold Sums at h k
  simpa only [Sums, map_add, add_mul, Pi.add_apply] using h.add k

private lemma Expansion.pow (hf : Expansion f F) (n : ℕ) :
    Expansion (f ^ n) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Eventually.of_forall fun _ => sums_one _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

private lemma expansion_const (c : ℂ) :
    Expansion (algebraMap ℂ (ℍ → ℂ) c) (algebraMap ℂ ℂ⟦X⟧ c) := by
  refine Eventually.of_forall fun z => ?_
  rw [PowerSeries.algebraMap_apply]
  change Sums _ (PowerSeries.C c) c
  have h := hasSum_single
    (f := fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c) * Periodic.qParam 1 z ^ n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [Sums] using h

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

private lemma zero_series (a : ℕ → ℂ)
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

private lemma expansion_iff : Expansion f F ↔ AtInfinity f F := by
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

private lemma Expansion.ne_zero (hf : Expansion f F) (ha : MDiff f) (hne : f ≠ 0) :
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

end Expansions

private abbrev E : ℂ⟦X⟧ := qExpansion 1 E₄ ^ 3

private lemma E_nonzero : E ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h₄ : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  rw [h, map_zero] at h₄
  exact zero_ne_one h₄

private lemma delta_expansion : Expansion discriminant (qExpansion 1 discriminant) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

private lemma four_expansion : Expansion (E₄ : ℍ → ℂ) (qExpansion 1 E₄) :=
  Eventually.of_forall fun z =>
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z

-- Multiplying by a power of Δ on the analytic side and E₄³ on the
-- formal side avoids dividing by a function at an interior zero.
private def Link (n : ℕ) (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  Expansion (f * discriminant ^ n) (F * E ^ n)

section LinkProperties

variable {n k : ℕ} {f g : ℍ → ℂ} {F G U V : ℂ⟦X⟧}

private lemma Link.add (h : Link n f F) (h' : Link n g G) :
    Link n (f+g) (F+G) := by
  rw [Link, add_mul, add_mul]
  exact Expansion.add h h'

private lemma Link.mul (h : Link n f F) (h' : Link k g G) :
    Link (n+k) (f*g) (F*G) := by
  rw [Link, pow_add, pow_add, mul_mul_mul_comm f g, mul_mul_mul_comm F G]
  exact Expansion.mul h h'

private lemma Link.pow (h : Link n f F) (k : ℕ) : Link (n*k) (f^k) (F^k) := by
  unfold Link at *
  simpa only [mul_pow, ← pow_mul, Nat.mul_assoc] using h.pow k

private lemma link_J : Link 1 J 1 := by
  have he : J * discriminant = (E₄ : ℍ → ℂ) ^ 3 := by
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

private lemma Link.left (h : Link n f F) (k : ℕ) : Link (n+k) (f*J^k) F := by
  simpa only [one_mul, one_pow, mul_one] using h.mul (link_J.pow k)

private lemma Link.right (h : Link n f F) (hU : U * E = qExpansion 1 discriminant) (k : ℕ) :
    Link (n+k) f (F*U^k) := by
  simpa only [one_mul, one_pow, mul_one] using h.mul ((link_U hU).pow k)

end LinkProperties

private lemma J_holo : MDiff J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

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
    Link j (algebraMap ℂ (ℍ → ℂ) c * J ^ j * f ^ i)
      (PowerSeries.C c * PowerSeries.map σ (F ^ i)) := by
  have h : Link 0 f (PowerSeries.map σ F) := by
    simpa only [Link, pow_zero, mul_one] using hf
  have hs : Link 0 (algebraMap ℂ (ℍ → ℂ) c) (PowerSeries.C c) := link_scalar c
  rw [_root_.map_pow]
  simpa only [zero_add, zero_mul, add_zero] using (hs.left j).mul (h.pow i)

private lemma sync_term (r : Retraction σ) (hu : U ≠ 0)
    (hf : Expansion f (PowerSeries.map σ F)) (c : ℂ) (i j : ℕ) :
    Sync r U (algebraMap ℂ (ℍ → ℂ) c * J ^ j * f ^ i)
      (algebraMap ℂ (ℍ → ℂ) (σ (r.eval c)) * J ^ j * f ^ i)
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
    Sync r U (p.aevalAeval J f)
      (((poly (poly r.eval) p).map (mapRingHom σ)).aevalAeval J f)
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

private lemma J_growth : J ∈ growth := by
  refine ⟨J_holo, 1, ?_⟩
  have h : J * discriminant ^ 1 = (E₄ : ℍ → ℂ) ^ 3 := by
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

private lemma jpoly_growth (p : ℂ[X]) : aeval J p ∈ growth := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add]
    exact growth.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact growth.mul_mem (scalar_growth c) (growth.pow_mem J_growth n)

private def atJ : ℂ[X] →+* ↥growth :=
  (aeval (R := ℂ) J).toRingHom.codRestrict growth jpoly_growth

private lemma atJ_value (p : ℂ[X]) (z : ℍ) : (atJ p).val z = p.eval (J z) := by
  change (aeval J p) z = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, Pi.add_apply, eval_add, hp, hq]
  | monomial n c => rw [aeval_monomial, eval_monomial, Pi.mul_apply, Pi.pow_apply] <;> rfl

private lemma realised (p : ℂ[X][Y]) (x : growth) :
    ((p.map atJ).eval x).val = p.aevalAeval J x.val := by
  rw [bieval]
  change growth.subtype ((p.map atJ).eval x) = _
  rw [← eval_map_apply, Polynomial.map_map] <;> rfl

private lemma point_value (p : ℂ[X][Y]) (x : ℍ → ℂ) (z : ℍ) :
    (p.aevalAeval J x) z = p.evalEval (J z) (x z) := by
  rw [bieval]
  let ev := Pi.evalRingHom (fun _ : ℍ => ℂ) z
  have h : (p.map (aeval (R := ℂ) J).toRingHom).map ev = p.map (evalRingHom (J z)) := by
    apply Polynomial.ext
    intro n
    simp only [coeff_map]
    exact atJ_value _ z
  change ev ((p.map (aeval (R := ℂ) J).toRingHom).eval x) = _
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
  have hJ : J ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
  have hmem : ((orbit S).coeff n).val ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := by
    refine full_mem hJ ((orbit S).coeff n).property ?_
    intro A z
    have h := congrArg (fun q : Polynomial (ℍ → ℂ) => q.coeff n) (orbit_invariant hs A)
    simp only [coeff_map] at h
    exact congrFun h z
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval ℂ J hmem
  exact ⟨p, Subtype.ext hp⟩

private lemma orbit_annihilates (hs : Complete S f) {p : ℂ[X][Y]}
    (hp : p.map atJ = orbit S) : p.aevalAeval J f = 0 := by
  obtain ⟨x,hx,rfl⟩ := hs.identity
  rw [← realised, hp, orbit, eval_prod]
  have he : ∏ y ∈ S, (X - C y).eval x = 0 := by
    apply Finset.prod_eq_zero hx
    rw [eval_sub, eval_X, eval_C, sub_self]
  rw [he] <;> rfl

private lemma all_roots (hs : Complete S f) {p : ℂ[X][Y]} (hp : p.aevalAeval J f = 0) :
    ∀ x ∈ S, (p.map atJ).eval x = 0 := by
  intro x hx
  obtain ⟨A,ha⟩ := (hs x.val).mp ⟨x, hx, rfl⟩
  apply Subtype.ext
  rw [realised]
  funext z
  rw [point_value, ha]
  change p.evalEval (J z) (f (A • z)) = 0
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
    (hd : p.natDegree = S.card) (hz : p.aevalAeval J f = 0) : p.map atJ = orbit S := by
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
    (z : ℍ) (t : ℂ) : p.evalEval (J z) t = ∏ x ∈ S, (t - x.val z) := by
  let ev := (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp growth.subtype
  have h : (p.map atJ).map ev = p.map (evalRingHom (J z)) := by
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
  have hy : MDiff ((p.map (mapRingHom σ)).aevalAeval J f) := by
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

/-- A monic equation at a cusp defined over K can be chosen so that all
its geometric roots are actual translates. Repeated functions are
removed before projection. -/
theorem descend_orbit [NeZero m] {l : ℕ} (σ : K →+* ℂ) (U F : K⟦X⟧) (u : ℍ → ℂ)
    (hU : PowerSeries.map σ U * qExpansion 1 E₄ ^ 3 = qExpansion 1 discriminant)
    (hn : F ≠ 0) (hf : AtInfinity (u ^ l) (PowerSeries.map σ F))
    (hu : MDiff u) (hi : ∀ x : Gamma0 m, ∀ z : ℍ, (u^l) (x.val • z) = (u^l) z)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖(u ^ l) (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : K[X][Y]) (f : ι → ℍ → ℂ),
      p.Monic ∧ p.coeff 0 ≠ 0 ∧ (∀ i, MDiff (f i)) ∧
      (∀ (z : ℍ) (t : ℂ),
        (p.map (Polynomial.mapRingHom σ)).evalEval (J z) t =
          ∏ i, (t - f i z ^ l)) ∧
      p.aevalAeval (algebraMap K⟦X⟧ (FractionRing K⟦X⟧) U)⁻¹
        (algebraMap K⟦X⟧ (FractionRing K⟦X⟧) F) = 0 := by
  letI : Fintype (Cosets m) := Fintype.ofFinite _
  have hh : MDiff (u^l) :=
    UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hu).pow _)
  let T := translates m (u^l) (translate_growth hh hg)
  have ht : Complete T (u^l) := complete_translates hi _
  obtain ⟨p,hp,h₀,_,ho,he⟩ := descent_aux ht hU (expansion_iff.mpr hf) hn
  have hchoice (x : ↥T) : ∃ A : SL(2, ℤ), x.val.val = rotate A (u^l) :=
    (ht _).mp ⟨x.val, x.property, rfl⟩
  choose A hA using hchoice
  refine ⟨↥T, inferInstance, p, fun i z => u (A i • z), hp, h₀, ?_, ?_, he⟩
  · exact fun i => hu.comp (mdifferentiable_smul (g := (A i : GL (Fin 2) ℝ)) (by simp))
  · intro z t
    rw [orbit_value ho, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun i _ => ?_
    change t - i.val.val z = _
    rw [hA] <;> rfl

end Descent

section Separating

open Polynomial
open scoped Polynomial Polynomial.Bivariate Classical

variable {K : Type} [Field K]

/-- A separating function has as its orbit the full set of cosets. -/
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
        (p.map (Polynomial.mapRingHom σ)).evalEval (J z) t =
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

end Separating

section Interpolation

open scoped Polynomial Polynomial.Bivariate Classical

variable (m : ℕ) [Fintype (Cosets m)] (d : ℍ → ℂ)

private def interpolate (F : ℍ → ℂ) : Polynomial (ℍ → ℂ) :=
  ∑ i : Cosets m, Polynomial.C (branch m F i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (-branch m d j))

private lemma interpolate_invariant {F : ℍ → ℂ} (hd : Invariant m d) (hF : Invariant m F) (A : SL(2, ℤ)) :
    (interpolate m d F).map (rotate A) = interpolate m d F := by
  let e : Equiv.Perm (Cosets m) := MulAction.toPerm A⁻¹
  unfold interpolate
  rw [Polynomial.map_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, rotate_branch hF, Polynomial.map_prod]
  apply congrArg (fun p => Polynomial.C (branch m F (e i)) * p)
  apply Finset.prod_equiv e
  · intro j
    simp [e.injective.eq_iff]
  · intro j _
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_neg,
      rotate_branch hd] <;> rfl

private lemma interpolate_growth {F : ℍ → ℂ}
    (hg : ∀ i : Cosets m, branch m d i ∈ growth)
    (hF : ∀ i : Cosets m, branch m F i ∈ growth) (n : ℕ) :
    (interpolate m d F).coeff n ∈ growth := by
  let L := Polynomial.lifts growth.subtype
  have hp : interpolate m d F ∈ L := by
    unfold interpolate
    apply L.sum_mem
    intro i _
    apply L.mul_mem
    · exact Polynomial.C_mem_lifts growth.subtype ⟨_,hF i⟩
    · apply L.prod_mem
      intro j _
      exact L.add_mem (Polynomial.X_mem_lifts growth.subtype)
        (Polynomial.C_mem_lifts growth.subtype ⟨_, growth.neg_mem (hg j)⟩)
  obtain ⟨c,hc⟩ := (Polynomial.lifts_iff_coeff_lifts (f := growth.subtype) _).mp hp n
  rw [← hc]
  exact c.property

private def denominator : ℍ → ℂ :=
  ∏ j ∈ Finset.univ.erase (QuotientGroup.mk (1 : SL(2, ℤ)) : Cosets m),
    (d + -branch m d j)

private lemma interpolate_eval {F : ℍ → ℂ} (hd : Invariant m d) (hi : Invariant m F) :
    (interpolate m d F).eval d = F * denominator m d := by
  let o : Cosets m := QuotientGroup.mk 1
  unfold interpolate
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem o (Finset.mem_univ _)]
  · simp only [o, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, branch_eq hi, denominator]
  · intro i _ hio
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hio, Finset.mem_univ _⟩)
    simp only [o, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      branch_eq hd, add_neg_cancel]

private lemma denominator_ne (hd : Invariant m d)
    (hg : ∀ i : Cosets m, branch m d i ∈ growth)
    (hinj : Function.Injective (branch m d)) : denominator m d ≠ 0 := by
  let o : Cosets m := QuotientGroup.mk 1
  have hh (j : Cosets m) (_ : j ∈ Finset.univ.erase o) : MDiff (d + -branch m d j) :=
    (growth.add_mem (show d ∈ growth by
      have h := hg o
      simpa only [o, branch_eq hd] using h) (growth.neg_mem (hg j))).1
  intro hz
  obtain ⟨j,hj,he⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.univ.erase o) (f := fun j => d + -branch m d j) hh).mp hz
  have heq : d = branch m d j := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  exact (Finset.mem_erase.mp hj).1 (hinj (heq.symm.trans (branch_eq hd).symm))

private lemma interpolate_analytic {f : ℍ → ℂ}
    (hd : Invariant m d) (hf : Invariant m f)
    (hg : ∀ i : Cosets m, branch m d i ∈ growth)
    (hg' : ∀ i : Cosets m, branch m f i ∈ growth) :
    ∃ q : ℂ[X][Y], q.aevalAeval J d = f * denominator m d := by
  have h : interpolate m d f ∈ Polynomial.lifts (Polynomial.aeval (R := ℂ) J).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hJ : J ∈ Algebra.adjoin ℂ ({J} : Set (ℍ → ℂ)) := Algebra.subset_adjoin (by simp)
    apply Algebra.adjoin_mem_exists_aeval ℂ J
    refine full_mem hJ (interpolate_growth m d hg hg' n) ?_
    intro A z
    have he := congrArg (fun p : Polynomial (ℍ → ℂ) => p.coeff n)
      (interpolate_invariant m d hd hf A)
    change ((interpolate m d f).map (rotate A)).coeff n = _ at he
    rw [Polynomial.coeff_map] at he
    exact congrFun he z
  obtain ⟨q,hq⟩ := (Polynomial.mem_lifts _).mp h
  exact ⟨q, by rw [bieval,hq,interpolate_eval m d hd hf]⟩

open Polynomial

private lemma orbit_polynomial {p : ℂ[X][Y]}
    (ho : ∀ z : ℍ, ∀ t : ℂ, p.evalEval (J z) t =
      ∏ i : Cosets m, (t - d (i.out⁻¹ • z))) :
    p.map (aeval (R := ℂ) J).toRingHom =
      ∏ i : Cosets m, (X + C (-branch m d i)) := by
  apply Polynomial.ext
  intro n
  funext z
  let ev := Pi.evalRingHom (fun _ : ℍ => ℂ) z
  have h : (p.map (aeval (R := ℂ) J).toRingHom).map ev =
      (∏ i : Cosets m, (X + C (-branch m d i))).map ev := by
    apply Polynomial.funext
    intro t
    have hp : (p.map (aeval (R := ℂ) J).toRingHom).map ev =
        p.map (evalRingHom (J z)) := by
      apply Polynomial.ext
      intro i
      simp only [coeff_map]
      exact atJ_value _ z
    rw [hp, map_evalRingHom_eval, ho, Polynomial.map_prod, eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C,
      sub_eq_add_neg] <;> rfl
  have he := congrArg (fun q : ℂ[X] => q.coeff n) h
  simp only [coeff_map] at he
  simp only [coeff_map]
  exact he

private lemma derivative_formula {K : Type} [Field K] {σ : K →+* ℂ}
    {p : K[X][Y]} (hd : Invariant m d)
    (ho : ∀ z : ℍ, ∀ t : ℂ, (p.map (mapRingHom σ)).evalEval (J z) t =
      ∏ i : Cosets m, (t - d (i.out⁻¹ • z))) :
    (p.derivative.map (mapRingHom σ)).aevalAeval J d = denominator m d := by
  rw [bieval, ← derivative_map, ← derivative_map, orbit_polynomial m d ho, derivative_prod_finset]
  have h1 : Invariant m (1 : ℍ → ℂ) := fun _ _ => rfl
  have h : (∑ i : Cosets m, (∏ j ∈ Finset.univ.erase i, (X + C (-branch m d j))) *
      derivative (X + C (-branch m d i))) = interpolate m d 1 := by
    unfold interpolate
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : branch m 1 i = 1 := _root_.map_one (rotate i.out⁻¹)
    rw [h₁, C_1, one_mul, derivative_X_add_C, mul_one]
  rw [h, interpolate_eval m d hd h1, one_mul]

end Interpolation

section FormalRatio

open A1Projection Polynomial
open scoped Polynomial Polynomial.Bivariate

variable {K : Type} [Field K] {σ : K →+* ℂ} {U D F : K⟦X⟧} {f d : ℍ → ℂ}

private lemma Link.unique {n : ℕ} {H G : ℂ⟦X⟧} (h : Link n f H) (h' : Link n f G) : H = G :=
  mul_right_cancel₀ (pow_ne_zero _ E_nonzero) (Expansion.unique h h')

private lemma Link.ne_zero {n : ℕ} {H : ℂ⟦X⟧} (h : Link n f H)
    (hf : MDiff f) (hne : f ≠ 0) : H ≠ 0 := by
  have hn : f * discriminant ^ n ≠ 0 := by
    intro he
    apply hne
    funext z
    have hz := congrFun he z
    rw [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (discriminant_ne_zero _))
  exact left_ne_zero_of_mul (Expansion.ne_zero h (times_delta hf n) hn)

private lemma projection_known (r : Retraction σ) (q : K[X][Y]) :
    poly (poly r.eval) (q.map (mapRingHom σ)) = q := by
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro j
  rw [coeff_poly, coeff_poly, coeff_map, coe_mapRingHom, coeff_map]
  simpa only [one_mul, r.one] using r.mul 1 ((q.coeff i).coeff j)

private lemma compare_cross {A B : ℍ → ℂ}
    (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant)
    (hf : Expansion f (PowerSeries.map σ F))
    {n k : ℕ} {H T : ℂ⟦X⟧} (ha : Link n A H) (hb : Link k B T) (he : A = f * B)
    (r : Retraction σ) :
    series r H * U ^ k = series r T * F * U ^ n := by
  have hf' : Link 0 f (PowerSeries.map σ F) := by simpa only [Link,pow_zero,mul_one] using hf
  have h₁ := ha.right hU k
  have h₂ := (hb.mul hf').right hU n
  rw [he, mul_comm f B] at h₁
  rw [add_zero, Nat.add_comm k n] at h₂
  have h := congrArg (series r) (h₁.unique h₂)
  rw [← _root_.map_pow, ← _root_.map_pow, series_mul, series_mul, series_mul] at h
  exact h

private lemma compare_identity {a b : Frac K} {n k : ℕ} {H G : K⟦X⟧}
    (hu : U ≠ 0) (ha : a * inc K U ^ n = inc K H)
    (hb : b * inc K U ^ k = inc K G) (he : H * U ^ k = G * F * U ^ n) :
    inc K F * b = a := by
  apply mul_right_cancel₀ (pow_ne_zero (n+k) (ne_inc hu))
  calc
    _ = (b * inc K U ^ k) * inc K F * inc K U ^ n := by rw [pow_add]; ring
    _ = inc K (G * F * U ^ n) := by rw [hb, _root_.map_mul, _root_.map_mul, _root_.map_pow]
    _ = inc K H * inc K U ^ k := by rw [← he, _root_.map_mul, _root_.map_pow]
    _ = a * inc K U ^ (n+k) := by rw [← ha, mul_assoc, pow_add]

private lemma formal_ratio
    (hU : PowerSeries.map σ U * E = qExpansion 1 discriminant)
    (hf : Expansion f (PowerSeries.map σ F))
    (hd : Expansion d (PowerSeries.map σ D)) (hgd : d ∈ growth)
    {q : K[X][Y]} {p : ℂ[X][Y]}
    (hne : (q.map (mapRingHom σ)).aevalAeval J d ≠ 0)
    (he : p.aevalAeval J d = f * (q.map (mapRingHom σ)).aevalAeval J d) :
    q.aevalAeval (inc K U)⁻¹ (inc K D) ≠ 0 ∧
      ∃ a : K[X][Y], inc K F * q.aevalAeval (inc K U)⁻¹ (inc K D) =
        a.aevalAeval (inc K U)⁻¹ (inc K D) := by
  obtain ⟨r⟩ := exists_retraction σ
  have hu := parameter_ne hU
  have hq := sync_all r hu hU hd (q.map (mapRingHom σ))
  rw [projection_known] at hq
  obtain ⟨n,H,h₁,_,h₂⟩ := sync_all r hu hU hd p
  obtain ⟨k,T,h₃,h₄,h₅⟩ := hq
  constructor
  · have ht : MDiff ((q.map (mapRingHom σ)).aevalAeval J d) := by
      let x : growth := ⟨d,hgd⟩
      rw [show d = x.val from rfl, ← realised]
      exact (((q.map (mapRingHom σ)).map atJ).eval x).property.1
    intro hz
    rw [hz,zero_mul] at h₅
    have hz' := IsFractionRing.injective K⟦X⟧ (Frac K)
      (h₅.symm.trans (_root_.map_zero (inc K)).symm)
    exact h₄.ne_zero ht hne (by rw [hz',_root_.map_zero])
  · exact ⟨_, compare_identity hu h₂ h₅ (compare_cross hU hf h₁ h₃ he r)⟩

end FormalRatio

section Representatives

open Polynomial
open scoped Polynomial Polynomial.Bivariate Classical

variable {K : Type} [Field K]

/-- Every regular representative is a rational function in the chosen
generator. The derivative of the orbit polynomial is a common nonzero
denominator, including for representatives with other poles at the cusps. -/
theorem representative_equation (m : ℕ) [Fintype (SL(2, ℤ) ⧸ Gamma0 m)]
    (σ : K →+* ℂ) (U D : K⟦X⟧) (d : ℍ → ℂ)
    (hU : PowerSeries.map σ U * qExpansion 1 E₄ ^ 3 = qExpansion 1 discriminant)
    (hD : AtInfinity d (PowerSeries.map σ D))
    (hd : MDiff d) (hi : ∀ x : Gamma0 m, ∀ z : ℍ, d (x.val • z) = d z)
    (hg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖d (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im))
    (hinj : Function.Injective (fun i : SL(2, ℤ) ⧸ Gamma0 m => fun z : ℍ => d (i.out⁻¹ • z)))
    (p : K[X][Y])
    (hp : ∀ (z : ℍ) (t : ℂ), (p.map (Polynomial.mapRingHom σ)).evalEval (J z) t =
      ∏ i : SL(2, ℤ) ⧸ Gamma0 m, (t - d (i.out⁻¹ • z)))
    (F : K⟦X⟧) (f : ℍ → ℂ) (hF : AtInfinity f (PowerSeries.map σ F))
    (hf : MDiff f) (hfi : ∀ x : Gamma0 m, ∀ z : ℍ, f (x.val • z) = f z)
    (hfg : ∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) :
    let e := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
    p.derivative.aevalAeval (e U)⁻¹ (e D) ≠ 0 ∧
      ∃ a : K[X][Y], e F * p.derivative.aevalAeval (e U)⁻¹ (e D) =
        a.aevalAeval (e U)⁻¹ (e D) := by
  have hd' (i : Cosets m) : branch m d i ∈ growth :=
    translate_growth hd hg i.out⁻¹
  have hf' (i : Cosets m) : branch m f i ∈ growth :=
    translate_growth hf hfg i.out⁻¹
  have hdg : d ∈ growth := by
    have h := hd' (QuotientGroup.mk 1)
    rwa [branch_eq (show Invariant m d from hi)] at h
  have he := derivative_formula m d (p := p) (σ := σ) hi hp
  obtain ⟨q,hq⟩ := interpolate_analytic m d hi hfi hd' hf'
  refine formal_ratio (q := p.derivative) (p := q)
    hU (expansion_iff.mpr hF) (expansion_iff.mpr hD) hdg ?_ ?_
  · rw [he]
    exact denominator_ne m d hi hd' hinj
  · rw [he, hq]

end Representatives

section FunctionField

open Polynomial
open scoped Polynomial Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L]

/-- The field generated by j and the chosen separating function,
inside the field of formal meromorphic expansions. -/
def functionField (U D : K⟦X⟧) : IntermediateField K (FractionRing K⟦X⟧) :=
  IntermediateField.adjoin K ({(inc K U)⁻¹, inc K D} : Set (Frac K))

theorem j_mem (U D : K⟦X⟧) : (inc K U)⁻¹ ∈ functionField U D :=
  IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)

theorem generator_mem (U D : K⟦X⟧) : inc K D ∈ functionField U D :=
  IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem eval_mem (U D : K⟦X⟧) (p : K[X][Y]) :
    p.aevalAeval (inc K U)⁻¹ (inc K D) ∈ functionField U D := by
  let A := functionField U D
  have he (q : K[X]) : aeval (inc K U)⁻¹ q ∈ A := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [_root_.map_add]
      exact A.add_mem hq hr
    | monomial n c =>
      rw [aeval_monomial]
      exact A.mul_mem (A.algebraMap_mem c) (_root_.pow_mem (j_mem U D) n)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add]
    exact A.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, aevalAeval_C, aevalAeval_Y]
    exact A.mul_mem (he c) (_root_.pow_mem (generator_mem U D) _)

theorem fraction_mem {U D F : K⟦X⟧} {q : K[X][Y]}
    (hb : q.aevalAeval (inc K U)⁻¹ (inc K D) ≠ 0)
    (he : ∃ p : K[X][Y], inc K F * q.aevalAeval (inc K U)⁻¹ (inc K D) =
      p.aevalAeval (inc K U)⁻¹ (inc K D)) :
    inc K F ∈ functionField U D := by
  obtain ⟨p,hp⟩ := he
  rw [(eq_div_iff hb).mpr hp]
  exact (functionField U D).div_mem (eval_mem U D p) (eval_mem U D q)

/-- Extension of constants on the ambient series fields. -/
def seriesExtension (ι : K →+* L) :
    FractionRing K⟦X⟧ →+* FractionRing L⟦X⟧ :=
  IsFractionRing.map (PowerSeries.map_injective ι ι.injective)

lemma seriesExtension_apply (ι : K →+* L) (F : K⟦X⟧) :
    seriesExtension ι (inc K F) = inc L (PowerSeries.map ι F) := by
  unfold seriesExtension IsFractionRing.map inc
  rw [IsLocalization.map_eq]

lemma seriesExtension_constant (ι : K →+* L) (x : K) :
    seriesExtension ι (algebraMap K (Frac K) x) = algebraMap L (Frac L) (ι x) := by
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K),
    IsScalarTower.algebraMap_apply L L⟦X⟧ (Frac L)]
  change seriesExtension ι (inc K (PowerSeries.C x)) = inc L (PowerSeries.C (ι x))
  rw [seriesExtension_apply, PowerSeries.map_C]

lemma seriesExtension_mem (ι : K →+* L) {U D : K⟦X⟧} {x : Frac K}
    (hx : x ∈ functionField U D) :
    seriesExtension ι x ∈ functionField (PowerSeries.map ι U) (PowerSeries.map ι D) := by
  let B := functionField (PowerSeries.map ι U) (PowerSeries.map ι D)
  unfold functionField at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases (show x = (inc K U)⁻¹ ∨ x = inc K D by simpa only [mem_insert_iff, mem_singleton_iff] using hx) with rfl | rfl
    · rw [map_inv₀, seriesExtension_apply]
      exact j_mem _ _
    · rw [seriesExtension_apply]
      exact generator_mem _ _
  | algebraMap c =>
    rw [seriesExtension_constant]
    exact B.algebraMap_mem _
  | add x y _ _ h h' => rw [_root_.map_add]; exact B.add_mem h h'
  | inv x _ h => rw [map_inv₀]; exact B.inv_mem h
  | mul x y _ _ h h' => rw [_root_.map_mul]; exact B.mul_mem h h'

def extend (ι : K →+* L) (U D : K⟦X⟧) :
    functionField U D →+* functionField (PowerSeries.map ι U) (PowerSeries.map ι D) :=
  ((seriesExtension ι).comp (functionField U D).val.toRingHom).codRestrict _
    fun x => seriesExtension_mem ι x.property

theorem extend_inc (ι : K →+* L) (U D : K⟦X⟧) (F : K⟦X⟧)
    (hF : inc K F ∈ functionField U D) :
    (extend ι U D ⟨inc K F,hF⟩).val = inc L (PowerSeries.map ι F) :=
  seriesExtension_apply ι F

end FunctionField

section FractionLift

variable {U D F G : ℂ⟦X⟧} {d f g : ℍ → ℂ} {x y : Frac ℂ}

private def Realises (m : ℕ) (U : ℂ⟦X⟧) (x : Frac ℂ) : Prop :=
  ∃ (a : ℍ → ℂ) (n : ℕ) (H : ℂ⟦X⟧), MDiff a ∧ Invariant m a ∧
    Link n a H ∧ x * inc ℂ U ^ n = inc ℂ H

private lemma mdiff_mul (hf : MDiff f) (hg : MDiff g) : MDiff (f*g) :=
  UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hf).mul
    (UpperHalfPlane.mdifferentiable_iff.mp hg))

private lemma mdiff_pow (hf : MDiff f) (n : ℕ) : MDiff (f^n) :=
  UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp hf).pow n)

private lemma Realises.mul (hx : Realises m U x) (hy : Realises m U y) :
    Realises m U (x*y) := by
  obtain ⟨a,n,H,ha,ia,la,ea⟩ := hx
  obtain ⟨b,k,T,hb,ib,lb,eb⟩ := hy
  refine ⟨a*b,n+k,H*T,mdiff_mul ha hb,?_,la.mul lb,?_⟩
  · intro g z
    rw [Pi.mul_apply, Pi.mul_apply, ia, ib]
  · rw [pow_add, mul_mul_mul_comm, ea, eb, map_mul]

private lemma Realises.add (hx : Realises m U x) (hy : Realises m U y)
    (hU : U * E = qExpansion 1 discriminant) :
    Realises m U (x+y) := by
  obtain ⟨a,n,H,ha,ia,la,ea⟩ := hx
  obtain ⟨b,k,T,hb,ib,lb,eb⟩ := hy
  have lb' := lb.right hU n
  rw [Nat.add_comm k n] at lb'
  refine ⟨a+b,n+k,H*U^k + T*U^n,?_,?_,(la.right hU k).add lb',?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp ha).add
      (UpperHalfPlane.mdifferentiable_iff.mp hb)
  · intro g z
    rw [Pi.add_apply, Pi.add_apply, ia, ib]
  · simp only [map_add, map_mul, map_pow]
    rw [← ea, ← eb, pow_add]
    ring

private lemma realise_polynomial (hu : U ≠ 0) (hU : U * E = qExpansion 1 discriminant)
    (hd : MDiff d) (hi : Invariant m d) (he : Expansion d D)
    (hx : x ∈ Algebra.adjoin ℂ ({(inc ℂ U)⁻¹, inc ℂ D} : Set (Frac ℂ))) :
    Realises m U x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases (show x = (inc ℂ U)⁻¹ ∨ x = inc ℂ D by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx) with rfl | rfl
    · refine ⟨J,1,1,J_holo,fun a => J_move a.val,link_J,?_⟩
      rw [pow_one, inv_mul_cancel₀ (ne_inc hu), map_one]
    · refine ⟨d,0,D,hd,hi,?_,by rw [pow_zero,mul_one]⟩
      simpa only [Link,pow_zero,mul_one] using he
  | algebraMap c =>
    refine ⟨_,0,_,?_,fun _ _ => rfl,link_scalar c,?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const c
    · rw [pow_zero,mul_one]
      exact IsScalarTower.algebraMap_apply ℂ ℂ⟦X⟧ (Frac ℂ) c
  | add _ _ _ _ h h' => exact h.add h' hU
  | mul _ _ _ _ h h' => exact h.mul h'

private lemma Realises.aligned (hx : Realises m U x) (hy : Realises m U y)
    (hU : U * E = qExpansion 1 discriminant) :
    ∃ (a b : ℍ → ℂ) (n : ℕ) (H T : ℂ⟦X⟧),
      MDiff a ∧ Invariant m a ∧ MDiff b ∧ Invariant m b ∧
      Link n a H ∧ Link n b T ∧
      x * inc ℂ U ^ n = inc ℂ H ∧ y * inc ℂ U ^ n = inc ℂ T := by
  obtain ⟨a,n,H,ha,ia,la,ea⟩ := hx
  obtain ⟨b,k,T,hb,ib,lb,eb⟩ := hy
  have lb' := lb.right hU n
  rw [Nat.add_comm k n] at lb'
  refine ⟨a,b,n+k,H*U^k,T*U^n,ha,ia,hb,ib,la.right hU k,lb',?_,?_⟩
  · rw [map_mul,map_pow,pow_add,← mul_assoc,ea]
  · rw [map_mul,map_pow,Nat.add_comm n k,pow_add,← mul_assoc,eb]

private lemma Expansion.same (hf : Expansion f F) (hg : Expansion g F)
    (df : MDiff f) (dg : MDiff g) : f = g := by
  have hz : Expansion (f-g) 0 := by
    filter_upwards [hf,hg] with z h h'
    unfold Sums at h h'
    simpa only [Sums, map_zero, zero_mul, sub_self, Pi.sub_apply] using h.sub h'
  have hs : MDiff (f-g) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp df).sub
      (UpperHalfPlane.mdifferentiable_iff.mp dg)
  by_contra h
  exact hz.ne_zero hs (sub_ne_zero.mpr h) rfl

private lemma Link.same {n : ℕ} (hf : Link n f F) (hg : Link n g F)
    (df : MDiff f) (dg : MDiff g) : f = g := by
  have h := Expansion.same hf hg (times_delta df n) (times_delta dg n)
  funext z
  exact mul_right_cancel₀ (pow_ne_zero n (discriminant_ne_zero z)) (congrFun h z)

private lemma Link.function_ne {n : ℕ} (h : Link n f F) (hn : F ≠ 0) : f ≠ 0 := by
  intro h0
  unfold Link at h
  rw [h0,zero_mul] at h
  have hz : Expansion 0 0 := Eventually.of_forall fun _ => by simp [Sums]
  exact mul_ne_zero hn (pow_ne_zero n E_nonzero) (h.unique hz)

end FractionLift

section Labels

variable {l : ℕ} {U D F G : ℂ⟦X⟧} {u v a b d : ℍ → ℂ}

/-- The analytic representative predicate, after embedding the constants in ℂ. -/
def Label (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) : Prop :=
  ∃ u : ℍ → ℂ,
    AnalyticOnNhd ℂ (fun z => u (ofComplex z)) {z : ℂ | 0 < z.im} ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im → u z ≠ 0) ∧
    (∀ g : GL (Fin 2) ℚ, ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im)) ∧
    AtInfinity (u ^ l) F ∧
    ∀ (g : Gamma0 m) z, u (g.val • z) =
      Complex.exp (2 * Real.pi * Complex.I / l) ^ (x g).val * u z

variable {x y : Gamma0 m → ZMod l}

theorem Label.nonzero (hx : Label x F) : F ≠ 0 := by
  obtain ⟨u,hu,⟨c,hc,h⟩,_,hF,_⟩ := hx
  let z : ℍ := ⟨⟨0,c+1⟩,by change 0 < c+1; linarith⟩
  have hz : c < z.im := by change c < c+1; linarith
  have hd : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  exact (expansion_iff.mpr hF).ne_zero (mdiff_pow hd l)
    (fun he => pow_ne_zero l (h z hz) (congrFun he z))

variable [NeZero l]

private lemma root_ratio {f g : ℍ → ℂ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (hf : MDiff f) (hg : MDiff g)
    (hp : f ^ l = g ^ l) : ∃ c : ℂ, ∀ z, f z = c * g z := by
  let D := fun (i : ℕ) (z : ℍ) => f z - ζ ^ i * g z
  have hD (i : ℕ) : MDiff (D i) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).sub
      ((differentiableOn_const _).mul (UpperHalfPlane.mdifferentiable_iff.mp hg))
  have hz : ∏ i ∈ Finset.range l, D i = 0 := by
    funext z
    rw [Finset.prod_apply, Pi.zero_apply]
    have he : f z ^ l = g z ^ l := congrFun hp z
    by_cases hg0 : g z = 0
    · have hf0 : f z = 0 := by
        rw [hg0, zero_pow (NeZero.ne l)] at he
        exact (pow_eq_zero_iff (NeZero.ne l)).mp he
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (NeZero.pos l))
      simp [D, hf0, hg0]
    · have hr : (f z / g z) ^ l = 1 := by
        rw [div_pow, he, div_self (pow_ne_zero _ hg0)]
      obtain ⟨i, hi, hi'⟩ := hζ.eq_pow_of_pow_eq_one hr
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_eq_zero.mpr
        ((div_eq_iff hg0).mp hi'.symm))
  obtain ⟨i, _, hi⟩ := (UpperHalfPlane.prod_eq_zero_iff
    (s := Finset.range l) (f := D) (fun i _ => hD i)).mp hz
  exact ⟨ζ ^ i, fun z => sub_eq_zero.mp (congrFun hi z)⟩

private lemma labels_eq_of_links (hx : Label x F) (hy : Label y G)
    {n : ℕ} {H T : ℂ⟦X⟧}
    (ha : MDiff a) (ia : Invariant m a) (hb : MDiff b) (ib : Invariant m b)
    (la : Link n a H) (lb : Link n b T) (hn : H ≠ 0)
    (he : F * H ^ l = G * T ^ l) : x = y := by
  have hF := hx.nonzero
  obtain ⟨u,hu,_,_,fu,tu⟩ := hx
  obtain ⟨v,hv,_,_,fv,tv⟩ := hy
  have du : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  have dv : MDiff v := UpperHalfPlane.mdifferentiable_iff.mpr hv.differentiableOn
  have pu : Link 0 (u^l) F := by
    simpa only [Link,pow_zero,mul_one] using expansion_iff.mpr fu
  have pv : Link 0 (v^l) G := by
    simpa only [Link,pow_zero,mul_one] using expansion_iff.mpr fv
  have h₁ := pu.mul (la.pow l)
  have h₂ := pv.mul (lb.pow l)
  rw [← mul_pow] at h₁ h₂
  have eq : (u*a)^l = (v*b)^l :=
    h₁.same (by rw [he]; exact h₂) (mdiff_pow (mdiff_mul du ha) l) (mdiff_pow (mdiff_mul dv hb) l)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l (NeZero.ne l)
  obtain ⟨c,hc⟩ := root_ratio hζ (mdiff_mul du ha) (mdiff_mul dv hb) eq
  have hn' : u*a ≠ 0 := by
    intro h
    apply h₁.function_ne (mul_ne_zero hF (pow_ne_zero _ hn))
    rw [h,zero_pow (NeZero.ne l)]
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn'
  funext g
  apply ZMod.val_injective l
  apply hζ.pow_inj (x g).val_lt (y g).val_lt
  apply mul_right_cancel₀ (show (u*a) z ≠ 0 from hz)
  calc
    _ = (u*a) (g.val • z) := by
      rw [Pi.mul_apply,Pi.mul_apply,tu,ia,mul_assoc]
    _ = c * (v*b) (g.val • z) := hc _
    _ = ζ ^ (y g).val * (u*a) z := by
      rw [hc z,Pi.mul_apply,Pi.mul_apply,tv,ib]
      change c * (ζ ^ (y g).val * v z * b z) = _
      ring

/-- A geometric root of the quotient identifies the two labels. -/
theorem label_of_root (hU : U * E = qExpansion 1 discriminant)
    (hd : MDiff d) (hi : Invariant m d) (he : AtInfinity d D)
    (hx : Label x F) (hy : Label y G) (w : functionField U D)
    (hw : w.val ^ l = inc ℂ G / inc ℂ F) : x = y := by
  have hf := ne_inc hx.nonzero
  have hg := ne_inc hy.nonzero
  have hu : U ≠ 0 := by
    intro h
    have hδ := delta_expansion.ne_zero delta_holo (fun h' =>
      discriminant_ne_zero UpperHalfPlane.I (congrFun h' _))
    exact hδ (by rw [← hU,h,zero_mul])
  obtain ⟨r,hr,s,hs,hw'⟩ := IntermediateField.mem_adjoin_iff_div.mp w.property
  have hw0 : r / s ≠ 0 := by
    intro h
    rw [hw',h,zero_pow (NeZero.ne l)] at hw
    exact div_ne_zero hg hf hw.symm
  have hr0 : r ≠ 0 := fun h => hw0 (by rw [h,zero_div])
  have hs0 : s ≠ 0 := fun h => hw0 (by rw [h,div_zero])
  have hh : inc ℂ F * r ^ l = inc ℂ G * s ^ l := by
    rw [mul_comm]
    rw [hw',div_pow] at hw
    exact (div_eq_div_iff (pow_ne_zero l hs0) hf).mp hw
  have rr := realise_polynomial hu hU hd hi (expansion_iff.mpr he) hr
  have rs := realise_polynomial hu hU hd hi (expansion_iff.mpr he) hs
  obtain ⟨a,b,n,H,T,ha,ia,hb,ib,la,lb,ea,eb⟩ := rr.aligned rs hU
  have hn : H ≠ 0 := by
    intro h
    rw [h,map_zero] at ea
    exact mul_ne_zero hr0 (pow_ne_zero n (ne_inc hu)) ea
  refine labels_eq_of_links hx hy ha ia hb ib la lb hn ?_
  apply IsFractionRing.injective ℂ⟦X⟧ (Frac ℂ)
  change inc ℂ _ = inc ℂ _
  rw [map_mul,map_mul,map_pow,map_pow,← ea,← eb,mul_pow,mul_pow,
      ← mul_assoc, ← mul_assoc, hh]

end Labels

section ArithmeticComparison

variable {K : Type} [Field K] {l : ℕ} [NeZero l] {x y : Gamma0 m → ZMod l}

theorem arithmetic_comparison (ι : K →+* ℂ) (U D F G : K⟦X⟧) (d : ℍ → ℂ)
    (hU : PowerSeries.map ι U * qExpansion 1 E₄ ^ 3 = qExpansion 1 discriminant)
    (hd : MDiff d) (hi : ∀ (a : Gamma0 m) z, d (a.val • z) = d z)
    (he : AtInfinity d (PowerSeries.map ι D))
    (hx : Label x (PowerSeries.map ι F)) (hy : Label y (PowerSeries.map ι G))
    (hF : inc K F ∈ functionField U D) (hG : inc K G ∈ functionField U D)
    (hw : ∃ w : functionField (PowerSeries.map ι U) (PowerSeries.map ι D),
      w ^ l = extend ι U D (⟨inc K G,hG⟩ / ⟨inc K F,hF⟩)) : x = y := by
  obtain ⟨w,hw⟩ := hw
  refine label_of_root hU hd hi he hx hy w ?_
  rw [map_div₀] at hw
  have heq := congrArg Subtype.val hw
  change w.val ^ l = (extend ι U D ⟨inc K G,hG⟩).val / (extend ι U D ⟨inc K F,hF⟩).val at heq
  rw [extend_inc,extend_inc] at heq
  exact heq

end ArithmeticComparison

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

theorem Coefficients.sheet_injective [IsDomain R] (h : Coefficients δ ε) {ζ ν : R}
    (hζ : IsPrimitiveRoot ζ m) (hν : (m : R) * ν = 1) :
    Injective (sheet δ ε ζ ν (m := m)) :=
  (branch_injective h.zero h.one h.unit hζ hν).comp (equiv m).injective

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

private lemma track_poly (hu : U ≠ 0) (hU : Width m J⁻¹ (PowerSeries.map ι U)) (p : K[X]) :
    Tracks m ι U (fun z => (p.map ι).eval (J z)) (atBase U p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, map_add]
    exact hp.add hq hU
  | monomial n c =>
    rw [Polynomial.map_monomial]
    simp only [Polynomial.eval_monomial]
    change Tracks m ι U (fun z => ι c * J z ^ n)
      (Polynomial.aeval (R := K) (inc K U)⁻¹ (Polynomial.monomial n c))
    rw [Polynomial.aeval_monomial]
    exact (track_C (m := m) (ι := ι) (U := U) c).mul
      ((track_J (m := m) (ι := ι) hu).pow n)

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
  have hD : A1Orbit.AtInfinity (D m) (PowerSeries.map ι (integralSeries K F)) := by
    rw [map_integral]
    exact hF
  obtain ⟨q,hq,h₀,hd,he,hr⟩ := A1Orbit.primitive_orbit m ι _ _ _ hU hn hD
    (D_holo m) (D_invariant m) (D_growth m) (D_injective m)
  exact ⟨F,q,hF,hq,h₀,hd,he,hr⟩

end Identities


section Local

open NumberField

variable {K : Type} [Field K] [NumberField K] {Q : Ideal (𝓞 K)} [Q.IsPrime]

/-- Only the characteristic-zero cusp branches are needed here.
Their primitive phase is fixed by inertia when the level is a unit. -/
structure LocalChart (Q : Ideal (𝓞 K)) [Q.IsPrime] (m : ℕ) [NeZero m] [Fintype (Cusps m)]
    (ι : K →+* ℂ) (δ ε : ℤ⟦X⟧) where
  root : K
  prim : IsPrimitiveRoot root m
  phase_eq : ι root = phase m
  level : (m : 𝓞 K ⧸ Q) ≠ 0
  series : ℤ⟦X⟧
  series_exp : AtInfinity (D m) (PowerSeries.map (Int.castRingHom ℂ) series)
  original : K[X][Y]
  monic : original.Monic
  degree : original.natDegree = Fintype.card (Cusps m)
  analytic : Orbit m ι original
  annihilates : original.aevalAeval
    (inc K (PowerSeries.map (Int.castRingHom K) (δ * ε)))⁻¹
    (inc K (PowerSeries.map (Int.castRingHom K) series)) = 0

variable [Fintype (Cusps m)]

theorem Coefficients.good_chart (h : Coefficients δ ε)
    (ι : K →+* ℂ) {«η» : K} (hη : IsPrimitiveRoot «η» m) (hm : (m : 𝓞 K ⧸ Q) ≠ 0) :
    Nonempty (LocalChart Q m ι δ ε) := by
  obtain ⟨ζ,hζ,hι⟩ := choose_phase m ι hη
  obtain ⟨F,p,hF,hp,_,hd,ho,hr⟩ := h.primitive (m := m) ι
  exact ⟨⟨ζ,hζ,hι,hm,F,hF,p,hp,hd,ho,hr⟩⟩

end Local

end KummerBranches
end

noncomputable section

namespace KummerCusp

open Polynomial
open scoped WithZero Polynomial.Bivariate

variable {R K E L : Type*} [CommRing R] [Field K] [Field E] [Field L]

private theorem dominant_zero (v : Valuation E ℤᵐ⁰) (f : R →+* E)
    (P : R[X]) (h0 : 0 < v (f (P.coeff 0))) (h : ∀ i, v (f (P.coeff i)) ≤ v (f (P.coeff 0)))
    {x : E} (hx : v x < 1) :
    v (P.eval₂ f x) = v (f (P.coeff 0)) := by
  rw [eval₂_eq_sum_range]
  let g := fun i : ℕ => f (P.coeff i) * x ^ i
  have eg : g 0 = f (P.coeff 0) := by simp [g]
  have hm : 0 ∈ Finset.range (P.natDegree + 1) := by simp
  refine (v.map_sum_eq_of_lt (f := g) hm ?_).trans (congrArg v eg)
  intro i hi
  have hne : i ≠ 0 := by simpa using (Finset.mem_sdiff.mp hi).2
  rw [eg]
  change v (f (P.coeff i) * x ^ i) < _
  rw [map_mul,map_pow]
  exact (mul_le_mul_of_nonneg_right (h i) (zero_le)).trans_lt
    ((mul_lt_mul_of_pos_left (pow_lt_one₀ (zero_le) hx hne) h0).trans_eq (mul_one _))

private theorem dominant_lead (v : Valuation E ℤᵐ⁰) (f : R →+* E)
    (P : R[X]) (hd : 0 < v (f (P.coeff P.natDegree)))
    (h : ∀ i, v (f (P.coeff i)) ≤ v (f (P.coeff P.natDegree)))
    {x : E} (hx : 1 < v x) :
    v (P.eval₂ f x) = v (f (P.coeff P.natDegree) * x ^ P.natDegree) := by
  rw [eval₂_eq_sum_range]
  let g := fun i : ℕ => f (P.coeff i) * x ^ i
  have hm : P.natDegree ∈ Finset.range (P.natDegree + 1) := by simp
  refine v.map_sum_eq_of_lt (f := g) hm ?_
  intro i hi
  have hi' : i < P.natDegree := by
    obtain ⟨hle, hne⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hle))
      (by simpa using hne)
  dsimp [g]
  rw [map_mul,map_pow,map_mul,map_pow]
  exact (mul_le_mul_of_nonneg_right (h i) (zero_le)).trans_lt
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hx hi') hd)

theorem unit_criterion (v : Valuation E ℤᵐ⁰) (f : R →+* E)
    (P : R[X]) (hd : 0 < v (f (P.coeff P.natDegree)))
    (h0 : v (f (P.coeff 0)) = v (f (P.coeff P.natDegree)))
    (h : ∀ i, v (f (P.coeff i)) ≤ v (f (P.coeff P.natDegree)))
    {x : E} (hx : P.eval₂ f x = 0) : v x = 1 := by
  rcases lt_trichotomy (v x) 1 with lt | e | gt
  · have he := dominant_zero v f P (hd.trans_eq h0.symm) (fun i => (h i).trans_eq h0.symm) lt
    rw [hx,map_zero,h0] at he
    exact (hd.ne he).elim
  · exact e
  · have he := dominant_lead v f P hd h gt
    rw [hx,map_zero,map_mul,map_pow] at he
    exact ((mul_pos hd (pow_pos (zero_lt_one.trans gt) _)).ne he).elim

variable [Algebra K E] [Algebra K L]

theorem value_at_small (v : Valuation E ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1)
    {u : E} (hu : v u < 1) (P : K[X]) (hp : P ≠ 0) :
    v (aeval u P) = v u ^ P.rootMultiplicity 0 := by
  obtain ⟨Q,he,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at he hq
  have hz : v (algebraMap K E (Q.coeff 0)) = 1 :=
    hv _ (mt X_dvd_iff.mpr hq)
  have h : ∀ i, v (algebraMap K E (Q.coeff i)) ≤ v (algebraMap K E (Q.coeff 0)) := by
    intro i
    rw [hz]
    by_cases hi : Q.coeff i = 0
    · rw [hi,map_zero,map_zero]
      exact zero_le
    · exact (hv _ hi).le
  have hvq : v (aeval u Q) = 1 := by
    rw [aeval_def]
    exact (dominant_zero v _ Q (zero_lt_one.trans_eq hz.symm) h hu).trans hz
  calc
    _ = v (aeval u (X ^ P.rootMultiplicity 0 * Q)) := congrArg (v ∘ aeval u) he
    _ = _ := by rw [map_mul, map_pow, aeval_X, map_mul, map_pow, hvq, mul_one]

theorem transfer_le (v : Valuation E ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1)
    (hw : ∀ c : K, c ≠ 0 → w (algebraMap K L c) = 1)
    {u : E} {U : L} (hu : v u < 1) (hu' : 0 < v u)
    (hU : w U < 1) (hU' : 0 < w U)
    (P Q : K[X]) (hQ : Q ≠ 0)
    (h : w (aeval U P) ≤ w (aeval U Q)) : v (aeval u P) ≤ v (aeval u Q) := by
  by_cases hp : P = 0
  · rw [hp,map_zero,map_zero]
    exact zero_le
  rw [value_at_small w hw hU P hp, value_at_small w hw hU Q hQ,
    pow_le_pow_iff_right_of_lt_one₀ hU' hU] at h
  rw [value_at_small v hv hu P hp, value_at_small v hv hu Q hQ,
    pow_le_pow_iff_right_of_lt_one₀ hu' hu]
  exact h

private theorem split_units (w : Valuation L ℤᵐ⁰) {ι : Type*} (y : ι → L)
    (hy : ∀ i, w (y i) = 1) (s : Finset ι) :
    let P := ∏ i ∈ s, ((X : L[X]) - C (y i))
    w (P.coeff 0) = 1 ∧ ∀ n, w (P.coeff n) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    dsimp only
    rw [Finset.prod_empty]
    constructor
    · simp
    · intro n
      rw [coeff_one]
      split <;> simp
  | insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert hi]
    let Q := ∏ j ∈ s, ((X : L[X]) - C (y j))
    have h0 : w (((X - C (y i)) * Q).coeff 0) = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C,
        zero_sub, map_mul, w.map_neg, hy, one_mul, ← coeff_zero_eq_eval_zero]
      exact ih.1
    refine ⟨h0, ?_⟩
    rintro (_ | n)
    · exact h0.le
    · rw [coeff_X_sub_C_mul]
      apply w.map_sub_le (ih.2 n)
      rw [map_mul,hy,one_mul]
      exact ih.2 (n+1)

section Branches

open Matrix

/-- Simultaneous evaluation on the branches diagonalises multiplication,
so the characteristic polynomial of an arbitrary element splits on them.
The branch values of that arbitrary element may coincide. -/
theorem branch_polynomial (b : PowerBasis K E) (f : Fin b.dim → E →ₐ[K] L)
    (hf : Function.Injective (fun i => f i b.gen)) (z : E) :
    ∃ P : K[X], P.Monic ∧ aeval z P = 0 ∧
      P.map (algebraMap K L) = ∏ i, (X - C (f i z)) := by
  letI : FiniteDimensional K E := b.finite
  let M := Algebra.leftMulMatrix b.basis z
  let V := Matrix.vandermonde fun i => f i b.gen
  let D := Matrix.diagonal fun i => f i z
  let N := M.map (algebraMap K L)
  have hV (i j) : V i j = f i (b.basis j) := by
    unfold V
    rw [Matrix.vandermonde_apply,b.basis_eq_pow,map_pow]
  have eq : V * N = D * V := by
    ext i j
    unfold D N M
    rw [Matrix.mul_apply,Matrix.diagonal_mul,hV]
    have e := congrArg (f i) (b.basis.sum_repr (z * b.basis j))
    rw [map_sum, map_mul (f i) z (b.basis j)] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul,hV,
      map_smul,Algebra.smul_def,mul_comm]
  have hu : IsUnit V := V.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hf))
  have hc : N.charpoly = D.charpoly := by
    obtain ⟨u,eu⟩ := hu
    rw [← eu] at eq
    rw [← Matrix.charpoly_units_conj u N, eq, mul_assoc]
    simp
  refine ⟨M.charpoly,Matrix.charpoly_monic _,?_,?_⟩
  · unfold M
    rw [Algebra.leftMulMatrix_apply,LinearMap.charpoly_toMatrix]
    exact Algebra.aeval_self_charpoly_lmul z
  · rw [← Matrix.charpoly_map]
    exact hc.trans (Matrix.charpoly_diagonal _)

theorem unit_transfer (b : PowerBasis K E) (f : Fin b.dim → E →ₐ[K] L)
    (hf : Function.Injective (fun i => f i b.gen)) (z : E)
    (v : Valuation E ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hcomp : ∀ a : K, w (algebraMap K L a) ≤ 1 → v (algebraMap K E a) ≤ 1)
    (hz : ∀ i, w (f i z) = 1) : v z = 1 := by
  obtain ⟨P,pm,pr,ps⟩ := branch_polynomial b f hf z
  have he (k : ℕ) :
      w (algebraMap K L (P.coeff k)) =
        w ((∏ i, (X - C (f i z))).coeff k) := by
    rw [← ps,coeff_map]
  obtain ⟨h0,hb⟩ := split_units w (fun i => f i z) hz Finset.univ
  have hw : w (algebraMap K L (P.coeff 0)) = 1 := (he 0).trans h0
  have hv0 : v (algebraMap K E (P.coeff 0)) = 1 := by
    have hn : P.coeff 0 ≠ 0 := by
      intro h
      rw [h,map_zero,map_zero] at hw
      exact zero_ne_one hw
    have hpos : 0 < v (algebraMap K E (P.coeff 0)) :=
      zero_lt_iff.mpr (v.ne_zero_iff.mpr (fun h => hn ((algebraMap K E).injective (h.trans (map_zero _).symm))))
    have hinv := hcomp (P.coeff 0)⁻¹ (by rw [map_inv₀,map_inv₀,hw,inv_one])
    rw [map_inv₀,map_inv₀,inv_le_one₀ hpos] at hinv
    exact le_antisymm (hcomp _ hw.le) hinv
  have hd : v (algebraMap K E (P.coeff P.natDegree)) = 1 := by
    rw [show P.coeff P.natDegree = 1 from pm.leadingCoeff, map_one, map_one]
  refine unit_criterion v (algebraMap K E) P (zero_lt_one.trans_eq hd.symm)
      (hv0.trans hd.symm) ?_ pr
  intro i
  rw [hd]
  exact hcomp _ ((he i).trans_le (hb i))

end Branches


/-- Valuations at the same rational parameter compare values with one in
the same way. Their choices of integral scale can be different. -/
theorem parameter_transfer (v w : Valuation E ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1)
    (hw : ∀ c : K, c ≠ 0 → w (algebraMap K E c) = 1)
    {u : E} (hu : v u < 1) (hu' : 0 < v u)
    (hU : w u < 1) (hU' : 0 < w u)
    (hgen : ∀ a : E, ∃ P Q : K[X], a = aeval u P / aeval u Q)
    (x : E) (hx : w x ≤ 1) : v x ≤ 1 := by
  by_cases hn : x = 0
  · rw [hn,map_zero]
    exact zero_le
  obtain ⟨P,Q,he⟩ := hgen x
  have hq : aeval u Q ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact hn he
  have hQ : Q ≠ 0 := by
    intro h
    exact hq (by rw [h, map_zero])
  have hwp : 0 < w (aeval u Q) := zero_lt_iff.mpr (w.ne_zero_iff.mpr hq)
  have hvp : 0 < v (aeval u Q) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hq)
  rw [he, map_div₀, div_le_one₀ hwp] at hx
  rw [he, map_div₀, div_le_one₀ hvp]
  exact transfer_le v w hv hw hu hu' hU hU' P Q hQ hx

theorem ratio_unit {B : Type*} [Field B] [Algebra K B] [Algebra B E] [Algebra B L]
    (b : PowerBasis B E) (f : Fin b.dim → E →ₐ[B] L)
    (hf : Function.Injective fun i => f i b.gen)
    (v : Valuation E ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap B E (algebraMap K B c)) = 1)
    (hw : ∀ c : K, c ≠ 0 → w (algebraMap B L (algebraMap K B c)) = 1)
    {u : B} (hu : v (algebraMap B E u) < 1) (hu' : 0 < v (algebraMap B E u))
    (hU : w (algebraMap B L u) < 1) (hU' : 0 < w (algebraMap B L u))
    (hgen : ∀ a : B, ∃ P Q : K[X], a = aeval u P / aeval u Q)
    (σ : L ≃+* L) (hσ : ∀ a, w (σ a) = w a)
    {F G : E} (hF : F ≠ 0) (he : ∀ i, f i G = σ (f i F)) :
    v (G / F) = 1 := by
  have hcomp : ∀ a : B, w (algebraMap B L a) ≤ 1 → v (algebraMap B E a) ≤ 1 :=
    parameter_transfer (v.comap (algebraMap B E)) (w.comap (algebraMap B L))
      hv hw (u := u) hu hu' hU hU' hgen
  apply unit_transfer b f hf _ v w hcomp
  intro i
  have hi : w (f i F) ≠ 0 := w.ne_zero_iff.mpr (by
    intro h
    exact hF ((f i).injective (h.trans (map_zero _).symm)))
  rw [map_div₀, he, map_div₀, hσ, div_self hi]

end KummerCusp

namespace A1Restriction

open Polynomial

variable {K E S : Type*} [Field K] [Field E] [Field S] [Algebra K E] [Algebra K S]
  {I : Type*} [Fintype I]

theorem basis (y : E) (hy : IntermediateField.adjoin K ({y} : Set E) = ⊤)
    (P : K[X]) (hP : P ≠ 0) (hr : aeval y P = 0) :
    ∃ b : PowerBasis K E, b.gen = y := by
  have h : IsAlgebraic K y := ⟨P,hP,hr⟩
  let e := (IntermediateField.equivOfEq hy).trans IntermediateField.topEquiv
  exact ⟨(IntermediateField.adjoin.powerBasis h.isIntegral).map e, rfl⟩

theorem restrict_basis (b : PowerBasis K E) (P : K[X]) (hr : aeval b.gen P = 0)
    (F : I → S) (hi : Function.Injective F)
    (he : P.map (algebraMap K S) = ∏ i, (X - C (F i))) :
    ∃ g : (E →ₐ[K] S) ↪ I, b.dim = Nat.card (E →ₐ[K] S) ∧
      ∀ φ : E →ₐ[K] S, φ b.gen = F (g φ) := by
  classical
  have hn : P.map (algebraMap K S) ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hs : (P.map (algebraMap K S)).Splits := by
    rw [he]
    exact Polynomial.Splits.prod (fun i _ => Polynomial.Splits.X_sub_C _)
  have hd := Polynomial.map_dvd (algebraMap K S) (minpoly.dvd K b.gen hr)
  have sep : IsSeparable K b.gen := by
    apply (Polynomial.separable_map (algebraMap K S)).mp
    apply Polynomial.Separable.of_dvd _ hd
    rw [he]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hi
  have hcard := AlgHom.natCard_of_powerBasis b sep (hs.of_dvd hn hd)
  have hex (φ : E →ₐ[K] S) : ∃ i : I, φ b.gen = F i := by
    have h : (P.map (algebraMap K S)).eval (φ b.gen) = 0 := by
      rw [eval_map_algebraMap, aeval_algHom_apply, hr, _root_.map_zero]
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at h
    obtain ⟨i,_,h⟩ := h
    rw [eval_sub, eval_X, eval_C] at h
    exact ⟨i,sub_eq_zero.mp h⟩
  choose g hg using hex
  have gi : Function.Injective g := by
    intro φ ψ h
    apply b.algHom_ext
    rw [hg,hg,h]
  exact ⟨⟨g,gi⟩,hcard.symm,hg⟩

theorem indexed_embeddings (b : PowerBasis K E) (P : K[X]) (hr : aeval b.gen P = 0)
    (F : I → S) (hi : Function.Injective F)
    (he : P.map (algebraMap K S) = ∏ i, (X - C (F i))) :
    ∃ (e : Fin b.dim ≃ (E →ₐ[K] S)) (g : Fin b.dim ↪ I),
      ∀ i, e i b.gen = F (g i) := by
  classical
  obtain ⟨g,hg,hφ⟩ := restrict_basis b P hr F hi he
  letI : Fintype (E →ₐ[K] S) := Fintype.ofInjective g g.injective
  let e : Fin b.dim ≃ (E →ₐ[K] S) := Fintype.equivOfCardEq
    ((Fintype.card_fin b.dim).trans (hg.trans Nat.card_eq_fintype_card))
  exact ⟨e,e.toEmbedding.trans g,fun i => hφ (e i)⟩

end A1Restriction

namespace A1Cusp

open scoped Polynomial Polynomial.Bivariate WithZero

section Transfer

variable {K E S : Type*} [Field K] [Field E] [Field S] [Algebra K E] [Algebra K S]

private lemma rational_parameter (u : E) :
    let B := IntermediateField.adjoin K ({u} : Set E)
    let U : B := ⟨u,IntermediateField.subset_adjoin K _ (Set.mem_singleton u)⟩
    ∀ x : B, ∃ p q : K[X], x = Polynomial.aeval U p / Polynomial.aeval U q := by
  intro B U x
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K x.val).mp x.property
  refine ⟨p,q,?_⟩
  apply B.val.injective
  rw [map_div₀]
  change B.val x = B.val (Polynomial.aeval U p) / B.val (Polynomial.aeval U q)
  rw [← Polynomial.aeval_algHom_apply B.val U p, ← Polynomial.aeval_algHom_apply B.val U q]
  exact he

private lemma single_generator (u y : E)
    (hg : IntermediateField.adjoin K ({u,y} : Set E) = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin K ({u} : Set E)) ({y} : Set E) = ⊤ := by
  let B := IntermediateField.adjoin K ({u} : Set E)
  let A := IntermediateField.adjoin B ({y} : Set E)
  apply top_unique
  intro x hxTop
  clear hxTop
  change x ∈ A
  have hx : x ∈ IntermediateField.adjoin K ({u,y} : Set E) := by rw [hg]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases (show z = u ∨ z = y by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz)
      with he | he
    · rw [he]
      exact A.algebraMap_mem (⟨u,IntermediateField.subset_adjoin K _
        (Set.mem_singleton u)⟩ : B)
    · rw [he]
      exact IntermediateField.subset_adjoin B _ (Set.mem_singleton y)
  | algebraMap c => exact A.algebraMap_mem (algebraMap K B c)
  | add x y _ _ hx hy => exact A.add_mem hx hy
  | inv x _ hx => exact A.inv_mem hx
  | mul x y _ _ hx hy => exact A.mul_mem hx hy

-- The arithmetic action need not preserve the chosen branch. Its action
-- on coefficients commutes with each branch map because the two
-- generators have fixed images on every branch.
private lemma conjugate_on_branch (u y : E)
    (hg : IntermediateField.adjoin K ({u,y} : Set E) = ⊤)
    (A : E →ₐ[K] S) (f : E →+* S) (hf : ∀ c : K, f (algebraMap K E c) = algebraMap K S c)
    (σ : K ≃+* K) (s : S ≃+* S)
    (hs : ∀ c : K, s (algebraMap K S c) = algebraMap K S (σ c))
    (hau : s (A u) = A u) (hay : s (A y) = A y)
    (hfu : s (f u) = f u) (hfy : s (f y) = f y)
    {F G : E} (h : A G = s (A F)) : f G = s (f F) := by
  have lift (x : E) (hx : x ∈ IntermediateField.adjoin K ({u,y} : Set E)) :
      ∃ z, A z = s (A x) ∧ f z = s (f x) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      rcases (show z = u ∨ z = y by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz)
        with he | he
      · rw [he]
        exact ⟨u,hau.symm,hfu.symm⟩
      · rw [he]
        exact ⟨y,hay.symm,hfy.symm⟩
    | algebraMap c =>
      exact ⟨algebraMap K E (σ c), by rw [A.commutes,A.commutes,hs], by rw [hf,hf,hs]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,ha'⟩ := hx
      obtain ⟨b,hb,hb'⟩ := hy
      exact ⟨a+b, by rw [map_add,ha,hb,map_add,map_add], by rw [map_add,ha',hb',map_add,map_add]⟩
    | inv x _ hx =>
      obtain ⟨a,ha,ha'⟩ := hx
      exact ⟨a⁻¹, by rw [map_inv₀,ha,map_inv₀,map_inv₀],
        by rw [map_inv₀,ha',map_inv₀,map_inv₀]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,ha'⟩ := hx
      obtain ⟨b,hb,hb'⟩ := hy
      exact ⟨a*b, by rw [map_mul,ha,hb,map_mul,map_mul], by rw [map_mul,ha',hb',map_mul,map_mul]⟩
  obtain ⟨z,hz,hz'⟩ := lift F (by rw [hg]; trivial)
  rw [A.injective (h.trans hz.symm)]
  exact hz'

private lemma map_param (P : K[X][Y]) (u : E) (f : E →ₐ[K] S) :
    (P.map (Polynomial.aeval u).toRingHom).map f.toRingHom =
      P.map (Polynomial.aeval (f u)).toRingHom := by
  rw [Polynomial.map_map,Polynomial.aeval_algHom]
  rfl

theorem transfer {I : Type*} [Fintype I] (u d : E) (hu : u ≠ 0)
    (hg : IntermediateField.adjoin K ({u,u*d} : Set E) = ⊤)
    (A T : E →ₐ[K] S) (P : K[X][Y]) (hm : P.Monic)
    (hr : (P.map (Polynomial.aeval (u⁻¹)).toRingHom).eval d = 0)
    (sheets : I → S) (hi : Function.Injective sheets)
    (hp : (P.map (Polynomial.aeval ((T u)⁻¹)).toRingHom).scaleRoots (T u) =
      ∏ i, (Polynomial.X - Polynomial.C (sheets i)))
    (σ : K ≃+* K) (s : S ≃+* S)
    (hs : ∀ c : K, s (algebraMap K S c) = algebraMap K S (σ c))
    (hau : s (A u) = A u) (had : s (A d) = A d)
    (htu : s (T u) = T u) (hY : ∀ i, s (sheets i) = sheets i)
    (v : Valuation E ℤᵐ⁰) (w : Valuation S ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1)
    (hw : ∀ c : K, c ≠ 0 → w (algebraMap K S c) = 1)
    (hvj : 1 < v (u⁻¹)) (hwU : w (T u) < 1) (hws : ∀ a, w (s a) = w a)
    {F G : E} (hF : F ≠ 0) (hG : A G = s (A F)) :
    v (G / F) = 1 := by
  let B := IntermediateField.adjoin K ({u} : Set E)
  let U : B := ⟨u,IntermediateField.subset_adjoin K _ (Set.mem_singleton u)⟩
  let t : B →ₐ[K] S := T.comp B.val
  letI : Algebra B S := t.toRingHom.toAlgebra
  let Q := P.map (Polynomial.aeval (U⁻¹)).toRingHom
  let R := Q.scaleRoots U
  have hQ : Q.Monic := hm.map _
  have hR : R ≠ 0 := ((Polynomial.monic_scaleRoots_iff _).mpr hQ).ne_zero
  have hr' : Polynomial.aeval d Q = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    change ((P.map (Polynomial.aeval (U⁻¹)).toRingHom).map B.val.toRingHom).eval d = 0
    rw [map_param, map_inv₀]
    exact hr
  have hr'' : Polynomial.aeval (u*d) R = 0 :=
    Polynomial.scaleRoots_aeval_eq_zero (r := U) hr'
  have hp' : R.map (algebraMap B S) = ∏ i, (Polynomial.X - Polynomial.C (sheets i)) := by
    change (Q.scaleRoots U).map t.toRingHom = _
    rw [Polynomial.map_scaleRoots _ _ _ (by rw [hQ.leadingCoeff, map_one]; exact one_ne_zero)]
    unfold Q
    rw [map_param, map_inv₀]
    exact hp
  obtain ⟨b,hb⟩ := A1Restriction.basis (u*d) (single_generator u (u*d) hg) R hR hr''
  obtain ⟨e,g,he⟩ := A1Restriction.indexed_embeddings b R (by rwa [hb]) sheets hi hp'
  have hei : Function.Injective (fun i => e i b.gen) := by
    intro i k h
    apply g.injective
    apply hi
    exact (he i).symm.trans ((show e i b.gen = e k b.gen from h).trans (he k))
  have hve : 0 < v u := zero_lt_iff.mpr (v.ne_zero_iff.mpr hu)
  have hwe : 0 < w (T u) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr ((map_ne_zero_iff _ T.injective).mpr hu))
  rw [map_inv₀, one_lt_inv₀ hve] at hvj
  have hwk : ∀ c : K, c ≠ 0 → w (algebraMap B S (algebraMap K B c)) = 1 := by
    intro c hc
    change w (T (algebraMap K E c)) = 1
    rw [T.commutes]
    exact hw c hc
  refine KummerCusp.ratio_unit (K := K) b e hei v w hv hwk (u := U)
    hvj hve hwU hwe (rational_parameter (K := K) u) s hws hF ?_
  intro i
  have hf (c : K) : e i (algebraMap K E c) = algebraMap K S c :=
    ((e i).commutes (algebraMap K B c)).trans (T.commutes c)
  have hu' : e i u = T u := (e i).commutes U
  have hy : e i (u*d) = sheets (g i) := by rw [← hb]; exact he i
  refine conjugate_on_branch u (u*d) hg A (e i).toRingHom hf σ s hs hau ?_ ?_ ?_ hG
  · rw [map_mul,map_mul,hau,had]
  · change s (e i u) = e i u
    rw [hu',htu]
  · change s (e i (u*d)) = e i (u*d)
    rw [hy,hY]

end Transfer

end A1Cusp

namespace A1Cusp

open scoped PowerSeries WithZero Polynomial Polynomial.Bivariate

section Formal

variable {K : Type} [Field K]

private abbrev Frac (K : Type) [Field K] := FractionRing K⟦X⟧
private abbrev inc (K : Type) [Field K] := algebraMap K⟦X⟧ (Frac K)

private def adic (K : Type) [Field K] : Valuation (Frac K) ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal K⟦X⟧).valuation (Frac K)

private lemma adic_unit {f : K⟦X⟧} (hf : IsUnit f) : adic K (inc K f) = 1 := by
  unfold adic inc
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  change f ∉ IsLocalRing.maximalIdeal K⟦X⟧
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  exact hf

private lemma adic_constant (c : K) (hc : c ≠ 0) :
    adic K (algebraMap K (Frac K) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K)]
  exact adic_unit ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K K⟦X⟧))

private lemma adic_small (U : K⟦X⟧) (h : PowerSeries.constantCoeff U = 0) :
    adic K (inc K U) < 1 := by
  unfold adic inc
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  change U ∈ IsLocalRing.maximalIdeal K⟦X⟧
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  exact h

private lemma adic_series (σ : K →+* K) (f : K⟦X⟧) :
    adic K (inc K (PowerSeries.map σ f)) = adic K (inc K f) := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    hf PowerSeries.X_irreducible
  rw [hu]
  simp only [map_mul, map_pow, PowerSeries.map_X, adic_unit u.isUnit,
    adic_unit (u.isUnit.map (PowerSeries.map σ))]

private lemma adic_invariant (σ : K →+* K) (x : Frac K) :
    adic K (A1Orbit.seriesExtension σ x) = adic K x := by
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective K⟦X⟧ x
  rw [← h]
  change adic K (A1Orbit.seriesExtension σ (inc K a / inc K b)) =
    adic K (inc K a / inc K b)
  rw [map_div₀,A1Orbit.seriesExtension_apply,A1Orbit.seriesExtension_apply,
    map_div₀,map_div₀,adic_series,adic_series]

private lemma series_surjective (σ : K ≃+* K) :
    Function.Surjective (A1Orbit.seriesExtension σ.toRingHom) := by
  have hi (f : K⟦X⟧) :
      A1Orbit.seriesExtension σ.toRingHom
        (A1Orbit.seriesExtension σ.symm.toRingHom (inc K f)) = inc K f := by
    rw [A1Orbit.seriesExtension_apply,A1Orbit.seriesExtension_apply]
    apply congrArg (inc K)
    apply PowerSeries.ext
    intro i
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map]
    exact σ.apply_symm_apply _
  intro x
  refine ⟨A1Orbit.seriesExtension σ.symm.toRingHom x,?_⟩
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective K⟦X⟧ x
  rw [← h]
  change A1Orbit.seriesExtension σ.toRingHom
    (A1Orbit.seriesExtension σ.symm.toRingHom (inc K a / inc K b)) = inc K a / inc K b
  rw [map_div₀,map_div₀,hi,hi]

private def conjugate (σ : K ≃+* K) : Frac K ≃+* Frac K :=
  RingEquiv.ofBijective (A1Orbit.seriesExtension σ.toRingHom)
    ⟨RingHom.injective _, series_surjective σ⟩

private lemma conjugate_inc (σ : K ≃+* K) (F : K⟦X⟧) :
    conjugate σ (inc K F) = inc K (PowerSeries.map σ.toRingHom F) :=
  A1Orbit.seriesExtension_apply σ.toRingHom F

variable (m : ℕ) [NeZero m]

private lemma expand_injective :
    Function.Injective (PowerSeries.expand m (NeZero.ne m) (R := K)).toRingHom := by
  intro f g h
  apply PowerSeries.ext
  intro i
  change PowerSeries.expand m (NeZero.ne m) f = PowerSeries.expand m (NeZero.ne m) g at h
  have h' := congrArg (PowerSeries.coeff (m*i)) h
  simpa only [PowerSeries.coeff_expand_mul] using h'

private def widthMap : Frac K →+* Frac K :=
  IsFractionRing.map (j := (PowerSeries.expand m (NeZero.ne m) (R := K)).toRingHom)
    (expand_injective (K := K) m)

private lemma widthMap_inc (F : K⟦X⟧) :
    widthMap m (inc K F) = inc K (PowerSeries.expand m (NeZero.ne m) F) := by
  unfold widthMap IsFractionRing.map inc
  rw [IsLocalization.map_eq] <;> rfl

private def width : Frac K →ₐ[K] Frac K :=
  { widthMap (K := K) m with
    commutes' := by
      intro c
      rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (Frac K)]
      change widthMap m (inc K (PowerSeries.C c)) = inc K (PowerSeries.C c)
      rw [widthMap_inc, PowerSeries.expand_C] }

private lemma width_inc (F : K⟦X⟧) :
    width m (inc K F) = inc K (PowerSeries.expand m (NeZero.ne m) F) :=
  widthMap_inc m F

end Formal

section Model

variable {K : Type} [Field K]

private def parameter (U D : K⟦X⟧) : A1Orbit.functionField U D :=
  (⟨(inc K U)⁻¹,A1Orbit.j_mem U D⟩ : A1Orbit.functionField U D)⁻¹

private def primitive (U D : K⟦X⟧) : A1Orbit.functionField U D :=
  ⟨inc K D,A1Orbit.generator_mem U D⟩

private lemma parameter_val (U D : K⟦X⟧) : (parameter U D).val = inc K U :=
  inv_inv _

private lemma generated (U D : K⟦X⟧) (hu : parameter U D ≠ 0) :
    IntermediateField.adjoin K
      ({parameter U D,parameter U D * primitive U D} : Set (A1Orbit.functionField U D)) = ⊤ := by
  let E := A1Orbit.functionField U D
  let u := parameter U D
  let d := primitive U D
  let B := IntermediateField.adjoin K ({u,u*d} : Set E)
  have h1 : u ∈ B := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have h2 : u*d ∈ B := IntermediateField.subset_adjoin K _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : d ∈ B := by
    have he := B.mul_mem (B.inv_mem h1) h2
    rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul] at he
    exact he
  have lift (x : Frac K) (hx : x ∈ A1Orbit.functionField U D) :
      ∃ y : E, y ∈ B ∧ y.val = x := by
    unfold A1Orbit.functionField at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      rcases (show z = (inc K U)⁻¹ ∨ z = inc K D by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz) with he | he
      · refine ⟨u⁻¹,B.inv_mem h1,?_⟩
        change (parameter U D).val⁻¹ = z
        rw [parameter_val,he]
      · exact ⟨d,hd,he.symm⟩
    | algebraMap c => exact ⟨algebraMap K E c,B.algebraMap_mem c,rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,B.add_mem ha hb,rfl⟩
    | inv x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨a⁻¹,B.inv_mem ha,rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a*b,B.mul_mem ha hb,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := lift x.val x.property
  have hxy : y = x := Subtype.ext he
  exact hxy ▸ hy

private lemma bieval (x y : Frac K) (p : K[X][Y]) :
    p.aevalAeval x y = (p.map (Polynomial.aeval (R := K) x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Polynomial.map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalAeval_C,
      Polynomial.aevalAeval_Y, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] <;> rfl

private lemma root_on_model (U D : K⟦X⟧) (P : K[X][Y])
    (hr : P.aevalAeval (inc K U)⁻¹ (inc K D) = 0) :
    (P.map (Polynomial.aeval (parameter U D)⁻¹).toRingHom).eval (primitive U D) = 0 := by
  let A := (A1Orbit.functionField U D).val
  apply A.injective
  rw [map_zero]
  change A.toRingHom _ = _
  rw [← Polynomial.eval_map_apply,map_param,map_inv₀]
  change (P.map (Polynomial.aeval (parameter U D).val⁻¹).toRingHom).eval (inc K D) = 0
  rw [parameter_val, ← bieval]
  exact hr

/-- The unregularised generator is D and the split generator is U·D.
Coefficientwise conjugation fixes every regularised sheet. -/
theorem pole {I : Type} [Fintype I] (m : ℕ) [NeZero m] (U D : K⟦X⟧)
    (h0 : PowerSeries.constantCoeff U = 0)
    (P : K[X][Y]) (hm : P.Monic)
    (hr : P.aevalAeval (inc K U)⁻¹ (inc K D) = 0)
    (sheets : I → K⟦X⟧) (hi : Function.Injective sheets)
    (hp : let V := inc K (PowerSeries.expand m (NeZero.ne m) U);
      (P.map (Polynomial.aeval (V⁻¹)).toRingHom).scaleRoots V =
        ∏ i, (Polynomial.X - Polynomial.C (inc K (sheets i))))
    (σ : K ≃+* K) (hσU : PowerSeries.map σ.toRingHom U = U)
    (hσD : PowerSeries.map σ.toRingHom D = D)
    (hσY : ∀ i, PowerSeries.map σ.toRingHom (sheets i) = sheets i)
    (v : Valuation (A1Orbit.functionField U D) ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K (A1Orbit.functionField U D) c) = 1)
    (hvj : 1 < v ⟨(inc K U)⁻¹,A1Orbit.j_mem U D⟩)
    {F G : A1Orbit.functionField U D} (hF : F ≠ 0)
    (hG : G.val = A1Orbit.seriesExtension σ.toRingHom F.val) :
    v (G / F) = 1 := by
  let A := (A1Orbit.functionField U D).val
  let T := (width (K := K) m).comp A
  let u := parameter U D
  let d := primitive U D
  let V := PowerSeries.expand m (NeZero.ne m) U
  have hvj' : 1 < v (u⁻¹) := by
    unfold u parameter
    rw [inv_inv]
    exact hvj
  have hu : u ≠ 0 := by
    intro e
    rw [e,inv_zero,map_zero] at hvj'
    exact (not_lt.mpr zero_le_one) hvj'
  have hA : A u = inc K U := parameter_val U D
  have hT : T u = inc K V := by
    rw [show T u = width m (A u) from rfl,hA,width_inc]
  have hY : Function.Injective (fun i => inc K (sheets i)) :=
    (IsFractionRing.injective K⟦X⟧ (Frac K)).comp hi
  have hs : ∀ c : K, conjugate σ (algebraMap K (Frac K) c) = algebraMap K (Frac K) (σ c) :=
    A1Orbit.seriesExtension_constant σ.toRingHom
  have hTσ : conjugate σ (T u) = T u := by
    rw [hT, conjugate_inc]
    unfold V
    rw [PowerSeries.map_expand,hσU]
  refine transfer u d hu (generated U D hu) A T P hm (root_on_model U D P hr)
    (fun i => inc K (sheets i)) hY ?_ σ (conjugate σ) hs ?_ ?_ hTσ ?_
    v (adic K) hv adic_constant hvj' ?_ (adic_invariant σ.toRingHom) hF hG
  · rw [hT]
    exact hp
  · rw [hA, conjugate_inc, hσU]
  · change conjugate σ (inc K D) = inc K D
    rw [conjugate_inc, hσD]
  · intro i
    rw [conjugate_inc, hσY]
  · rw [hT]
    apply adic_small
    unfold V
    rw [PowerSeries.constantCoeff_expand, h0]

end Model

end A1Cusp

namespace A1Cusp

open NumberField KummerBranches
open scoped WithZero PowerSeries Polynomial Polynomial.Bivariate

variable {K : Type} [Field K] [CharZero K] {m : ℕ} [NeZero m] [Fintype (Cusps m)]
  {δ ε : ℤ⟦X⟧}

private lemma integral_fixed (σ : K ≃+* K) (f : ℤ⟦X⟧) :
    PowerSeries.map σ.toRingHom (PowerSeries.map (Int.castRingHom K) f) =
      PowerSeries.map (Int.castRingHom K) f := by
  apply PowerSeries.ext
  intro i
  simp only [PowerSeries.coeff_map]
  exact map_intCast σ.toRingHom _

theorem ratio_coefficients (h : Coefficients δ ε) (ι : K →+* ℂ)
    (D : ℤ⟦X⟧) (P : K[X][Y]) (hp : P.Monic)
    (hd : P.natDegree = Fintype.card (Cusps m)) (ho : Orbit m ι P)
    (hr : P.aevalAeval (inc K (PowerSeries.map (Int.castRingHom K) (δ*ε)))⁻¹
      (inc K (PowerSeries.map (Int.castRingHom K) D)) = 0)
    {ζ : K} (hζ : ι ζ = phase m)
    (σ : K ≃+* K) (hσ : ∀ x : Cusps m,
      PowerSeries.map σ.toRingHom (sheet δ ε ζ (m : K)⁻¹ x) = sheet δ ε ζ (m : K)⁻¹ x) :
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    let d := PowerSeries.map (Int.castRingHom K) D
    let E := A1Orbit.functionField U d
    ∀ (v : Valuation E ℤᵐ⁰), (∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) →
      1 < v ⟨(inc K U)⁻¹,A1Orbit.j_mem U d⟩ →
      ∀ (F G : E), F ≠ 0 → G.val = A1Orbit.seriesExtension σ.toRingHom F.val →
      v (G / F) = 1 := by
  intro U d E v hv hj F G hF hG
  have h0 : PowerSeries.constantCoeff U = 0 := by
    unfold U
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h.base_leading.1, map_zero]
  have hz : IsPrimitiveRoot ζ m := by
    apply IsPrimitiveRoot.of_map_of_injective _ ι.injective
    rw [hζ]
    exact primitive_phase m
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  exact pole m U d h0 P hp hr (sheet δ ε ζ (m : K)⁻¹)
    (h.sheet_injective hz (mul_inv_cancel₀ hn)) (h.split hζ ho hp hd)
    σ (integral_fixed σ _) (integral_fixed σ _) hσ v hv hj hF hG

/-- Inertia fixes the valuations of the representative along all arithmetic
branches over the pole of j, including components not rational over K. -/
theorem ratio_chart [NumberField K] {Q : Ideal (𝓞 K)} [Q.IsPrime]
    {ι : K →+* ℂ} (h : Coefficients δ ε) (C : LocalChart Q m ι δ ε)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ∈ Q.inertia (K ≃ₐ[ℚ] K)) :
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    let d := PowerSeries.map (Int.castRingHom K) C.series
    let E := A1Orbit.functionField U d
    ∀ (v : Valuation E ℤᵐ⁰), (∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) →
      1 < v ⟨(inc K U)⁻¹,A1Orbit.j_mem U d⟩ →
      ∀ (F G : E), F ≠ 0 → G.val = A1Orbit.seriesExtension σ.toRingHom F.val →
      v (G / F) = 1 := by
  exact ratio_coefficients h ι C.series C.original C.monic C.degree C.analytic C.annihilates
    C.phase_eq σ.toRingEquiv (fun x => inertia_branch δ ε C.prim Q C.level σ hσ (equiv m x))

end A1Cusp

section FiniteCentres

open Polynomial
open scoped WithZero Polynomial.Bivariate

namespace KummerCusp

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem generic_value (v : Valuation E ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) {j : E}
    (hj : v j ≤ 1) (hg : ∀ m : K[X], Irreducible m → m.Monic → ¬ v (aeval j m) < 1)
    (p : K[X]) (hp : p ≠ 0) : v (aeval j p) = 1 := by
  classical
  have hb : ∀ q : K[X], v (aeval j q) ≤ 1 := by
    intro q
    rw [aeval_def,eval₂_eq_sum_range]
    apply v.map_sum_le
    intro i _
    rw [v.map_mul,_root_.map_pow]
    have hv' : v (algebraMap K E (q.coeff i)) ≤ 1 := by
      by_cases h : q.coeff i = 0
      · rw [h,map_zero,map_zero]
        exact zero_le
      exact (hv _ h).le
    exact mul_le_one₀ hv' (zero_le) (pow_le_one₀ (zero_le) hj)
  have unit (q : K[X]) (hq : IsUnit q) : v (aeval j q) = 1 := by
    obtain ⟨c,hc,rfl⟩ := Polynomial.isUnit_iff.mp hq
    rw [aeval_C]
    exact hv _ hc.ne_zero
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit a ha => exact unit _ ha
  | mul a i ha hi ih =>
    have hn : v (aeval j (normalize i)) = 1 :=
      le_antisymm (hb _) (le_of_not_gt (hg _ ((normalize_associated i).irreducible_iff.mpr hi)
        (monic_normalize hi.ne_zero)))
    obtain ⟨d,hd⟩ := normalize_associated i
    have hi' : v (aeval j i) = 1 := by
      calc
        _ = v (aeval j (normalize i * d.val)) := congrArg (fun p => v (aeval j p)) hd.symm
        _ = _ := by rw [_root_.map_mul, v.map_mul, hn, unit _ d.isUnit, one_mul]
    rw [_root_.map_mul, v.map_mul, hi', ih ha, one_mul]

theorem finite_or_generic (v : Valuation E ℤᵐ⁰)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) {j F : E}
    (hj : v j ≤ 1) (P : K[X][Y]) (pm : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (he : P.eval₂ (aeval j).toRingHom F = 0) :
    v F = 1 ∨ ∃ m : K[X], Irreducible m ∧ m.Monic ∧ v (aeval j m) < 1 := by
  by_cases h : ∃ m : K[X], Irreducible m ∧ m.Monic ∧ v (aeval j m) < 1
  · exact Or.inr h
  have gen : ∀ q : K[X], q ≠ 0 → v (aeval j q) = 1 :=
    generic_value v hv hj (fun m hi hm hw => h ⟨m,hi,hm,hw⟩)
  have hd := gen _ (show P.coeff P.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr pm.ne_zero)
  refine Or.inl (unit_criterion v _ P (zero_lt_one.trans_eq hd.symm)
    ((gen _ h0).trans hd.symm) ?_ he)
  intro i
  by_cases heq : P.coeff i = 0
  · rw [heq,map_zero,map_zero]
    exact zero_le
  exact (gen _ heq).le.trans_eq hd.symm

end KummerCusp

end FiniteCentres

noncomputable section
namespace A1Ramification

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set ModularForm
open scoped MatrixGroups Manifold ModularForm

private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'

def J (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

private lemma e_move (A : SL(2, ℤ)) (z : ℍ) :
    E₄ (A • z) = denom A z ^ (4 : ℕ) * E₄ z := by
  have hh : E₄ (A • z) = denom A z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₄ (γ := (A : GL (Fin 2) ℝ)) ⟨A,rfl⟩ z
  simpa only [zpow_ofNat] using hh

private lemma J_holo : MDiff J := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact ((UpperHalfPlane.mdifferentiable_iff.mp (show MDiff (E₄ : ℍ → ℂ) from
    E₄.holo')).pow 3).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma J_move (A : SL(2, ℤ)) (z : ℍ) : J (A • z) = J z := by
  rw [J, J, e_move, delta_move, zpow_ofNat, mul_pow, ← pow_mul,
    show (4 : ℕ) * 3 = 12 by rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero _ _))]

section Ramification

open ModularForm
open scoped ModularForm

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
  have hq' : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  exact (h.analyticAt (Metric.isOpen_ball.mem_nhds hq')).pow 3

private def j : ℂ → ℂ := J ∘ ofComplex

private lemma j_analytic (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ j z :=
  (UpperHalfPlane.mdifferentiable_iff.mp J_holo).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)

open OnePoint in
private lemma J_surj : Function.Surjective J := by
  intro c
  by_contra hc
  have hne (z : ℍ) : J z - c ≠ 0 := sub_ne_zero.mpr (fun hz => hc ⟨z, hz⟩)
  let F := fun z : ℍ => (J z - c)⁻¹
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
      have hi : J z - c = (E₄ z ^ 3 - c * discriminant z) / discriminant z := by
        rw [J, sub_div, mul_div_cancel_right₀ _ (discriminant_ne_zero _)]
      rw [show F z = (J z - c)⁻¹ from rfl, hi, inv_div]
    rw [he]
    have hlim := hd.div (ht.sub (hd.const_mul c))
      (by simp : (1 : ℂ) - c * 0 ≠ 0)
    rw [zero_div] at hlim
    exact hlim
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

section Wronskian

private abbrev κ : ℂ := 2 * Real.pi * Complex.I

private lemma κ_ne : κ ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma qderiv (z : ℂ) :
    HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z * κ) z := by
  change HasDerivAt (fun w : ℂ => Periodic.qParam 1 w) (Periodic.qParam 1 z * κ) z
  simpa only [Periodic.qParam,Complex.ofReal_one,div_one,mul_one,κ] using
    ((hasDerivAt_id' z).const_mul κ).cexp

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
  rw [j_eq, div_eq_iff (delta_ne t), add_mul, div_mul_cancel₀ _ (delta_ne t)]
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
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide,
    show (3 : ℕ) - 1 = 2 by decide, pow_one] at h
  linear_combination -h

end Critical

/-- The elliptic values have exact orders three and two. Elsewhere
the derivative of the invariant is nonzero. -/
theorem J_order (z : ℍ) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 3 ∧ analyticOrderAt (fun t => j t - j z) (z : ℂ) = e := by
  have hw := wronskian z z.im_pos
  have hδ : analyticOrderAt δ (z : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (delta_ne z))
  have ho := analyticOrderAt_mul
    ((j_analytic z z.im_pos).sub (analyticAt_const (v := j z))) (delta_analytic z z.im_pos)
  change analyticOrderAt ((fun t => j t - j z) * δ) (z : ℂ) =
    analyticOrderAt (fun t => j t - j z) (z : ℂ) + _ at ho
  rw [hδ,add_zero] at ho
  by_cases h0 : j z = 0
  · have hz : e4 z = 0 := by
      by_contra h
      apply div_ne_zero (pow_ne_zero 3 h) (delta_ne z)
      rw [← j_eq, h0]
    have hd : deriv e4 z ≠ 0 := by
      intro h
      apply hw
      simp only [hz, h, zero_mul, mul_zero, sub_zero]
    have he : (fun t => j t - j z) * δ = e4 ^ 3 := by
      funext t
      simp only [Pi.mul_apply,Pi.pow_apply,h0,sub_zero]
      rw [j_eq,div_mul_cancel₀ _ (delta_ne t)]
    refine ⟨3,by decide,le_rfl,?_⟩
    rw [← ho,he,analyticOrderAt_pow (e4_analytic z z.im_pos),
      (e4_analytic z z.im_pos).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd,
      nsmul_eq_mul,mul_one]
  by_cases h1 : j z = 1728
  · have hz : e6 z = 0 := by
      by_contra h
      apply div_ne_zero (pow_ne_zero 2 h) (delta_ne z)
      rw [← j_shift,h1,sub_self]
    have hd : deriv e6 z ≠ 0 := by
      intro h
      apply hw
      simp only [hz, h, zero_mul, mul_zero, sub_zero]
    have he : (fun t => j t - j z) * δ = e6 ^ 2 := by
      funext t
      simp only [Pi.mul_apply,Pi.pow_apply,h1]
      rw [j_shift,div_mul_cancel₀ _ (delta_ne t)]
    refine ⟨2,by decide,by decide,?_⟩
    rw [← ho,he,analyticOrderAt_pow (e6_analytic z z.im_pos),
      (e6_analytic z z.im_pos).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd,
      nsmul_eq_mul,mul_one]
  refine ⟨1,by decide,by decide,?_⟩
  rw [Nat.cast_one]
  exact (j_analytic z z.im_pos).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (j_regular z z.im_pos h0 h1)

theorem J_ramification_three :
    ∀ b : ℂ, ∃ w : ℍ, J w = b ∧
      ∃ e : ℕ, 0 < e ∧ e ≤ 3 ∧ analyticOrderAt (fun t => j t - j w) (w : ℂ) = e := by
  intro b
  obtain ⟨w,hw⟩ := J_surj b
  exact ⟨w,hw,J_order w⟩

end Ramification

end A1Ramification
end

noncomputable section
namespace A1Horizontal

open scoped Polynomial Polynomial.Bivariate WithZero
open Polynomial

abbrev Functions := ℂ → ℂ

variable {z : ℂ} {e t i j : ℕ} {p q : Polynomial Functions}

private lemma order_zero (z : ℂ) : analyticOrderAt (0 : Functions) z = ⊤ :=
  analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall fun _ => rfl)

def weight (z : ℂ) (e t : ℕ) (p : Polynomial Functions) (i : ℕ) : ℕ∞ :=
  (e : ℕ∞) * analyticOrderAt (p.coeff i) z + (t : ℕ∞) * i

def Minimum (z : ℂ) (e t : ℕ) (p : Polynomial Functions) (j : ℕ) : Prop :=
  weight z e t p j < ⊤ ∧ ∀ i : ℕ, i ≠ j → weight z e t p j < weight z e t p i

private lemma Minimum.le (h : Minimum z e t p j) (i : ℕ) :
    weight z e t p j ≤ weight z e t p i := by
  rcases eq_or_ne i j with rfl | hi
  · exact le_rfl
  exact (h.2 i hi).le

private lemma Minimum.add (hp : Minimum z e t p j)
    (hq : ∀ i, weight z e t p j < weight z e t q i) :
    Minimum z e t (p + q) j := by
  have hl : analyticOrderAt (p.coeff j) z < analyticOrderAt (q.coeff j) z := by
    by_contra! hn
    exact (hq j).not_ge (add_le_add (mul_le_mul_of_nonneg_left hn bot_le) le_rfl)
  have he : weight z e t (p + q) j = weight z e t p j := by
    rw [weight, coeff_add, analyticOrderAt_add_eq_left_of_lt hl] <;> rfl
  unfold Minimum
  rw [he]
  refine ⟨hp.1, fun i hi => ?_⟩
  have hv := le_analyticOrderAt_add (f := p.coeff i) (g := q.coeff i) (z₀ := z)
  conv_rhs => rw [weight, coeff_add]
  rcases le_total (analyticOrderAt (p.coeff i) z) (analyticOrderAt (q.coeff i) z) with h | h
  · rw [min_eq_left h] at hv
    exact (hp.2 i hi).trans_le (add_le_add (mul_le_mul_of_nonneg_left hv bot_le) le_rfl)
  · rw [min_eq_right h] at hv
    exact (hq i).trans_le (add_le_add (mul_le_mul_of_nonneg_left hv bot_le) le_rfl)

private lemma weight_shift (z : ℂ) (e t : ℕ) (p : Polynomial Functions) (i : ℕ) :
    weight z e t (p * X) (i + 1) = weight z e t p i + t := by
  rw [weight, coeff_mul_X, weight, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]

private lemma weight_shift_zero (z : ℂ) (t : ℕ) (p : Polynomial Functions) (he : 0 < e) :
    weight z e t (p * X) 0 = ⊤ := by
  have h : (e : ℕ∞) ≠ 0 := by exact_mod_cast he.ne'
  simp only [weight, coeff_mul_X_zero, order_zero, ENat.mul_top h, Nat.cast_zero,
    mul_zero, add_zero]

private lemma Minimum.shift (hp : Minimum z e t p j) (he : 0 < e) :
    Minimum z e t (p * X) (j + 1) := by
  have hf : weight z e t (p * X) (j + 1) < ⊤ := by
    rw [weight_shift]
    exact ENat.add_lt_top.mpr ⟨hp.1, lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)⟩
  refine ⟨hf, fun i hi => ?_⟩
  cases i with
  | zero => rw [weight_shift_zero z t p he]; exact hf
  | succ i =>
    rw [weight_shift, weight_shift]
    exact (ENat.add_lt_add_iff_right (ENat.natCast_ne_top _)).mpr
      (hp.2 i fun h => hi (congrArg Nat.succ h))

private lemma weight_scale {a : Functions} (t e : ℕ)
    (hp : AnalyticAt ℂ (p.coeff i) z) (ha : AnalyticAt ℂ a z) :
    weight z e t (p * C a) i = weight z e t p i + (e : ℕ∞) * analyticOrderAt a z := by
  rw [weight, coeff_mul_C, analyticOrderAt_mul hp ha, weight, mul_add]
  ac_rfl

private lemma Minimum.scale {a : Functions} (hp : Minimum z e t p j)
    (hh : ∀ i, AnalyticAt ℂ (p.coeff i) z) (ha : AnalyticAt ℂ a z)
    (hn : (e : ℕ∞) * analyticOrderAt a z < ⊤) :
    Minimum z e t (p * C a) j := by
  unfold Minimum
  rw [weight_scale t e (hh j) ha]
  refine ⟨ENat.add_lt_top.mpr ⟨hp.1, hn⟩, fun i hi => ?_⟩
  rw [weight_scale t e (hh i) ha]
  exact (ENat.add_lt_add_iff_right hn.ne).mpr (hp.2 _ hi)

private lemma multiply_step {a : Functions} (he : 0 < e)
    (hp : Minimum z e t p j) (hh : ∀ i, AnalyticAt ℂ (p.coeff i) z)
    (ha : AnalyticAt ℂ a z) (hn : (t : ℕ∞) ≠ (e : ℕ∞) * analyticOrderAt a z) :
    ∃ j, Minimum z e t (p * (X + C a)) j := by
  rw [mul_add]
  rcases lt_or_gt_of_ne hn with ht | ht
  · refine ⟨j + 1, (hp.shift he).add fun i => ?_⟩
    rw [weight_shift, weight_scale t e (hh i) ha]
    exact ENat.add_lt_add_of_le_of_lt hp.1.ne (hp.le i) ht
  · have hfin := ht.trans (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _))
    have hs := hp.scale hh ha hfin
    rw [add_comm]
    refine ⟨j, hs.add fun i => ?_⟩
    cases i with
    | zero => rw [weight_shift_zero z t p he]; exact hs.1
    | succ i =>
      rw [weight_shift, weight_scale t e (hh j) ha]
      exact ENat.add_lt_add_of_le_of_lt hp.1.ne (hp.le i) ht

private lemma product_minimum {ι : Type} {l : ℕ} (he : 0 < e) (hnt : ¬ l ∣ t)
    (f : ι → Functions) (hf : ∀ i, AnalyticAt ℂ (f i) z) (s : Finset ι) :
    let p := ∏ i ∈ s, (X + C (-(f i ^ l)))
    (∀ i, AnalyticAt ℂ (p.coeff i) z) ∧ ∃ j, Minimum z e t p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨fun i => ?_, 0, ?_⟩
    · rw [coeff_one]
      split <;> exact analyticAt_const
    · have h0 : analyticOrderAt (1 : Functions) z = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr one_ne_zero)
      have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he.ne'
      unfold Minimum
      rw [weight, coeff_one_zero, h0, mul_zero, Nat.cast_zero, mul_zero, zero_add]
      refine ⟨by simp, fun i hi => ?_⟩
      simp [weight, coeff_one, hi, order_zero, ENat.mul_top he']
  | insert i s hi ih =>
    let p := ∏ k ∈ s, (X + C (-(f k ^ l)))
    let a := -(f i ^ l)
    have ha : AnalyticAt ℂ a z := ((hf i).pow l).neg
    have hne : (t : ℕ∞) ≠ (e : ℕ∞) * analyticOrderAt a z := by
      intro h
      unfold a at h
      rw [analyticOrderAt_neg, analyticOrderAt_pow (hf i), nsmul_eq_mul] at h
      have hh := congrArg ENat.toNat h
      simp only [ENat.toNat_mul, ENat.toNat_natCast] at hh
      exact hnt ⟨e * (analyticOrderAt (f i) z).toNat, by rw [hh]; ring⟩
    obtain ⟨hh, j, hp⟩ := ih
    rw [Finset.prod_insert hi, mul_comm]
    refine ⟨fun r => ?_, multiply_step he hp hh ha hne⟩
    change AnalyticAt ℂ ((p * (X + C a)).coeff r) z
    rw [mul_add, coeff_add, coeff_mul_C]
    refine AnalyticAt.add ?_ ((hh r).mul ha)
    cases r with
    | zero => rw [coeff_mul_X_zero]; exact analyticAt_const
    | succ r => rw [coeff_mul_X]; exact hh r

theorem orbit_minimum {ι : Type} [Fintype ι] {l : ℕ} (he : 0 < e) (hnt : ¬ l ∣ t)
    (f : ι → Functions) (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    ∃ j, Minimum z e t (∏ i, (X + C (-(f i ^ l)))) j :=
  (product_minimum he hnt f hf Finset.univ).2

end A1Horizontal
end

noncomputable section
namespace A1Horizontal

open scoped Polynomial Polynomial.Bivariate WithZero
open Polynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {v : Valuation E ℤᵐ⁰} {u : E}

private lemma bounded_argument {R : Type} [CommRing R] [Nontrivial R] (φ : R →+* E)
    (hb : ∀ c, v (φ c) ≤ 1) (P : R[X]) (hP : P.Monic)
    (ht : v (P.eval₂ φ u) < 1) : v u ≤ 1 := by
  by_contra! h
  let f := fun i => φ (P.coeff i) * u ^ i
  have htop : v (f P.natDegree) = v u ^ P.natDegree := by
    dsimp only [f]
    rw [hP.coeff_natDegree, _root_.map_one, one_mul, _root_.map_pow]
  have he : v (P.eval₂ φ u) = v (f P.natDegree) := by
    rw [eval₂_eq_sum, Polynomial.sum]
    refine v.map_sum_eq_of_lt (f := f) (natDegree_mem_support_of_nonzero hP.ne_zero) ?_
    intro i hi
    obtain ⟨his, hi'⟩ := Finset.mem_sdiff.mp hi
    have hl := lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp his))
      (show i ≠ P.natDegree by simpa using hi')
    rw [htop]
    dsimp only [f]
    rw [v.map_mul, _root_.map_pow]
    exact (mul_le_of_le_one_left (zero_le) (hb _)).trans_lt (pow_lt_pow_right₀ h hl)
  rw [he, htop] at ht
  exact ht.not_ge (one_le_pow₀ h.le)

private lemma bounded_polynomial
    (hv : ∀ c : K, v (algebraMap K E c) ≤ 1) (hu : v u ≤ 1) (q : K[X]) :
    v (aeval u q) ≤ 1 := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
  apply v.map_sum_le
  intro i _
  rw [v.map_mul, _root_.map_pow]
  exact mul_le_one₀ (hv _) (zero_le) (pow_le_one₀ (zero_le) hu)

private lemma coprime_values {m q : K[X]} (hc : IsCoprime m q)
    (hb : ∀ p : K[X], v (aeval u p) ≤ 1) (hm : v (aeval u m) < 1)
    (σ : K →+* ℂ) {a : ℂ} (ha : (m.map σ).eval a = 0) :
    v (aeval u q) = 1 ∧ (q.map σ).eval a ≠ 0 := by
  obtain ⟨r, s, he⟩ := hc
  constructor
  · refine (hb q).eq_of_not_lt fun hq => ?_
    have hmul (b c : K[X]) (h : v (aeval u c) < 1) : v (aeval u (b*c)) < 1 := by
      rw [_root_.map_mul, v.map_mul]
      exact (mul_le_of_le_one_left (zero_le) (hb b)).trans_lt h
    have h := v.map_add_lt (hmul r m hm) (hmul s q hq)
    rw [← _root_.map_add, he, _root_.map_one, v.map_one] at h
    exact lt_irrefl _ h
  · intro hq
    have h := congrArg (fun p : K[X] => (p.map σ).eval a) he
    simp [ha, hq] at h

private lemma chosen_geometric_root [CharZero K] {m : K[X]} (hp : Irreducible m)
    (hm : m.Monic) (σ : K →+* ℂ) :
    ∃ a : ℂ, (m.map σ).eval a = 0 ∧ (m.map σ).rootMultiplicity a = 1 := by
  have hn := (hm.map σ).ne_zero
  have hd : (m.map σ).degree ≠ 0 := by
    rw [degree_eq_natDegree hn, hm.natDegree_map]
    exact_mod_cast hp.natDegree_pos.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨a, ha, le_antisymm (rootMultiplicity_le_one_of_separable hp.separable.map a)
    (Nat.succ_le_of_lt ((rootMultiplicity_pos hn).mpr ha))⟩

private lemma polynomial_order (σ : K →+* ℂ) {a : ℂ} {m : K[X]}
    (hp : Irreducible m) (ha : (m.map σ).eval a = 0)
    (ha' : (m.map σ).rootMultiplicity a = 1)
    (hb : ∀ p : K[X], v (aeval u p) ≤ 1) (hm : v (aeval u m) < 1)
    (q : K[X]) (hq : q ≠ 0) :
    v (aeval u q) = v (aeval u m) ^ (q.map σ).rootMultiplicity a := by
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with | _ n ih
  subst h
  rcases hp.isCoprime_or_dvd q with hc | ⟨s, rfl⟩
  · obtain ⟨hv, hn⟩ := coprime_values hc hb hm σ ha
    rw [rootMultiplicity_eq_zero (show ¬ (q.map σ).IsRoot a from hn), pow_zero, hv]
  · have hs : s ≠ 0 := right_ne_zero_of_mul hq
    have ht : s.natDegree < (m * s).natDegree := by
      rw [natDegree_mul hp.ne_zero hs]
      exact Nat.lt_add_of_pos_left hp.natDegree_pos
    have he : v (aeval u s) = v (aeval u m) ^ (s.map σ).rootMultiplicity a :=
      ih _ ht s hs rfl
    have hn : (m.map σ) * (s.map σ) ≠ 0 := by
      rw [← Polynomial.map_mul]
      exact (Polynomial.map_ne_zero_iff σ.injective).mpr hq
    rw [_root_.map_mul, v.map_mul, he, Polynomial.map_mul, rootMultiplicity_mul hn, ha',
      pow_add, pow_one]

private lemma parameter (hu : u ≠ 0) (hv : v u ≤ 1) :
    ∃ n : ℕ, v u = WithZero.exp (-(n : ℤ)) := by
  have h0 : v u ≠ 0 := v.ne_zero_iff.mpr hu
  have hn : WithZero.log (v u) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact hv
  refine ⟨(-WithZero.log (v u)).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hn), neg_neg, WithZero.exp_log h0]

private lemma bival (j F : E) (p : K[X][Y]) :
    p.aevalAeval j F = p.eval₂ (aeval (R := K) j).toRingHom F := by
  rw [← eval_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [_root_.map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, aevalAeval_C, aevalAeval_Y,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul,
      eval_pow, eval_C, eval_X] <;> rfl

theorem closed_point_values [CharZero K] (σ : K →+* ℂ) {p : K[X][Y]} (hp : p.Monic)
    {j F : E} {m : K[X]} (hi : Irreducible m) (hm : m.Monic)
    (hj : Transcendental K j)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1)
    (hc : v (aeval j m) < 1) (hn : F ≠ 0) (hr : p.aevalAeval j F = 0) :
    ∃ a : ℂ, ∃ e k : ℕ, 0 < e ∧ v F = WithZero.exp (-(k : ℤ)) ∧
      ∀ (q : K[X]), q ≠ 0 → ∀ i : ℕ,
        v (aeval j q * F ^ i) =
          WithZero.exp (-((e * (q.map σ).rootMultiplicity a + i * k : ℕ) : ℤ)) := by
  have hconst (c : K) : v (algebraMap K E c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | h
    · rw [_root_.map_zero, v.map_zero]
      exact zero_le_one
    exact (hv c h).le
  have hb : v j ≤ 1 :=
    bounded_argument (algebraMap K E) hconst m hm (by rwa [← aeval_def])
  have hb' := bounded_polynomial hconst hb
  have hF : v F ≤ 1 := by
    refine bounded_argument (aeval (R := K) j).toRingHom hb' p hp ?_
    rw [← bival, hr, v.map_zero]
    exact zero_lt_one
  obtain ⟨k, hk⟩ := parameter hn hF
  have hmn : aeval j m ≠ 0 := fun h => hj ⟨m,hi.ne_zero,h⟩
  obtain ⟨e, he⟩ := parameter hmn hc.le
  have he' : 0 < e := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    rw [he, h0, Nat.cast_zero, neg_zero, WithZero.exp_zero] at hc
    exact lt_irrefl _ hc
  obtain ⟨a, ha, ha'⟩ := chosen_geometric_root hi hm σ
  refine ⟨a, e, k, he', hk, fun q hq i => ?_⟩
  rw [v.map_mul, _root_.map_pow, polynomial_order σ hi ha ha' hb' hc q hq,
    he, hk, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  ring

end A1Horizontal
end

noncomputable section
namespace A1Horizontal

open UpperHalfPlane Polynomial
open scoped WithZero Polynomial Polynomial.Bivariate Manifold

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {z : ℂ} {a j : Functions}

private lemma analytic_eval (p : ℂ[X]) (ha : AnalyticAt ℂ a z) :
    AnalyticAt ℂ (fun t => p.eval (a t)) z := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n c ih =>
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact analyticAt_const.mul (ha.pow _)

private lemma order_eval (hj : AnalyticAt ℂ j z) (p : ℂ[X]) (hp : p ≠ 0) :
    analyticOrderAt (fun t => p.eval (j t)) z =
      p.rootMultiplicity (j z) * analyticOrderAt (fun t => j t - j z) z := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (j z)
  have hq0 : q.eval (j z) ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  let b := fun t => j t - j z
  have hb : AnalyticAt ℂ b z := hj.sub analyticAt_const
  have he : (fun t => p.eval (j t)) =
      b ^ p.rootMultiplicity (j z) * (fun t => q.eval (j t)) := by
    funext t
    conv_lhs => rw [hq]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    all_goals rfl
  rw [he, analyticOrderAt_mul (hb.pow _) (analytic_eval q hj),
    (analytic_eval q hj).analyticOrderAt_eq_zero.mpr hq0, add_zero,
    analyticOrderAt_pow hb, nsmul_eq_mul]

private def coefficients (σ : K →+* ℂ) (u : Functions) : K[X] →+* Functions where
  toFun q t := (q.map σ).eval (u t)
  map_one' := by ext1; simp
  map_zero' := by ext1; simp
  map_add' := by intro q r; ext1; simp
  map_mul' := by intro q r; ext1; simp

private lemma lift_orbit {ι : Type} [Fintype ι] (l : ℕ)
    {σ : K →+* ℂ} {p : K[X][Y]} {u : Functions} {f : ι → Functions}
    (ho : ∀ z t : ℂ, (p.map (mapRingHom σ)).evalEval (u z) t =
      ∏ i, (t - f i z ^ l)) :
    p.map (coefficients σ u) = ∏ i, (X + C (-(f i ^ l))) := by
  apply Polynomial.ext
  intro r
  funext z
  let ev := Pi.evalRingHom (fun _ : ℂ => ℂ) z
  have h1 : (p.map (coefficients σ u)).map ev =
      (p.map (mapRingHom σ)).map (evalRingHom (u z)) := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map] <;> rfl
  have h2 : (p.map (coefficients σ u)).map ev =
      (∏ i, (X + C (-(f i ^ l)))).map ev := by
    apply Polynomial.funext
    intro t
    rw [h1, map_evalRingHom_eval, ho, Polynomial.map_prod, eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
      eval_C, sub_eq_add_neg] <;> rfl
  have h := congrArg (fun q : ℂ[X] => q.coeff r) h2
  rw [coeff_map]
  simp only [coeff_map] at h
  exact h

private lemma weight_formula {σ : K →+* ℂ} {p : K[X][Y]} {u : Functions}
    {d : ℕ} (hu : AnalyticAt ℂ u z)
    (hd : analyticOrderAt (fun t => u t - u z) z = d)
    (e k i : ℕ) (hi : p.coeff i ≠ 0) :
    weight z e (d * k) (p.map (coefficients σ u)) i =
      ((d * (e * ((p.coeff i).map σ).rootMultiplicity (u z) + i * k) : ℕ) : ℕ∞) := by
  rw [weight, coeff_map]
  have hn : (p.coeff i).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hi
  have hq : coefficients σ u (p.coeff i) = (fun t => ((p.coeff i).map σ).eval (u t)) := rfl
  rw [hq, order_eval hu _ hn, hd]
  push_cast
  ring

private lemma minimiser_in_support {σ : K →+* ℂ} {p : K[X][Y]} {u : Functions}
    {e t r : ℕ} (he : 0 < e) (hmin : Minimum z e t (p.map (coefficients σ u)) r) :
    r ∈ p.support := by
  have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he.ne'
  apply mem_support_iff.mpr
  intro h
  have h' := hmin.1
  rw [weight, coeff_map, h, _root_.map_zero, order_zero, ENat.mul_top he', top_add] at h'
  exact lt_irrefl _ h'

private lemma no_minimum {σ : K →+* ℂ} {p : K[X][Y]} {u : Functions}
    {e d k r : ℕ} {x F : E} {v : Valuation E ℤᵐ⁰}
    (hu : AnalyticAt ℂ u z)
    (hd : analyticOrderAt (fun t => u t - u z) z = d) (he : 0 < e)
    (hv : ∀ q : K[X], q ≠ 0 → ∀ i : ℕ,
      v (aeval x q * F ^ i) =
        WithZero.exp (-((e * (q.map σ).rootMultiplicity (u z) + i * k : ℕ) : ℤ)))
    (hp : p.aevalAeval x F = 0) (hmin : Minimum z e (d * k) (p.map (coefficients σ u)) r) :
    False := by
  let g := fun i : ℕ => aeval x (p.coeff i) * F ^ i
  have hsum : ∑ i ∈ p.support, g i = 0 := by
    rw [bival, eval₂_eq_sum, Polynomial.sum] at hp
    exact hp
  have hr := minimiser_in_support he hmin
  have hr' := mem_support_iff.mp hr
  have hg : v (∑ i ∈ p.support, g i) = v (g r) := by
    refine v.map_sum_eq_of_lt hr ?_
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp hi
    have hiq := mem_support_iff.mp hi
    have hlt := hmin.2 i (by simpa using hi')
    rw [weight_formula hu hd _ _ _ hr', weight_formula hu hd _ _ _ hiq,
      ENat.natCast_lt_natCast] at hlt
    have hlt' := lt_of_mul_lt_mul_left hlt (Nat.zero_le d)
    dsimp only [g]
    rw [hv _ hiq, hv _ hr', WithZero.exp_lt_exp]
    apply neg_lt_neg
    exact_mod_cast hlt'
  rw [hsum, v.map_zero] at hg
  dsimp only [g] at hg
  rw [hv _ hr'] at hg
  exact WithZero.exp_ne_zero hg.symm

theorem horizontal_three :
    ∀ (l : ℕ), l.Prime → 3 < l →
    ∀ {K E ι : Type} [Field K] [CharZero K] [Field E] [Algebra K E] [Fintype ι]
    (σ : K →+* ℂ) (p : K[X][Y]) (f : ι → ℍ → ℂ),
    p.Monic → (∀ i, MDiff (f i)) →
    (∀ (z : ℍ) (t : ℂ),
      (p.map (Polynomial.mapRingHom σ)).evalEval (A1Ramification.J z) t =
        ∏ i, (t - f i z ^ l)) →
    ∀ (j F : E) (m : K[X]) (v : Valuation E ℤᵐ⁰),
    Irreducible m → m.Monic → Transcendental K j →
    (∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) →
    v (Polynomial.aeval j m) < 1 → F ≠ 0 → p.aevalAeval j F = 0 →
    ∃ k : ℤ, v F = WithZero.exp (k * (l : ℤ)) := by
  have hN := A1Ramification.J_ramification_three
  intro l hl hNl K E ι _ _ _ _ _ σ p f hp hf ho j F m v hi hm hj hv hc hn hr
  obtain ⟨a, e, k, he, hF, hval⟩ := closed_point_values σ hp hi hm hj hv hc hn hr
  obtain ⟨w, hw, d, hd, hdn, hdw⟩ := hN a
  have hdiv : l ∣ k := by
    by_contra hk
    have hnd : ¬ l ∣ d * k := by
      intro h
      rcases hl.dvd_mul.mp h with h | h
      · exact (hdn.trans_lt hNl).not_ge (Nat.le_of_dvd hd h)
      exact hk h
    let g := fun i => f i ∘ ofComplex
    have hg (i : ι) : AnalyticAt ℂ (g i) (w : ℂ) :=
      (UpperHalfPlane.mdifferentiable_iff.mp (hf i)).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)
    obtain ⟨r, hmin⟩ := orbit_minimum he hnd g hg
    have ho' := lift_orbit (σ := σ) (p := p) (u := A1Ramification.j) (f := g)
      l (fun z t => ho (ofComplex z) t)
    rw [← ho'] at hmin
    have hw' : A1Ramification.j w = a := by simp [A1Ramification.j, hw]
    rw [← hw'] at hval
    exact no_minimum (A1Ramification.j_analytic _ w.im_pos) hdw he hval hr hmin
  obtain ⟨b, rfl⟩ := hdiv
  refine ⟨-(b : ℤ), ?_⟩
  rw [hF]
  congr 1
  push_cast
  ring

end A1Horizontal
end

namespace KummerArithmetic

open Polynomial IsDedekindDomain UpperHalfPlane
open scoped WithZero Polynomial.Bivariate Manifold

/-- The analytic coset polynomial, descended to the field of constants. -/
def Orbit {K E : Type} [Field K] [Field E] [Algebra K E]
    (l : ℕ) (σ : K →+* ℂ) (j F : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : K[X][Y]) (f : ι → ℍ → ℂ),
    P.Monic ∧ P.coeff 0 ≠ 0 ∧ (∀ i, MDiff (f i)) ∧
    (∀ (z : ℍ) (t : ℂ),
      (P.map (Polynomial.mapRingHom σ)).evalEval (A1Ramification.J z) t =
        ∏ i, (t - f i z ^ l)) ∧
    P.aevalAeval j F = 0

theorem interior :
    ∀ (l : ℕ), l.Prime → 3 < l →
    ∀ {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    (σ : K →+* ℂ) (j F : E) (v : Valuation E ℤᵐ⁰),
    Transcendental K j → F ≠ 0 → Orbit l σ j F →
    (∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) → v j ≤ 1 →
    ∃ k : ℤ, v F = WithZero.exp (k * (l : ℤ)) := by
  have H := A1Horizontal.horizontal_three
  intro l hl hn K _ _ E _ _ σ j F v hj hF ho hv hfin
  obtain ⟨ι,fi,P,f,hp,h0,hd,he,hr⟩ := ho
  have eval : P.eval₂ (aeval j).toRingHom F = 0 := by
    rw [← A1Horizontal.bival]
    exact hr
  rcases KummerCusp.finite_or_generic v hv hfin P hp h0 eval with h | ⟨m,hm,hmon,hv'⟩
  · exact ⟨0, by rw [h,zero_mul,WithZero.exp_zero]⟩
  exact H l hl hn σ P f hp hd he j F m v hm hmon hj hv hv' hF hr

theorem all_orders :
    ∀ (l : ℕ), l.Prime → 3 < l →
    ∀ {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    (σ : K →+* ℂ) (j F G : E), Transcendental K j → F ≠ 0 → G ≠ 0 →
    Orbit l σ j F → Orbit l σ j G →
    ∀ (v : Valuation E ℤᵐ⁰), (∀ c : K, c ≠ 0 → v (algebraMap K E c) = 1) →
      (1 < v j → v (G / F) = 1) → ∃ k : ℤ, v (G / F) = WithZero.exp (k * (l : ℤ)) := by
  have H := interior
  intro l hl hn K _ _ E _ _ σ j F G hj hF hG hOF hOG v hv hc
  by_cases h : 1 < v j
  · exact ⟨0, by rw [hc h,zero_mul,WithZero.exp_zero]⟩
  obtain ⟨a,ha⟩ := H l hl hn σ j F v hj hF hOF hv (le_of_not_gt h)
  obtain ⟨b,hb⟩ := H l hl hn σ j G v hj hG hOG hv (le_of_not_gt h)
  exact ⟨b-a, by rw [map_div₀,hb,ha,sub_mul,WithZero.exp_sub]⟩

end KummerArithmetic

namespace KummerGood

section GenericDivisors

open IsLocalRing IsDedekindDomain
open scoped WithZero

variable {R k B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] [Algebra R k] [IsFractionRing R k] [Field B] [Algebra k B]

/-- Divisibility of all geometric orders is intrinsic to the
arithmetic function field and pulls back to any finite cover. -/
def Divisible (k : Type) [Field k] [Algebra k B] (l : ℕ) (f : B) : Prop :=
  ∀ v : Valuation B ℤᵐ⁰,
    (∀ c : k, c ≠ 0 → v (algebraMap k B c) = 1) →
    ∃ n : ℤ, v f = WithZero.exp (n * (l : ℤ))

end GenericDivisors
end KummerGood

namespace A1Divisor

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open KummerBranches NumberField EisensteinSeries ModularForm
open scoped WithZero Manifold MatrixGroups PowerSeries Polynomial Polynomial.Bivariate

variable {K : Type} [Field K] [NumberField K] {m l : ℕ} [NeZero m] [Fintype (Cusps m)]
  {Q : Ideal (𝓞 K)} [Q.IsPrime] {ι : K →+* ℂ} {δ ε : ℤ⟦X⟧}

private lemma integral_map (ι : K →+* ℂ) (f : ℤ⟦X⟧) :
    PowerSeries.map ι (PowerSeries.map (Int.castRingHom K) f) =
      PowerSeries.map (Int.castRingHom ℂ) f := by
  apply PowerSeries.ext
  intro i
  simp only [PowerSeries.coeff_map]
  exact map_intCast ι _

private lemma formal_transcendental (U : K⟦X⟧)
    (h0 : PowerSeries.coeff 0 U = 0) (h1 : PowerSeries.coeff 1 U = 1) :
    Transcendental K U := by
  have hu : U ≠ 0 := by
    intro hu
    rw [hu, map_zero] at h1
    exact zero_ne_one h1
  let f : K⟦X⟧ →ₐ[K] K :=
    { (PowerSeries.constantCoeff : K⟦X⟧ →+* K) with
      commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }
  have hfu : f U = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    exact h0
  rintro ⟨p, hp, he⟩
  obtain ⟨q, hq, hq0⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero]
    at he
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)
  have h := congrArg f he'
  rw [← Polynomial.aeval_algHom_apply, hfu, Polynomial.coe_aeval_eq_eval, map_zero] at h
  exact hq0 (Polynomial.dvd_iff_isRoot.mpr h)

theorem transcendental_j (h : Coefficients δ ε) (d : K⟦X⟧) :
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    Transcendental K (⟨(inc K U)⁻¹,A1Orbit.j_mem U d⟩ : A1Orbit.functionField U d) := by
  intro U
  have h0 : PowerSeries.coeff 0 U = 0 := by
    unfold U
    rw [PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.base_leading.1, map_zero]
  have h1 : PowerSeries.coeff 1 U = 1 := by
    unfold U
    rw [PowerSeries.coeff_map,h.base_leading.2,map_one]
  have hU := formal_transcendental U h0 h1
  have hU' : Transcendental K (inc K U) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective K⟦X⟧ (Frac K))).mpr hU
  intro hJ
  have ha := (isAlgebraic_algHom_iff (A1Orbit.functionField U d).val
    (A1Orbit.functionField U d).val.injective).mpr hJ
  exact hU' (IsAlgebraic.inv_iff.mp ha)

private lemma eval_image {E S : Type} [Field E] [Field S] [Algebra K E] [Algebra K S]
    (A : E →ₐ[K] S) (x y : E) (p : K[X][Y]) :
    A (p.aevalAeval x y) = p.aevalAeval (A x) (A y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,Polynomial.aevalAeval_C,Polynomial.aevalAeval_Y,
      Polynomial.aeval_algHom_apply]

private lemma analytic_power (hl : l.Prime) {x : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (hx : A1Orbit.Label x F) :
    ∃ u : ℍ → ℂ, MDiff u ∧ A1Orbit.AtInfinity (u ^ l) F ∧ MDiff (u ^ l) ∧
      (∀ (a : Gamma0 m) z, (u ^ l) (a.val • z) = (u ^ l) z) ∧
      ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
        ‖(u ^ l) (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤
          Real.exp (C * z.im) := by
  obtain ⟨u,hu,_,hg,hf,ht⟩ := hx
  have du : MDiff u := UpperHalfPlane.mdifferentiable_iff.mpr hu.differentiableOn
  have dp : MDiff (u ^ l) :=
    UpperHalfPlane.mdifferentiable_iff.mpr ((UpperHalfPlane.mdifferentiable_iff.mp du).pow _)
  refine ⟨u,du,hf,dp,?_,?_⟩
  · intro a z
    let ζ := Complex.exp (2 * Real.pi * Complex.I / l)
    have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l hl.ne_zero
    rw [Pi.pow_apply, ht, mul_pow]
    change (ζ ^ (x a).val) ^ l * u z ^ l = u z ^ l
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  · intro g
    obtain ⟨C,hC,H⟩ := hg g
    have pos : (1 : ℝ) ≤ l := by exact_mod_cast hl.one_le
    refine ⟨l * C, by positivity, ?_⟩
    intro z hz
    rw [Pi.pow_apply, norm_pow, mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (H z ((le_mul_of_one_le_left hC pos).trans_lt hz)) _

/-- An arithmetic label has an actual function-field representative and its
finite-centre orbit relation. Both use exactly the coordinates of the chart. -/
theorem representative (h : Coefficients δ ε) (C : LocalChart Q m ι δ ε) (hl : l.Prime)
    {x : Gamma0 m → ZMod l} {F : K⟦X⟧} (hx : A1Orbit.Label x (PowerSeries.map ι F)) :
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    let d := PowerSeries.map (Int.castRingHom K) C.series
    let E := A1Orbit.functionField U d
    ∃ hf : inc K F ∈ E, (⟨inc K F,hf⟩ : E) ≠ 0 ∧
      KummerArithmetic.Orbit l ι (⟨(inc K U)⁻¹,A1Orbit.j_mem U d⟩ : E) ⟨inc K F,hf⟩ := by
  intro U d E
  have hU : PowerSeries.map ι U * qExpansion 1 E₄ ^ 3 = qExpansion 1 discriminant := by
    unfold U
    rw [integral_map]
    exact h.base
  have hd : A1Orbit.AtInfinity (D m) (PowerSeries.map ι d) := by
    unfold d
    rw [integral_map]
    exact C.series_exp
  have hn : F ≠ 0 := fun hz => hx.nonzero (by rw [hz,map_zero])
  obtain ⟨u,hu,hF,hul,hi,hg⟩ := analytic_power hl hx
  obtain ⟨hden,hnum⟩ := A1Orbit.representative_equation m ι U d (D m) hU hd
    (D_holo m) (D_invariant m) (D_growth m) (D_injective m)
    C.original C.analytic F (u^l) hF hul hi hg
  have hmem : inc K F ∈ E := A1Orbit.fraction_mem hden hnum
  refine ⟨hmem,?_,?_⟩
  · intro hz
    have he : inc K F = 0 := congrArg E.val hz
    exact hn (IsFractionRing.injective K⟦X⟧ (Frac K) (he.trans (map_zero _).symm))
  obtain ⟨I,fi,p,f,hp,h0,hf,he,hr⟩ := A1Orbit.descend_orbit (m := m) (l := l)
    ι U F u hU hn hF hu hi hg
  refine ⟨I,fi,p,f,hp,h0,hf,he,?_⟩
  apply E.val.injective
  rw [map_zero]
  exact (eval_image E.val _ _ p).trans hr

/-- Uniformly in the field of definition and chosen level, the quotient of
two conjugate labels has order divisible by the residual prime everywhere. -/
theorem ratio_divisible :
    ∀ l : ℕ, l.Prime → 3 < l →
    ∀ {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m] [Fintype (Cusps m)]
      {Q : Ideal (𝓞 K)} [Q.IsPrime] {ι : K →+* ℂ} {δ ε : ℤ⟦X⟧},
    Coefficients δ ε → ∀ C : LocalChart Q m ι δ ε,
    ∀ σ : K ≃ₐ[ℚ] K, σ ∈ Q.inertia (K ≃ₐ[ℚ] K) →
    ∀ (x y : Gamma0 m → ZMod l) (F G : K⟦X⟧),
      A1Orbit.Label x (PowerSeries.map ι F) → A1Orbit.Label y (PowerSeries.map ι G) →
      G = PowerSeries.map σ.toRingHom F →
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    let d := PowerSeries.map (Int.castRingHom K) C.series
    let E := A1Orbit.functionField U d
    ∃ (hF : inc K F ∈ E) (hG : inc K G ∈ E),
      (⟨inc K G,hG⟩ : E) / ⟨inc K F,hF⟩ ≠ 0 ∧
      KummerGood.Divisible K l ((⟨inc K G,hG⟩ : E) / ⟨inc K F,hF⟩) := by
  have H := KummerArithmetic.all_orders
  intro l hl hn K _ _ m _ _ Q _ ι δ ε h C σ hσ x y F G hx hy hfg U d E
  obtain ⟨hF,hnF,hoF⟩ := representative h C hl hx
  obtain ⟨hG,hnG,hoG⟩ := representative h C hl hy
  let f : E := ⟨inc K F,hF⟩
  let g : E := ⟨inc K G,hG⟩
  have he : g.val = A1Orbit.seriesExtension σ.toRingHom f.val := by
    change inc K G = A1Orbit.seriesExtension σ.toRingHom (inc K F)
    rw [A1Orbit.seriesExtension_apply,hfg]
  refine ⟨hF,hG,div_ne_zero hnG hnF,?_⟩
  intro v hv
  exact H l hl hn ι (⟨(inc K U)⁻¹,A1Orbit.j_mem U d⟩ : E) f g
    (transcendental_j h d) hnF hnG hoF hoG v hv (fun hj =>
      A1Cusp.ratio_chart h C σ hσ v hv hj f g hnF he)

end A1Divisor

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

end KummerBranches

noncomputable section

namespace A1Divisor

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open KummerBranches NumberField EisensteinSeries ModularForm
open scoped WithZero Manifold MatrixGroups PowerSeries Polynomial Polynomial.Bivariate

/-- The geometric constants are the image of the whole complex field.
The map from the original function field need only commute with its
given embedding of the constants. -/
theorem geometric_extension {K A V : Type} [Field K] [Field A] [Field V]
    [Algebra K A] [Algebra ℂ V] (ι : K →+* ℂ) (j : A →+* V)
    (hj : ∀ c : K, j (algebraMap K A c) = algebraMap ℂ V (ι c))
    {r : A} {l : ℕ} (hn : ∀ z : V, z ^ l ≠ j r) :
    ∃ (W : Type) (_ : Field W) (_ : Algebra A W) (_ : Algebra K W)
      (_ : IsScalarTower K A W) (C : IntermediateField K W), IsAlgClosed C ∧
        ∀ z : W, z ^ l ≠ algebraMap A W r := by
  letI : Algebra K ℂ := ι.toAlgebra
  letI : Algebra A V := j.toAlgebra
  letI : Algebra K V := ((algebraMap ℂ V).comp ι).toAlgebra
  letI : IsScalarTower K A V := IsScalarTower.of_algebraMap_eq fun c => (hj c).symm
  let e : ℂ →ₐ[K] V :=
    { algebraMap ℂ V with
      commutes' := fun _ => rfl }
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, e.fieldRange,
    IsAlgClosed.of_ringEquiv ℂ e.fieldRange e.equivFieldRange.toRingEquiv, hn⟩

variable {K : Type} [Field K] [NumberField K] {m l : ℕ} [NeZero m] [NeZero l]
  [Fintype (Cusps m)] {Q : Ideal (𝓞 K)} [Q.IsPrime] {ι : K →+* ℂ} {δ ε : ℤ⟦X⟧}

theorem geometric_nonpower (h : Coefficients δ ε) (C : LocalChart Q m ι δ ε)
    {x y : Gamma0 m → ZMod l} {F G : K⟦X⟧}
    (hx : A1Orbit.Label x (PowerSeries.map ι F))
    (hy : A1Orbit.Label y (PowerSeries.map ι G)) (hne : x ≠ y) :
    let U := PowerSeries.map (Int.castRingHom K) (δ*ε)
    let d := PowerSeries.map (Int.castRingHom K) C.series
    let A := A1Orbit.functionField U d
    ∀ (hF : inc K F ∈ A) (hG : inc K G ∈ A),
    ∃ (V : Type) (_ : Field V) (_ : Algebra A V) (_ : Algebra K V)
      (_ : IsScalarTower K A V) (B : IntermediateField K V), IsAlgClosed B ∧
        ∀ z : V, z ^ l ≠ algebraMap A V ((⟨inc K G,hG⟩ : A) / ⟨inc K F,hF⟩) := by
  intro U d A hF hG
  let V := A1Orbit.functionField (PowerSeries.map ι U) (PowerSeries.map ι d)
  refine geometric_extension ι (A1Orbit.extend ι U d) ?_ ?_
  · intro c
    apply V.val.injective
    exact A1Orbit.seriesExtension_constant ι c
  · intro z hz
    apply hne
    refine A1Orbit.arithmetic_comparison ι U d F G (D m) ?_ (D_holo m) (D_invariant m)
      ?_ hx hy hF hG ⟨z,hz⟩
    · unfold U
      rw [integral_map]
      exact h.base
    · unfold d
      rw [integral_map]
      exact C.series_exp

end A1Divisor

open KummerBranches NumberField
open scoped PowerSeries WithZero Classical

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain Ideal ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm Polynomial

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  have H := A1Divisor.ratio_divisible
  intro l hl hn m hm K _ _ ι Q _ hQ hqm hζ σ hσ R x y F G hx hy hne
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero l := ⟨hl.out.ne_zero⟩
  letI : Fintype (Cusps m) := Fintype.ofFinite _
  obtain ⟨«η»,hη⟩ := hζ
  obtain ⟨δ,ε,h⟩ := coefficients_exist
  obtain ⟨C⟩ := h.good_chart ι hη hqm
  have hx' : A1Orbit.Label x (PowerSeries.map ι F) := hx
  have hy' : A1Orbit.Label y (PowerSeries.map ι G) := hy
  obtain ⟨hF,hG,h0,hv⟩ := H l hl.out hn h C σ hσ x y F G hx' hy' rfl
  refine ⟨δ*ε,C.series,?_⟩
  intro Δ
  refine ⟨h.base,C.expansion_eq,?_⟩
  intro a b A
  exact ⟨⟨inc K F,hF⟩,⟨inc K G,hG⟩,rfl,rfl,h0,hv,
    A1Divisor.geometric_nonpower h C hx' hy' hne hF hG⟩

end
