import OMAStatements.S_oeis_a202943
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

open OMA.S_oeis_a202943
open PowerSeries

namespace P202943

abbrev R2 := ZMod 2

-- Source: Frobenius argument adapted from proofs/oeis-a395839.lean by @justusklocke-cloud.
theorem frob (F : PowerSeries R2) : F ^ 2 = expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := F)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

lemma exp2 (F : PowerSeries R2) (n : ℕ) :
    expand (2^n) (pow_ne_zero _ (by decide)) F = F^(2^n) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    refine (expand_mul (2^n) (pow_ne_zero _ (by decide)) 2 (by decide) F).trans ?_
    rw [ih,← frob,← pow_mul,pow_succ']

lemma shift (n : ℕ) : (1+X : PowerSeries R2)^(2^n) = 1+X^(2^n) := by
  rw [← exp2,map_add,map_one,expand_X]

theorem mdb_succ (n : ℕ) : IsMoserDeBruijn n ↔ (n % 4 = 0 ∨ n % 4 = 1) ∧ IsMoserDeBruijn (n / 4) := by
  unfold IsMoserDeBruijn
  have z (P : ℕ → Prop) : (∀ k,P k) ↔ P 0 ∧ ∀ i,P (i+1) :=
    ⟨fun h => ⟨h _,fun _ => h _⟩,by rintro ⟨a,b⟩ (_|m); exact a; exact b m⟩
  rw [z]
  apply and_congr
  · simp; omega
  · exact forall_congr' fun k => by
      rw [show 2*(k+1)+1=2+(2*k+1) by omega,pow_add,Nat.div_div_eq_div_mul]
      rfl

open Classical in
noncomputable def M : PowerSeries R2 := mk fun n => if IsMoserDeBruijn n then 1 else 0

theorem M0 : constantCoeff M = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [M, coeff_mk]
  rw [if_pos]
  intro k; simp

theorem M_eq : M = (1 + X) * expand 4 (by decide) M := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    simp only [M, coeff_mk]
    rw [mdb_succ (n + 1)]
    grind

-- M = (1+X) M^4. Cancelling the nonzero series gives the inverse cube.
theorem invCube : (1+X)*M^3 = 1 := by
  have hn : M ≠ 0 := fun e => by simpa [e] using M0
  apply mul_right_cancel₀ hn
  rw [mul_assoc,← pow_succ,one_mul]
  exact (congrArg ((1+X)*·) (exp2 M 2).symm).trans M_eq.symm

end P202943

open P202943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202943.main := by
  classical
  intro A hA hE
  set φ := Int.castRingHom (ZMod 2)
  set B := A.map φ with hBdef
  have hC : (PowerSeries.mk (fun n =>
      if ∃ m : ℕ, IsMoserDeBruijn m ∧ n = 32 * m then (1 : ZMod 2) else 0)) =
      expand 32 (by decide) M := by
    ext n
    rw [coeff_expand, coeff_mk]
    simp only [M,coeff_mk]
    split_ifs <;> grind
  rw [hC]
  set C := (1 + X) * (1 + X ^ 2) * (1 + X ^ 8) * expand 32 (by decide) M with hCdef
  have hF : F202943.map φ = 1 + X := by
    ext n
    rw [coeff_map, F202943, coeff_mk, map_add, coeff_one, coeff_X]
    rcases n with _ | _ | n
    · simp [φ]
    · simp [φ]; rfl
    · aesop
  have hB3 : B ^ 3 = 1 + X := by grind
  have hC3 : C ^ 3 = 1 + X := by
    have h : expand 32 (by decide) M = M^32 := exp2 M 5
    have a : (1+X : PowerSeries R2)^2 = 1+X^2 := shift 1
    have b : (1+X : PowerSeries R2)^8 = 1+X^8 := shift 3
    rw [hCdef,h,← a,← b]
    have e := invCube
    generalize (1+X : PowerSeries R2) = y at e ⊢
    calc
      _ = y*(y*M^3)^32 := by ring
      _ = _ := by rw [e,one_pow,mul_one]
  have hB0 : constantCoeff B = 1 := by
    rw [hBdef,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hA]
    simp
  have hC0 : constantCoeff C = 1 := by
    rw [hCdef]; simp [constantCoeff_expand,M0]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (B-C)*(B^2+B*C+C^2)=0 by
    rw [show (B-C)*(B^2+B*C+C^2)=B^3-C^3 by ring,hB3,hC3,sub_self])).resolve_right
  intro e
  have := congrArg constantCoeff e
  rw [map_add,map_add,map_mul,map_pow,map_pow,hB0,hC0] at this
  revert this; decide
