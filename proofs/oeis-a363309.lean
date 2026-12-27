import OMAStatements.S_oeis_a363309
import Mathlib.Tactic.LinearCombination

/-!
# Proof of OEIS A363309

For every integer `n ≥ 1`, we construct formal power series `F, A, B ∈ ℤ⟦X⟧`
satisfying
- `F = 1 + X * F ^ n`,
- `A = F.subst (X * F ^ (2 * n - 1))`,
- `B = A.subst (X * B ^ (n - 1))`,

by a shared recursion on coefficients, using the divisibility criterion
`X ^ (k + 1) ∣ P - Q` to show that degree-`k` coefficients of powers and
substitutions depend only on lower-order coefficients.

Given any triple `(F, A, B)` satisfying these equations, substituting
`u = X * F ^ (2 * n - 1)` into `F = 1 + X * F ^ n` yields
`A = 1 + X * F ^ (2 * n - 1) * A ^ n`, and then substituting
`v = X * B ^ (n - 1)` yields `B = 1 + X * R ^ (2 * n - 1)` with
`R = B * F.subst (X * B ^ (n - 1))` and `R.constantCoeff = 1`.
-/

namespace OMA.Proof_oeis_a363309

open PowerSeries

lemma constantCoeff_subst_of_zero {f g : PowerSeries ℤ}
    (hg : constantCoeff g = 0) :
    constantCoeff (f.subst g) = constantCoeff f := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsub, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, hg, zero_pow hd, smul_zero]

lemma coeff_pow_eq_of_dvd {P Q : PowerSeries ℤ} {k m : ℕ}
    (h : X ^ (k + 1) ∣ P - Q) :
    coeff k (P ^ m) = coeff k (Q ^ m) := by
  have hd : X ^ (k + 1) ∣ P ^ m - Q ^ m := h.trans (sub_dvd_pow_sub_pow P Q m)
  have h0 : coeff k (P ^ m - Q ^ m) = 0 := X_pow_dvd_iff.mp hd k (Nat.lt_succ_self k)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

noncomputable def bSeq (n : ℕ) (A : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 =>
    coeff (k + 1)
      (A.subst (X * (mk fun i => if _ : i < k + 1 then bSeq n A i else 0) ^ (n - 1)))

lemma exists_B (n : ℕ) (A : PowerSeries ℤ) (hA0 : constantCoeff A = 1) :
    ∃ B : PowerSeries ℤ, B = A.subst (X * B ^ (n - 1)) := by
  refine ⟨mk (bSeq n A), ?_⟩
  ext k
  cases k with
  | zero =>
    have h0 : constantCoeff (X * mk (bSeq n A) ^ (n - 1)) = 0 := by simp
    rw [coeff_mk, coeff_zero_eq_constantCoeff, constantCoeff_subst_of_zero h0, hA0, bSeq]
  | succ k =>
    let B : PowerSeries ℤ := mk (bSeq n A)
    let Q : PowerSeries ℤ := mk fun i => if _ : i < k + 1 then bSeq n A i else 0
    let gB : PowerSeries ℤ := X * B ^ (n - 1)
    let gQ : PowerSeries ℤ := X * Q ^ (n - 1)
    have hBQ : X ^ (k + 1) ∣ B - Q := by
      rw [X_pow_dvd_iff]
      intro i hi
      simp [B, Q, Nat.lt_succ_iff.mp hi]
    have hg : X ^ (k + 2) ∣ gB - gQ := by
      rw [pow_succ']
      exact (by simpa [gB,gQ,mul_sub] using
        mul_dvd_mul_left X (hBQ.trans (sub_dvd_pow_sub_pow B Q (n-1))))
    have hgB : HasSubst gB := HasSubst.of_constantCoeff_zero' (by simp [gB])
    have hgQ : HasSubst gQ := HasSubst.of_constantCoeff_zero' (by simp [gQ])
    have hsubst : coeff (k + 1) (A.subst gB) = coeff (k + 1) (A.subst gQ) := by
      rw [coeff_subst' hgB, coeff_subst' hgQ]
      refine finsum_congr fun d => ?_
      rw [coeff_pow_eq_of_dvd hg]
    rw [coeff_mk, bSeq]
    exact hsubst.symm

lemma exists_defines (n : ℕ) :
    ∃ F A B, OMA.S_oeis_a363309.Defines n F A B := by
  obtain ⟨F,h⟩ := exists_B (n+1) (1+X) (by simp)
  have hu := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*F^n) = 0 by simp)
  have hF : F = 1+X*F^n := by
    rwa [Nat.add_sub_cancel,← coe_substAlgHom (R:=ℤ) hu,map_add,map_one,substAlgHom_X] at h
  let A : PowerSeries ℤ := F.subst (X * F ^ (2 * n - 1))
  have hF0 : constantCoeff F = 1 := by
    simpa using congrArg constantCoeff hF
  have hA0 : constantCoeff A = 1 := by
    dsimp [A]
    rw [constantCoeff_subst_of_zero (by simp), hF0]
  obtain ⟨B, hB⟩ := exists_B n A hA0
  exact ⟨F, A, B, hF, rfl, hB⟩

lemma exists_root (n : ℕ) (hn : 1 ≤ n) (F A B : PowerSeries ℤ)
    (hdef : OMA.S_oeis_a363309.Defines n F A B) :
    ∃ R : PowerSeries ℤ, constantCoeff R = 1 ∧ B = 1 + X * R ^ (2 * n - 1) := by
  rcases hdef with ⟨hF, hA, hB⟩
  have hF0 : constantCoeff F = 1 := by
    simpa using congrArg constantCoeff hF
  have hA0 : constantCoeff A = 1 := by
    rw [hA, constantCoeff_subst_of_zero (by simp), hF0]
  have hB0 : constantCoeff B = 1 := by
    rw [hB, constantCoeff_subst_of_zero (by simp), hA0]
  let u : PowerSeries ℤ := X * F ^ (2 * n - 1)
  have hu : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u])
  have hA_eq : A = 1 + X * F ^ (2 * n - 1) * A ^ n := by
    have h1 := congrArg (substAlgHom hu) hF
    rw [map_add,map_one,map_mul,map_pow,substAlgHom_X,coe_substAlgHom hu] at h1
    simpa [u,hA] using h1
  let v : PowerSeries ℤ := X * B ^ (n - 1)
  have hv : HasSubst v := HasSubst.of_constantCoeff_zero' (by simp [v])
  refine ⟨B * F.subst v, ?_, ?_⟩
  · rw [map_mul, hB0, constantCoeff_subst_of_zero (by simp [v]), hF0, mul_one]
  · have h1 := congrArg (substAlgHom hv) hA_eq
    rw [map_add,map_one,map_mul,map_mul,map_pow,map_pow,substAlgHom_X,
      coe_substAlgHom hv,show A.subst v = B from hB.symm] at h1
    rw [mul_pow,show B^(2*n-1)=B^(n-1)*B^n by rw [← pow_add,show n-1+n=2*n-1 by omega]]
    dsimp [v] at h1 ⊢
    linear_combination h1

end OMA.Proof_oeis_a363309

theorem OMA.solution : type_of% @OMA.S_oeis_a363309.main := fun n hn =>
  ⟨OMA.Proof_oeis_a363309.exists_defines n, OMA.Proof_oeis_a363309.exists_root n hn⟩
