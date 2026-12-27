import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
import Mathlib

/-! The stable linear coefficient detects a ternary digit of a power of two. -/

-- Credit: @remuonageru

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo digitModPow)

/- The earlier reduction with 120 digits uses the cubing recurrence.
   We factor out its increment to see directly which digits are fixed.
   Credit for that recurrence and the digit lemmas used below follows. -/
-- Credit: @bigdegenenergy
private def nextCoeff (v u : ℕ) : ℕ :=
  u + 3 ^ (v+1) * (u ^ 2 + 3 ^ v * u ^ 3)

private def coeff : ℕ → ℕ
  | 0 => 1
  | v+1 => nextCoeff v (coeff v)

private lemma cube_formula (v : ℕ) :
    4 ^ (3 ^ v) = 1 + 3 ^ (v+1) * coeff v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [pow_succ 3 v, pow_mul, ih, coeff, nextCoeff]
    simp only [pow_succ]
    ring

-- From index i on, the increment is a multiple of 3^(i+1).
private lemma stationary (i v : ℕ) (h : i ≤ v) :
    coeff v ≡ coeff i [MOD 3 ^ (i+1)] := by
  induction v, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ v hv ih =>
    rw [coeff, nextCoeff]
    have hz : 3 ^ (v+1) * (coeff v ^ 2 + 3 ^ v * coeff v ^ 3) ≡ 0 [MOD 3 ^ (i+1)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _)
    simpa only [add_zero] using ih.add hz

-- The exact coefficient grows too quickly to evaluate. Reduce after every step.
private def bounded : ℕ → ℕ
  | 0 => 1
  | v+1 => nextCoeff v (bounded v) % 3 ^ 192

private lemma bounded_correct (v : ℕ) : coeff v ≡ bounded v [MOD 3 ^ 192] := by
  induction v with
  | zero => exact Nat.ModEq.refl _
  | succ v ih =>
    rw [coeff, bounded]
    apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
    exact ih.add (((ih.pow 2).add ((ih.pow 3).mul_left _)).mul_left _)

private def U : ℕ := 24017992092242029141583469623257476250620510847838477538771699341911904958955733160066300124

set_option maxRecDepth 4096 in
private lemma checked : bounded 191 = U := by decide +kernel

private lemma low_digits (i v : ℕ) (hi : i < min (v+1) 192) :
    coeff v ≡ U [MOD 3 ^ (i+1)] := by
  have hu := bounded_correct 191
  rw [checked] at hu
  exact ((stationary i v (by omega)).trans (stationary i 191 (by omega)).symm).trans
    (hu.of_dvd (Nat.pow_dvd_pow 3 (by omega)))

private lemma linear_term (q u w : ℕ) :
    ∃ z : ℕ, (1 + q*u)^w = 1 + q*(u*w + q*z) := by
  induction w with
  | zero => exact ⟨0, by simp⟩
  | succ w ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + u*(u*w + q*z), ?_⟩
    rw [pow_succ, hz]
    ring

private lemma shifted (s v w : ℕ) (hs : 2^s < 3^(v+1)) :
    ∃ z : ℕ, 2^(s + 2*(3^v*w)) / 3^(v+1) = 2^s * coeff v * w + 3^(v+1)*z := by
  obtain ⟨z, hz⟩ := linear_term (3^(v+1)) (coeff v) w
  refine ⟨2^s*z, ?_⟩
  rw [pow_add, pow_mul 2 2, pow_mul (2^2) (3^v), show (2:ℕ)^2 = 4 by rfl, cube_formula, hz,
    mul_add, mul_one, mul_left_comm (2^s) (3^(v+1)), Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hs, zero_add]
  ring

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1.H3 := by
  intro s v w i hs hi h
  change (2^s * U * w) / 3^i % 3 = 2 at h
  obtain ⟨z, hz⟩ := shifted s v w hs
  have hzero : 3^(v+1)*z ≡ 0 [MOD 3^(i+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _)
  have hm : (2^s * coeff v * w + 3^(v+1)*z) % 3^(i+1) = (2^s * U * w) % 3^(i+1) := by
    exact (((((low_digits i v hi).mul_left (2^s)).mul_right w).add hzero).trans
      (by rw [add_zero]))
  apply digitTwo (i := v+1+i)
  rw [pow_add 3 (v+1) i, ← Nat.div_div_eq_div_mul, hz,
    digitModPow _ (i+1) i (by omega), hm, ← digitModPow _ (i+1) i (by omega)]
  exact h
