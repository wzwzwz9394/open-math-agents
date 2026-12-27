import OMAReductions.R_oeis_a341037_R1_H2_R1_H1_R1
import Mathlib

/-!
The half-modulus argument is suggested by @Zihanbubu in the parent
reduction. We use the right divisibility test of @vick33 in R1.
For a strictly smaller successor, the multiple in the test is positive
and strictly below twice the divisor. Its quotient is therefore one.
-/

open OMA.S_oeis_a341037 OMA.R_oeis_a341037_R1

private theorem recorded {y j : ℕ} (h : y ∈ terms j) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = y := by
  induction j with
  | zero =>
    have e : y = 1 := List.mem_singleton.mp h
    exact ⟨1, by decide, by simpa [a, terms] using e.symm⟩
  | succ j ih =>
    rcases List.mem_append.mp h with h | h
    · exact ih h
    exact ⟨j+2, by omega, by simpa [a, terms] using (List.mem_singleton.mp h).symm⟩

private theorem quotient_one {x z : ℕ} (hz : 0 < z)
    (edge : concat x z % (x+z) = x)
    (small : z * (10^(Nat.digits 10 z).length-4) < 2*x) :
    z * (10^(Nat.digits 10 z).length-3) = x := by
  let D := 10^(Nat.digits 10 z).length
  have w : 10 ≤ D := by
    dsimp [D]
    rw [Nat.length_digits 10 z (by decide) hz.ne', pow_succ]
    have : 0 < 10^(Nat.log 10 z) := by positivity
    omega
  have h : x+z ∣ z*(D-2) := (edge_iff_right _ _ hz).mp edge
  obtain ⟨k,hk⟩ := h
  have nz : k ≠ 0 := by
    have pos : 0 < z*(D-2) := Nat.mul_pos hz (by omega)
    intro eq
    rw [hk,eq,mul_zero] at pos
    omega
  have lt : k < 2 := by
    by_contra! hn
    have p := Nat.mul_le_mul_left (x+z) hn
    rw [← hk, show D-2 = D-4+2 by omega, mul_add] at p
    change z*(D-4) < 2*x at small
    omega
  rw [show k = 1 by omega, mul_one, show D-2 = D-3+1 by omega, mul_add, mul_one] at hk
  exact Nat.add_right_cancel hk

theorem OMA.solution : OMA.R_oeis_a341037_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a341037_R1_H2_R1_H1_R1.H1
  intro F G y hy hF hit
  obtain ⟨n,hn,ha⟩ := hit
  let D := 10^(Nat.digits 10 y).length
  have prop : 10 ≤ D ∧ D % 2 = 0 := by
    dsimp [D]
    rw [Nat.length_digits 10 y (by decide) (by omega), pow_succ]
    have : 0 < 10^(Nat.log 10 y) := by positivity
    omega
  let L := terms (n-1)
  have eq : L.getLastD 0 = G y := ha
  by_cases mem : y ∈ L
  · exact recorded mem
  have legal : concat (L.getLastD 0) y % (L.getLastD 0+y) = L.getLastD 0 := by
    rw [eq]
    apply (edge_iff_right _ _ hy).mpr
    change y*(D/2-2)+y ∣ y*(D-2)
    refine ⟨2, ?_⟩
    rw [show D-2 = (D/2-2+1)*2 by omega, ← mul_assoc, mul_add, mul_one]
  let A := {z : ℕ | 1 ≤ z ∧ z ∉ L ∧
    concat (L.getLastD 0) z % (L.getLastD 0+z) = L.getLastD 0}
  have yok : y ∈ A := ⟨hy,mem,legal⟩
  have le : next L ≤ y := Nat.sInf_le yok
  have ok : next L ∈ A := Nat.sInf_mem ⟨y,yok⟩
  rcases le.eq_or_lt with e | lt
  · refine ⟨n+1,by omega,?_⟩
    change (terms n).getLastD 0 = y
    conv_lhs => rw [show n = n-1+1 by omega, terms]
    simpa [L] using e
  have step := ok.2.2
  rw [eq] at step
  exfalso
  apply hF (next L) ok.1
  apply quotient_one ok.1 step
  have width : 10^(Nat.digits 10 (next L)).length ≤ D :=
    Nat.pow_le_pow_right (by decide) (Nat.le_length_digits_le 10 _ _ lt.le)
  calc
    _ ≤ next L * (D-4) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right width 4)
    _ < y * (D-4) := Nat.mul_lt_mul_of_pos_right lt (by omega)
    _ = 2 * G y := by
      change y*(D-4) = 2*(y*(D/2-2))
      rw [show D-4 = (D/2-2)*2 by omega, ← mul_assoc, mul_comm _ 2]
