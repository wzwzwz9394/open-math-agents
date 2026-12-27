import OMAStatements.S_oeis_a024385
import Mathlib

namespace OMA.P024385

open OMA.S_oeis_a024385

lemma closed (N : ℕ) :
    6 * (stats N).1 = 12 * (N : ℤ) ^ 2 - 6 * (N : ℤ) ∧
    6 * (stats N).2 = 12 * (N : ℤ) ^ 4 - 28 * (N : ℤ) ^ 3 + 15 * (N : ℤ) ^ 2 + (N : ℤ) := by
  induction N with
  | zero => simp [stats]
  | succ N ih =>
    rw [stats]
    constructor <;> push_cast
    · linear_combination ih.1
    · linear_combination ih.2 + (4*(N:ℤ)+1)*ih.1

-- The exact remainder after clearing denominators is only 3(n+1).
lemma value (n : ℕ) (h : 0 < n) : a n = (n : ℤ)^2 + ((n:ℤ)-3)/6 := by
  by_cases e : n = 1
  · subst n
    decide
  obtain ⟨h1,h2⟩ := closed (n+1)
  rw [a,if_neg h.ne']
  generalize (stats (n+1)).1 = A at h1 ⊢
  generalize (stats (n+1)).2 = B at h2 ⊢
  push_cast at h1 h2
  have bound : 3*((n:ℤ)+1) < A := by
    have hn : 2 ≤ (n:ℤ) := by omega
    nlinarith
  have remainder : 6*B = (6*(n:ℤ)^2+n-3)*A + 3*(n+1) := by
    apply mul_left_cancel₀ (show (6:ℤ) ≠ 0 by decide)
    linear_combination 6*h2 - (6*(n:ℤ)^2+n-3)*h1
  have pos : 0 < A := by omega
  have lo : 6*(((n:ℤ)-3)/6) ≤ (n:ℤ)-3 := by omega
  have hi : (n:ℤ)-3 ≤ 6*(((n:ℤ)-3)/6)+5 := by omega
  apply le_antisymm
  · have := mul_le_mul_of_nonneg_right hi pos.le
    have H : B / A < (n:ℤ)^2 + ((n:ℤ)-3)/6 + 1 :=
      (Int.ediv_lt_iff_lt_mul pos).mpr (by linarith)
    omega
  · exact (Int.le_ediv_iff_mul_le pos).mpr (by
      linarith [mul_le_mul_of_nonneg_right lo pos.le])

lemma step (n : ℕ) (h : 0 < n) : a (n+6) - a n = 12*(n:ℤ) + 37 := by
  rw [value _ (by omega),value _ h]
  push_cast
  ring_nf
  omega

lemma rec (m : ℕ) : a (m+9) = 2*a (m+8)-a (m+7)+a (m+3)-2*a (m+2)+a (m+1) := by
  have h := step (m+3) (by omega)
  have g := step (m+2) (by omega)
  have f := step (m+1) (by omega)
  simp only [Nat.add_assoc,Nat.cast_add,Nat.cast_ofNat] at h g f
  linear_combination h - 2*g + f

end OMA.P024385

open PowerSeries OMA.S_oeis_a024385 OMA.P024385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a024385.main := by
  constructor
  · rintro (_|_|_|_|_|_|_|_|_|m) h <;> try omega
    exact OMA.P024385.rec m
  · rw [mul_comm]
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [pow_succ,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
        coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
    all_goals try decide
    linear_combination OMA.P024385.rec m
