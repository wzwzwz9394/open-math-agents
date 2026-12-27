import OMAStatements.S_oeis_a058347
import Mathlib

open OMA.S_oeis_a058347 Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a058347.main := by
  let S (n k : ℕ) : ℚ := T n k/2^(n*k)
  let q (n : ℕ) : ℚ := (2^n)⁻¹
  have t n : T n 0 = 0 := by rcases n with _ | _ | n <;> simp [T]
  have z n : S 0 n = 0 ∧ S n 0 = 0 ∧ S 1 n = n ∧ q (n+1) = q n/2 ∧ q 0 = 1 := by
    rcases n with _ | n <;> simp [S, T, q, t] <;> ring
  have v n k : S (n+1) (k+1) = q (k+1)*S n (k+1)+(1-q (k+1))*(S n k+2+2*n*q (k+1))+2*(k-1)*q (n+1)+4*q (n+1)*q (k+1) := by
    simp only [S, q]
    match n, k with
    | 0, _ | _+1, 0 =>
      simp [T, t]
      field_simp
      ring
    | n+1, k+1 =>
      rw [T]
      push_cast [cast_sub (le_self_pow (by omega : k+3 ≠ 0) 2), cast_sub (Nat.one_le_two_pow (n := k+2))]
      field_simp
      ring
  have s N : ∀ n k, n+k < N → S n k = S k n := by
    induction N with
    | zero => simp
    | succ N H =>
      rintro (_ | _ | n) (_ | _ | k) h
      any_goals simp [z]
      · grind
      · grind
      linear_combination (norm := (simp only [z]; push_cast; ring)) v (n+1) (k+1)-v (k+1) (n+1)+q k/4*(H (n+1) (k+2) (by omega)+v (k+1) n)+q n/4*(H (n+2) (k+1) (by omega)-v (n+1) k)-(1-q n/2)/2*(v n k+q k/2*H n (k+1) (by omega)+(1-q k/2)*H n k (by omega))+(1-q k/2)/2*(v k n-q n/2*H (n+1) k (by omega))+(3-q k/2-q n/2-q n*q k/4)/2*H (n+1) (k+1) (by omega)
  intro n k
  simpa [S, mul_comm k n] using s _ n k (by omega : _ < n+k+1)
