import OMAStatements.S_oeis_a380191
import Mathlib

open OMA.S_oeis_a380191 PowerSeries Finset Nat

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- `A 2 r n` is the coefficient of x^n in D^r and `A 1 j i` the ballot number [x^i] C^j (C = Catalan series). All families
-- satisfy w (j+1) (n+1) = w j (n+1) + w (j+c) n, so `s` moves one unit from the first factor of a convolution to the
-- second. Used for D^r D = D^(r+1), for binomial(2i+j, i), and for 2 binomial(2i, i) - binomial(2i+1, i) = A 1 1 i.
def A (c r : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((c + 1) * n + r + c).choose (n + 1) - c * ((c + 1) * n + r + c).choose n

theorem a (c r n : ℕ) : A c (r + 1) (n + 1) = A c r (n + 1) + A c (r + (c + 1)) n := by
  obtain _ | m := n
  · simp [A]
  · simp only [A]
    rw [show (c + 1) * (m + 1) + (r + 1) + c = (c + 1) * (m + 1) + r + c + 1 by ring, show (c + 1) * m + (r + (c + 1)) + c = (c + 1) * (m + 1) + r + c by ring, choose_succ_succ', choose_succ_succ' _ m]
    push_cast
    ring

theorem z (c n : ℕ) : A c 0 (n + 1) = 0 := by
  have := choose_succ_right_eq ((c + 1) * n + c) n
  rw [show (c + 1) * n + c - n = c * (n + 1) by grind, ← mul_assoc] at this
  simp [A, Nat.eq_of_mul_eq_mul_right (by simp) this]
  ring

def S (w : ℕ → ℕ → ℚ) (e n j k : ℕ) := ∑ p ∈ antidiagonal n, w j p.1 * A 2 (e * p.1 + k) p.2

theorem s (w) (c e : ℕ) (g : c + e = 3) (h0 : ∀ j, w (j + 1) 0 = w j 0) (h : ∀ j n, w (j + 1) (n + 1) = w j (n + 1) + w (j + c) n) (n : ℕ) :
    ∀ j k, S w e n (j + 1) k = S w e n j (k + 1) := by
  induction n with
  | zero => simp [S, h0, A]
  | succ n i =>
    intro j k
    have : ∀ d j k, S w e n (j + d) k = S w e n j (k + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d l => intro j k; rw [← add_assoc, i, l]; ring_nf
    have t := this c j (k + e)
    rw [add_assoc, add_comm e, g] at t
    trans S w e (n + 1) j k + S w e n j (k + 3)
    · rw [← t]
      simp [S, Nat.sum_antidiagonal_succ, h, h0, add_mul, sum_add_distrib, mul_add, add_assoc, add_comm e]
    · simp [S, Nat.sum_antidiagonal_succ', ← add_assoc, a, mul_add, sum_add_distrib, show ∀ r, A 2 r 0 = 1 from fun _ => rfl]

theorem F (r : ℕ) : D ^ r = mk (A 2 r) := by
  have : D = mk (A 2 1) := by
    ext n
    cases n with
    | zero => simp [D, A]
    | succ n =>
      have := choose_succ_right_eq (3 * n + 3) n
      rw [show 3 * n + 3 - n = 2 * n + 3 by omega] at this
      qify at this
      simp [D, A]
      grind
  have z : mk (A 2 0) = 1 := by
    ext (_ | _) <;> simp [z] <;> rfl
  induction r with
  | zero => simp [z]
  | succ r i =>
    have e : mk (A 2 r) * mk (A 2 1) = mk (A 2 (r + 1)) * mk (A 2 0) := by
      ext n
      simpa [S, coeff_mul] using (s (A 2) 3 0 rfl (fun _ => rfl) (a 2) n r 0).symm
    rw [pow_succ, i, this, e, z, mul_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a380191.main := by
  intro n k h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have t (i) (h : i ≤ n) : T (n + k) (i + k) = A 2 (i + k) (n - i) + A 2 (i + k) (n - i) - A 2 (i + k + 1) (n - i) := by
    rw [T, show n + k = n - i + (i + k) by omega, show (2 - D) * (X * D) ^ (i + k) = (D ^ (i + k) + D ^ (i + k) - D ^ (i + k + 1)) * X ^ (i + k) by ring, coeff_mul_X_pow, F, F]
    simp
  have u : A110616 (n + k) k = A 2 (k + 1) n := by
    rw [A110616, show D * (X * D) ^ k = D ^ (k + 1) * X ^ k by ring, coeff_mul_X_pow, F, coeff_mk]
  have b := s (fun j i => (2 * i + j).choose i) 2 1 rfl (by simp) (by
    intro j n
    rw [show 2 * (n + 1) + (j + 1) = 2 * n + (j + 2) + 1 by ring, choose_succ_succ']
    push_cast
    ring_nf) n 0 k
  have c := s (A 1) 2 1 rfl (fun _ => rfl) (a 1) n 0 k
  have d : S (A 1) 1 n 0 (k + 1) = A 2 (k + 1) n := by
    cases n <;> simp [S, Nat.sum_antidiagonal_succ, z] <;> simp [A]
  have v i : A 1 1 i = (2 * i).choose i + (2 * i).choose i - (2 * i + 1).choose i := by
    cases i <;> simp [A, mul_add, choose_succ_succ' (_ + 1 + 1)]
  rw [u, Nat.add_sub_cancel, sum_congr rfl fun i hi => by rw [t i (by grind)], ← Nat.sum_antidiagonal_eq_sum_range_succ fun i m => ((2 * i).choose i : ℚ) * (A 2 (i + k) m + A 2 (i + k) m - A 2 (i + k + 1) m), ← d, ← c]
  simp [S, v, sub_mul, mul_sub, add_mul, mul_add, sum_add_distrib, add_assoc] at *
  simp [b]
