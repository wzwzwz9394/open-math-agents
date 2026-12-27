import OMAReductions.R_oeis_a128379_R1_H1_R1
import Mathlib

/-!
Jacobi's cube identity by a finite Gaussian-binomial recurrence.
The unsigned kernel is q^(k(k+1)/2) times the Gaussian binomial
[2n+1 choose n-k]. The discrete Wronskian with the signed odd
weights telescopes. Truncating modulo X^m then makes the identity
stable without any analytic convergence argument.
-/
-- Credit: @Zihanbubu

namespace JacobiCube
open Finset PowerSeries
noncomputable section

private abbrev S := PowerSeries ℤ
private abbrev q : S := X
private def P (n : ℕ) : S := ∏ j ∈ Icc 1 n, (1 - q ^ j)
private def D (n : ℕ) : S := Ring.inverse (P n)

private lemma stepP (n : ℕ) : P (n+1) = P n * (1-q^(n+1)) := by
  unfold P
  rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]

private lemma unitP (n : ℕ) : IsUnit (P n) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [stepP]
    exact ih.mul (by rw [isUnit_iff_constantCoeff]; simp [q])

private lemma cancelP (n : ℕ) : P n * D n = 1 :=
  Ring.mul_inverse_cancel _ (unitP n)

private lemma stepD (n : ℕ) : D n = (1-q^(n+1)) * D (n+1) := by
  apply (unitP n).mul_left_cancel
  rw [cancelP, ← mul_assoc, ← stepP, cancelP]

private def L (n k : ℕ) : S := if k ≤ n then D (n-k) else 0

private lemma stepL (n k : ℕ) : L n k = (1-q^(n+1-k)) * L (n+1) k := by
  unfold L
  by_cases h : k ≤ n
  · rw [if_pos h, if_pos (by omega : k ≤ n+1), show n+1-k = n-k+1 by omega, ← stepD]
  · simp [h, show n+1-k = 0 by omega]

private lemma diagL (n k : ℕ) : L (n+1) (k+1) = L n k := by
  simp [L]

private def T (k : ℕ) := k*(k+1)/2
private lemma stepT (k : ℕ) : T (k+1) = T k + (k+1) := by
  unfold T
  rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private def b (n k : ℕ) : S :=
  q^(T k) * P (2*n+1) * L n k * D (n+k+1)

private lemma cutoff {n k : ℕ} (h : n < k) : b n k = 0 := by
  simp [b, L, not_le.mpr h]

private lemma algebraic {R : Type} [CommRing R] (x y z : R) :
    (1-(x*y)^2)*(1-(x*y)^2*z) =
    (1+(x*y)^2)*(1-x)*(1-x*y^2*z) +
      x*(1-x*y^2)*(1-x*y^2*z) + x*y^2*(1-x)*(z-x) := by
  ring

-- All four neighbors can be written over the same pair of q-factorials.
private def common (n k : ℕ) : S :=
  q^(T k) * P (2*n+1) * L (n+1) k * D (n+k+2)

private lemma center (n k : ℕ) :
    b n k = common n k * (1-q^(n+1-k)) * (1-q^(n+k+2)) := by
  unfold b common
  rw [stepL n k, stepD (n+k+1)]
  ring

private lemma up (n k : ℕ) :
    b (n+1) k = common n k * (1-(q^(n+1))^2) * (1-(q^(n+1))^2*q) := by
  unfold b common
  rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, stepP (2*n+1+1), stepP (2*n+1),
    show n+1+k+1 = n+k+2 by omega, ← pow_mul,
    show (n+1)*2 = 2*n+1+1 by omega, ← pow_succ]
  ring

private lemma prev (n k : ℕ) (hk : k ≤ n+1) :
    q^(n+1)*b n (k-1) =
      common n k * q^(n+1-k) * (1-q^(n+k+1)) * (1-q^(n+k+2)) := by
  cases k with
  | zero =>
    rw [Nat.zero_sub, center]
    simp only [Nat.sub_zero, Nat.add_zero]
    ring
  | succ k =>
    rw [Nat.succ_sub_one]
    unfold b common
    rw [diagL, stepT, stepD (n+k+1), stepD (n+k+2),
      show n+(k+1)+1 = n+k+2 by omega, show n+(k+1)+2 = n+k+2+1 by omega,
      show q^(n+1) = q^(n+1-(k+1)) * q^(k+1) by rw [← pow_add, Nat.sub_add_cancel hk],
      pow_add q (T k)]
    ring

private lemma nextTerm (n k : ℕ) (hk : k ≤ n+1) :
    q^(n+1)*b n (k+1) =
      common n k * q^(n+k+1) * (1-q^(n+1-k)) * (q-q^(n+1-k)) := by
  by_cases h : k ≤ n
  · unfold b common
    rw [stepT, pow_add q (T k), stepL n (k+1), diagL, stepL n k,
      show n+(k+1)+1 = n+k+2 by omega, show n+1-(k+1) = n-k by omega,
      show n+k+1 = n+1+k by omega, pow_add q (n+1) k,
      show n+1-k = n-k+1 by omega, pow_succ q (n-k), pow_succ q k]
    ring
  · rw [cutoff (by omega : n < k+1), show n+1-k = 0 by omega]
    simp

set_option maxHeartbeats 800000 in
private lemma recB (n k : ℕ) (hk : k ≤ n+1) :
    b (n+1) k = (1+(q^(n+1))^2)*b n k + q^(n+1)*b n (k-1) + q^(n+1)*b n (k+1) := by
  rw [prev n k hk, nextTerm n k hk, center n k, up n k]
  have a : q^(n+1) = q^(n+1-k)*q^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have c : q^(n+k+1) = q^(n+1-k)*(q^k)^2 := by
    rw [← pow_mul, ← pow_add, show n+1-k+k*2 = n+k+1 by omega]
  rw [pow_succ q (n+k+1), c, a]
  linear_combination common n k * algebraic (q^(n+1-k)) (q^k) q

private def w (k : ℕ) : S := C ((-1 : ℤ)^k * (2*(k:ℤ)+1))

private lemma oddRec (k : ℕ) : w (k-1) + 2*w k + w (k+1) = 0 := by
  cases k with
  | zero => norm_num [w]
  | succ k =>
    simp only [w, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one,
      pow_succ, map_mul, map_add, map_one, map_neg, map_ofNat]
    ring

-- On the half-line the reflected value at index -1 is the value at 0.
-- This kills the lower boundary term. The upper one vanishes by support.
private def flux (n k : ℕ) : S :=
  q^(n+1) * (w k * b n (k-1) - w (k-1) * b n k)

private lemma telescope (n k : ℕ) (hk : k ≤ n+1) :
    w k * b (n+1) k = (1-q^(n+1))^2 * (w k*b n k) +
      (flux n k - flux n (k+1)) := by
  rw [recB n k hk]
  unfold flux
  rw [Nat.add_sub_cancel]
  linear_combination q^(n+1) * b n k * oddRec k

private lemma finiteCube (n : ℕ) :
    (∑ k ∈ range (n+1), w k * b n k) = P n ^ 2 := by
  induction n with
  | zero =>
    have d0 : D 0 = 1 := by simpa [P] using cancelP 0
    have h : b 0 0 = 1 := by
      simpa [b, T, L, d0] using cancelP 1
    simp [h, w, P]
  | succ n ih =>
    have h : ∀ k ∈ range (n+1+1), w k * b (n+1) k =
        (1-q^(n+1))^2 * (w k*b n k) + (flux n k - flux n (k+1)) :=
      fun k hk => telescope n k (Nat.le_of_lt_succ (mem_range.mp hk))
    have h0 : flux n 0 = 0 := by simp [flux]
    have hn : flux n (n+1+1) = 0 := by
      simp only [flux, Nat.add_sub_cancel, cutoff (by omega : n < n+1),
        cutoff (by omega : n < n+1+1), mul_zero, sub_zero]
    rw [sum_congr rfl h, sum_add_distrib, sum_range_sub', h0, hn,
      ← mul_sum, sum_range_succ, cutoff (by omega : n < n+1), ih, stepP]
    ring

private lemma tri_ge (k : ℕ) : k ≤ T k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [stepT]; omega

variable {R : Type} [CommRing R] (f : S →+* R) {m : ℕ}

private lemma stable (hm : f q ^ (m+1) = 0) {n : ℕ} (hn : m ≤ n) :
    f (P n) = f (P m) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [stepP, map_mul, ih, map_sub, map_one, map_pow,
        pow_eq_zero_of_le (by omega : m+1 ≤ n+1) hm, sub_zero, mul_one]

private lemma stableB (hm : f q ^ (m+1) = 0) (k : ℕ) (hk : k ≤ m) :
    f (b (2*m) k) * f (P m) = f (q ^ T k) := by
  have inv (j : ℕ) (hj : m ≤ j) : f (P m) * f (D j) = 1 := by
    rw [← stable f hm hj, ← map_mul, cancelP, map_one]
  unfold b L
  rw [if_pos (by omega : k ≤ 2*m), map_mul, map_mul, map_mul,
      stable f hm (by omega : m ≤ 2*(2*m)+1)]
  calc
    _ = f (q ^ T k) * (f (P m)*f (D (2*m-k))) * (f (P m)*f (D (2*m+k+1))) := by ring
    _ = _ := by rw [inv _ (by omega), inv _ (by omega), mul_one, mul_one]

private def theta (m : ℕ) : S := ∑ k ∈ range (m+1), w k * q ^ T k

-- At n = 2m, every surviving k satisfies n-k ≥ m. All three
-- q-factorials in that summand therefore stabilize simultaneously.
private lemma cube (hm : f q ^ (m+1) = 0) :
    f (theta m) = f (P m)^3 := by
  have rel := congrArg f (finiteCube (2*m))
  rw [map_sum, map_pow, stable f hm (by omega : m ≤ 2*m)] at rel
  unfold theta
  rw [map_sum, pow_succ, ← rel, sum_mul]
  calc
    _ = ∑ k ∈ range (m+1), f (w k * b (2*m) k) * f (P m) := by
      refine sum_congr rfl fun k hk => ?_
      rw [map_mul, map_mul, mul_assoc, stableB f hm k (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := by
      refine sum_subset (range_mono (by omega : m+1 ≤ 2*m+1)) ?_
      intro k _ hk
      have h : m+1 ≤ T k := le_trans (not_lt.mp (mt mem_range.mpr hk)) (tri_ge k)
      simp only [b, map_mul, map_pow, pow_eq_zero_of_le h hm, zero_mul, mul_zero]

private lemma coefficient (m : ℕ) :
    coeff m (q * (P m ^ 3) ^ 8) = coeff m (q * theta m ^ 8) := by
  let I : Ideal S := Ideal.span {q^(m+1)}
  let g := Ideal.Quotient.mk I
  have h : g q ^ (m+1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have eq : g (q * (P m ^ 3) ^ 8) = g (q * theta m ^ 8) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, cube g h]
  have dv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have e := X_pow_dvd_iff.mp dv m (by omega)
  rwa [map_sub, sub_eq_zero] at e

end
end JacobiCube

open Finset PowerSeries in
theorem OMA.solution : OMA.R_oeis_a128379_R1_H1_R1.H1 := by
  intro m _
  rw [prod_pow]
  exact JacobiCube.coefficient m
