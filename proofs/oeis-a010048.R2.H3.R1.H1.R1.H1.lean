import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1

/-!
# No integer zeros of the half-degree Fibonomial polynomial

The result holds for every m ≥ 2. If Q_m is the reciprocal transform of
the row of degree 2m, a two-row Pascal identity gives

  Q_(m+1)(a) = L_(2m+1) Q_m(a) + (-1)^m a Q_m(-a).

Suppose Q_m(a) = 0. Choose v = 1 or -4 so that N = a^2 + v^2 is odd.
For each prime p dividing N, diagonalize the recurrence at r = v/a
and -r modulo p. The first product vanishes because v is one of the
first two signed Lucas numbers w_k = (-1)^k L_(2k+1). Therefore the
second product also vanishes, so p divides w_k + v for some k.
Both possible sums factor into Lucas numbers. This forces 5 to be a
nonzero square modulo p, so p^2 = 1 modulo 5 by quadratic reciprocity.
Then N^2 = 1 modulo 5, which would require 5 to divide a. The same
recurrence excludes that case directly.

Source: https://oeis.org/A010048, conjecture of Ralf Stephan.
The statement is by @sntntHb. We use FibRows.pascal, FibRows.diag,
FibRows.zero, FibReciprocal.fibonomial_symm and FibReciprocal.sum_pairs
from @follperson's reduction R2.H3.R1, which credits @LK46DPA and
@BulletproofXXII. We use the integral Dickson lift of R2.H3.R1.H1.R1.
This result covers the finite range checked by @mjkang-estrella and
all higher indices. Higher-degree factors remain a separate problem.
Credit: @thesky1231 with OpenAI Codex.
-/

namespace FibonomialTrace

open OMA.S_oeis_a010048


def F (n : ℕ) : ℤ := Nat.fib n

def L (n : ℕ) : ℤ := 2 * F (n + 1) - F n

def row (n k : ℕ) : ℤ := fibonomial n k

lemma nextF (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  simp [F, Nat.fib_add_two]

lemma addF (n k : ℕ) :
    F (n + k + 1) = F n * F k + F (n + 1) * F (k + 1) := by
  simp [F, Nat.fib_add]

lemma addF' (n k : ℕ) :
    F (n + k + 2) = F n * F (k + 1) + F (n + 1) * (F k + F (k + 1)) := by
  rw [show n + k + 2 = n + (k + 1) + 1 by omega, addF, nextF]

lemma cassini (n : ℕ) :
    F (n + 1) ^ 2 - F n * F (n + 1) - F n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [pow_succ (-1 : ℤ), ← ih]
    change F (n + 2) ^ 2 - F (n + 1) * F (n + 2) - F (n + 1) ^ 2 = _
    rw [nextF]
    ring

lemma lucas_norm (n : ℕ) : L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n := by
  unfold L
  rw [← cassini]
  ring

lemma lucas_first (k : ℕ) :
    L (2 * k + 1) + (-1) ^ k = L k * L (k + 1) := by
  unfold L
  rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
  ring

lemma lucas_second (k : ℕ) :
    L (2 * k + 1) - 4 * (-1) ^ k = (3 * F k - F (k + 1)) * L (k + 2) := by
  unfold L
  rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 2 + 1 = (k + 1) + 2 by omega, nextF (k+1),
    show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
  ring

lemma prev_lucas (k : ℕ) : 3 * F (k + 1) - F (k + 1 + 1) = L k := by
  unfold L
  rw [show k + 1 + 1 = k + 2 by rfl, nextF]
  ring

lemma outside (n k : ℕ) (h : n < k) : row n k = 0 := by
  have hz : (∏ i ∈ Finset.range k, Nat.fib (n - i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
  simp [row, fibonomial, hz]

lemma row_symm (n k : ℕ) (h : k ≤ n) : row n k = row n (n - k) := by
  unfold row
  rw [FibReciprocal.fibonomial_symm n k h]

lemma pascalZ (n k : ℕ) (h : k ≤ n) :
    row (n + 1) (k + 1) = F k * row n (k + 1) + F (n - k + 1) * row n k := by
  rcases h.eq_or_lt with h | h
  · subst k
    rw [outside n (n+1) (by omega)]
    simp [row, FibRows.diag, F]
  unfold row F
  exact_mod_cast FibRows.pascal n k h

lemma ratio (n k : ℕ) (h : k ≤ n) :
    F (k + 1) * row n (k + 1) = F (n - k) * row n k := by
  rcases h.eq_or_lt with h | h
  · subst k
    rw [outside n (n+1) (by omega), Nat.sub_self]
    simp [F]
  have a := pascalZ n k h.le
  have b := pascalZ n (n - (k + 1)) (by omega)
  rw [show n - (k + 1) + 1 = n - k by omega,
    row_symm (n+1) (n-k) (by omega), show n + 1 - (n - k) = k + 1 by omega,
    row_symm n (n-k) (by omega), Nat.sub_sub_self h.le,
    row_symm n (n-(k+1)) (by omega), Nat.sub_sub_self (by omega : k + 1 ≤ n),
    nextF k] at b
  have hf : F (n - k + 1) = F (n - (k + 1)) + F (n - k) := by
    simpa only [show n - (k+1) + 1 = n - k by omega,
      show n - (k+1) + 2 = n - k + 1 by omega] using nextF (n-(k+1))
  rw [hf] at a
  linarith only [a, b]

lemma raise_right (n k : ℕ) (h : k ≤ n) :
    F (k + 1) * row (n + 1) (k + 1) = F (n + 1) * row n k := by
  have hf := addF k (n-k)
  rw [Nat.add_sub_of_le h] at hf
  rw [pascalZ n k h, hf]
  linear_combination F k * ratio n k h

lemma raise_left (n k : ℕ) (h : k ≤ n) :
    F (n - k + 1) * row (n + 1) k = F (n + 1) * row n k := by
  have a := raise_right n (n-k) (by omega)
  rw [row_symm (n+1) (n-k+1) (by omega), show n+1-(n-k+1) = k by omega,
    row_symm n (n-k) (by omega), Nat.sub_sub_self h] at a
  exact a

def prevRow (n k : ℕ) : ℤ := if k = 0 then 0 else row n (k - 1)

lemma previous_ratio (n k : ℕ) (h : k ≤ n) :
    F (n - k + 1) * prevRow n k = F k * row n k := by
  cases k with
  | zero => simp [F, prevRow]
  | succ k =>
    have hh := ratio n k (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega]
    simpa [prevRow] using hh.symm

lemma local_identity (k t : ℕ) (he : (-1 : ℤ) ^ k = (-1) ^ t) :
    F (k + t + 1) * F (k + t + 2) =
      L (k + t + 1) * F (k + 1) * F (t + 1) +
      (-1) ^ (k + 1) * (F k * F (k + 1) + F t * F (t + 1)) := by
  have ht := cassini t
  rw [← he] at ht
  unfold L
  rw [show k + t + 1 + 1 = k + t + 2 by rfl, addF' k t, addF k t, pow_succ (-1 : ℤ)]
  linear_combination -F k * F (k + 1) * ht - F t * F (t + 1) * cassini k

lemma signs (m k : ℕ) (hk : k ≤ 2 * m) :
    (-1 : ℤ) ^ k = (-1) ^ (2 * m - k) := by
  have hsq (j : ℕ) : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    _ = (-1 : ℤ) ^ k * ((-1) ^ (2 * m - k) * (-1) ^ (2 * m - k)) := by rw [hsq, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, pow_mul]
      norm_num

/-- A second-order Pascal identity. Out-of-range neighbors are zero. -/
lemma two_rows (m k : ℕ) (hk : k ≤ 2 * m) :
    row (2 * m + 2) (k + 1) =
      L (2 * m + 1) * row (2 * m) k +
      (-1) ^ (k + 1) * (row (2 * m) (k + 1) + prevRow (2 * m) k) := by
  let n := 2 * m
  let t := n - k
  have he := local_identity k t (signs m k hk)
  rw [show k + t = n by unfold t n; omega] at he
  have hr := raise_right (n + 1) k (by unfold n; omega)
  have hl := raise_left n k hk
  have h₁ := ratio n k hk
  have h₂ := previous_ratio n k hk
  have hld : F (k + 1) * F (t + 1) ≠ 0 := by
    unfold F
    exact mul_ne_zero (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < k + 1)).ne')
      (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < t + 1)).ne')
  apply mul_left_cancel₀ hld
  change F (k + 1) * F (t + 1) * row (n + 1 + 1) (k + 1) =
    F (k + 1) * F (t + 1) *
      (L (n + 1) * row n k + (-1) ^ (k + 1) * (row n (k + 1) + prevRow n k))
  change F (t + 1) * row (n + 1) k = _ at hl
  change F (k + 1) * row n (k + 1) = F t * row n k at h₁
  change F (t + 1) * prevRow n k = _ at h₂
  rw [show n + 2 = n + 1 + 1 by rfl] at he
  linear_combination F (t + 1) * hr + F (n + 1 + 1) * hl + row n k * he
    - (-1 : ℤ) ^ (k + 1) * F (t + 1) * h₁
    - (-1 : ℤ) ^ (k + 1) * F (k + 1) * h₂



open Finset Polynomial

noncomputable def Q (m : ℕ) : ℤ[X] :=
  C (row (2 * m) m) +
  ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)

section Ring

variable {R : Type*} [CommRing R]

def P (n : ℕ) (x : R) : R :=
  ∑ k ∈ range (n + 1), (row n k : R) * x ^ k

lemma sum_next (n : ℕ) (x : R) :
    (∑ k ∈ range (n+1), (row n (k+1) : R) * x ^ (k+1)) = P n x - 1 := by
  have h := sum_range_succ' (fun k => (row n k : R) * x ^ k) (n+1)
  rw [sum_range_succ _ (n+1), outside n (n+1) (by omega),
    show row n 0 = 1 by simp [row, FibRows.zero]] at h
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, pow_zero, one_mul] at h
  exact eq_sub_of_add_eq h.symm

lemma sum_prev (n : ℕ) (x : R) :
    (∑ k ∈ range (n+1), (prevRow n k : R) * x ^ (k+1)) = x ^ 2 * (P n x - x ^ n) := by
  have h : P n x - x ^ n = ∑ k ∈ range n, (row n k : R) * x ^ k := by
    unfold P
    rw [sum_range_succ, show row n n = 1 by simp [row, FibRows.diag]]
    simp
  rw [h, mul_sum, sum_range_succ']
  simp only [prevRow, if_true, Int.cast_zero, zero_mul, add_zero,
    Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro k _
  ring

lemma sum_mid (m : ℕ) (x : R) :
    (∑ k ∈ range (2*m+1), (row (2*m+2) (k+1) : R) * x ^ (k+1)) =
      (L (2*m+1) : R) * x * P (2*m) x +
      (∑ k ∈ range (2*m+1), (row (2*m) (k+1) : R) * (-x) ^ (k+1)) +
      ∑ k ∈ range (2*m+1), (prevRow (2*m) k : R) * (-x) ^ (k+1) := by
  unfold P
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [two_rows m k (by have := mem_range.mp hk; omega)]
  push_cast
  rw [neg_pow]
  ring

theorem P_step (m : ℕ) (x : R) :
    P (2*(m+1)) x = (1+x^2) * P (2*m) (-x) + (L (2*m+1) : R) * x * P (2*m) x := by
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  unfold P
  rw [sum_range_succ _ (2*m+2), sum_range_succ' _ (2*m+1),
    show row (2*m+2) 0 = 1 by simp [row, FibRows.zero],
    show row (2*m+2) (2*m+2) = 1 by simp [row, FibRows.diag],
    sum_mid, sum_next, sum_prev]
  have hx : (-x) ^ (2*m) = x ^ (2*m) := by rw [pow_mul, neg_sq, pow_mul]
  rw [hx, neg_sq]
  simp only [Int.cast_one, one_mul, pow_zero, P]
  ring

lemma reconstruct (m : ℕ) (a : ℤ) (x y : R) (hxy : x*y=1) (hs : x+y=(a : R)) :
    P (2*m) x = x^m * (((Q m).eval a : ℤ) : R) := by
  have evalD (j : ℕ) :
      (((dickson 1 (1 : ℤ) j).eval a : ℤ) : R) = x^j + y^j := by
    change Int.castRingHom R ((dickson 1 (1 : ℤ) j).eval a) = _
    rw [← eval_map_apply, map_dickson, map_one]
    change (dickson 1 (1 : R) j).eval (a : R) = _
    rw [← hs]
    exact dickson_one_one_eval_add_inv x y hxy j
  unfold P Q
  rw [FibReciprocal.sum_pairs]
  simp only [eval_add, eval_finsetSum, eval_mul, eval_C, Int.cast_add, Int.cast_sum,
    Int.cast_mul, evalD, mul_add, mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro i hi
  have hk := mem_range.mp hi
  have hr := row_symm (2*m) (m+i+1) (by omega)
  rw [show 2*m-(m+i+1) = m-(i+1) by omega] at hr
  have hpow : x^m * y^(i+1) = x^(m-(i+1)) := by
    calc
      _ = x^(m-(i+1)) * (x*y)^(i+1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i+1 ≤ m)]
      _ = _ := by rw [hxy, one_pow, mul_one]
  rw [hr, ← hpow, pow_add, pow_add]
  ring

end Ring


lemma Q_zero (a : ℤ) : (Q 0).eval a = 1 := by
  simp [Q, row, FibRows.zero]

/-- The signed recurrence is valid over the integers for every trace. -/
theorem Q_step (m : ℕ) (a : ℤ) :
    (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
      (-1)^m * a * (Q m).eval (-a) := by
  let K := QuadraticAlgebra ℤ (-1) a
  let x : K := QuadraticAlgebra.omega
  let y : K := (a : K) - x
  have coe (z : ℤ) : algebraMap ℤ K z = (z : K) := by
    simp
  have hx : x*x = -1 + (a : K)*x := by
    rw [show x * x = algebraMap ℤ K (-1) + algebraMap ℤ K a * x by
      exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    rw [coe, coe]
    norm_num
  have hxy : x*y = 1 := by
    unfold y
    rw [mul_sub, hx]
    ring
  have hs : x+y = (a : K) := by unfold y; ring
  have hn : -x + -y = ((-a : ℤ) : K) := by rw [Int.cast_neg, ← hs]; ring
  have h := P_step m x
  rw [reconstruct (m+1) a x y hxy hs,
    reconstruct m (-a) (-x) (-y) (by rw [neg_mul_neg, hxy]) hn,
    reconstruct m a x y hxy hs] at h
  have he : 1+x^2 = (a : K) * x := by rw [sq, hx]; ring
  rw [he, neg_pow] at h
  have eq : x^(m+1) * algebraMap ℤ K ((Q (m+1)).eval a) =
      x^(m+1) * algebraMap ℤ K (L (2*m+1) * (Q m).eval a + (-1)^m * a * (Q m).eval (-a)) := by
    simp only [map_add, map_mul, map_pow, map_neg, map_one]
    simp only [coe]
    rw [h]
    ring
  have hu : y^(m+1) * x^(m+1) = 1 := by rw [← mul_pow, mul_comm, hxy, one_pow]
  have h' := congrArg (fun z => y^(m+1) * z) eq
  rw [← mul_assoc, ← mul_assoc, hu, one_mul, one_mul] at h'
  apply (QuadraticAlgebra.algebraMap_injective (R := ℤ) (a := -1) (b := a))
  exact h'



def w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)

lemma sign_square (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma anti_one (k : ℕ) : w k + 1 = (-1) ^ k * (L k * L (k + 1)) := by
  unfold w
  rw [← lucas_first, mul_add, sign_square]

lemma anti_four (k : ℕ) :
    w k + (-4) = (-1) ^ k * ((3 * F k - F (k + 1)) * L (k + 2)) := by
  unfold w
  rw [← lucas_second]
  linear_combination 4 * sign_square k

lemma w0 : w 0 = 1 := by decide
lemma w1 : w 1 = -4 := by decide

variable {p : ℕ} [Fact p.Prime]

lemma lucas_collision {v : ℤ} (hv : v = 1 ∨ v = -4) (k : ℕ)
    (hc : (w k : ZMod p) + v = 0) : ∃ j : ℕ, (L j : ZMod p) = 0 := by
  have hu : (((-1 : ℤ) ^ k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← Int.cast_add] at hc
  rcases hv with rfl | rfl
  · rw [anti_one, Int.cast_mul, Int.cast_mul] at hc
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
    · exact ⟨k, h⟩
    exact ⟨k + 1, h⟩
  rw [anti_four, Int.cast_mul, Int.cast_mul] at hc
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
  · cases k with
    | zero => simp [F] at h
    | succ j =>
      rw [prev_lucas] at h
      exact ⟨j, h⟩
  exact ⟨k + 2, h⟩

lemma two_nonzero (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  simpa using ZMod.prime_ne_zero p 2 hp

lemma at_five (k : ℕ) : (L k : ZMod 5) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hn := congrArg (Int.castRingHom (ZMod 5)) (lucas_norm k)
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
    Int.coe_castRingHom] at hn
  rw [h, show (5 : ZMod 5) = 0 by decide] at hn
  have hu : (4 : ZMod 5) * (-1) ^ k ≠ 0 :=
    mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  exact hu (by simpa using hn.symm)

/-- The product of signed terms can have a collision only at primes
where five is a nonzero square, provided minus one is a square. -/
lemma good_prime (hp : p ≠ 2) {r : ZMod p} (hr : r ^ 2 = -1)
    (hL : ∃ j : ℕ, (L j : ZMod p) = 0) : (p : ZMod 5) ^ 2 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨j, hj⟩ := hL
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact at_five j hj
  have hn : (L j : ZMod p) ^ 2 - 5 * (F j : ZMod p) ^ 2 = 4 * (-1) ^ j := by
    have eq := congrArg (Int.castRingHom (ZMod p)) (lucas_norm j)
    simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Int.coe_castRingHom] using eq
  rw [hj] at hn
  have hx : (2 * r ^ (j + 1)) ^ 2 = 5 * (F j : ZMod p) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (j+1) 2, pow_mul, hr, pow_succ]
    linear_combination hn
  have hr' : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hf : (F j : ZMod p) ≠ 0 := by
    intro h
    have hh : (2 * r ^ (j + 1)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (two_nonzero hp) (pow_ne_zero _ hr'))
    exact hh (by rw [hx, h]; ring)
  have h5 : IsSquare ((5 : ℕ) : ZMod p) := by
    refine ⟨(2 * r ^ (j + 1)) / F j, ?_⟩
    rw [← sq, div_pow, hx]
    push_cast
    field_simp
  have hs : IsSquare (p : ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp).mpr h5
  have hnz := ZMod.prime_ne_zero 5 p hp5.symm
  obtain ⟨x, hx'⟩ := hs
  rw [hx'] at hnz ⊢
  exact (show ∀ v : ZMod 5, v * v ≠ 0 → (v * v) ^ 2 = 1 by decide) x hnz


noncomputable def value (m : ℕ) (a : ℤ) : ℤ := (Q m).eval a

lemma value_step (m : ℕ) (a : ℤ) :
    (value (m + 1) a : ZMod p) = (L (2*m+1) : ZMod p) * value m a +
      (-1 : ZMod p)^m * a * value m (-a) := by
  have h := congrArg (Int.castRingHom (ZMod p)) (Q_step m a)
  simpa only [value, map_mul, map_add, map_pow, map_neg, map_one, Int.coe_castRingHom] using h

lemma value_nonzero_five (m : ℕ) {a : ℤ} (ha : (a : ZMod 5) = 0) :
    (value m a : ZMod 5) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction m with
  | zero => simp [value, Q_zero]
  | succ m ih =>
    rw [value_step, ha, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (at_five _) ih

noncomputable def project (m : ℕ) (a : ℤ) (r : ZMod p) : ZMod p :=
  (value m a : ZMod p) + r * value m (-a)

lemma project_step (m : ℕ) (a : ℤ) {r : ZMod p} (hr : r ^ 2 = -1) :
    project (m + 1) a r =
      ((L (2*m+1) : ZMod p) - (-1 : ZMod p)^m * a * r) * project m a r := by
  unfold project
  rw [value_step, value_step, neg_neg, Int.cast_neg]
  linear_combination (-1 : ZMod p)^m * a * value m (-a) * hr

lemma factor_vanish (m : ℕ) (a : ℤ) (r : ZMod p) :
    (L (2*m+1) : ZMod p) - (-1 : ZMod p)^m * a * r = 0 ↔
      (w m : ZMod p) = a * r := by
  have h : (-1 : ZMod p)^m * (-1 : ZMod p)^m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  unfold w
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  constructor
  · intro hz
    rw [sub_eq_zero.mp hz]
    linear_combination (a : ZMod p) * r * h
  intro hz
  linear_combination (-1 : ZMod p)^m * hz - (L (2*m+1) : ZMod p) * h

lemma project_zero (hp : p ≠ 2) (m : ℕ) (a : ℤ) {r : ZMod p} (hr : r ^ 2 = -1) :
    project m a r = 0 ↔ ∃ k < m, (w k : ZMod p) = (a : ZMod p) * r := by
  induction m with
  | zero =>
    have h : (1 : ZMod p) + r ≠ 0 := by
      intro h
      have he : r = -1 := by simpa using eq_neg_of_add_eq_zero_right h
      rw [he, neg_sq, one_pow] at hr
      apply two_nonzero hp
      linear_combination hr
    simp [project, value, Q_zero, h]
  | succ m ih =>
    rw [project_step m a hr, mul_eq_zero, factor_vanish, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨m, by omega, h⟩
      exact ⟨k, by omega, h⟩
    rintro ⟨k, hk, h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
    · exact Or.inr ⟨k,h',h⟩
    exact Or.inl (h' ▸ h)

lemma prime_restriction {m : ℕ} (hm : 2 ≤ m) {a : ℤ} (ha : value m a = 0)
    {v : ℤ} (hv : v = 1 ∨ v = -4) (hp : p ≠ 2)
    (hd : (a : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0) :
    (p : ZMod 5) ^ 2 = 1 := by
  have hvp : (v : ZMod p) ≠ 0 := by
    rcases hv with rfl | rfl
    · simp
    rw [Int.cast_neg, Int.cast_ofNat]
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (two_nonzero hp))
  have hpa : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hd
    exact pow_ne_zero 2 hvp hd
  let r := (v : ZMod p) / a
  have hr : r ^ 2 = -1 := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hpa)]
    linear_combination hd
  have hv' : (a : ZMod p) * r = v := by unfold r; field_simp
  have h₁ : project m a r = 0 := by
    apply (project_zero hp m a hr).mpr
    rw [hv']
    rcases hv with rfl | rfl
    · exact ⟨0, by omega, by rw [w0]⟩
    exact ⟨1, by omega, by rw [w1]⟩
  have h₂ : project m a (-r) = 0 := by
    unfold project at h₁ ⊢
    rw [ha, Int.cast_zero, zero_add] at h₁
    rw [ha, Int.cast_zero, zero_add, neg_mul, h₁, neg_zero]
  obtain ⟨k, _, hk⟩ := (project_zero hp m a (by rw [neg_sq, hr] : (-r)^2 = -1)).mp h₂
  rw [mul_neg, hv'] at hk
  exact good_prime hp hr (lucas_collision hv k (by rw [hk, neg_add_cancel]))


lemma from_prime_factors (N : ℕ) (hN : 0 < N)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → (p : ZMod 5) ^ 2 = 1) :
    (N : ZMod 5) ^ 2 = 1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases he : N = 1
    · simp [he]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hN)
    have hl : k < p * k := by nlinarith [hp.two_le]
    rw [Nat.cast_mul, mul_pow, h p hp (dvd_mul_right _ _), one_mul]
    exact ih k hl hk (fun l hl hld => h l hl (dvd_mul_of_dvd_right hld _))

lemma odd_norm {a v : ℤ} {m : ℕ} (hm : 2 ≤ m) (ha : value m a = 0)
    (hv : v = 1 ∨ v = -4) (ho : (a : ZMod 2) ^ 2 + (v : ZMod 2) ^ 2 ≠ 0) :
    ((a : ZMod 5) ^ 2 + (v : ZMod 5) ^ 2) ^ 2 = 1 := by
  let N := (a ^ 2 + v ^ 2).toNat
  have hpos : 0 < a ^ 2 + v ^ 2 := by
    rcases hv with rfl | rfl <;> nlinarith [sq_nonneg a]
  have hN : (N : ℤ) = a ^ 2 + v ^ 2 := Int.toNat_of_nonneg hpos.le
  have hcast (r : ℕ) : (N : ZMod r) = (a : ZMod r) ^ 2 + (v : ZMod r) ^ 2 := by
    rw [← Int.cast_natCast, hN, Int.cast_add, Int.cast_pow, Int.cast_pow]
  rw [← hcast]
  apply from_prime_factors N (by omega)
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    rw [← hcast, ZMod.natCast_eq_zero_iff]
    exact hd
  have hne : p ≠ 2 := by
    rintro rfl
    exact ho hz
  exact prime_restriction hm ha hv hne hz

/-- No even positive Fibonomial row of degree at least four has an
integer zero in its reciprocal Dickson polynomial. -/
theorem no_integer_root (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    (Q m).eval a ≠ 0 := by
  intro h
  change value m a = 0 at h
  have h5 : (a : ZMod 5) ≠ 0 := by
    intro he
    apply value_nonzero_five m he
    rw [h]
    simp
  have forbidden : ((a : ZMod 5) ^ 2 + 1) ^ 2 ≠ 1 :=
    (show ∀ x : ZMod 5, x ≠ 0 → (x ^ 2 + 1) ^ 2 ≠ 1 by decide) _ h5
  apply forbidden
  by_cases he : (a : ZMod 2) = 0
  · have ho : (a : ZMod 2) ^ 2 + ((1 : ℤ) : ZMod 2) ^ 2 ≠ 0 := by rw [he]; decide
    simpa using odd_norm hm h (Or.inl rfl) ho
  have he' : (a : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ he
  have ho : (a : ZMod 2) ^ 2 + ((-4 : ℤ) : ZMod 2) ^ 2 ≠ 0 := by rw [he']; decide
  have hnorm := odd_norm hm h (Or.inr rfl) ho
  rw [show ((-4 : ℤ) : ZMod 5) = 1 by decide, one_pow] at hnorm
  exact hnorm

end FibonomialTrace

theorem OMA.solution : OMA.R_oeis_a010048_R2_H3_R1_H1_R1.H1 := by
  intro m hm _ a
  exact FibonomialTrace.no_integer_root m (by omega) a

