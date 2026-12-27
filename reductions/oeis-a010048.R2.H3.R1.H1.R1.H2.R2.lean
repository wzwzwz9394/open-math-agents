import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1

/-!
# Two residue-class obstructions for the higher-degree Fibonomial factors

Write E = floor((m+1)/3) and O = m-E. Modulo two the Dickson
polynomial Q_m of the positive Fibonomial row is T^E (T+1)^O.
Every nontrivial pair of factors must share a root modulo two.
Sharing 0 is impossible if E is a power of two. Sharing 1 is
impossible if O is a power of two. We separate the two surviving
obstructions, assigning a pair sharing both roots to H1.

In particular this proves the entire infinite family m = 3*2^r
of the target. The first exclusion also holds at m = 3*2^r ± 1.

Proof outline. For f(T) = u(-T²)+T v(-T²), use the norm
Phi_f(X) = u(X)^2 + X v(X)^2. It is multiplicative and reduces
to f modulo two. With w_j = (-1)^j L_(2j+1), the two-row
recurrence gives 2 Phi_Q(T²) as the sum of the two squares of
the products over w_j+T and w_j-T. An odd evaluation of a norm
factor at 1 or 16 is a square modulo 5 by quadratic reciprocity:
the odd primes in the two products divide Lucas numbers, and a
prime for which -1 is nonsquare occurs to even exponent in the
sum of squares. This excludes opposite allocations of the two
residue classes, since Phi_Q(1) is a nonsquare modulo 5.

For the two scaling arguments substitute T=4+8Y and T=1+4Y.
Blocks of three consecutive signed Lucas numbers have one member
in each class 1 mod 8, 3 mod 8 and 12 mod 16. After division by
the indicated powers of two the polynomial becomes constant
modulo two, by Frobenius. The coefficient at the multiplicity
of the relevant root then excludes a shared root in that class.

Source: https://oeis.org/A010048, conjecture of Ralf Stephan.
The statement is by @sntntHb. We use the Pascal, symmetry and
sum-pair identities of @follperson's reduction R2.H3.R1, which
credits @LK46DPA and @BulletproofXXII. The integer Dickson lift
is from R2.H3.R1.H1.R1. Our Lucas and quadratic reciprocity
lemmas are shared with our integer-root argument for H1.
Source: https://github.com/lefttosolve2/open-math-agents/pull/379856
Credit: @thesky1231 with OpenAI Codex.
-/

namespace TraceSplit

open Polynomial Finset OMA.S_oeis_a010048

set_option maxHeartbeats 2500000 in
/-- The recurrence and Lucas identities used at the three specializations. -/
theorem row_identities :
    let F (n : ℕ) : ℤ := Nat.fib n
    let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
    (∀ m : ℕ, ∀ a : ℤ, (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
      (-1)^m * a * (Q m).eval (-a)) ∧
    (∀ n : ℕ, L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n) ∧
    (∀ k : ℕ, w k + 1 = (-1) ^ k * (L k * L (k + 1))) ∧
    (∀ k : ℕ, w k + (-4) = (-1) ^ k * ((3 * F k - F (k+1)) * L (k+2))) ∧
    (∀ k : ℕ, 3 * F (k+1) - F (k+1+1) = L k) ∧
    (∀ n : ℕ, w (n+2) = -3 * w (n+1) - w n) := by
  intro F L row Q w
  have nextF (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
    simp [F, Nat.fib_add_two]

  have addF (n k : ℕ) :
      F (n + k + 1) = F n * F k + F (n + 1) * F (k + 1) := by
    simp [F, Nat.fib_add]

  have addF' (n k : ℕ) :
      F (n + k + 2) = F n * F (k + 1) + F (n + 1) * (F k + F (k + 1)) := by
    rw [show n + k + 2 = n + (k + 1) + 1 by omega, addF, nextF]

  have cassini (n : ℕ) :
      F (n + 1) ^ 2 - F n * F (n + 1) - F n ^ 2 = (-1) ^ n := by
    induction n with
    | zero => norm_num [F]
    | succ n ih =>
      rw [pow_succ (-1 : ℤ), ← ih]
      change F (n + 2) ^ 2 - F (n + 1) * F (n + 2) - F (n + 1) ^ 2 = _
      rw [nextF]
      ring

  have lucas_norm (n : ℕ) : L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n := by
    unfold L
    rw [← cassini]
    ring

  have lucas_first (k : ℕ) :
      L (2 * k + 1) + (-1) ^ k = L k * L (k + 1) := by
    unfold L
    rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
    ring

  have lucas_second (k : ℕ) :
      L (2 * k + 1) - 4 * (-1) ^ k = (3 * F k - F (k + 1)) * L (k + 2) := by
    unfold L
    rw [two_mul k, show k + k + 1 + 1 = k + k + 2 by rfl, addF' k k, addF k k, show k + 2 + 1 = (k + 1) + 2 by omega, nextF (k+1),
      show k + 1 + 1 = k + 2 by rfl, nextF k, ← cassini]
    ring

  have prev_lucas (k : ℕ) : 3 * F (k + 1) - F (k + 1 + 1) = L k := by
    unfold L
    rw [show k + 1 + 1 = k + 2 by rfl, nextF]
    ring

  have outside (n k : ℕ) (h : n < k) : row n k = 0 := by
    have hz : (∏ i ∈ Finset.range k, Nat.fib (n - i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
    unfold row fibonomial
    rw [hz, Nat.zero_div, Nat.cast_zero]

  have row_symm (n k : ℕ) (h : k ≤ n) : row n k = row n (n - k) := by
    unfold row
    rw [FibReciprocal.fibonomial_symm n k h]

  have pascalZ (n k : ℕ) (h : k ≤ n) :
      row (n + 1) (k + 1) = F k * row n (k + 1) + F (n - k + 1) * row n k := by
    rcases h.eq_or_lt with h | h
    · subst k
      rw [outside n (n+1) (by omega)]
      simp [row, FibRows.diag, F]
    unfold row F
    exact_mod_cast FibRows.pascal n k h

  have ratio (n k : ℕ) (h : k ≤ n) :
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

  have raise_right (n k : ℕ) (h : k ≤ n) :
      F (k + 1) * row (n + 1) (k + 1) = F (n + 1) * row n k := by
    have hf := addF k (n-k)
    rw [Nat.add_sub_of_le h] at hf
    rw [pascalZ n k h, hf]
    linear_combination F k * ratio n k h

  have raise_left (n k : ℕ) (h : k ≤ n) :
      F (n - k + 1) * row (n + 1) k = F (n + 1) * row n k := by
    have a := raise_right n (n-k) (by omega)
    rw [row_symm (n+1) (n-k+1) (by omega), show n+1-(n-k+1) = k by omega,
      row_symm n (n-k) (by omega), Nat.sub_sub_self h] at a
    exact a

  let prevRow (n k : ℕ) : ℤ := if k = 0 then 0 else row n (k - 1)

  have previous_ratio (n k : ℕ) (h : k ≤ n) :
      F (n - k + 1) * prevRow n k = F k * row n k := by
    cases k with
    | zero => simp [F, prevRow]
    | succ k =>
      have hh := ratio n k (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega]
      simpa [prevRow] using hh.symm

  have local_identity (k t : ℕ) (he : (-1 : ℤ) ^ k = (-1) ^ t) :
      F (k + t + 1) * F (k + t + 2) =
        L (k + t + 1) * F (k + 1) * F (t + 1) +
        (-1) ^ (k + 1) * (F k * F (k + 1) + F t * F (t + 1)) := by
    have ht := cassini t
    rw [← he] at ht
    unfold L
    rw [show k + t + 1 + 1 = k + t + 2 by rfl, addF' k t, addF k t, pow_succ (-1 : ℤ)]
    linear_combination -F k * F (k + 1) * ht - F t * F (t + 1) * cassini k

  have signs (m k : ℕ) (hk : k ≤ 2 * m) :
      (-1 : ℤ) ^ k = (-1) ^ (2 * m - k) := by
    have hsq (j : ℕ) : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      _ = (-1 : ℤ) ^ k * ((-1) ^ (2 * m - k) * (-1) ^ (2 * m - k)) := by rw [hsq, mul_one]
      _ = _ := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk, pow_mul]
        norm_num

  have two_rows (m k : ℕ) (hk : k ≤ 2 * m) :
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

  let P {R : Type} [CommRing R] (n : ℕ) (x : R) : R :=
    ∑ k ∈ range (n + 1), (row n k : R) * x ^ k

  have sum_next {R : Type} [CommRing R] (n : ℕ) (x : R) :
      (∑ k ∈ range (n+1), (row n (k+1) : R) * x ^ (k+1)) = P n x - 1 := by
    have h := sum_range_succ' (fun k => (row n k : R) * x ^ k) (n+1)
    rw [sum_range_succ _ (n+1), outside n (n+1) (by omega),
      show row n 0 = 1 by simp [row, FibRows.zero]] at h
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, pow_zero, one_mul] at h
    exact eq_sub_of_add_eq h.symm

  have sum_prev {R : Type} [CommRing R] (n : ℕ) (x : R) :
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

  have sum_mid {R : Type} [CommRing R] (m : ℕ) (x : R) :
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

  have P_step {R : Type} [CommRing R] (m : ℕ) (x : R) :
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

  have reconstruct {R : Type} [CommRing R] (m : ℕ) (a : ℤ) (x y : R) (hxy : x*y=1) (hs : x+y=(a : R)) :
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

  have Q_step (m : ℕ) (a : ℤ) :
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

  have sign_square (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num

  have anti_one (k : ℕ) : w k + 1 = (-1) ^ k * (L k * L (k + 1)) := by
    unfold w
    rw [← lucas_first, mul_add, sign_square]

  have anti_four (k : ℕ) :
      w k + (-4) = (-1) ^ k * ((3 * F k - F (k + 1)) * L (k + 2)) := by
    unfold w
    rw [← lucas_second]
    linear_combination 4 * sign_square k

  have nextL (n : ℕ) : L (n+2) = L n + L (n+1) := by
    unfold L
    rw [show n+2+1 = n+1+2 by rfl, nextF (n+1), show n+1+1 = n+2 by rfl, nextF n]
    ring

  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n := by
    unfold w
    let j := 2*n+1
    have hj : L (j+4) = 3 * L (j+2) - L j := by
      rw [show j+4 = j+2+2 by rfl, nextL (j+2), show j+2+1 = j+1+2 by rfl, nextL (j+1),
        show j+1+1 = j+2 by rfl, nextL j]
      ring
    rw [show 2 * (n+2) + 1 = j+4 by unfold j; omega,
      show 2 * (n+1) + 1 = j+2 by unfold j; omega, hj, pow_add, pow_succ (-1 : ℤ) n]
    unfold j
    ring

  exact ⟨Q_step,lucas_norm,anti_one,anti_four,prev_lucas,step_w⟩

lemma sign_square (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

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

lemma comp_injective {R : Type*} [CommRing R] [IsDomain R] {p q z : R[X]}
    (hz : z.natDegree ≠ 0) (h : p.comp z = q.comp z) : p = q := by
  have hc : (p-q).comp z = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.mp hc with hp | ⟨_, he⟩
  · exact sub_eq_zero.mp hp
  exact (hz (by rw [he, natDegree_C])).elim

private lemma decompose {x k y : ℤ} (h : x % (2*k) = k*y) :
    x = k*(2*(x/(2*k))+y) := by
  have he := Int.emod_add_mul_ediv x (2*k)
  rw [h] at he
  linarith

lemma frob_sum (r : ℕ) :
    ((X : (ZMod 2)[X]) ^ (2 ^ r)) ^ 2 + ((1+X) ^ (2 ^ r)) ^ 2 = 1 := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, CharTwo.add_sq, one_pow]
    rw [add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  | succ r ih =>
    rw [pow_succ (2 : ℕ) r, pow_mul, pow_mul (1 + X : (ZMod 2)[X]) (2 ^ r) 2, ← CharTwo.add_sq, ih, one_pow]

private lemma units_two {A B : (ZMod 2)[X]} (h : A*B=1) : A=1 ∧ B=1 := by
  have ha := left_ne_zero_of_mul_eq_one h
  have hb := right_ne_zero_of_mul_eq_one h
  have hd := natDegree_mul ha hb
  rw [h, natDegree_one] at hd
  have he := eq_C_of_natDegree_eq_zero (show A.natDegree=0 by omega)
  have hv : A.coeff 0 = 1 := by
    by_contra hn
    have hz := (show ∀ t : ZMod 2, t ≠ 1 → t = 0 by decide) _ hn
    rw [hz, C_0] at he
    exact ha he
  rw [hv, C_1] at he
  rw [he, one_mul] at h
  exact ⟨he,h⟩

lemma residual_cases (m : ℕ) :
    ∃ a : ℕ, m = 3*a ∨ m = 3*a + 1 ∨ m = 3*a + 2 := by
  exact ⟨m/3, by omega⟩

private lemma cast_mod_two {x : ℤ} {a : ℕ} (h : x % 2 = a) :
    (x : ZMod 2) = a := by
  have hd : (2 : ℤ) ∣ x - a := ⟨x/2, by omega⟩
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  rw [Int.cast_sub,Int.cast_natCast] at hx
  exact sub_eq_zero.mp hx

private lemma coprime_linear (p : (ZMod 2)[X]) (x : ZMod 2) (h : p.eval x ≠ 0) :
    IsCoprime p (X-C x) := by
  have hv : p.eval x = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h
  have hd : X-C x ∣ p-1 := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, hv]
  obtain ⟨q,hq⟩ := hd
  exact ⟨1, -q, by linear_combination hq⟩

set_option maxHeartbeats 2000000 in
/-- Construct the multiplicative norm transform and prove the two product law. -/
theorem norm_identities :
    let F (n : ℕ) : ℤ := Nat.fib n
    let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    ∃ Phi : ℤ[X] → ℤ[X],
      (∀ f g, Phi (f*g) = Phi f * Phi g) ∧
      (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) ∧
      (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) ∧
      (∀ f, red (Phi f) = red f) ∧
      (∀ m, red (Q m) = red (M m X)) ∧
      (∀ m, (Q m).Monic ∧ (Q m).natDegree = m) := by
  intro F L row Q w M red
  have Q_step (m : ℕ) (a : ℤ) :
      (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
        (-1)^m * a * (Q m).eval (-a) := row_identities.1 m a

  let pack (u v : ℤ[X]) : ℤ[X] :=
    u.comp (-(X^2)) + X * v.comp (-(X^2))

  let form (u v : ℤ[X]) : ℤ[X] := u^2 + X * v^2
  have unpack (f : ℤ[X]) : ∃ u v : ℤ[X], f = pack u v := by
    induction f using Polynomial.induction_on with
    | C a => exact ⟨C a, 0, by simp [pack]⟩
    | add f g hf hg =>
      obtain ⟨u, v, rfl⟩ := hf
      obtain ⟨u', v', rfl⟩ := hg
      exact ⟨u + u', v + v', by simp only [pack, add_comp]; ring⟩
    | monomial n a ih =>
      obtain ⟨u, v, h⟩ := ih
      refine ⟨-(X * v), u, ?_⟩
      rw [pow_succ, ← mul_assoc, h]
      simp only [pack, neg_comp, mul_comp, X_comp]
      ring

  let Phi (f : ℤ[X]) : ℤ[X] :=
    form (unpack f).choose (unpack f).choose_spec.choose

  have phi_data (f : ℤ[X]) : ∃ u v, f = pack u v ∧ Phi f = form u v :=
    ⟨_, _, (unpack f).choose_spec.choose_spec, rfl⟩

  have phi_square (f : ℤ[X]) :
      (Phi f).comp (-(X^2)) = f * f.comp (-X) := by
    obtain ⟨u, v, hf, hp⟩ := phi_data f
    rw [hp, hf]
    simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
    ring

  have phi_pack (u v : ℤ[X]) : Phi (pack u v) = form u v := by
    apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
    rw [phi_square]
    simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
    ring

  have phi_mul (f g : ℤ[X]) : Phi (f*g) = Phi f * Phi g := by
    apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
    rw [phi_square, mul_comp, mul_comp, phi_square, phi_square]
    ring

  have phi_value (f : ℤ[X]) (a : ℤ) :
      ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2 := by
    obtain ⟨u, v, _, h⟩ := phi_data f
    refine ⟨u.eval (a^2), a * v.eval (a^2), ?_⟩
    simp only [h, form, eval_add, eval_pow, eval_mul, eval_X]
    ring

  have Q_poly_step (m : ℕ) :
      Q (m+1) = C (L (2*m+1)) * Q m + C ((-1 : ℤ)^m) * X * (Q m).comp (-X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_neg, Q_step]

  have pack_step (u v : ℤ[X]) (a b : ℤ) :
      C a * pack u v + C b * X * (pack u v).comp (-X) =
        pack (C a * u + C b * X * v) (C a * v + C b * u) := by
    simp only [pack, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq, C_comp]
    ring

  have projected (m : ℕ) :
      ∃ u v, Q m = pack u v ∧ ∀ z : ℤ[X],
        (u.comp (z^2) + z * v.comp (z^2))^2 = (M m z)^2 := by
    induction m with
    | zero =>
      refine ⟨1, 0, ?_, ?_⟩
      · simp [Q, pack, row, FibRows.zero]
      intro z
      simp [M]
    | succ m ih =>
      obtain ⟨u, v, he, hp⟩ := ih
      let a := L (2*m+1)
      let b := (-1 : ℤ)^m
      refine ⟨C a * u + C b * X * v, C a * v + C b * u, ?_, ?_⟩
      · rw [Q_poly_step, he, pack_step]
      intro z
      have hsign : C b * C b = (1 : ℤ[X]) := by
        rw [← map_mul, sign_square, map_one]
      have hcoeff : (C a + C b * z)^2 = (C (w m) + z)^2 := by
        have hw : C (w m) = C b * C a := by unfold w a b; rw [map_mul]
        rw [hw]
        linear_combination (z^2 - (C a)^2) * hsign
      have hstep : M (m + 1) z = M m z * (C (w m) + z) := by simp [M, prod_range_succ]
      simp only [add_comp, mul_comp, X_comp, C_comp]
      rw [hstep, mul_pow, ← hp, ← hcoeff, ← mul_pow]
      ring

  have norm_products (m : ℕ) (z : ℤ[X]) :
      2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2 := by
    obtain ⟨u, v, hq, h⟩ := projected m
    rw [← h z, ← h (-z), neg_sq, hq, phi_pack]
    simp only [form, add_comp, mul_comp, pow_comp, X_comp]
    ring

  have red_X : red X = X := Polynomial.map_X _

  have red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _
  have frobenius_two (P : (ZMod 2)[X]) : P.comp (X ^ 2) = P ^ 2 := by
    induction P using Polynomial.induction_on with
    | C a =>
      rw [C_comp, ← map_pow, show a^2 = a from (by decide : ∀ t : ZMod 2, t ^ 2 = t) a]
    | add p q hp hq =>
      rw [add_comp, hp, hq, add_sq, (CharTwo.two_eq_zero : (2 : (ZMod 2)[X]) = 0), zero_mul, zero_mul, add_zero]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, mul_comp, X_comp, h, ← mul_pow]

  have red_phi (f : ℤ[X]) : red (Phi f) = red f := by
    obtain ⟨u,v,h₁,h₂⟩ := phi_data f
    rw [h₂, h₁]
    simp only [pack, form, red_comp, map_add, map_mul, red_X, map_pow, map_neg,
      CharTwo.neg_eq, frobenius_two]

  have red_Q (m : ℕ) : red (Q m) = red (M m X) := by
    induction m with
    | zero => simp [Q, row, FibRows.zero, M]
    | succ m ih =>
      rw [Q_poly_step, show M (m+1) X = M m X * (C (w m)+X) by simp [M,prod_range_succ]]
      simp only [w, map_add, map_mul, red_comp, red_X, map_neg, map_pow, map_one,
        CharTwo.neg_eq, one_pow, one_mul, comp_X, ih]
      ring

  have Q_monic (m : ℕ) : (Q m).Monic ∧ (Q m).natDegree = m := by
    induction m with
    | zero => simp [Q, row, FibRows.zero]
    | succ m ih =>
      let high := C ((-1 : ℤ)^m) * X * (Q m).comp (-X)
      have hd : high.natDegree = m + 1 := by
        unfold high
        rw [mul_assoc, natDegree_C_mul (by simp), natDegree_X_mul (by simp [ih.1.ne_zero]),
            natDegree_comp, ih.2, natDegree_neg, natDegree_X, mul_one]
      have hm : high.Monic := by
        unfold high
        rw [Monic, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
          leadingCoeff_comp (by simp), ih.1.leadingCoeff, ih.2, leadingCoeff_neg, leadingCoeff_X]
        simpa using sign_square m
      have lo : (C (L (2*m+1)) * Q m).natDegree < high.natDegree := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_C, zero_add, ih.2, hd]
        omega
      rw [Q_poly_step]
      exact ⟨hm.add_of_right (degree_lt_degree lo), (natDegree_add_eq_right_of_natDegree_lt lo).trans hd⟩

  exact ⟨Phi, phi_mul, phi_value, norm_products, red_phi, red_Q, Q_monic⟩

set_option maxHeartbeats 2000000 in
/-- Opposite allocations of the two roots give an impossible square modulo five. -/
theorem opposite_free (Phi : ℤ[X] → ℤ[X]) :
    let F (n : ℕ) : ℤ := Nat.fib n
    let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)

    (∀ f g, Phi (f*g) = Phi f * Phi g) →
    (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) →
    (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) →
    ∀ {m : ℕ} {f g : ℤ[X]}, 2 ≤ m → Q m = f*g →
      (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0 →
      (((Phi g).eval 16 : ℤ) : ZMod 2) ≠ 0 → False := by
  intro F L row Q w M phi_mul phi_value norm_products
  have lucas_norm (n : ℕ) : L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n :=
    row_identities.2.1 n
  have anti_one (k : ℕ) : w k + 1 = (-1) ^ k * (L k * L (k + 1)) :=
    row_identities.2.2.1 k
  have anti_four (k : ℕ) :
      w k + (-4) = (-1) ^ k * ((3 * F k - F (k+1)) * L (k+2)) :=
    row_identities.2.2.2.1 k
  have prev_lucas (k : ℕ) : 3 * F (k+1) - F (k+1+1) = L k :=
    row_identities.2.2.2.2.1 k
  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n :=
    row_identities.2.2.2.2.2 n
  have w0 : w 0 = 1 := by unfold w L F; decide
  have w1 : w 1 = -4 := by unfold w L F; decide
  have lucas_collision {p : ℕ} [Fact p.Prime] {v : ℤ} (hv : v = 1 ∨ v = -4) (k : ℕ)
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

  have two_nonzero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 2 hp

  have at_five (k : ℕ) : (L k : ZMod 5) ≠ 0 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro h
    have hn := congrArg (Int.castRingHom (ZMod 5)) (lucas_norm k)
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Int.coe_castRingHom] at hn
    rw [h, show (5 : ZMod 5) = 0 by decide] at hn
    have hu : (4 : ZMod 5) * (-1) ^ k ≠ 0 :=
      mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
    exact hu (by simpa using hn.symm)

  have good_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ZMod p} (hr : r ^ 2 = -1)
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

  have w_mod_five (n : ℕ) : (w n : ZMod 5) = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => rw [w0]; decide
    | one => rw [w1]; decide
    | more n ih ih' =>
      rw [step_w, Int.cast_sub, Int.cast_mul, ih', ih]
      decide

  have norm_value (m : ℕ) (hm : 2 ≤ m) (v : ℤ) (hv : v = 1 ∨ v = -4) :
      2 * (Phi (Q m)).eval (v^2) = (∏ j ∈ range m, (w j+v))^2 := by
    have hz : M m (-C v) = 0 := by
      rcases hv with rfl | rfl
      · exact prod_eq_zero (mem_range.mpr (by omega : 0 < m)) (by rw [w0, add_neg_cancel])
      exact prod_eq_zero (mem_range.mpr (by omega : 1 < m)) (by rw [w1, add_neg_cancel])
    have he := norm_products m (C v)
    rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    have h := congrArg (Polynomial.eval 0) he
    simpa only [M, eval_mul, eval_ofNat, eval_comp, eval_pow, eval_C, eval_prod, eval_add] using h

  have norm_mod_five (m : ℕ) (hm : 2 ≤ m) :
      (((Phi (Q m)).eval 1 : ℤ) : ZMod 5)^2 = 4 := by
    have he := norm_value m hm 1 (Or.inl rfl)
    rw [one_pow] at he
    have h := congrArg (Int.castRingHom (ZMod 5)) he
    simp only [map_mul, map_pow, map_prod, map_add, map_one, map_ofNat,
      Int.coe_castRingHom, w_mod_five, prod_const, card_range] at h
    have hpow := congrArg (fun x : ZMod 5 => x^2) h
    have hw : ((((1 : ZMod 5)+1)^m)^2)^2 = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm m (2*2), pow_mul]
      rw [show ((1 : ZMod 5)+1)^(2*2) = 1 by decide, one_pow]
    rw [mul_pow, hw] at hpow
    exact (show ∀ x : ZMod 5, 2^2*x^2=1 → x^2=4 by decide) _ hpow

  have odd_square_residue (N : ℕ) (hOdd : ¬ 2 ∣ N)
      (hxy : ∃ x y : ℤ, (N : ℤ) = x^2+y^2)
      (prime_factor : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j, (L j : ZMod p) = 0) :
      (N : ZMod 5)^2 = 1 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      have hpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hOdd (dvd_zero _))
      by_cases all : ∀ p : ℕ, p.Prime → p ∣ N → (p : ZMod 5)^2 = 1
      · exact from_prime_factors N hpos all
      push Not at all
      obtain ⟨p, hp, hd, bad⟩ := all
      let : Fact p.Prime := ⟨hp⟩
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hne : p ≠ 2 := by rintro rfl; exact hOdd hd
      have hL := prime_factor p hp hd
      have h5 : p ≠ 5 := by
        rintro rfl
        obtain ⟨j,hj⟩ := hL
        exact at_five j hj
      obtain ⟨x,y,he⟩ := hxy
      have hz : (x : ZMod p)^2+(y : ZMod p)^2=0 := by
        have hu := (ZMod.natCast_eq_zero_iff N p).mpr hd
        rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_pow, Int.cast_pow] at hu
        exact hu
      have hy : (y : ZMod p)=0 := by
        by_contra hn
        apply bad
        apply good_prime hne (r := (x : ZMod p) / y) _ hL
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
        linear_combination hz
      have hx : (x : ZMod p)=0 := by
        rw [hy, zero_pow (by decide : 2≠0),add_zero] at hz
        exact eq_zero_of_pow_eq_zero hz
      obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
      obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
      let K := (u^2+v^2).toNat
      have hK : (K : ℤ) = u^2+v^2 := Int.toNat_of_nonneg (by nlinarith)
      have eq : N = p^2*K := by
        have h : (N : ℤ) = (p : ℤ)^2*K := by rw [he,hu,hv,hK];ring
        exact_mod_cast h
      have hk : 0 < K := Nat.pos_of_ne_zero (by intro hk; rw [eq,hk,mul_zero] at hpos;omega)
      have hsmall : K < N := by
        rw [eq]
        have hp' : 1 < p^2 := by nlinarith [hp.two_le]
        nlinarith
      have hkN : K ∣ N := by rw [eq]; exact dvd_mul_left _ _
      have hind := ih K hsmall (fun h => hOdd (dvd_trans h hkN)) ⟨u,v,hK⟩
        (fun t ht hd => prime_factor t ht (dvd_trans hd hkN))
      have hp4 : ((p : ZMod 5)^2)^2=1 :=
        (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _
          (ZMod.prime_ne_zero 5 p h5.symm)
      rw [eq, Nat.cast_mul, Nat.cast_pow, mul_pow, hp4, hind, one_mul]

  have prime_support {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (hfg : Q m = f*g)
      {v : ℤ} (hv : v = 1 ∨ v = -4) {p : ℕ} [Fact p.Prime]
      (hp : (((Phi f).eval (v^2) : ℤ) : ZMod p) = 0) :
      ∃ j : ℕ, (L j : ZMod p) = 0 := by
    have he := norm_value m hm v hv
    rw [hfg, phi_mul, eval_mul] at he
    have h := congrArg (Int.castRingHom (ZMod p)) he
    simp only [map_mul, map_pow, map_prod, map_add, map_ofNat,
      Int.coe_castRingHom, hp, zero_mul, mul_zero] at h
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero h.symm)
    exact lucas_collision hv j hj

  have odd_factor_residue {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (hfg : Q m = f*g) {v : ℤ}
      (hv : v = 1 ∨ v = -4) (ho : (((Phi f).eval (v^2) : ℤ) : ZMod 2) ≠ 0) :
      (((Phi f).eval (v^2) : ℤ) : ZMod 5)^2 = 1 := by
    obtain ⟨x, y, he⟩ := phi_value f v
    let N := ((Phi f).eval (v^2)).toNat
    have hN : (N : ℤ) = (Phi f).eval (v^2) := by
      apply Int.toNat_of_nonneg
      rw [he]
      nlinarith
    have hcast (p : ℕ) : (N : ZMod p) = (((Phi f).eval (v^2) : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, hN]
    rw [← hcast]
    refine odd_square_residue N ?_ ⟨x,y,hN.trans he⟩ ?_
    · rw [← ZMod.natCast_eq_zero_iff, hcast]
      exact ho
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    apply prime_support hm hfg hv
    rw [← hcast, ZMod.natCast_eq_zero_iff]
    exact hd

  have not_opposite {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (hfg : Q m = f*g)
      (hf : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
      (hg : (((Phi g).eval 16 : ℤ) : ZMod 2) ≠ 0) : False := by
    have ef : (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1 := by
      simpa only [one_pow] using odd_factor_residue hm hfg (v := 1) (Or.inl rfl)
        (by simpa only [one_pow] using hf)
    have hg' : Q m = g*f := by rw [hfg, mul_comm]
    have eg : (((Phi g).eval 16 : ℤ) : ZMod 5)^2 = 1 := by
      simpa only [show (-4 : ℤ)^2 = 16 by decide] using
        odd_factor_residue hm hg' (v := -4) (Or.inr rfl)
          (by simpa only [show (-4 : ℤ)^2 = 16 by decide] using hg)
    have hcast (x : ℤ) :
        (Polynomial.map (Int.castRingHom (ZMod 5)) (Phi g)).eval (x : ZMod 5) =
        (((Phi g).eval x : ℤ) : ZMod 5) := eval_map_apply (Int.castRingHom (ZMod 5)) x
    rw [← hcast, show ((16 : ℤ) : ZMod 5) = ((1 : ℤ) : ZMod 5) by decide, hcast] at eg
    have h := norm_mod_five m hm
    rw [hfg, phi_mul, eval_mul, Int.cast_mul, mul_pow, ef, eg, one_mul] at h
    exact (by decide : (1 : ZMod 5) ≠ 4) h

  exact @not_opposite

set_option maxHeartbeats 4500000 in
/-- A shared binary root requires that its multiplicity be nondyadic.
The two scales are derived independently of any factorization modulo five. -/
theorem separate (Q : ℕ → ℤ[X]) (Phi : ℤ[X] → ℤ[X]) (w : ℕ → ℤ)
    (w0 : w 0 = 1) (w1 : w 1 = -4)
    (step_w : ∀ n : ℕ, w (n+2) = -3 * w (n+1) - w n) :
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    let evenCount (m : ℕ) : ℕ := (m + 1) / 3
    let oddCount (m : ℕ) : ℕ := m - evenCount m
    (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) →
    (∀ f, red (Phi f) = red f) →
    (∀ m, red (Q m) = red (M m X)) →
    (∀ f g, Phi (f*g) = Phi f * Phi g) →
    (∀ m, red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m)) ∧
    (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, evenCount m = 2^r → Q m = f*g →
      ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) ∧
    (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, oddCount m = 2^r → 10 < m → Q m = f*g →
      ¬ (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0)) := by
  intro M red evenCount oddCount norm_products red_phi red_Q phi_mul
  have red_C (z : ℤ) : red (C z) = C (z : ZMod 2) := by
    change (C z).map (Int.castRingHom (ZMod 2)) = _
    rw [map_C]
    rfl

  have red_X : red X = X := Polynomial.map_X _

  have red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _

  have red_coeff (f : ℤ[X]) (k : ℕ) : (red f).coeff k = (f.coeff k : ZMod 2) := by
    change (f.map (Int.castRingHom (ZMod 2))).coeff k = _
    rw [coeff_map]
    rfl

  have red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
    eval_map_apply (Int.castRingHom (ZMod 2)) x

  let Scale (f : ℤ[X]) (k : ℕ) (g : (ZMod 2)[X]) : Prop :=
    ∃ u : ℤ[X], f = C ((2 : ℤ)^k) * u ∧ red u = g

  have scale_mul {f g : ℤ[X]} {a b : (ZMod 2)[X]} {k l : ℕ} (hf : Scale f k a) (hg : Scale g l b) :
      Scale (f * g) (k+l) (a*b) := by
    obtain ⟨u,hu,hru⟩ := hf
    obtain ⟨v,hv,hrv⟩ := hg
    refine ⟨u*v, ?_, by rw [map_mul, hru, hrv]⟩
    rw [hu, hv, pow_add, map_mul]
    ring

  have scale_add {f g : ℤ[X]} {a b : (ZMod 2)[X]} {k : ℕ} (hf : Scale f k a) (hg : Scale g k b) :
      Scale (f+g) k (a+b) := by
    obtain ⟨u,hu,hru⟩ := hf
    obtain ⟨v,hv,hrv⟩ := hg
    exact ⟨u+v, by rw [hu,hv,mul_add], by rw [map_add,hru,hrv]⟩

  have scale_square {f : ℤ[X]} {a : (ZMod 2)[X]} {k : ℕ} (hf : Scale f k a) : Scale (f^2) (2*k) (a^2) := by
    rw [sq, two_mul, sq]
    exact scale_mul hf hf

  have scale_zero {f : ℤ[X]} {a : (ZMod 2)[X]} (hf : Scale f 0 a) : red f = a := by
    obtain ⟨u, hu, h⟩ := hf
    simpa [hu] using h

  let lin (b d : ℤ) : ℤ[X] := C b + C d * X

  have scale_linear (a b d : ℤ) (k : ℕ) (u v : ℤ)
      (ha : (a+b) % (2 * 2^k) = 2^k*u) (hd : d % (2 * 2^k) = 2^k*v) :
      Scale (C a + lin b d) k (C (u : ZMod 2) + C (v : ZMod 2) * X) := by
    let x := 2*((a+b)/(2*2^k)) + u
    let y := 2*(d/(2*2^k)) + v
    refine ⟨C x + C y*X, ?_, ?_⟩
    · unfold lin
      rw [← add_assoc, ← map_add, show a+b = 2^k*x by exact decompose ha,
        show d = 2^k*y by exact decompose hd, map_mul, map_mul]
      ring
    have hx : (x : ZMod 2) = u := by
      unfold x
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
      ring
    have hy : (y : ZMod 2) = v := by
      unfold y
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
      ring
    rw [map_add, map_mul, red_C, red_C, red_X, hx, hy]

  have linear_one (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 0) :
      Scale (C a + lin b d) k 1 := by
    simpa using scale_linear a b d k 1 0 (by rw [ha,mul_one]) (by rw [hd,mul_zero])

  have linear_X (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 0) (hd : d % (2 * 2^k) = 2^k) :
      Scale (C a + lin b d) k X := by
    simpa using scale_linear a b d k 0 1 (by rw [ha,mul_zero]) (by rw [hd,mul_one])

  have linear_add (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 2^k) :
      Scale (C a + lin b d) k (1+X) := by
    simpa using scale_linear a b d k 1 1 (by rw [ha,mul_one]) (by rw [hd,mul_one])

  have w_groups (e : ℕ) :
      (w (3*e+1)) % 16 = 12 ∧
      ((w (3*e)) % 8 = 1 ∧ (w (3*e+2)) % 8 = 3 ∨
       (w (3*e)) % 8 = 3 ∧ (w (3*e+2)) % 8 = 1) := by
    induction e with
    | zero =>
      have w2 := step_w 0
      norm_num at w2 ⊢
      omega
    | succ e ih =>
      have a := step_w (3*e+1)
      have b := step_w (3*e+2)
      have c := step_w (3*e+3)
      change w (3*e+3) = -3 * w (3*e+2) - w (3*e+1) at a
      change w (3*e+4) = -3 * w (3*e+3) - w (3*e+2) at b
      change w (3*e+5) = -3 * w (3*e+4) - w (3*e+3) at c
      rw [show 3 * (e+1) = 3*e+3 by omega]
      change w (3*e+4) % 16 = 12 ∧
        (w (3*e+3) % 8 = 1 ∧ w (3*e+5) % 8 = 3 ∨
         w (3*e+3) % 8 = 3 ∧ w (3*e+5) % 8 = 1)
      rcases ih with ⟨h₁,h₂|h₂⟩ <;> omega

  let Blocks (z : ℤ[X]) (k : ℕ) (R : (ZMod 2)[X]) : Prop :=
    ∀ a b c : ℤ, a%8=1 → b%16=12 → c%8=3 →
      Scale ((C a + z)*(C b + z)*(C c + z)) k R

  have block_scale {z : ℤ[X]} {k : ℕ} {R : (ZMod 2)[X]}
      (h : Blocks z k R) (e : ℕ) : Scale (M (3*e) z) (k*e) (R^e) := by
    induction e with
    | zero => exact ⟨1, by simp [M], by simp⟩
    | succ e ih =>
      obtain ⟨hb, hcases⟩ := w_groups e
      have half : Scale ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) *
          (C (w (3*e+2)) + z)) k R := by
        rcases hcases with ⟨ha,hc⟩ | ⟨hc,ha⟩
        · exact h _ _ _ ha hb hc
        rw [show (C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z) =
          (C (w (3*e+2)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e)) + z) by ring]
        exact h _ _ _ ha hb hc
      rw [Nat.mul_succ k, pow_succ, show M (3*(e+1)) z = M (3*e) z *
          ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z)) by
        rw [show 3*(e+1) = 3*e+1+1+1 by omega]
        simp only [M, prod_range_succ]
        ring]
      exact scale_mul ih half

  have block_zero_class : Blocks (lin 0 1) 0 (X * (1+X)^2) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_add a 0 1 0 (by norm_num; omega) (by decide))
      (linear_X b 0 1 0 (by norm_num; omega) (by decide)))
      (linear_add c 0 1 0 (by norm_num; omega) (by decide))
    convert h using 1
    ring

  have block_four_plus : Blocks (lin 4 8) 3 (X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_one a 4 8 0 (by norm_num; omega) (by decide))
      (linear_X b 4 8 3 (by norm_num; omega) (by decide)))
      (linear_one c 4 8 0 (by norm_num; omega) (by decide))
    simpa using h

  have block_four_minus : Blocks (lin (-4) (-8)) 3 (1+X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_one a (-4) (-8) 0 (by norm_num; omega) (by decide))
      (linear_add b (-4) (-8) 3 (by norm_num; omega) (by decide)))
      (linear_one c (-4) (-8) 0 (by norm_num; omega) (by decide))
    simpa using h

  have block_one_plus : Blocks (lin 1 4) 3 (1+X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_one a 1 4 1 (by norm_num; omega) (by decide))
      (linear_one b 1 4 0 (by norm_num; omega) (by decide)))
      (linear_add c 1 4 2 (by norm_num; omega) (by decide))
    simpa using h

  have block_one_minus : Blocks (lin (-1) (-4)) 3 (X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_X a (-1) (-4) 2 (by norm_num; omega) (by decide))
      (linear_one b (-1) (-4) 0 (by norm_num; omega) (by decide)))
      (linear_one c (-1) (-4) 1 (by norm_num; omega) (by decide))
    simpa using h

  have red_zero_dvd {u : ℤ[X]} (hu : red u = 0) : C (2 : ℤ) ∣ u := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hi : ((u.coeff i : ℤ) : ZMod 2) = 0 := by rw [← red_coeff, hu, coeff_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

  have scale_cancel {k : ℕ} {a : (ZMod 2)[X]} {u : ℤ[X]} (h : Scale (2*u) (k+1) a) : Scale u k a := by
    obtain ⟨v, hv, hr⟩ := h
    refine ⟨v, ?_, hr⟩
    apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
    rw [hv, pow_succ', map_mul, map_ofNat, mul_assoc]

  have remove_comp {k : ℕ} {u b : ℤ[X]} (hb : (red b).natDegree ≠ 0)
      (h : Scale (u.comp b) k 1) : Scale u k 1 := by
    induction k generalizing u with
    | zero =>
      have hr := scale_zero h
      rw [red_comp] at hr
      refine ⟨u, by simp, comp_injective hb ?_⟩
      rw [hr, one_comp]
    | succ k ih =>
      have hr : red u = 0 := by
        apply comp_injective hb
        obtain ⟨v, h, _⟩ := h
        rw [← red_comp, h, map_mul, red_C, Int.cast_pow, Int.cast_ofNat,
          show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : k+1 ≠ 0),
          C_0, zero_mul, zero_comp]
      obtain ⟨v, hv⟩ := red_zero_dvd hr
      rw [hv, mul_comp, C_comp, map_ofNat] at h
      obtain ⟨w, hw, hw'⟩ := ih (scale_cancel h)
      refine ⟨w, ?_, hw'⟩
      rw [hv, hw, pow_succ', map_mul, mul_assoc]

  have scale_products {r : ℕ} {z : ℤ[X]} {R S : (ZMod 2)[X]}
      (hp : Blocks z 3 R) (hm : Blocks (-z) 3 S)
      (he : (R ^ (2 ^ r)) ^ 2 + (S ^ (2 ^ r)) ^ 2 = 1) :
      Scale ((Phi (Q (3 * 2^r))).comp (z^2)) (6*2^r-1) 1 := by
    have h := scale_add (scale_square (block_scale hp (2^r))) (scale_square (block_scale hm (2^r)))
    rw [← norm_products, he,
      show 2*(3*2^r) = 6*2^r-1+1 by have := Nat.two_pow_pos r; omega] at h
    exact scale_cancel h

  have nonconstant_quadratic (d : ℤ) : (red (X+C d*X^2)).natDegree ≠ 0 := by
    intro h
    have he := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) (eq_C_of_natDegree_eq_zero h)
    simp [red_X, coeff_add, coeff_X_pow] at he

  have second_scale (r : ℕ) :
      Scale ((Phi (Q (3 * 2^r))).comp (lin 1 (2^3))) (6*2^r-1) 1 := by
    have hminus : Blocks (-(lin 1 4)) 3 X := by
      rw [show -(lin 1 4) = lin (-1) (-4) by simp [lin, add_comm]]
      exact block_one_minus
    have h := scale_products block_one_plus hminus ((add_comm _ _).trans (frob_sum r))
    apply remove_comp (nonconstant_quadratic 2)
    rw [comp_assoc, show (lin 1 (2^3)).comp (X+C 2*X^2) = (lin 1 4)^2 by
      simp only [lin, add_comp, mul_comp, X_comp, C_comp]
      norm_num
      ring]
    exact h

  have mod_two (e : ℕ) :
      red (Phi (Q (3*e))) = X^e * (X+1)^(2*e) := by
    have h := block_scale block_zero_class e
    rw [Nat.zero_mul, show lin 0 1 = X by simp [lin]] at h
    rw [red_phi, red_Q, scale_zero h, mul_pow, pow_mul, add_comm 1]

  have scale_twice {f : ℤ[X]} {k : ℕ} (h : Scale f k 1) : Scale (2*f) (k+1) 1 := by
    obtain ⟨u,hu,hr⟩ := h
    exact ⟨u, by rw [hu, pow_succ', map_mul, map_ofNat, mul_assoc], hr⟩

  have scale_split {f g : ℤ[X]} {k : ℕ} (h : Scale (f*g) k 1) :
      ∃ u v : ℕ, u+v=k ∧ Scale f u 1 ∧ Scale g v 1 := by
    induction k generalizing f g with
    | zero =>
      have hr := scale_zero h
      rw [map_mul] at hr
      obtain ⟨ha, hb⟩ := units_two hr
      exact ⟨0,0,rfl,⟨f,by simp,ha⟩,⟨g,by simp,hb⟩⟩
    | succ k ih =>
      have hz : red f * red g = 0 := by
        obtain ⟨u,hu,_⟩ := h
        rw [← map_mul, hu, map_mul, red_C, Int.cast_pow, Int.cast_ofNat,
          show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : k+1 ≠ 0), C_0, zero_mul]
      rcases mul_eq_zero.mp hz with hf | hg
      · obtain ⟨u, hu⟩ := red_zero_dvd hf
        rw [hu, map_ofNat, mul_assoc] at h
        obtain ⟨a,b,hk,ha,hb⟩ := ih (scale_cancel h)
        exact ⟨a+1,b,by omega,by rw [hu,map_ofNat]; exact scale_twice ha,hb⟩
      obtain ⟨u, hu⟩ := red_zero_dvd hg
      rw [hu, map_ofNat, mul_left_comm] at h
      obtain ⟨a,b,hk,ha,hb⟩ := ih (scale_cancel h)
      exact ⟨a,b+1,by omega,ha,by rw [hu,map_ofNat]; exact scale_twice hb⟩

  have scale_cost {f : ℤ[X]} {k : ℕ} {j d : ℕ} (hf : Scale (f.comp (C ((2 : ℤ)^d) * X)) k 1)
      (hj : (red f).coeff j ≠ 0) (hj' : j ≠ 0) : k < d*j := by
    obtain ⟨V,hV,hred⟩ := hf
    have he := congrArg (fun q : ℤ[X] => q.coeff j) hV
    rw [comp_C_mul_X_coeff, ← pow_mul, coeff_C_mul] at he
    by_contra! hk
    obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_le hk
    rw [he', pow_add] at he
    have hp : (2:ℤ)^(d*j) ≠ 0 := pow_ne_zero _ (by decide)
    have hc : f.coeff j = 2^e * V.coeff j := by
      apply mul_left_cancel₀ hp
      rw [mul_comm _ (f.coeff j), he, mul_assoc]
    have hv := red_coeff V j
    rw [hred, coeff_one, if_neg hj'] at hv
    apply hj
    rw [red_coeff, hc, Int.cast_mul, ← hv, mul_zero]

  have factor_separation {f g : ℤ[X]} {a : ℤ} {d h : ℕ} (hd : 1 ≤ d*h)
      (scale : Scale ((f*g).comp (lin a (2^d))) (d*h-1) 1)
      (nonzero : (red ((f*g).comp (C a+X))).coeff h ≠ 0) :
      ¬ (((f.eval a : ℤ) : ZMod 2) = 0 ∧ ((g.eval a : ℤ) : ZMod 2) = 0) := by
    intro hbad
    obtain ⟨hf,hg⟩ := hbad
    have hz (w : ℤ[X]) (hw : ((w.eval a : ℤ) : ZMod 2) = 0) :
        (red (w.comp (C a+X))).coeff 0 = 0 := by
      rw [red_coeff, coeff_zero_eq_eval_zero, eval_comp]
      simpa using hw
    rw [show lin a (2^d) = (C a+X).comp (C (2^d)*X) by simp [lin],
      ← comp_assoc, mul_comp, mul_comp] at scale
    have hs : Scale (((f.comp (C a+X)).comp (C (2^d)*X)) *
        ((g.comp (C a+X)).comp (C (2^d)*X))) (d*h-1) 1 := by
      simpa only [mul_comp] using scale
    obtain ⟨u,v,he,hu,hv⟩ := scale_split hs
    apply nonzero
    rw [mul_comp,map_mul,coeff_mul]
    apply sum_eq_zero
    rintro ⟨i,j⟩ hij
    have hsum : i+j=h := mem_antidiagonal.mp hij
    rw [mul_eq_zero]
    by_contra! hh
    have hi : i ≠ 0 := by
      rintro rfl
      exact hh.1 (hz f hf)
    have hj : j ≠ 0 := by
      rintro rfl
      exact hh.2 (hz g hg)
    have h₁ := scale_cost hu hh.1 hi
    have h₂ := scale_cost hv hh.2 hj
    change u < d*i at h₁
    change v < d*j at h₂
    have hmul : d*i+d*j=d*h := by rw [← mul_add, hsum]
    omega

  have odd_at_zero (e : ℕ) :
      (red ((Phi (Q (3*e))).comp (C 1+X))).coeff (2*e) ≠ 0 := by
    rw [red_comp, mod_two, map_add, red_C, red_X, Int.cast_one, C_1,
      mul_comp, pow_comp, X_comp, pow_comp, add_comp, X_comp, one_comp,
      show (1 : (ZMod 2)[X])+X+1=X by rw [add_comm 1, add_assoc,CharTwo.add_self_eq_zero,add_zero]]
    have h := coeff_mul_X_pow (((1 : (ZMod 2)[X])+X)^e) (2*e) 0
    rw [zero_add, coeff_zero_eq_eval_zero ((1+X)^e)] at h
    rw [h]
    simp

  have separate_at_one {f g : ℤ[X]} (r : ℕ) (h : Phi (Q (3*2^r)) = f*g) :
      ¬ (((f.eval 1 : ℤ) : ZMod 2) = 0 ∧ ((g.eval 1 : ℤ) : ZMod 2) = 0) := by
    have hs := second_scale r
    have hd := odd_at_zero (2^r)
    rw [h] at hs hd
    rw [show 6*2^r=3*(2*2^r) by ring] at hs
    exact factor_separation (d := 3) (h := 2*2^r) (by have := Nat.two_pow_pos r; omega) hs hd

  have extra (a : ℕ) : w (3*a) % 2 = 1 ∧ w (3*a+1) % 16 = 12 := by
    obtain ⟨h, h'⟩ := w_groups a
    omega

  have M_succ (m : ℕ) (z : ℤ[X]) :
      M (m+1) z = M m z * (C (w m) + z) := by
    simp [M,prod_range_succ]

  have mod_two_all (m : ℕ) :
      red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m) := by
    obtain ⟨a,h⟩ := residual_cases m
    obtain ⟨ho,he⟩ := extra a
    have hx : (w (3*a) : ZMod 2) = 1 := by
      simpa using cast_mod_two (a := 1) (x := w (3*a)) (by omega)
    have hy : (w (3*a+1) : ZMod 2) = 0 := by
      simpa using cast_mod_two (a := 0) (x := w (3*a+1)) (by omega)
    have hz := mod_two a
    rw [red_phi, red_Q] at hz ⊢
    rcases h with rfl | rfl | rfl
    · rw [show evenCount (3*a) = a by unfold evenCount; omega,
        show oddCount (3*a) = 2*a by unfold oddCount evenCount; omega]
      exact hz
    · rw [M_succ, map_mul, hz, map_add, red_C, hx, C_1, red_X,
        show evenCount (3*a+1) = a by unfold evenCount; omega,
        show oddCount (3*a+1) = 2*a+1 by unfold oddCount evenCount; omega]
      ring
    rw [M_succ (3*a+1), M_succ (3*a), map_mul, map_mul, hz, map_add, map_add,
      red_C, red_C, hx, hy, C_0, C_1, red_X,
      show evenCount (3*a+2) = a+1 by unfold evenCount; omega,
      show oddCount (3*a+2) = 2*a+1 by unfold oddCount evenCount; omega]
    ring

  have extend_block {z : ℤ[X]} {R : (ZMod 2)[X]}
      (base : Blocks z 3 R)
      (odd : ∀ x : ℤ, x%2 = 1 → Scale (C x+z) 0 1)
      (even : ∀ x : ℤ, x%16 = 12 → Scale (C x+z) 3 R)
      (m : ℕ) :
      Scale (M m z) (3*evenCount m) (R^(evenCount m)) := by
    obtain ⟨a,h⟩ := residual_cases m
    obtain ⟨ho,he⟩ := extra a
    have h₁ := block_scale base a
    have h₂ := scale_mul h₁ (odd _ ho)
    rw [Nat.add_zero, mul_one, ← M_succ] at h₂
    have h₃ := scale_mul h₂ (even _ he)
    rw [← Nat.mul_succ, ← pow_succ, ← M_succ] at h₃
    rcases h with rfl | rfl | rfl
    · rw [show evenCount (3*a) = a by unfold evenCount; omega]
      exact h₁
    · rw [show evenCount (3*a+1) = a by unfold evenCount; omega]
      exact h₂
    rw [show evenCount (3*a+2) = a+1 by unfold evenCount; omega]
    exact h₃

  have first_scale_all (m r : ℕ) (he : evenCount m = 2^r) :
      Scale ((Phi (Q m)).comp (lin 16 (2^6))) (6*2^r-1) 1 := by
    have hp := extend_block block_four_plus
      (fun x h => linear_one x 4 8 0 (by norm_num; omega) (by decide))
      (fun x h => linear_X x 4 8 3 (by norm_num; omega) (by decide)) m
    have hn := extend_block block_four_minus
      (fun x h => linear_one x (-4) (-8) 0 (by norm_num; omega) (by decide))
      (fun x h => linear_add x (-4) (-8) 3 (by norm_num; omega) (by decide)) m
    rw [he] at hp hn
    rw [show lin (-4) (-8) = -(lin 4 8) by simp [lin,add_comm]] at hn
    have h := scale_add (scale_square hp) (scale_square hn)
    rw [← norm_products, frob_sum,
      show 2*(3*2^r) = 6*2^r-1+1 by have := Nat.two_pow_pos r; omega] at h
    apply remove_comp (nonconstant_quadratic 1)
    rw [comp_assoc, show (lin 16 (2^6)).comp (X+C 1*X^2) = (lin 4 8)^2 by
      simp only [lin, add_comp, mul_comp, X_comp, C_comp]
      norm_num
      ring]
    exact scale_cancel h

  have even_at_zero_all (m : ℕ) :
      (red ((Phi (Q m)).comp (C 16+X))).coeff (evenCount m) ≠ 0 := by
    rw [red_comp, mod_two_all, map_add, red_C, red_X,
      show ((16 : ℤ) : ZMod 2) = 0 by decide, C_0, zero_add, comp_X]
    have h := coeff_X_pow_mul (((X : (ZMod 2)[X])+1)^(oddCount m)) (evenCount m) 0
    rw [zero_add, coeff_zero_eq_eval_zero ((X+1)^(oddCount m))] at h
    rw [h]
    simp

  have test_zero (f : ℤ[X]) :
      (((Phi f).eval 16 : ℤ) : ZMod 2) = 0 ↔ f.eval 0 % 2 = 0 := by
    rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) by decide,
      red_eval f 0, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 0 ↔ f.eval 0 % 2 = 0)

  have test_one (f : ℤ[X]) :
      (((Phi f).eval 1 : ℤ) : ZMod 2) = 0 ↔ f.eval 1 % 2 = 0 := by
    rw [← red_eval, red_phi, red_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 1 ↔ f.eval 1 % 2 = 0)

  have no_common_zero {m : ℕ} {f g : ℤ[X]} (r : ℕ) (he : evenCount m = 2^r) (hfg : Q m = f*g) :
      ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) := by
    have hs := first_scale_all m r he
    have hd := even_at_zero_all m
    rw [hfg, phi_mul] at hs hd
    rw [he] at hd
    rw [← test_zero, ← test_zero]
    exact factor_separation (d := 6) (h := 2^r) (by have := Nat.two_pow_pos r; omega) hs hd

  have no_common_one {m : ℕ} {f g : ℤ[X]} (r : ℕ) (he : oddCount m = 2^r) (hm : 10 < m) (hfg : Q m = f*g) :
      ¬ (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0) := by
    unfold oddCount evenCount at he
    cases r with
    | zero => rw [pow_zero] at he; omega
    | succ r =>
      rw [pow_succ] at he
      have h : m = 3 * 2^r := by omega
      rw [h] at hfg
      rw [← test_one, ← test_one]
      exact separate_at_one r (by rw [hfg, phi_mul])

  exact ⟨mod_two_all, @no_common_zero, @no_common_one⟩

set_option maxHeartbeats 1500000 in
/-- Every factorization of the target kind faces one of the two
mutually exclusive shared-root obstructions. -/
theorem factor_alternatives :
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let evenCount (m : ℕ) : ℕ := (m + 1) / 3
    let oddCount (m : ℕ) : ℕ := m - evenCount m
    ∀ {m : ℕ} {f g : ℤ[X]}, 10 < m → Q m = f*g →
      2 ≤ f.natDegree → 2 ≤ g.natDegree →
      ((∀ r : ℕ, evenCount m ≠ 2^r) ∧ f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) ∨
      ((∀ r : ℕ, oddCount m ≠ 2^r) ∧ f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0 ∧
        ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) := by
  intro row Q evenCount oddCount
  let F (n : ℕ) : ℤ := Nat.fib n

  let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
  let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
  let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
    ∏ j ∈ range m, (C (w j) + z)
  let red : ℤ[X] →+* (ZMod 2)[X] :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

  have hpkg :
      ∃ Phi : ℤ[X] → ℤ[X],
        (∀ f g, Phi (f*g) = Phi f * Phi g) ∧
        (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) ∧
        (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) ∧
        (∀ f, red (Phi f) = red f) ∧
        (∀ m, red (Q m) = red (M m X)) ∧
        (∀ m, (Q m).Monic ∧ (Q m).natDegree = m) := norm_identities
  obtain ⟨Phi, phi_mul, phi_value, norm_products, red_phi, red_Q, Q_monic⟩ := hpkg
  have w0 : w 0 = 1 := by unfold w L F; decide
  have w1 : w 1 = -4 := by unfold w L F; decide
  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n :=
    row_identities.2.2.2.2.2 n
  have hsep :
      (∀ m, red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m)) ∧
      (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, evenCount m = 2^r → Q m = f*g →
        ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) ∧
      (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, oddCount m = 2^r → 10 < m → Q m = f*g →
        ¬ (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0)) :=
    separate Q Phi w w0 w1 step_w norm_products red_phi red_Q phi_mul
  obtain ⟨mod_two_all, no_common_zero, no_common_one⟩ := hsep
  have not_opposite {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (hfg : Q m = f*g)
      (hf : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
      (hg : (((Phi g).eval 16 : ℤ) : ZMod 2) ≠ 0) : False :=
    opposite_free Phi phi_mul phi_value norm_products hm hfg hf hg
  have red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
    eval_map_apply (Int.castRingHom (ZMod 2)) x

  have unit_of_red_unit {n : ℕ} {f g : ℤ[X]} (h : Q n = f * g)
      (hu : IsUnit (red f)) : IsUnit f := by
    have hm := (Q_monic n).1
    have hn : f * g ≠ 0 := h ▸ hm.ne_zero
    have hn' : red f * red g ≠ 0 := by
      rw [← map_mul, ← h]
      exact (hm.map (Int.castRingHom (ZMod 2))).ne_zero
    have he : (red (Q n)).natDegree = (Q n).natDegree :=
      hm.natDegree_map (Int.castRingHom (ZMod 2))
    rw [h, map_mul, natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
      natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      natDegree_eq_zero_of_isUnit hu, zero_add] at he
    have hd : (red g).natDegree ≤ g.natDegree := natDegree_map_le
    by_contra hnu
    have hpos := natDegree_pos_of_not_isUnit_of_dvd_monic hm hnu (show f ∣ Q n from ⟨g,h⟩)
    omega

  have unit_of_both_all {e : ℕ} {f g : ℤ[X]} (h : Q e = f * g)
      (h₁ : (((Phi f).eval 1 : ℤ) : ZMod 2) ≠ 0)
      (h₂ : (((Phi f).eval 16 : ℤ) : ZMod 2) ≠ 0) : IsUnit f := by
    rw [← red_eval, red_phi, Int.cast_one] at h₁
    rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = 0 by decide] at h₂
    have hX : IsCoprime (red f) X := by simpa using coprime_linear _ 0 h₂
    have hY : IsCoprime (red f) (X+1) := by
      simpa only [C_1, CharTwo.sub_eq_add] using coprime_linear _ 1 h₁
    have hd : red f ∣ X^(evenCount e) * (X+1)^(oddCount e) := by
      rw [← mod_two_all, red_phi, h, map_mul]
      exact dvd_mul_right _ _
    exact unit_of_red_unit h ((hX.pow_right.mul_right hY.pow_right).isUnit_of_dvd hd)

  have test_zero (f : ℤ[X]) :
      (((Phi f).eval 16 : ℤ) : ZMod 2) = 0 ↔ f.eval 0 % 2 = 0 := by
    rw [← red_eval, red_phi, show ((16 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) by decide,
      red_eval f 0, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 0 ↔ f.eval 0 % 2 = 0)

  have test_one (f : ℤ[X]) :
      (((Phi f).eval 1 : ℤ) : ZMod 2) = 0 ↔ f.eval 1 % 2 = 0 := by
    rw [← red_eval, red_phi, red_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat] using (Int.dvd_iff_emod_eq_zero : (2 : ℤ) ∣ f.eval 1 ↔ f.eval 1 % 2 = 0)

  have common_root {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (h : Q m = f*g)
      (hf : 2 ≤ f.natDegree) (hg : 2 ≤ g.natDegree) :
      (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) ∨
      (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0) := by
    rw [← test_zero f, ← test_zero g, ← test_one f, ← test_one g]
    have h' : Q m = g*f := by rw [h, mul_comm]
    by_contra hbad
    have h₁ := not_or.mp hbad
    by_cases ho : (((Phi f).eval 1 : ℤ) : ZMod 2) = 0
    · have hg₁ := fun hg => h₁.2 ⟨ho, hg⟩
      apply not_isUnit_of_natDegree_pos g (by omega)
      apply unit_of_both_all h' hg₁
      intro hg₂
      exact not_opposite hm h' hg₁ (fun hf => h₁.1 ⟨hf,hg₂⟩)
    apply not_isUnit_of_natDegree_pos f (by omega)
    apply unit_of_both_all h ho
    intro he
    exact not_opposite hm h ho (fun hg => h₁.1 ⟨he,hg⟩)

  intro m f g hm h hf hg
  by_cases h₀ : f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0
  · exact Or.inl ⟨fun r he => no_common_zero r he h h₀,h₀⟩
  have h₁ := (common_root (by omega) h hf hg).resolve_left h₀
  exact Or.inr ⟨fun r he => no_common_one r he hm h h₁, h₁.1, h₁.2, h₀⟩

end TraceSplit

namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2

open Polynomial Finset OMA.S_oeis_a010048

/-- A shared zero modulo 2, in the remaining non-dyadic multiplicities. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) →
    (∀ r : ℕ, (m + 1) / 3 ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree →
    f.eval 0 % 2 = 0 → g.eval 0 % 2 = 0 → False

/-- A shared root at 1 modulo 2 without a shared root at 0. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) →
    (∀ r : ℕ, m - (m + 1) / 3 ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree →
    f.eval 1 % 2 = 0 → g.eval 1 % 2 = 0 →
    ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0) → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1_H1_R1.H2 := by
  intro evenCase oddCase m hm hn f g hfg hf hg
  rcases TraceSplit.factor_alternatives (m := m) (f := f) (g := g) hm hfg hf hg with
    ⟨he, h₁, h₂⟩ | ⟨ho, h₁, h₂, h₃⟩
  · exact evenCase m hm hn he f g hfg hf hg h₁ h₂
  exact oddCase m hm hn ho f g hfg hf hg h₁ h₂ h₃

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2
