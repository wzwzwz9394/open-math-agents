import OMAStatements.S_oeis_a228884
import Mathlib

open OMA.S_oeis_a228884 Finset Nat

-- `L k n` is the k-th eigenvalue of the circulant matrix gcd(i - j, n): `E` computes it with a root of unity, and
-- `a n = ∏ k < n, L k n` follows from a Vandermonde matrix. `L k` is multiplicative, so a prime divisor of `a n`
-- divides the value at a prime power, which `Q` bounds.
def L (k : ℕ) : ArithmeticFunction ℕ := ⟨fun e => if e ∣ k then e else 0, by simp⟩ * ⟨φ, totient_zero⟩

theorem D (k n : ℕ) : L k n = ∑ e ∈ n.divisors, (if e ∣ k then e else 0) * φ (n / e) :=
  ArithmeticFunction.mul_apply.trans (sum_divisorsAntidiagonal fun x y => (if x ∣ k then x else 0) * φ y)

theorem Q (n k p : ℕ) (h : 1 < n) (g : ¬ n.Prime) (i : p.Prime) (j : p ∣ L k n) : p < n := by
  have M : (L k).IsMultiplicative := by
    refine .mul ⟨by simp, fun {m n} h => ?_⟩ ⟨by simp, totient_mul⟩
    have : m * n ∣ k ↔ m ∣ k ∧ n ∣ k := ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun g => h.mul_dvd_of_dvd_of_dvd g.1 g.2⟩
    simp
    grind
  rw [M.multiplicative_factorization _ (by omega)] at j
  obtain ⟨q, hq, j⟩ := (i.prime.dvd_finsuppProd_iff ..).1 j
  have o := prime_of_mem_primeFactors hq
  have l := ordProj_dvd n q
  rw [Finsupp.mem_support_iff] at hq
  obtain ⟨a, u⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' o.two_le
  rw [u] at l j
  have e : ∀ x ∈ range (a + 1), (if (r + 2) ^ x ∣ k then (r + 2) ^ x else 0) * φ ((r + 2) ^ (a + 1) / (r + 2) ^ x) = (r + 2) ^ a * if (r + 2) ^ x ∣ k then r + 1 else 0 := by
    intro x hx
    rw [Nat.pow_div (by grind) o.pos, totient_prime_pow o (by grind)]
    have := pow_add (r + 2) x (a + 1 - x - 1)
    grind
  rw [D, sum_divisors_prime_pow o, sum_range_succ, sum_congr rfl e, ← mul_sum, Nat.div_self (by positivity), show ((if (r + 2) ^ (a + 1) ∣ k then (r + 2) ^ (a + 1) else 0) * φ 1 = (r + 2) ^ a * if (r + 2) ^ (a + 1) ∣ k then r + 2 else 0) by grind [totient_one], ← mul_add, sum_range_succ', i.dvd_mul] at j
  have : p ≤ (a + 1) * (r + 1) + (r + 2) := by
    obtain j | j := j
    · have := (prime_dvd_prime_iff_eq i o).1 (i.dvd_of_dvd_pow j)
      omega
    · have := sum_le_card_nsmul (range a) (fun x => if (r + 2) ^ (x + 1) ∣ k then r + 1 else 0) (r + 1) (by grind)
      have := le_of_dvd (by simp) j
      simp at *
      grind
  have : p ≠ n := by grind
  suffices (a + 1) * (r + 1) + (r + 2) ≤ n by omega
  obtain _ | a := a
  · obtain ⟨_ | _ | s, rfl⟩ := l
    · simp at h
    · simp [o] at g
    · simp; nlinarith
  · refine .trans ?_ (le_of_dvd (by omega) l)
    clear * -
    induction a with
    | zero => grind
    | succ a i => linarith [pow_succ (r + 2) (a + 1 + 1), Nat.le_mul_of_pos_left (r + 1) (by positivity : 0 < (r + 2) ^ (a + 1 + 1))]

theorem E (m k : ℕ) (z : ℂ) (h : IsPrimitiveRoot z (m + 1)) : ∑ r : Fin (m + 1), (Nat.gcd r (m + 1) : ℂ) * (z ^ (r : ℕ)) ^ k = L k (m + 1) := by
  have g r : (Nat.gcd r (m + 1) : ℂ) = ∑ d ∈ (m + 1).divisors, if d ∣ r then (φ d : ℂ) else 0 := by
    rw [← sum_filter, show {d ∈ (m + 1).divisors | d ∣ r} = (Nat.gcd r (m + 1)).divisors by ext; simp [Nat.dvd_gcd_iff]; grind]
    exact_mod_cast (sum_totient _).symm
  rw [Fin.sum_univ_eq_sum_range fun r => (Nat.gcd r (m + 1) : ℂ) * (z ^ r) ^ k, D, ← sum_div_divisors]
  simp only [g, sum_mul]
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨c, hc⟩ := dvd_of_mem_divisors hd
  have d0 := pos_of_mem_divisors hd
  have c0 : 0 < c := by grind
  have t : ∑ x ∈ range (d * c), (if d ∣ x then (φ d : ℂ) else 0) * (z ^ x) ^ k = φ d * ∑ s ∈ range c, (z ^ (d * k)) ^ s := by
    simp only [ite_mul, zero_mul, ← sum_filter, mul_sum]
    symm
    refine sum_nbij (d * ·) (by simp [d0]) (by simp [d0.ne']) (fun x => ?_) fun _ _ => by ring
    simp
    rintro z ⟨s, rfl⟩
    exact ⟨s, by simpa [d0] using z⟩
  rw [hc] at h ⊢
  rw [t, Nat.mul_div_cancel_left _ d0, Nat.mul_div_cancel _ c0]
  have := mul_geom_sum (z ^ (d * k)) c
  have := h.pow_eq_one_iff_dvd (d * k)
  have : (z ^ (d * k)) ^ c = 1 := by rw [← pow_mul, mul_right_comm, pow_mul, h.pow_eq_one, one_pow]
  rw [Nat.mul_dvd_mul_iff_left d0] at *
  split_ifs
  · simp_all [mul_comm]
  · grind

theorem OMA.solution : type_of% @OMA.S_oeis_a228884.main := by
  have A n (h : 1 ≤ n) : a n = ∏ k ∈ range n, (L k n : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h := Complex.isPrimitiveRoot_exp (m + 1) (by simp)
    generalize Complex.exp _ = z at *
    have v : (Matrix.vandermonde fun i : Fin (m + 1) => z ^ (i : ℕ)).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 fun x y e => Fin.ext (h.pow_inj x.2 y.2 e)
    rw [← Fin.prod_univ_eq_prod_range fun k => (L k (m + 1) : ℤ)]
    apply Int.cast_injective (α := ℂ)
    apply mul_right_cancel₀ v
    push_cast
    simp only [← E m _ z h]
    rw [a, mul_comm (∏ _, _), ← Matrix.det_diagonal, ← Matrix.det_mul, Int.cast_det, ← Matrix.det_mul]
    congr 1
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun r => ?_
    have e : z ^ ((i + r : Fin (m + 1)) : ℕ) = z ^ (i : ℕ) * z ^ (r : ℕ) := by
      rw [Fin.val_add, ← pow_add, ← pow_eq_pow_mod _ h.pow_eq_one]
    have : Int.gcd (i - (i + r : Fin (m + 1))) (m + 1) = Nat.gcd r (m + 1) := by
      rw [Fin.val_add]
      push_cast
      rw [Int.emod_def, show (i - (i + r - (m + 1) * ((i + r) / (m + 1))) : ℤ) = - r + (m + 1) * ((i + r) / (m + 1)) by ring]
      simp
      rfl
    simp [e, mul_pow, this]
    ring
  constructor
  · intro n h
    rw [A n h]
    norm_cast
    constructor
    · exact prod_pos fun k _ => D k n ▸ sum_pos' (by simp) ⟨1, by simp; omega, by simp; omega⟩
    · obtain rfl | h := h.eq_or_lt
      · simp [b]
      have e : ∏ k ∈ insert 0 {k ∈ range n | n.Coprime k}, L k n = b n := by
        rw [prod_insert (by simp; omega), prod_congr rfl fun k hk => show _ = φ n from ?_, prod_const, ← totient_eq_card_coprime, mul_comm, b, D, ← sum_div_divisors]
        · congr! 2 with d hd
          simp [Nat.div_div_self (dvd_of_mem_divisors hd) (by omega), mul_comm]
        · rw [D, sum_eq_single 1]
          · simp
          · intro e he h1
            simp at he hk ⊢
            exact fun g => (h1 (eq_one_of_dvd_coprimes hk.2 he.1 g)).elim
          · simp
      exact e ▸ prod_dvd_prod_of_subset _ _ _ (by intro; simp; omega)
  · intro n h g p i j
    rw [A n h.le] at j
    norm_cast at j
    obtain ⟨k, _, j⟩ := i.prime.exists_mem_finset_dvd j
    exact Q n k p h g i j
