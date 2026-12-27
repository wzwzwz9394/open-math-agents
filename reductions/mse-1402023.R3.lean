import OMAStatements.S_mse_1402023

/-!
# A two-sided size window followed by divisibility

Write s = sigma(n), k = tau(n), M = 2^(k+1)-1. H1 is a uniform
bound on the abundancy of powers. At each prime q the growth
relative to the original abundancy is at most 1/(1-q^(-2)).
Even the product of these bounds over all integers from 2 to N
is only 2N/(N+1).

Apply the comparison once at n and once at s. Outside the resulting
window the identity is impossible by size alone. Inside, H2 asks
for rigidity under divisibility, without prescribing the quotient M.
This is a stronger conjectural test on that window.
Both child statements remain open here.

The four local helpers below adapt the corresponding proofs by
@perturbedmuffin in reductions/mse-1402023.R1.lean (Apache-2.0,
upstream revision 93b31d4912ce38963cc24bed3bbd6a056abda0ab).
They are made local to this reduction to meet the root import rule.
Credit: @TheBeems
-/

namespace OMA.R_mse_1402023_R3
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem prod_divisors_sq (n : ℕ) :
    (∏ d ∈ n.divisors, d ^ 2) = n ^ σ 0 n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  calc
    (∏ d ∈ n.divisors, d ^ 2) =
        (∏ d ∈ n.divisors, d) * (∏ d ∈ n.divisors, n / d) := by
      rw [Nat.prod_div_divisors n (fun d => d), ← Finset.prod_mul_distrib]
      simp only [pow_two]
    _ = n ^ n.divisors.card := by
      rw [← Finset.prod_mul_distrib]
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1

private theorem sigma_two_pow (b : ℕ) : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (b + 1)
  simp only [Nat.reduceAdd, mul_one] at h
  omega

private theorem strict_product {x y : ℕ} (hx : 1 < x) (hy : 1 < y) :
    2 * (x * y) - 1 < (2 * y - 1) * (2 * x - 1) := by
  have hx' : 1 ≤ 2 * x := by omega
  have hy' : 1 ≤ 2 * y := by omega
  have hxy' : 1 ≤ 2 * (x * y) := Nat.succ_le_iff.mpr (by positivity)
  zify [hx', hy', hxy']
  have hp : (0 : ℤ) < ((x : ℤ) - 1) * ((y : ℤ) - 1) :=
    mul_pos (by omega) (by omega)
  nlinarith

private theorem odd_of_perfect_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : σ 1 ((2 * n) ^ k) = (2 ^ (k + 1) - 1) * σ 1 (n ^ k)) : Odd n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases ha : a = 0
  · simpa [ha] using hm
  have hcop : (2 : ℕ).Coprime m := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  have hs : 0 < σ 1 (m ^ k) := ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ hmpos.ne')
  have htwon : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
  have hleft : σ 1 ((2 * (2 ^ a * m)) ^ k) =
      (2 ^ ((a + 1) * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [htwon, mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left ((a + 1) * k)).pow_right k), sigma_two_pow]
  have hright : σ 1 ((2 ^ a * m) ^ k) =
      (2 ^ (a * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left (a * k)).pow_right k), sigma_two_pow]
  rw [hleft, hright, ← mul_assoc] at h
  have hh := (Nat.mul_right_cancel hs h)
  have hX : 1 < (2 : ℕ) ^ (a * k) := one_lt_pow₀ (by decide) (Nat.mul_ne_zero ha hk.ne')
  have hY : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hgap := strict_product hX hY
  rw [← pow_add, ← Nat.add_one_mul, ← pow_succ', ← pow_succ', ← pow_succ'] at hgap
  exact (hgap.ne hh).elim

def H1 : Prop :=
  ∀ a k : ℕ, 0 < a → 0 < k →
    a ^ k ≤ σ 1 (a ^ k) ∧
    σ 1 (a ^ k) * a ≤ 2 * a ^ k * σ 1 a

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let s := σ 1 n
    let k := σ 0 n
    let M : ℕ := 2 ^ (k + 1) - 1
    s ^ k * n ≤ M * (2 * n ^ k * s) →
    M * n ^ k * s ≤ 2 * s ^ k * σ 1 s →
    σ 1 (n ^ k) ∣ σ 1 (s ^ k) → s = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_mse_1402023.main := by
  intro h1 h2 n hn hid
  rw [prod_divisors_sq] at hid
  have pos : 0 < n := by omega
  let s := σ 1 n
  let k := σ 0 n
  let M : ℕ := 2 ^ (k + 1) - 1
  have hs : 0 < s := sigma_pos _ _ pos.ne'
  have hk : 0 < k := sigma_pos _ _ pos.ne'
  have eq : σ 1 (s ^ k) = M * σ 1 (n ^ k) := hid
  obtain ⟨nl, nu⟩ := h1 n k pos hk
  obtain ⟨sl, su⟩ := h1 s k hs hk
  have left : s ^ k * n ≤ M * (2 * n ^ k * s) := by
    calc
      _ ≤ σ 1 (s ^ k) * n := Nat.mul_le_mul_right n sl
      _ = M * (σ 1 (n ^ k) * n) := by rw [eq, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left M nu
  have right : M * n ^ k * s ≤ 2 * s ^ k * σ 1 s := by
    calc
      _ ≤ M * σ 1 (n ^ k) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left M nl)
      _ = σ 1 (s ^ k) * s := by rw [eq]
      _ ≤ _ := su
  have dv : σ 1 (n ^ k) ∣ σ 1 (s ^ k) := ⟨M, eq.trans (Nat.mul_comm _ _)⟩
  have perf : σ 1 n = 2 * n := h2 n pos left right dv
  rw [perf] at hid
  exact ⟨odd_of_perfect_identity pos hk hid,
    (Nat.perfect_iff_sum_divisors_eq_two_mul pos).2
      (by simpa only [sigma_one_apply] using perf)⟩

end OMA.R_mse_1402023_R3
