import OMAReductions.R_oeis_a065069_R1_H2_R1_H1_R1

/-! Product tree certificate. For every index, the gcd with the square
of the factorial divides a common squarefree product. -/

namespace FibonacciSmallSquares

def block : ℕ → ℕ → ℕ
  | 0, a => a+1
  | k+1, a => block k a * block k (a+2^k)

theorem block_dvd (k a m : ℕ) (hl : a < m) (hr : m ≤ a+2^k) : m ∣ block k a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at hr
    rw [block,show m=a+1 by omega]
  | succ k ih =>
    rw [block]
    rw [pow_succ] at hr
    by_cases h : m ≤ a+2^k
    · exact dvd_mul_of_dvd_left (ih a hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def candidates : List ℕ := [1711, 2189, 2947, 3151, 3197, 3406, 5017, 6501, 6754, 6773, 8128, 8515, 10603]

def known : List ℕ := [2, 3, 5, 7, 13, 47, 89, 199, 233, 277, 353, 397, 509, 521, 613, 1049, 1087, 1229, 1523, 2207, 4481, 4729, 5081, 9377, 11789, 15761, 19801, 26737, 27941, 28657, 52009]

set_option maxHeartbeats 4000000 in
theorem check : candidates.all (fun n =>
    decide (n ≤ 2^16 ∧ Nat.gcd (Nat.fib n) ((block 16 0)^2) ∣ known.prod)) = true := by
  decide +kernel

theorem known_sq : Squarefree known.prod := by
  apply (Nat.squarefree_iff_nodup_primeFactorsList (by decide +kernel : known.prod ≠ 0)).2
  have hp : ∀ q ∈ known, Nat.Prime q := by
    intro q hq
    simp only [known, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact (Nat.primeFactorsList_unique rfl hp).nodup_iff.mp (by decide +kernel)

theorem large {n p : ℕ} (hn : n ∈ candidates) (hp : p.Prime) (hd : p^2 ∣ Nat.fib n) :
    2^16 < p := by
  by_contra! h
  have hl := block_dvd 16 0 p hp.pos (by simpa using h)
  have he := (of_decide_eq_true (List.all_eq_true.mp check n hn)).2
  have hf := (Nat.dvd_gcd hd (pow_dvd_pow_of_dvd hl 2)).trans he
  rw [pow_two] at hf
  exact Nat.squarefree_iff_prime_squarefree.mp known_sq p hp hf

theorem cutoff : OMA.R_oeis_a065069_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  change n ∈ candidates at hn
  have hh : candidates.all (fun j => decide (j ≠ 0)) = true := by decide
  exact ⟨of_decide_eq_true (List.all_eq_true.mp hh n hn),
    (of_decide_eq_true (List.all_eq_true.mp check n hn)).1, fun _ => large hn⟩

end FibonacciSmallSquares

theorem OMA.solution : OMA.R_oeis_a065069_R1_H2_R1_H1_R1.H2 :=
  FibonacciSmallSquares.cutoff
