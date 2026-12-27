import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1

/-!
An even tail traps half the powers in intervals [a,a+1/2).
The interval indices must follow the rounded-up 3/2 map. Two successive
odd indices are impossible: the first rounding leaves an error below 1/4,
too small for the next rounding. Thus the remaining orbit problem involves
only a fixed modulus and an autonomous integer recurrence.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1_H2_R1

def H1 : Prop :=
  ∀ (x : ℚ) (a b c : ℕ),
    a ≤ x → x < a + 1/2 →
    b ≤ 3*x/2 → 3*x/2 < b + 1/2 →
    c ≤ 9*x/4 → 9*x/4 < c + 1/2 →
    b = (3*a+1)/2 ∧ a % 4 ≠ 3

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 0 < a 0 →
    (∀ k : ℕ, a (k+1) = (3*a k+1)/2) → ∃ k : ℕ, a k % 4 = 3

lemma local_bound : H1 := by
  intro x a b c ha ha' hb hb' hc hc'
  have p : 3*a < 2*b+1 := by
    exact_mod_cast (show 3*(a : ℚ) < 2*b+1 by linarith)
  have q : 4*b < 6*a+3 := by
    exact_mod_cast (show 4*(b : ℚ) < 6*a+3 by linarith)
  have r : 3*b < 2*c+1 := by
    exact_mod_cast (show 3*(b : ℚ) < 2*c+1 by linarith)
  have s : 8*c < 18*a+9 := by
    exact_mod_cast (show 8*(c : ℚ) < 18*a+9 by linarith)
  omega

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H2 := by
  intro h orbit N
  by_contra! bad
  let x : ℕ → ℚ := fun n => 3^n / 2^(n+1)
  let a : ℕ → ℕ := fun n => 3^n / 2^(n+1)
  have trap (n : ℕ) (hn : N ≤ n) : (a n : ℚ) ≤ x n ∧ x n < a n + 1/2 := by
    have eq : ((3^n % 2^(n+1) : ℕ) : ℚ) + 2^(n+1)*(a n : ℚ) = 3^n := by
      dsimp [a]
      exact_mod_cast Nat.mod_add_div (3^n) (2^(n+1))
    have lt : ((3^n % 2^(n+1) : ℕ) : ℚ) < 2^n := by exact_mod_cast bad n hn
    have nn : 0 ≤ ((3^n % 2^(n+1) : ℕ) : ℚ) := by positivity
    dsimp [x]
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    rw [pow_succ (2 : ℚ) n] at eq ⊢
    constructor <;> linarith
  have step (n : ℕ) : x (n+1) = 3*x n/2 := by
    dsimp [x]
    rw [pow_succ 3, pow_succ 2 (n+1)]
    ring
  have pair (n : ℕ) (hn : N ≤ n) :
      a (n+1) = (3*a n+1)/2 ∧ a n % 4 ≠ 3 := by
    have u := trap (n+1) (by omega)
    have v := trap (n+1+1) (by omega)
    rw [step] at u
    rw [step, step, show 3*(3*x n/2)/2 = 9*x n/4 by ring] at v
    exact h _ _ _ _ (trap n hn).1 (trap n hn).2 u.1 u.2 v.1 v.2
  have pos (n : ℕ) : 2^(n+2+1) ≤ 3^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ 2 (n+2+1), pow_succ 3 (n+2)]
      omega
  obtain ⟨k, hk⟩ := orbit (fun i => a (N+2+i))
    (Nat.div_pos (pos N) (by positivity)) (fun i => (pair (N+2+i) (by omega)).1)
  exact (pair (N+2+k) (by omega)).2 hk

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1_H2_R1
