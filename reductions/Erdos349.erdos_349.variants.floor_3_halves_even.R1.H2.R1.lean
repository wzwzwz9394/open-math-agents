import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1

/-!
If the floors stay odd, write a for half the next even integer.
The error 2a - (3/2)^n lies in (0,1]. At the next step it is
multiplied by 3/2 and reduced by a % 2. Two successive odd values
would give an error at most 9/4 - 3/2 - 1 < 0.
Thus it suffices to hit residue 1 modulo 4 under a fixed integer map.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1

/-- Local rounding rule with denominators cleared. -/
def H1 : Prop :=
  ∀ x d a b : ℕ, x < 2 * a * d → 2 * a * d ≤ x + d →
    3 * x < 2 * b * (2 * d) → 2 * b * (2 * d) ≤ 3 * x + 2 * d →
    b = 3 * a / 2

/-- Finite orbit hitting problem, restricted to the candidate starting values. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ,
    ((fun a : ℕ => 3 * a / 2)^[k] (3 ^ N / 2 ^ (N + 1) + 1)) % 4 = 1

theorem rounding_rule : H1 := by
  intro x d a b h₁ h₂ h₃ h₄
  have hd : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at h₁
  have hl : 2 * b ≤ 3 * a := by
    by_contra! h
    have hm := Nat.mul_le_mul_right d (show 3 * a + 1 ≤ 2 * b by omega)
    nlinarith
  have hu : 3 * a < 2 * b + 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_right d h
    nlinarith
  omega

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H2 := by
  intro rule hit N
  by_contra! bad
  let a : ℕ → ℕ := fun n => 3 ^ n / 2 ^ (n + 1) + 1
  have bounds (n : ℕ) (hn : N ≤ n) :
      3 ^ n < 2 * a n * 2 ^ n ∧ 2 * a n * 2 ^ n ≤ 3 ^ n + 2 ^ n := by
    have lo := bad n hn
    have hi := Nat.mod_lt (3 ^ n) (show 0 < 2 ^ (n + 1) by positivity)
    have eq := Nat.mod_add_div (3 ^ n) (2 ^ (n + 1))
    dsimp [a]
    rw [pow_succ] at lo hi eq ⊢
    constructor <;> nlinarith
  have step (n : ℕ) (hn : N ≤ n) : a (n + 1) = 3 * a n / 2 := by
    obtain ⟨l, u⟩ := bounds n hn
    obtain ⟨l', u'⟩ := bounds (n + 1) (by omega)
    rw [pow_succ, pow_succ] at l' u'
    exact rule _ _ _ _ l u (by nlinarith) (by nlinarith)
  have orbit (k : ℕ) : a (N + k) = (fun t : ℕ => 3 * t / 2)^[k] (a N) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ, step _ (by omega), ih, Function.iterate_succ_apply']
  obtain ⟨k, hk⟩ := hit N
  let n := N + k
  have ha : a n % 4 = 1 := by unfold n; rw [orbit]; exact hk
  have s := step n (by unfold n; omega)
  have t := step (n + 1) (by unfold n; omega)
  have he : 4 * a (n + 2) + 5 = 9 * a n := by
    have hq : a n = 4 * (a n / 4) + 1 := by omega
    have hb : a (n + 1) = 6 * (a n / 4) + 1 := by
      rw [s, show 3 * a n = 2 * (6 * (a n / 4) + 1) + 1 by omega]
      omega
    rw [t, hb]
    omega
  have hm := congrArg (fun z : ℕ => z * 2 ^ n) he
  have upper := (bounds n (by unfold n; omega)).2
  have lower := (bounds (n + 2) (by unfold n; omega)).1
  rw [pow_add 3 n 2, pow_add 2 n 2] at lower
  nlinarith only [upper, lower, hm, Nat.zero_le (2 ^ n)]

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1_H2_R1
