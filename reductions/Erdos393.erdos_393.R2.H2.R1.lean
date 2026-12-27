import OMAReductions.R_Erdos393_erdos_393_R2

/-!
A bounded interval gives two nearby smooth numbers at its endpoints.
Only the larger endpoint and the number of available integers are needed
to bound the whole product.
-/

namespace OMA.R_Erdos393_erdos_393_R2_H2_R1

open Filter
open scoped Nat

/-- Elementary growth estimate, obtainable by comparing successive ratios. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, C ^ n < n !

/-- For each fixed gap bound, the larger member of any pair of positive
n-smooth integers within that gap is at most exponential in n.
The base may depend on the gap bound. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ,
    0 < a → a < b → b ≤ a + M →
    (∀ p : ℕ, Nat.Prime p → p ∣ a → p ≤ n) →
    (∀ p : ℕ, Nat.Prime p → p ∣ b → p ≤ n) → b ≤ B ^ n

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R2.H2 := by
  intro growth pairs M
  obtain ⟨B, hB⟩ := pairs M
  filter_upwards [hB, growth (B ^ (M + 1))] with n bound large
  intro m hm hM a s hs ha hb heq
  have divides (i : ℕ) (hi : i ∈ s) : i ∣ n ! := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j : ℕ => j) hi
  have smooth (i : ℕ) (hi : i ∈ s) (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ i) :
      p ≤ n := hp.dvd_factorial.mp (dvd_trans hd (divides i hi))
  have hpos : 0 < a := Nat.pos_of_dvd_of_pos (divides a ha) (Nat.factorial_pos n)
  have upper := bound a (a + m) hpos (by omega) (by omega) (smooth a ha) (smooth _ hb)
  have size : s.card ≤ M + 1 := by
    have h := Finset.card_le_card hs
    rw [Nat.card_Icc] at h
    omega
  apply large.not_ge
  calc
    n ! = ∏ i ∈ s, i := heq.symm
    _ ≤ (a + m) ^ s.card := Finset.prod_le_pow_card s (fun i => i) _ fun i hi =>
      (Finset.mem_Icc.mp (hs hi)).2
    _ ≤ (a + m) ^ (M + 1) := Nat.pow_le_pow_right (by omega) size
    _ ≤ (B ^ n) ^ (M + 1) := Nat.pow_le_pow_left upper _
    _ = (B ^ (M + 1)) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n]

end OMA.R_Erdos393_erdos_393_R2_H2_R1
