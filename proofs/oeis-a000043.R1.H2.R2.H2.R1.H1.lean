import OMAReductions.R_oeis_a000043_R1_H2_R2_H2_R1

namespace OMA.A000043Leaf

-- Fuel-bounded binary modular exponentiation and its soundness lemma.
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, M => 1 % M
  | f + 1, b, e, M =>
    if e = 0 then 1 % M else
      if e % 2 = 1 then pmf f (b * b % M) (e / 2) M * b % M
      else pmf f (b * b % M) (e / 2) M

theorem pmf_eq : ∀ f b e M, e < 2 ^ f → pmf f b e M = b ^ e % M := by
  intro f
  induction f with
  | zero => intro b e M h; simp at h; subst h; simp [pmf]
  | succ f ih =>
    intro b e M h
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have hr := ih (b * b % M) (e / 2) M h2
    simp only [pmf]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [hr, ← Nat.pow_mod, ← sq, ← pow_mul, Nat.mod_mul_mod, ← pow_succ]
      congr 2; omega
    · rw [hr, ← Nat.pow_mod, ← sq, ← pow_mul]
      congr 2; omega

end OMA.A000043Leaf

open OMA.A000043Leaf in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a000043_R1_H2_R2_H2_R1.H1
  intro p hp hle hpow hmod
  have hb : 2 ^ p - 2 < 2 ^ 310 := by
    have h1 : 2 ^ p ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num) hle
    have h2 : (2:ℕ) ^ 300 < 2 ^ 310 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  unfold Nat.ModEq at hmod
  rw [← pmf_eq 310 _ _ _ hb] at hmod
  show (mersenne p).Prime
  rcases (show p = 2 ∨ p = 257 ∨ (p ≠ 2 ∧ p ≠ 257) by omega) with rfl | rfl | ⟨h2, h257⟩
  · exact (hpow ⟨0, rfl⟩).elim
  · exact (hpow ⟨8, rfl⟩).elim
  interval_cases p <;> first
    | omega
    | (norm_num at hp; done)
    | exact absurd hmod (by decide +kernel)
    | exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
    | (norm_num [mersenne]; done)
