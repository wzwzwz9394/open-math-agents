import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

-- Step mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ m : ℕ, 121000 < m → m ≤ 125000 → Odd m →     ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

namespace OMA.P470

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

def chk : Bool :=
  (List.range 2000).all fun j =>
    (pmf 80 2 (4 * (121001 + 2 * j) ^ 4) (((2 * (121001 + 2 * j)) ^ 4 + 1) ^ 2) + 1) %
      (((2 * (121001 + 2 * j)) ^ 4 + 1) ^ 2) != 0

theorem chk_true : chk = true := by decide +kernel

theorem X : ∀ m : ℕ, 121000 < m → m ≤ 125000 → Odd m →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1) := by
  intro m h1 h2 hodd hdvd
  obtain ⟨j, rfl⟩ := hodd
  have hj : j - 60500 < 2000 := by omega
  have hc := chk_true
  simp only [chk, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc
  have := hc (j - 60500) hj
  have hm : 121001 + 2 * (j - 60500) = 2 * j + 1 := by omega
  rw [hm, pmf_eq] at this
  · apply this
    rw [Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hdvd
  · have : (2 * j + 1) ^ 4 ≤ 125000 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc 4 * (2 * j + 1) ^ 4 ≤ 4 * 125000 ^ 4 := by omega
      _ < 2 ^ 80 := by norm_num

end OMA.P470

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1
  exact OMA.P470.X
