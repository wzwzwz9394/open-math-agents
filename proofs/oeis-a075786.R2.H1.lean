import OMAReductions.R_oeis_a075786_R2

-- Step oeis-a075786.R2.H1: hypothesis H1 of reduction oeis-a075786.R2
-- Credit: @amp2600
-- H1 := ∀ p d : ℕ, 5 ≤ p → 0 < d → (∀ i ≤ p, p.choose i < 10 ^ d) →     let l := Nat.digits 10 ((10 ^ d + 1) ^ p)     l.length = p*d + 1 ∧       ∀ i < p, (10 ≤ p.choose i ↔         ∃ j : ℕ, 0 < j ∧ j < d ∧ l.getD (i*d+j) 0 ≠ 0)

open Finset

private lemma block_pos {c d : ℕ} (hc : c < 10 ^ d) :
    10 ≤ c ↔ ∃ j : ℕ, 0 < j ∧ j < d ∧ c / 10 ^ j % 10 ≠ 0 := by
  constructor
  · intro h
    let j := Nat.log 10 c
    have hlo : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa)
    have hle : 10 ^ j ≤ c := Nat.pow_log_le_self _ (by omega)
    have hlt : c < 10 ^ j * 10 := by
      rw [← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) c
    have hp : 0 < 10 ^ j := by positivity
    have hq : c / 10 ^ j < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm])
    refine ⟨j, hlo, Nat.log_lt_of_lt_pow (by omega) hc, ?_⟩
    rw [Nat.mod_eq_of_lt hq]
    exact (Nat.div_pos hle hp).ne'
  · rintro ⟨j, hj, _, h⟩
    have hle : 10 ^ 1 ≤ (10 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) hj
    by_contra! ht
    rw [Nat.div_eq_of_lt (show c < 10 ^ j by simpa using ht.trans_le (by simpa using hle))] at h
    exact h rfl

theorem OMA.solution : OMA.R_oeis_a075786_R2.H1 := by
  intro p d _ hd hc
  let b := 10 ^ d
  let S (k : ℕ) := ∑ i ∈ range k, b ^ i * p.choose i
  have succS (k) : S (k+1) = S k + b ^ k * p.choose k := sum_range_succ _ _
  have small (k : ℕ) (hk : k ≤ p+1) : S k < b ^ k := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have ch : p.choose k + 1 ≤ b := hc k (by omega)
      rw [succS, pow_succ]
      have hi := ih (by omega)
      have hm := Nat.mul_le_mul_left (b ^ k) ch
      rw [Nat.mul_add, mul_one] at hm
      omega
  have full : (10 ^ d + 1) ^ p = S (p+1) := by
    simp [add_pow, S, b]
  rw [full]
  dsimp only
  constructor
  · have top : S (p+1) = S p + 10 ^ (p*d) := by
      rw [succS, Nat.choose_self, mul_one, Nat.mul_comm p d, pow_mul]
    have low := small p (by omega)
    change S p < (10 ^ d) ^ p at low
    rw [← pow_mul, Nat.mul_comm] at low
    rw [top]
    apply le_antisymm
    · rw [Nat.digits_length_le_iff (by decide), pow_succ]
      omega
    · exact (Nat.lt_digits_length_iff (by decide) _).mpr (by omega)
  intro i hi
  have rest (k : ℕ) (hk : i+1 ≤ k) :
      S k % b ^ (i+1) = S (i+1) := by
    induction k, hk using Nat.le_induction with
    | base => exact Nat.mod_eq_of_lt (small _ (by omega))
    | succ k hk ih =>
      have hv : b ^ (i+1) ∣ b ^ k * p.choose k :=
        dvd_mul_of_dvd_left (pow_dvd_pow b hk) _
      rw [succS, Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, add_zero, Nat.mod_mod, ih]
  have digit : S (p+1) / 10 ^ (i*d) % 10 ^ d = p.choose i := by
    rw [Nat.mul_comm i d, pow_mul]
    change S (p+1) / b ^ i % b = _
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, rest _ (by omega),
      succS, Nat.add_mul_div_left _ _ (by unfold b; positivity),
      Nat.div_eq_of_lt (small _ (by omega)), zero_add]
  have one (j : ℕ) (hj : j < d) :
      (Nat.digits 10 (S (p+1))).getD (i*d+j) 0 = p.choose i / 10 ^ j % 10 := by
    rw [Nat.getD_digits _ _ (by decide), pow_add, ← Nat.div_div_eq_div_mul, ← digit,
      ← Nat.mod_mul_right_div_self _ (10 ^ j) 10, ← Nat.mod_mul_right_div_self _ (10 ^ j) 10,
      Nat.mod_mod_of_dvd _ (show 10 ^ j * 10 ∣ (10 : ℕ) ^ d by
        rw [← pow_succ]
        exact pow_dvd_pow _ hj)]
  rw [block_pos (hc i hi.le)]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun h => by rw [one j h]
