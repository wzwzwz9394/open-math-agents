import OMAReductions.R_oeis_a305237_R1_H3_R1
-- Credit: @damred
-- Source: https://oeis.org/A305237

namespace A305237R

def rt (N e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi => if hi ≤ lo + 1 then lo else
      if ((lo+hi)/2)^e ≤ N then rt N e f ((lo+hi)/2) hi else rt N e f lo ((lo+hi)/2)

def ok (N e : ℕ) : Bool :=
  let r := rt N e 480 0 (2^(Nat.log2 N/e+1)); decide (r^e < N) && decide (N < (r+1)^e)

theorem no {N e q : ℕ} (h : ok N e = true) : q^e ≠ N := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hq
  rcases Nat.lt_or_ge (rt N e 480 0 (2^(Nat.log2 N/e+1))) q with c | c
  · exact absurd hq (Nat.ne_of_gt (h.2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt c) e)))
  · exact absurd hq (Nat.ne_of_lt ((Nat.pow_le_pow_left c e).trans_lt h.1))

theorem big {q e : ℕ} (hq : 2 ≤ q) (he : 476 ≤ e) : 3^300 + 2 < q^e :=
  (by decide : 3^300 + 2 < 2^476).trans_le
    ((Nat.pow_le_pow_right (by omega) he).trans (Nat.pow_le_pow_left hq e))

def ok2 (N e : ℕ) : Bool := if e % 2 = 0 then ok N 2 else if e % 3 = 0 then ok N 3 else ok N e

theorem no2 {N e q : ℕ} (h : ok2 N e = true) : q^e ≠ N := by
  unfold ok2 at h
  split_ifs at h with h2 h3
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
    rw [pow_mul']; exact no h
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
    rw [pow_mul']; exact no h
  · exact no h

set_option maxHeartbeats 0 in
theorem t (a : ℕ) (ha : a < 43) : ∀ i < 7, 6 ≤ 7*a+i → ∀ e < 476, 2 ≤ e →
    ok2 ((3^(7*a+i)-1)/2) e = true := by
  interval_cases a <;> decide +kernel

end A305237R

open A305237R in
theorem OMA.solution : OMA.R_oeis_a305237_R1_H3_R1.H1 := by
  intro j q e hj hj6 hq he h
  have h3 : 3^j ≤ 3^300 := Nat.pow_le_pow_right (by omega) hj
  have : e < 476 := by
    by_contra c
    have := big (e := e) hq.two_le (by omega)
    omega
  have k := t (j/7) (by omega) (j%7) (by omega) (by omega) e this he
  rw [Nat.div_add_mod] at k
  exact no2 (q := q) k (by omega)
