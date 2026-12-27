import OMAReductions.R_oeis_a305237_R1_H1_R1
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

def ok3 (N e : ℕ) : Bool := if e % 3 = 0 then ok N 3 else ok N e

theorem no3 {N e q : ℕ} (h : ok3 N e = true) : q^e ≠ N := by
  unfold ok3 at h
  split_ifs at h with h3
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
    rw [pow_mul']; exact no h
  · exact no h

def c1 (x e : ℕ) : Bool := e < 3 || e % 2 == 0 || (ok3 (3^x+2) e && (x < 2 || ok3 (3^x-2) e))

set_option maxHeartbeats 0 in
theorem t (a : ℕ) (ha : a < 43) : ∀ i < 7, ∀ e < 476, c1 (7*a+i) e = true := by
  interval_cases a <;> decide +kernel

end A305237R

open A305237R in
theorem OMA.solution : OMA.R_oeis_a305237_R1_H1_R1.H1 := by
  intro x p e hx hp ho he
  have h3 : 3^x ≤ 3^300 := Nat.pow_le_pow_right (by omega) hx
  have h8 : 2^e ≤ p^e := Nat.pow_le_pow_left hp.two_le e
  have h8' : 2^3 ≤ 2^e := Nat.pow_le_pow_right (by omega) he
  by_cases c : 476 ≤ e
  · have := big (e := e) hp.two_le c
    constructor <;> omega
  have k := t (x/7) (by omega) (x%7) (by omega) e (by omega)
  rw [Nat.div_add_mod] at k
  have ho := Nat.odd_iff.mp ho
  simp only [c1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  rcases k with (k | k) | ⟨k1, k2⟩
  · omega
  · omega
  refine ⟨fun h => no3 k1 h.symm, fun h => ?_⟩
  rcases k2 with c | c
  · have : 3^x ≤ 3^1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact no3 (q := p) c (by omega)
