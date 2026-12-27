import OMAReductions.R_oeis_a056888_R1_H2_R1

-- Credit: @bdolan02
-- Credit: @StarrySky123123 (balanced support and sharp minimum)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383342
-- Source: https://oeis.org/A056888
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/313169

/-!
# Nonzero digits in powers of nine

Count two equal-width halves recursively. Zero padding never changes the
support. The exact lower bound on this interval is 1022, attained at 1207.
-/
namespace DecimalSupport

def support (n : ℕ) := ((Nat.digits 10 n).filter (fun x => x != 0)).length

lemma step (n : ℕ) : support n = (1 - (1 - n % 10)) + support (n / 10) := by
  by_cases h : n = 0
  · simp [h, support]
  unfold support
  rw [Nat.digits_eq_cons_digits_div (by decide) h]
  by_cases e : n % 10 = 0 <;> simp [e]
  omega

lemma splitAt (d n : ℕ) :
    support n = support (n % 10^d) + support (n / 10^d) := by
  induction d generalizing n with
  | zero => simp [support, Nat.mod_one]
  | succ d ih =>
    rw [Nat.pow_succ', step n, step (n % _), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih (n/10), Nat.div_div_eq_div_mul, Nat.add_assoc]

def count : ℕ → ℕ → ℕ
  | 0, n => 1 - (1 - n)
  | k+1, n =>
    let b := 10^(2^k)
    count k (n%b) + count k (n/b)

lemma exactCount (k n : ℕ) (h : n < 10^(2^k)) : count k n = support n := by
  induction k generalizing n with
  | zero =>
    change n < 10 at h
    rw [count, step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    simp [support]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add] at h
    rw [count, splitAt (2^k) n]
    exact congrArg₂ Nat.add (ih _ (Nat.mod_lt _ (Nat.pow_pos (by decide))))
      (ih _ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr h))

def block : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => Nat.ble 1022 (count 11 (9^a)) && block k (a+1)

lemma good {k a : ℕ} (h : block k a = true) (j : ℕ) (l : a ≤ j) (u : j < a+k) :
    1022 ≤ count 11 (9^j) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases e : j = a
    · subst j
      exact h.1
    exact ih h.2 (by omega) (by omega)

lemma size (j : ℕ) (h : j ≤ 1500) : 9^j < 10^(2^11) :=
  (Nat.pow_le_pow_left (by decide : 9 ≤ 10) j).trans_lt
    (Nat.pow_lt_pow_right (by decide) (h.trans_lt (by decide)))

lemma attained : support (9^1207) = 1022 := by
  rw [← exactCount 11 _ (size 1207 (by decide))]
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1200 : block 43 1200 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1243 : block 43 1243 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1286 : block 43 1286 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1329 : block 43 1329 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1372 : block 43 1372 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1415 : block 43 1415 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private lemma b1458 : block 43 1458 = true := by decide +kernel

lemma minimum (j : ℕ) (l : 1200 ≤ j) (u : j ≤ 1500) :
    1022 ≤ support (9^j) := by
  rw [← exactCount 11 _ (size j u)]
  by_cases h0 : j < 1243
  · exact good b1200 j (by omega) (by omega)
  by_cases h1 : j < 1286
  · exact good b1243 j (by omega) (by omega)
  by_cases h2 : j < 1329
  · exact good b1286 j (by omega) (by omega)
  by_cases h3 : j < 1372
  · exact good b1329 j (by omega) (by omega)
  by_cases h4 : j < 1415
  · exact good b1372 j (by omega) (by omega)
  by_cases h5 : j < 1458
  · exact good b1415 j (by omega) (by omega)
  exact good b1458 j (by omega) (by omega)

end DecimalSupport

theorem OMA.solution : OMA.R_oeis_a056888_R1_H2_R1.H1 := by
  intro k hl hu
  exact lt_of_lt_of_le (by decide : 891 < 1022) (DecimalSupport.minimum k hl hu)
