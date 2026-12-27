import FormalConjectures.OEIS.«217703»

/-!
Sun's sign conjecture, with the counterexample of Ansh Mishra and Aryan
Senthilkumar. We use the factorial square normalization from @Deldor14's
interval proof. Rounding one pair of integers at each step suffices because
the two errors admit uniform linear and quadratic bounds.

Write X(t) = scale * a(t) / (t!)² and Y(t) = t² * (X(t) - X(t-1)).
The recurrence gives Y(t+1) = Y(t) - X(t) and
X(t+1) = X(t) + Y(t+1)/(t+1)². If the respective errors are at most
2t and t², the new Y error is at most t² + 2t < (t+1)². Division by
(t+1)² and rounding down therefore add at most two to the X error.
-/

open OeisA217703

private def scale : ℤ := 10^15

private def path : ℕ → ℤ × ℤ
  | 0 => (0, -scale)
  | n + 1 =>
    let v := path n
    let d := v.2 - v.1
    (v.1 + d / (n + 2 : ℤ)^2, d)

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private lemma endpoint : 2 * 81935 < (path 81934).1 := by decide +kernel

private def A (n : ℕ) := scale * a n

/-- q is ((n + 1)!)². We only need positivity and the step q ↦ (n + 2)² q. -/
private theorem errors (n : ℕ) :
    let v := path n
    let t := (n : ℤ) + 1
    ∃ q : ℤ, 0 < q ∧ |v.1 * q - A (n + 1)| ≤ 2 * t * q ∧
      |v.2 * q - t^2 * (A (n + 1) - t^2 * A n)| ≤ t^2 * q := by
  induction n with
  | zero => exact ⟨1, by norm_num [path, A, a, scale]⟩
  | succ n ih =>
    obtain ⟨q, hq, x, y⟩ := ih
    let M := (n + 2 : ℤ)^2
    let d := (path n).2 - (path n).1
    have hm : 0 < M := by unfold M; positivity
    have h : |d * q - (A (n + 2) - M * A (n + 1))| ≤ M * q := by
      have e := (abs_sub _ _).trans (add_le_add y x)
      unfold A at e ⊢
      rw [a]
      dsimp [d, M]
      convert! e.trans (show _ ≤ (↑n + 2 : ℤ)^2 * q by nlinarith) using 1
      congr 1
      ring1
    have mulError {a b : ℤ} (u : |a| ≤ b) : |M * a| ≤ M * b := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left u hm.le
    refine ⟨M * q, mul_pos hm hq, ?_, ?_⟩
    · change |((path n).1 + d / M) * (M * q) - A (n + 2)| ≤ 2 * (↑(n + 1) + 1 : ℤ) * (M * q)
      rw [Nat.cast_add_one]
      have e := (abs_sub _ _).trans (add_le_add h
        (show |d % M * q| ≤ M * q by
          rw [abs_of_nonneg (mul_nonneg (Int.emod_nonneg d hm.ne') hq.le)]
          exact mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos d hm).le hq.le))
      have f := (abs_add_le _ _).trans (add_le_add (mulError x) e)
      rw [Int.emod_def] at f
      convert! f using 1
      · congr 1
        ring1
      · ring
    · rw [Nat.cast_add_one, add_assoc, one_add_one_eq_two]
      have e := mulError h
      change |d * (M * q) - M * (A (n + 2) - M * A (n + 1))| ≤ M * (M * q)
      convert! e using 1
      congr 1
      ring1

theorem OMA.solution : type_of% @OeisA217703.conjecture_2 := by
  intro h
  obtain ⟨q, hq, x, _⟩ := errors 81934
  have neg := mul_neg_of_pos_of_neg (show 0 < scale by norm_num [scale])
    ((h 81935).2 (Or.inr (by decide)))
  have u := (abs_le.mp x).2
  change _ - scale * a 81935 ≤ 2 * 81935 * q at u
  linarith [mul_lt_mul_of_pos_right endpoint hq]
