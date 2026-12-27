import OMAReductions.R_mo_173442_R1
import Mathlib

-- Reduction mo-173442.R1.H1.R1 of step mo-173442.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_173442_R1_H1_R1

/- Missing digit ten gives a bound of nine tenths on every tail.
Completing the square turns this interval into a window of radius
nine times the absolute leading coefficient, with centers spaced
twenty times that coefficient apart. The descent removes factors of
eleven from the leading coefficient. The integer separation input
below remains open. -/
/-- A digit omission confines every tail to the interval from zero to
nine tenths. This elementary part does not require algebraicity. -/
def H1 : Prop :=
  ∀ x : ℝ, (∀ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * x⌋ % 11 ≠ 10) →
    ∀ n : ℕ, (11 : ℝ) ^ n * x - ⌊(11 : ℝ) ^ n * x⌋ ≤ 9 / 10

/-- Integer separation problem. At some scale the scaled discriminant
avoids every square interval centered on the given arithmetic progression.
Only scales with radius less than half the scaled square root are used. -/
def H2 : Prop :=
  ∀ a b D : ℤ, a ≠ 0 → ¬ 11 ∣ a → 0 < D → (∀ u : ℤ, D ≠ u ^ 2) → 4 * a ∣ b ^ 2 - D →
    ∃ n : ℕ, 4 * a ^ 2 < D * (11 ^ n) ^ 2 ∧
      ∀ m : ℤ, 20 * a ∣ m - (10 * b * 11 ^ n + 9 * a) →
        100 * D * (11 ^ n) ^ 2 < (m - 9 * |a|) ^ 2 ∨
          (m + 9 * |a|) ^ 2 < 100 * D * (11 ^ n) ^ 2

theorem tail_bound : H1 := by
  intro x hx
  let t := fun n : ℕ => (11 : ℝ) ^ n * x
  let f := fun n => t n - ⌊t n⌋
  have step (n : ℕ) : 11 * (f n - 9 / 10) ≤ f (n + 1) - 9 / 10 := by
    have h : t (n + 1) = 11 * t n := by dsimp [t]; rw [pow_succ']; ring
    have hi : ⌊t (n + 1)⌋ < 11 * ⌊t n⌋ + 11 := by
      apply Int.floor_lt.mpr
      push_cast
      linarith [Int.lt_floor_add_one (t n)]
    have hn : ⌊t (n + 1)⌋ % 11 ≠ 10 := hx n
    have hd : ⌊t (n + 1)⌋ ≤ 11 * ⌊t n⌋ + 9 := by omega
    have hd' : (⌊t (n + 1)⌋ : ℝ) ≤ 11 * ⌊t n⌋ + 9 := by exact_mod_cast hd
    dsimp only [f]
    linarith
  intro n
  change f n ≤ 9 / 10
  by_contra! h
  have grow (k : ℕ) : 11 ^ k * (f n - 9 / 10) ≤ f (n + k) - 9 / 10 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (step (n+k))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (f n - 9 / 10)) (by norm_num : (1 : ℝ) < 11)
  have hl := (div_lt_iff₀ (by linarith : 0 < f n - 9 / 10)).mp hk
  have hu : f (n + k) < 1 := by
    dsimp only [f]
    linarith [Int.lt_floor_add_one (t (n+k))]
  linarith [grow k]

private theorem oriented (sep : H2) {x : ℝ} (hx : Irrational x)
    (bound : ∀ n : ℕ, (11 : ℝ) ^ n * x - ⌊(11 : ℝ) ^ n * x⌋ ≤ 9 / 10)
    (a b c : ℤ) (ha : a ≠ 0) (unit : ¬ 11 ∣ a)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (pos : 0 ≤ 2 * (a : ℝ) * x + b) : False := by
  let D := b ^ 2 - 4 * a * c
  let w := 2 * (a : ℝ) * x + b
  have hw : w ^ 2 = D := by
    dsimp [w, D]
    push_cast
    linear_combination 4 * (a : ℝ) * root
  have hi : Irrational w := by
    have h := (hx.intCast_mul (show 2 * a ≠ 0 by exact mul_ne_zero (by decide) ha)).add_intCast b
    push_cast at h
    exact h
  have hn : ∀ u : ℤ, D ≠ u ^ 2 := by
    intro u h
    rw [h, Int.cast_pow] at hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with e | e
    · exact hi.ne_int u e
    · exact hi.ne_int (-u) (by simpa using e)
  have hd : 0 < D := by
    have h : (0 : ℝ) < D := by
      rw [← hw]
      exact sq_pos_of_ne_zero (by simpa using hi.ne_int 0)
    exact_mod_cast h
  obtain ⟨n, hl, avoid⟩ := sep a b D ha unit hd hn ⟨c, by dsimp [D]; ring⟩
  let y := (11 : ℝ) ^ n * x
  let m := 20 * a * ⌊y⌋ + (10 * b * 11 ^ n + 9 * a)
  have hm : 20 * a ∣ m - (10 * b * 11 ^ n + 9 * a) := ⟨⌊y⌋, by dsimp [m]; ring⟩
  let t := 10 * (11 : ℝ) ^ n * w
  have ht : t ^ 2 = 100 * (D : ℝ) * (11 ^ n) ^ 2 := by
    dsimp [t]
    rw [mul_pow, hw]
    ring
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) pos
  have hl' : 4 * (a : ℝ) ^ 2 < (D : ℝ) * (11 ^ n) ^ 2 := by exact_mod_cast hl
  have hlarge : 20 * |(a : ℝ)| < t := by
    apply (sq_lt_sq₀ (by positivity) ht0).mp
    rw [mul_pow, sq_abs, ht]
    linarith
  have err : |t - (m : ℝ)| ≤ 9 * |(a : ℝ)| := by
    have h : t - (m : ℝ) = (20 * (y - ⌊y⌋) - 9) * a := by
      dsimp [m, t, w, y]
      push_cast
      simp only [Int.fract]
      ring
    rw [h, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h' : y - ⌊y⌋ ≤ 9 / 10 := bound n
    exact abs_le.mpr ⟨by linarith [Int.floor_le y], by linarith⟩
  obtain ⟨lo, up⟩ := abs_le.mp err
  have L : (m - 9 * |a|) ^ 2 ≤ 100 * D * (11 ^ n) ^ 2 := by
    have h : ((m : ℝ) - 9 * |(a : ℝ)|) ^ 2 ≤ t ^ 2 := by
      apply (sq_le_sq₀ (by linarith [abs_nonneg (a : ℝ)]) ht0).mpr
      linarith
    rw [ht] at h
    exact_mod_cast h
  have U : 100 * D * (11 ^ n) ^ 2 ≤ (m + 9 * |a|) ^ 2 := by
    have h : t ^ 2 ≤ ((m : ℝ) + 9 * |(a : ℝ)|) ^ 2 := by
      apply (sq_le_sq₀ ht0 (by linarith)).mpr
      linarith
    rw [ht] at h
    exact_mod_cast h
  exact (avoid m hm).elim (not_lt.mpr L) (not_lt.mpr U)

/-- Scaling the argument by eleven discards the first digit and removes
one factor of eleven from the leading coefficient. -/
private theorem descend (h1 : H1) (h2 : H2) (a : ℤ) (ha : a ≠ 0) (b c : ℤ)
    (x : ℝ) (hx : Irrational x) (root : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (miss : ∀ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * x⌋ % 11 ≠ 10) : False := by
  by_cases h : 11 ∣ a
  · obtain ⟨d, hd⟩ := h
    have hd0 : d ≠ 0 := by intro e; rw [e, mul_zero] at hd; exact ha hd
    have hi : Irrational (11 * x) := by
      simpa using hx.intCast_mul (show (11 : ℤ) ≠ 0 by decide)
    have hr : (d : ℝ) * (11 * x) ^ 2 + b * (11 * x) + ↑(11 * c : ℤ) = 0 := by
      rw [hd] at root
      push_cast at root ⊢
      linear_combination 11 * root
    apply descend h1 h2 d hd0 b (11 * c) (11 * x) hi hr
    intro n
    rw [← mul_assoc, ← pow_succ]
    exact miss (n + 1)
  · have bound := h1 x miss
    rcases le_total 0 (2 * (a : ℝ) * x + b) with pos | neg
    · exact oriented h2 hx bound a b c ha h root pos
    · apply oriented h2 hx bound (-a) (-b) (-c) (neg_ne_zero.mpr ha) (by simpa using h)
      · push_cast
        linarith
      · push_cast
        linarith
termination_by a.natAbs
decreasing_by omega

theorem main : H1 → H2 → OMA.R_mo_173442_R1.H1 := by
  rintro h1 h2 x _ hx ⟨a, b, c, ha, root⟩
  by_contra! miss
  exact descend h1 h2 a ha b c x hx root miss

end OMA.R_mo_173442_R1_H1_R1
