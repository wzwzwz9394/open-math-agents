import OMAStatements.S_oeis_a174510
import Mathlib

open OMA.S_oeis_a174510 Filter Topology Real

noncomputable def c (r t : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c r t j * (r ^ (j + 1) * (1 - t * r ^ j) / (1 - r ^ (j + 1)))

noncomputable def f (r t v : ℝ) := ∑' j, c r t j * v ^ j

-- `f r t v = ∑ c j v^j` satisfies two contiguous relations (`B`). They give the complete quotients of the continued fraction
-- in closed form (ratios of values of f, main theorem), and `X` identifies x with the first one: both sides satisfy
-- E(t) E(r t) = 1 / (1 - t) and tend to 1 at t = 0. `J` is one step of the continued fraction algorithm.
theorem B (r t v : ℝ) (h : -0.27 < r ∧ r < 0) (g : |t| ≤ 0.4) (i : |v| ≤ 1) : |f r t v - 1| ≤ 3 / 4 ∧
    f r t v - t * f r t (r * v) = (1 - t) * f r (r * t) v ∧ f r t v - f r t (r * v) = r * v * (f r t (r * v) - t * f r t (r * (r * v))) := by
  have a : |r| < 0.27 := abs_lt.2 ⟨h.1, by linarith⟩
  have p j : 1 - r ^ (j + 1) > 0.9 := by
    obtain _ | j := j
    · simp; linarith
    · have := pow_le_pow_of_le_one (abs_nonneg r) (by linarith) (by simp : 2 ≤ j + 1 + 1)
      have := le_abs_self (r ^ (j + 1 + 1))
      rw [abs_pow] at this
      nlinarith [abs_nonneg r]
  have q t j (g : |t| ≤ 0.4) : |c r t j| ≤ (3 / 7) ^ j := by
    induction j with
    | zero => simp [c]
    | succ j i =>
      rw [c, abs_mul, pow_succ (3 / 7)]
      refine mul_le_mul i ?_ (abs_nonneg _) (by positivity)
      have := p j
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (a := 1 - r ^ (j + 1)) (by linarith), div_le_iff₀ (by linarith)]
      have : |1 - t * r ^ j| ≤ 1.4 := by
        have := pow_le_one₀ (n := j) (abs_nonneg r) (by linarith)
        have := abs_sub 1 (t * r ^ j)
        rw [abs_mul, abs_pow, abs_one] at this
        nlinarith [abs_nonneg t]
      have : |r| ^ (j + 1) ≤ 0.27 := (pow_le_of_le_one (abs_nonneg r) (by linarith) (by simp)).trans a.le
      nlinarith [abs_nonneg (1 - t * r ^ j)]
  have H t v j (g : |t| ≤ 0.4) (i : |v| ≤ 1) : ‖c r t j * v ^ j‖ ≤ (3 / 7) ^ j := by
    rw [norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul (q t j g) (pow_le_one₀ (abs_nonneg v) i) (by simp) (by positivity)).trans (by simp)
  have S t v (g : |t| ≤ 0.4) (i : |v| ≤ 1) := Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (H t v · g i)
  have l x y (h : |x| ≤ y) : |r * x| ≤ y := by rw [abs_mul]; nlinarith [abs_nonneg x]
  have k j : c r t j * (1 - t * r ^ j) = (1 - t) * c r (r * t) j := by
    induction j with
    | zero => simp [c]
    | succ j i =>
      rw [c, c]
      linear_combination r ^ (j + 1) * (1 - t * r ^ (j + 1)) / (1 - r ^ (j + 1)) * i
  have m v (i : |v| ≤ 1) : f r t v - t * f r t (r * v) = (1 - t) * f r (r * t) v := by
    rw [f, f, f, ← tsum_mul_left, ← tsum_mul_left, ← (S t v g i).tsum_sub ((S t (r * v) g (l v 1 i)).mul_left t)]
    congr! 2 with j
    linear_combination v ^ j * k j
  refine ⟨?_, m v i, ?_⟩
  · have := tsum_of_norm_bounded (f := fun j => c r t (j + 1) * v ^ (j + 1)) ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 7 : ℝ) < 1)).mul_left (3 / 7)) fun j => (H t v (j + 1) g i).trans (by rw [pow_succ'])
    rw [f, (S t v g i).tsum_eq_zero_add]
    norm_num [c] at *
    exact this
  · rw [m (r * v) (l v 1 i), f, f, f, ← tsum_mul_left, ← tsum_mul_left, ← (S t v g i).tsum_sub (S t (r * v) g (l v 1 i)), ((S t v g i).sub (S t (r * v) g (l v 1 i))).tsum_eq_zero_add]
    simp [c]
    congr! 2 with j
    have D := div_mul_cancel₀ (r ^ (j + 1) * (1 - t * r ^ j)) (by linarith [p j] : 1 - r ^ (j + 1) ≠ 0)
    linear_combination c r t j * v ^ (j + 1) * D + r ^ (j + 1) * v ^ (j + 1) * k j

theorem J (v u : ℝ) (b : ℤ) (h : v = b + u⁻¹) (g : 1 < u) : oeisTerm v 0 = some (b : ℝ) ∧ ∀ k, oeisTerm v (k + 1) = oeisTerm u k := by
  have a := inv_lt_one_of_one_lt₀ g
  have a' : 0 < u⁻¹ := by positivity
  have f : ⌊v⌋ = b := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have e : Int.fract v = u⁻¹ := by rw [Int.fract, f, h]; ring
  refine ⟨by simp [oeisTerm, f], fun k => ?_⟩
  obtain _ | k := k
  · simp [oeisTerm, GenContFract.partDens]
    exact ⟨_, GenContFract.of_s_head (by rw [e]; exact a'.ne'), by simp [e]⟩
  · simp [oeisTerm, GenContFract.partDens, GenContFract.of_s_succ, e]

theorem I (n : ℕ) : ∃ i j : ℤ, A080040 (2 * n + 1) = 2 ^ n * i ∧ A080040 (2 * n + 2) = 2 ^ (n + 1) * j ∧ 2 ≤ i ∧ 4 ≤ j := by
  induction n with
  | zero => exact ⟨2, 4, by simp [A080040]⟩
  | succ n h =>
    obtain ⟨i, j, a, b, c, d⟩ := h
    have e : A080040 (2 * n + 3) = 2 * A080040 (2 * n + 2) + 2 * A080040 (2 * n + 1) := rfl
    have f : A080040 (2 * n + 4) = 2 * A080040 (2 * n + 3) + 2 * A080040 (2 * n + 2) := rfl
    exact ⟨2 * j + i, 3 * j + i, by grind, by grind, by omega, by omega⟩

theorem X (r t : ℝ) (h : -0.27 < r ∧ r < 0) (g : |t| ≤ 0.4) : exp (∑' n : ℕ, t ^ (n + 1) / ((n + 1) * (1 + r ^ (n + 1)))) = (1 - t * f r t r / f r t 1)⁻¹ := by
  let l (t : ℝ) := ∑' n : ℕ, t ^ (n + 1) / ((n + 1) * (1 + r ^ (n + 1)))
  let D (t : ℝ) := exp (l t) * (1 - t * f r t r / f r t 1)
  have a : |r| < 0.27 := abs_lt.2 ⟨h.1, by linarith⟩
  have e (n : ℕ) : 0.7 < 1 + r ^ (n + 1) := by
    have := pow_le_of_le_one (abs_nonneg r) (by linarith) (by simp : n + 1 ≠ 0)
    have := neg_abs_le (r ^ (n + 1))
    rw [abs_pow] at this
    linarith
  have b t (g : |t| ≤ 0.4) (n : ℕ) : ‖t ^ (n + 1) / ((n + 1) * (1 + r ^ (n + 1)))‖ ≤ 2 * |t| * 0.4 ^ n := by
    have := e n
    rw [norm_div, norm_pow, norm_eq_abs, norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), pow_succ]
    have : 1 ≤ 2 * ((n + 1) * (1 + r ^ (n + 1))) := by nlinarith
    calc _ ≤ 0.4 ^ n * |t| * 1 := by rw [mul_one]; gcongr
      _ ≤ 0.4 ^ n * |t| * (2 * ((n + 1) * (1 + r ^ (n + 1)))) := by gcongr
      _ = _ := by ring
  have G := hasSum_geometric_of_lt_one (r := 0.4) (by norm_num) (by norm_num)
  have L t (g : |t| ≤ 0.4) : |r * t| ≤ 0.4 := by rw [abs_mul]; nlinarith [abs_nonneg t]
  have F t v (g : |t| ≤ 0.4) (i : |v| ≤ 1) := abs_le.1 (B r t v h g i).1
  have u t (g : |t| ≤ 0.4) : D t * D (r * t) = 1 := by
    have s := abs_le.1 g
    have o := hasSum_pow_div_log_of_abs_lt_one (x := t) (by linarith)
    have p : l t + l (r * t) = -log (1 - t) := by
      rw [← o.tsum_eq, ← (Summable.of_norm_bounded (G.summable.mul_left _) (b t g)).tsum_add (Summable.of_norm_bounded (G.summable.mul_left _) (b _ (L t g)))]
      congr! 2 with n
      have := e n
      field_simp
      ring
    have q := (B r t 1 h g (by simp)).2
    have q' := (B r t r h g (by linarith)).2.1
    have : f r t 1 ≠ 0 := by linarith [F t 1 g (by simp)]
    have : f r (r * t) 1 ≠ 0 := by linarith [F (r * t) 1 (L t g) (by simp)]
    have k : (1 - t * f r t r / f r t 1) * (1 - r * t * f r (r * t) r / f r (r * t) 1) = 1 - t := by
      simp at q
      have k : f r (r * t) 1 - r * t * f r (r * t) r = f r t 1 := by
        apply mul_left_cancel₀ (by linarith : 1 - t ≠ 0)
        linear_combination r * t * q' + t * q.2 - q.1
      generalize f r (r * t) 1 = x, f r (r * t) r = y at *
      field_simp
      linear_combination (x - r * t * y) * q.1 + (1 - t) * x * k
    have : exp (l t + l (r * t)) = (1 - t)⁻¹ := by rw [p, exp_neg, exp_log (by linarith)]
    rw [exp_add] at this
    grind
  have w (n : ℕ) : |(r * r) ^ n * t| ≤ 0.4 ∧ D ((r * r) ^ n * t) = D t := by
    induction n with
    | zero => simpa
    | succ n i =>
      have := u _ i.1
      have := u _ (L _ i.1)
      rw [show (r * r) ^ (n + 1) * t = r * (r * ((r * r) ^ n * t)) by ring]
      exact ⟨L _ (L _ i.1), by rw [← i.2]; grind⟩
  have T : Tendsto (fun n => (r * r) ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_self_nonneg r) (by nlinarith)).mul_const t
  have d : D t = 1 := by
    refine tendsto_nhds_unique (f := fun n => D ((r * r) ^ n * t)) (l := atTop) (by simp only [w]; exact tendsto_const_nhds) ?_
    have K : Tendsto (fun n => 10 * ‖(r * r) ^ n * t‖) atTop (𝓝 0) := by simpa using T.norm.const_mul 10
    have M := squeeze_zero_norm (f := fun n => l ((r * r) ^ n * t)) (fun n => (tsum_of_norm_bounded (G.mul_left _) (b _ (w n).1)).trans (by rw [norm_eq_abs]; linarith [abs_nonneg ((r * r) ^ n * t)])) K
    have N := squeeze_zero_norm (f := fun n => (r * r) ^ n * t * f r ((r * r) ^ n * t) r / f r ((r * r) ^ n * t) 1) (fun n => by
      have := F _ 1 (w n).1 (by simp)
      have := F _ r (w n).1 (by linarith)
      rw [norm_div, norm_mul, norm_of_nonneg (by linarith : 0 ≤ f r _ r), norm_of_nonneg (by linarith : 0 ≤ f r _ 1), div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg ((r * r) ^ n * t)]) K
    simpa using M.rexp.mul (N.const_sub 1)
  rw [eq_inv_of_mul_eq_one_left d]

theorem OMA.solution : type_of% @OMA.S_oeis_a174510.main := by
  obtain ⟨t, h, a, b⟩ : ∃ t : ℝ, 2 * t ^ 2 + 2 * t = 1 ∧ 0.365 < t ∧ t < 0.37 := by
    have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have := sqrt_nonneg 3
    exact ⟨(√3 - 1) / 2, by grind, by nlinarith, by nlinarith⟩
  obtain ⟨r, e⟩ : ∃ r, r = 2 * t - 1 := ⟨_, rfl⟩
  have hr : -0.27 < r ∧ r < 0 := by constructor <;> linarith
  have ht : |t| ≤ 0.4 := abs_le.2 ⟨by linarith, by linarith⟩
  have P n : A080040 n * t ^ n = 1 + r ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [A080040]
    | one => norm_num [A080040, e]
    | more n i j =>
      simp only [A080040, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have : r ^ 2 = 2 * t * r + 2 * t ^ 2 := by grind
      linear_combination 2 * t ^ 2 * i + 2 * t * j + h - r ^ n * this
  let F m := f r t (r ^ m)
  have B m := B r t (r ^ m) hr ht (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg r) (abs_le.2 ⟨by linarith, by linarith⟩))
  have F0 m : 0 < F m := by linarith [(abs_le.1 (B m).1).1]
  have F1 m : F m = (1 + r ^ (m + 1)) * F (m + 1) - r ^ (m + 1) * t * F (m + 2) := by
    have := (B m).2.2
    simp only [F, pow_succ']
    linear_combination this
  let z n := (-r) ^ n * t * F (2 * n + 1) / F (2 * n)
  have s : 0 < -r := by linarith
  have Z n : 0 < z n := by have := F0 (2 * n); have := F0 (2 * n + 1); positivity
  let w n := (1 - z n)⁻¹
  have H n : ∃ i j : ℤ, 2 < (z n)⁻¹ ∧ (z n)⁻¹ = i + (j - z (n + 1))⁻¹ ∧ A080040 (2 * n + 1) = 2 ^ n * i ∧ A080040 (2 * n + 2) = 2 ^ (n + 1) * j ∧ 4 ≤ j := by
    obtain ⟨i, j, p, q, k, l⟩ := I n
    refine ⟨i, j, ?_⟩
    have p' := P (2 * n + 1)
    have q' := P (2 * n + 2)
    rw [p] at p'
    rw [q] at q'
    have u : (-r) ^ n = 2 ^ n * t ^ (2 * n) := by rw [show -r = 2 * t ^ 2 by linarith, mul_pow, ← pow_mul]
    have o : r ^ (2 * n) = ((-r) ^ n) ^ 2 := by rw [pow_mul, ← neg_sq r, ← pow_mul, ← pow_mul, mul_comm]
    have f1 := F1 (2 * n)
    have f2 := F1 (2 * n + 1)
    have p1 : i * (-r) ^ n * t = 1 + r ^ (2 * n + 1) := by rw [← p', u]; push_cast; ring
    have q1 : j * (-r) ^ n * -r = 1 + r ^ (2 * n + 2) := by rw [← q', u, show -r = 2 * t ^ 2 by linarith]; push_cast; ring
    have b1 := F0 (2 * n + 1)
    have c1 := F0 (2 * n + 2)
    have e1 : j - z (n + 1) = F (2 * n + 1) / ((-r) ^ n * -r * F (2 * n + 2)) := by
      simp only [z, mul_add, mul_one, pow_succ]
      rw [eq_div_iff (by positivity)]
      field_simp
      linear_combination F (2 * n + 2) * q1 - f2 + r ^ 2 * t * F (2 * n + 3) * o
    have e2 : (z n)⁻¹ = i + (j - z (n + 1))⁻¹ := by
      rw [e1]
      simp only [z]
      field_simp
      linear_combination f1 - F (2 * n + 1) * p1 - r * t * F (2 * n + 2) * o
    refine ⟨?_, e2, p, q, l⟩
    have : 0 < (j - z (n + 1))⁻¹ := by rw [e1]; positivity
    have : (2 : ℝ) ≤ i := by exact_mod_cast k
    linarith
  have W n : oeisTerm (w n) 0 = some 1 ∧ oeisTerm (w n) 1 = some ((A080040 (2 * n + 1) : ℝ) / 2 ^ n - 1) ∧ oeisTerm (w n) 2 = some ((A080040 (2 * n + 2) : ℝ) / 2 ^ (n + 1) - 1) ∧ ∀ k, oeisTerm (w n) (k + 3) = oeisTerm (w (n + 1)) k := by
    obtain ⟨i, j, p, q, k, l, o⟩ := H n
    obtain ⟨_, _, p', _⟩ := H (n + 1)
    have c := Z n
    have c' := Z (n + 1)
    have d := (lt_inv_comm₀ (by simp) c).1 p
    have d' := (lt_inv_comm₀ (by simp) c').1 p'
    have o : (4 : ℝ) ≤ j := by exact_mod_cast o
    have x1 := J (w n) ((z n)⁻¹ - 1) 1 (by
      have : 1 - z n ≠ 0 := by linarith
      simp only [w]
      field_simp
      ring) (by linarith)
    have x2 := J ((z n)⁻¹ - 1) (j - z (n + 1)) (i - 1) (by rw [q]; push_cast; ring) (by linarith)
    have x3 := J (j - z (n + 1)) (w (n + 1)) (j - 1) (by simp [w]) ((one_lt_inv₀ (by linarith)).2 (by linarith))
    refine ⟨by simpa using x1.1, ?_, ?_, fun k => ?_⟩
    · rw [x1.2, x2.1, k]
      simp
    · rw [x1.2, x2.2, x3.1, l]
      simp
    · rw [x1.2, x2.2, x3.2]
  have V : x = w 0 := by
    have := X r t hr ht
    simp [w, z, F]
    rw [← this, x]
    congr! 3 with n
    have := P (n + 1)
    have : 0 < t ^ (n + 1) := by positivity
    rw [← P (n + 1)]
    push_cast
    field_simp
  have K n : ∀ k, oeisTerm x (3 * n + k) = oeisTerm (w n) k := by
    induction n with
    | zero => simp [V]
    | succ n i => intro k; rw [← (W n).2.2.2, ← i]; ring_nf
  intro n h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := W n
  simp only [← K] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩
