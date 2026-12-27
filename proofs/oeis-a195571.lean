import OMAStatements.S_oeis_a195571
import Mathlib

namespace OMA.S_oeis_a195571

private lemma s_sq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
private lemma s_gt : (5.09 : ℝ) < Real.sqrt 26 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma s_lt : Real.sqrt 26 < 5.1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma x0 : x 0 = (1 + Real.sqrt 26) / 5 := by
  have h : Real.sqrt (1 + (1 / 5 : ℝ) ^ 2) = Real.sqrt 26 / 5 := by
    rw [show (1 : ℝ) + (1 / 5) ^ 2 = (Real.sqrt 26 / 5) ^ 2 by simp only [div_pow, s_sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  simp only [x, h]; ring

private lemma fx0 : ⌊x 0⌋ = 1 := by
  rw [Int.floor_eq_iff, x0]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

private lemma x1 : x 1 = (Real.sqrt 26 + 4) / 2 := by
  have h : x 0 - ⌊x 0⌋ = (Real.sqrt 26 - 4) / 5 := by rw [fx0, x0]; push_cast; ring
  show 1 / (x 0 - ⌊x 0⌋) = _
  rw [h, div_div_eq_mul_div, one_mul, div_eq_div_iff (by linarith [s_gt]) (by norm_num)]
  nlinarith [s_sq]

private lemma fx1 : ⌊x 1⌋ = 4 := by
  rw [Int.floor_eq_iff, x1]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

private lemma x2 : x 2 = (Real.sqrt 26 + 4) / 5 := by
  have h : x 1 - ⌊x 1⌋ = (Real.sqrt 26 - 4) / 2 := by rw [fx1, x1]; push_cast; ring
  show 1 / (x 1 - ⌊x 1⌋) = _
  rw [h, div_div_eq_mul_div, one_mul, div_eq_div_iff (by linarith [s_gt]) (by norm_num)]
  nlinarith [s_sq]

private lemma fx2 : ⌊x 2⌋ = 1 := by
  rw [Int.floor_eq_iff, x2]; constructor <;> push_cast <;> linarith [s_gt, s_lt]

private lemma x3 : x 3 = x 0 := by
  have h : x 2 - ⌊x 2⌋ = (Real.sqrt 26 - 1) / 5 := by rw [fx2, x2]; push_cast; ring
  show 1 / (x 2 - ⌊x 2⌋) = _
  rw [h, x0, div_div_eq_mul_div, one_mul, div_eq_div_iff (by linarith [s_gt]) (by norm_num)]
  nlinarith [s_sq]

private lemma x_per : ∀ k, x (k + 3) = x k
  | 0 => x3
  | k + 1 => by show 1 / (x (k + 3) - ⌊x (k + 3)⌋) = 1 / (x k - ⌊x k⌋); rw [x_per k]

private lemma dm (k : ℕ) : d k = if k % 3 = 1 then 4 else 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k; exact fx0; exact fx1; exact fx2
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have : d (j + 3) = d j := by unfold d; rw [x_per]
      rw [this, ih j (by omega)]; simp

private lemma step_d (u : ℕ → ℤ) (hu : ∀ k, u (k + 2) = d (k + 2) * u (k + 1) + u k) (n : ℕ) :
    u (n + 2) = (if (n + 2) % 3 = 1 then 4 else 1) * u (n + 1) + u n := by rw [hu, dm]

private lemma r6 (u : ℕ → ℤ) (hu : ∀ k, u (k + 2) = d (k + 2) * u (k + 1) + u k) (k : ℕ) :
    u (k + 6) = 10 * u (k + 3) + u k := by
  have hd (n : ℕ) : u (n + 2) = (if (n + 2) % 3 = 1 then 4 else 1) * u (n + 1) + u n :=
    step_d u hu n
  have h5 := hd (k + 4); have h4 := hd (k + 3); have h3 := hd (k + 2)
  have h2 := hd (k + 1); have h1 := hd k
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with r | r | r
  · simp [r, Nat.add_mod] at h1 h2 h3 h4 h5; linarith
  · simp [r, Nat.add_mod] at h1 h2 h3 h4 h5; linarith
  · simp [r, Nat.add_mod] at h1 h2 h3 h4 h5; linarith

private lemma step3 (u : ℕ → ℤ) (hu : ∀ k, u (k + 2) = d (k + 2) * u (k + 1) + u k) (m : ℕ) :
    u (3 * m + 2) = u (3 * m + 1) + u (3 * m) ∧
    u (3 * m + 3) = u (3 * m + 2) + u (3 * m + 1) ∧
    u (3 * m + 4) = 4 * u (3 * m + 3) + u (3 * m + 2) ∧
    u (3 * m + 5) = u (3 * m + 4) + u (3 * m + 3) := by
  have hd := step_d u hu
  exact ⟨by simpa [show (3 * m + 2) % 3 = 2 by omega] using hd (3 * m),
    by simpa [show (3 * m + 3) % 3 = 0 by omega] using hd (3 * m + 1),
    by simpa [show (3 * m + 4) % 3 = 1 by omega] using hd (3 * m + 2),
    by simpa [show (3 * m + 5) % 3 = 2 by omega] using hd (3 * m + 3)⟩

private lemma det : ∀ k, p (k + 1) * q k - p k * q (k + 1) = (-1) ^ k
  | 0 => by simp [p, q, d, fx0, fx1]
  | k + 1 => by
    change (d (k + 2) * p (k + 1) + p k) * q (k + 1) -
      p (k + 1) * (d (k + 2) * q (k + 1) + q k) = (-1) ^ (k + 1)
    rw [pow_succ]; linear_combination (-1 : ℤ) * det k

private lemma pos : ∀ k, 0 < p k ∧ 0 < q k ∧ 0 < p (k + 1) ∧ 0 < q (k + 1)
  | 0 => by simp [p, q, d, fx0, fx1]
  | k + 1 => by
    have ⟨_, _, h3, h4⟩ := pos k
    have hd : 0 < d (k + 2) := by rw [dm]; split_ifs <;> norm_num
    exact ⟨h3, h4, by change 0 < d (k + 2) * p (k + 1) + p k; nlinarith [pos k],
      by change 0 < d (k + 2) * q (k + 1) + q k; nlinarith [pos k]⟩

private lemma par3 (m : ℕ) :
    p (3 * m) % 2 = 1 ∧ q (3 * m) % 2 = 1 ∧
    (p (3 * m + 1) + q (3 * m + 1)) % 2 = 1 ∧ (p (3 * m + 2) + q (3 * m + 2)) % 2 = 1 := by
  induction m with
  | zero => simp [p, q, d, fx0, fx1, fx2]
  | succ m ih =>
    have := step3 p (fun _ => rfl) m
    have := step3 q (fun _ => rfl) m
    have e0 : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [e0, show 3 * m + 3 + 1 = 3 * m + 4 by omega, show 3 * m + 3 + 2 = 3 * m + 5 by omega]
    omega

private lemma a_val (k : ℕ) : (a (k + 1) : ℤ) = (if k % 3 = 0 then 1 else 2) * (p k * q k) := by
  set P := p k; set Q := q k
  have hc : IsCoprime P Q := ⟨-(q (k + 1)) * (-1) ^ k, p (k + 1) * (-1) ^ k, by
    have hsq : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℤ) ^ k) * det k + hsq⟩
  have hP := (pos k).1; have hQ := (pos k).2.1
  have hP2 : IsCoprime (P ^ 2 - Q ^ 2) P := by
    simpa [show -(Q ^ 2) + P * P = P ^ 2 - Q ^ 2 by ring] using
      (hc.symm.pow_left (m := 2)).neg_left.add_mul_left_left P
  have hQ2 : IsCoprime (P ^ 2 - Q ^ 2) Q := by
    have h := (hc.pow_left (m := 2)).add_mul_left_left (-Q)
    rwa [show P ^ 2 + Q * -Q = P ^ 2 - Q ^ 2 by ring] at h
  have hpar := par3 (k / 3)
  rw [show a (k + 1) = (((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ))).den by simp [a, P, Q]]
  by_cases h3 : k % 3 = 0
  · have hp : P % 2 = 1 := by change p k % 2 = 1; rw [show k = 3 * (k / 3) by omega]; exact hpar.1
    have hq : Q % 2 = 1 := by change q k % 2 = 1; rw [show k = 3 * (k / 3) by omega]; exact hpar.2.1
    have h2dvd : (2 : ℤ) ∣ P ^ 2 - Q ^ 2 := by
      have : P ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hp]; norm_num
      have : Q ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hq]; norm_num
      omega
    obtain ⟨U, hU⟩ := h2dvd
    have hUc : IsCoprime U (P * Q) :=
      (by rwa [hU] at hP2 : IsCoprime (2 * U) P).of_mul_left_right.mul_right
        (by rwa [hU] at hQ2 : IsCoprime (2 * U) Q).of_mul_left_right
    have hv : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) = (U : ℚ) / (P * Q : ℤ) := by
      have : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
      have : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
      rw [show (P : ℚ) ^ 2 - (Q : ℚ) ^ 2 = 2 * U by exact_mod_cast hU]; push_cast; field_simp
    rw [if_pos h3, one_mul, hv,
      Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp hUc)]
  · have hodd : (P + Q) % 2 = 1 := by
      change (p k + q k) % 2 = 1
      rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with r | r
      · rw [show k = 3 * (k / 3) + 1 by omega]; exact hpar.2.2.1
      · rw [show k = 3 * (k / 3) + 2 by omega]; exact hpar.2.2.2
    have hmod : (P ^ 2 - Q ^ 2) % 2 = 1 := by
      rw [show P ^ 2 - Q ^ 2 = (P + Q) * (P - Q) by ring, Int.mul_emod, hodd,
        show (P - Q) % 2 = 1 by omega]; norm_num
    have h2 : IsCoprime (P ^ 2 - Q ^ 2) 2 := ⟨1, -((P ^ 2 - Q ^ 2) / 2), by omega⟩
    have hv : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) =
        (P ^ 2 - Q ^ 2 : ℤ) / (2 * P * Q : ℤ) := by push_cast; rfl
    rw [if_neg h3, hv,
      Rat.den_div_eq_of_coprime (by positivity)
        (Int.isCoprime_iff_gcd_eq_one.mp ((h2.mul_right hP2).mul_right hQ2))]; ring

end OMA.S_oeis_a195571

theorem OMA.solution : type_of% @OMA.S_oeis_a195571.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  have h := OMA.S_oeis_a195571.a_val
  rw [show j + 10 = (j + 9) + 1 by omega, show j + 9 + 1 - 3 = (j + 6) + 1 by omega,
    show j + 9 + 1 - 6 = (j + 3) + 1 by omega, show j + 9 + 1 - 9 = j + 1 by omega,
    h, h, h, h, show (j + 9) % 3 = j % 3 by omega, show (j + 6) % 3 = j % 3 by omega,
    show (j + 3) % 3 = j % 3 by omega]
  have hp1 := OMA.S_oeis_a195571.r6 OMA.S_oeis_a195571.p (fun _ => rfl) (j + 3)
  have hp2 := OMA.S_oeis_a195571.r6 OMA.S_oeis_a195571.p (fun _ => rfl) j
  have hq1 := OMA.S_oeis_a195571.r6 OMA.S_oeis_a195571.q (fun _ => rfl) (j + 3)
  have hq2 := OMA.S_oeis_a195571.r6 OMA.S_oeis_a195571.q (fun _ => rfl) j
  rw [show j + 3 + 6 = j + 9 by omega, show j + 3 + 3 = j + 6 by omega] at hp1 hq1
  rw [hp1, hp2, hq1, hq2]; split_ifs <;> ring
