import OMAReductions.R_oeis_a301587_R1

/-! Chebyshev-character lower bound for primes `p ≡ 3 (mod 4)` in `(X, 2 * X]`.
Adapted from the mod-12 character combination to prove `c * X / Real.log X ≤ #S`. -/

namespace M301587

open Finset
open ArithmeticFunction (vonMangoldt)

private def tab (c : Fin 4) (r : ℕ) : ℤ :=
  (([[1,1,1,1,1,1,1,1,1,1,1,1], [0,1,0,0,0,1,0,-1,0,0,0,-1], [0,1,0,0,0,-1,0,1,0,0,0,-1],
    [0,1,0,0,0,-1,0,-1,0,0,0,1]] : List (List ℤ)).getD c.val []).getD r 0

private def ps (c : Fin 4) (r : ℕ) : ℤ :=
  (([[0,1,2,3,4,5,6,7,8,9,10,11], [0,1,1,1,1,2,2,1,1,1,1,0], [0,1,1,1,1,0,0,1,1,1,1,0],
    [0,1,1,1,1,0,0,-1,-1,-1,-1,0]] : List (List ℤ)).getD c.val []).getD r 0

private def tot (c : Fin 4) : ℤ := if c = 0 then 12 else 0

private def Xchar (c : Fin 4) (n : ℕ) : ℤ := tab c (n % 12)

private def sx (c : Fin 4) (m : ℕ) : ℤ := ((m / 12 : ℕ) : ℤ) * tot c + ps c (m % 12)

private lemma tab_mul : ∀ c : Fin 4, ∀ x < 12, ∀ y < 12,
    tab c ((x * y) % 12) = tab c x * tab c y := by
  decide +kernel

private lemma ps_succ : ∀ c : Fin 4, ∀ r < 12,
    ps c ((r + 1) % 12) + (if r = 11 then tot c else 0) = ps c r + tab c ((r + 1) % 12) := by
  decide +kernel

private lemma ps_abs : ∀ c : Fin 4, c ≠ 0 → ∀ r < 12, |ps c r| ≤ 2 := by decide +kernel

private lemma Xchar_mul (c : Fin 4) (a b : ℕ) : Xchar c (a * b) = Xchar c a * Xchar c b := by
  unfold Xchar
  rw [Nat.mul_mod]
  exact tab_mul c _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

private lemma sx_zero (c : Fin 4) : sx c 0 = 0 := by
  revert c; decide

private lemma sx_succ (c : Fin 4) (m : ℕ) : sx c (m + 1) = sx c m + Xchar c (m + 1) := by
  unfold sx Xchar
  have h1 : (m + 1) % 12 = (m % 12 + 1) % 12 := by omega
  have h2 : (m + 1) / 12 = m / 12 + (if m % 12 = 11 then 1 else 0) := by split_ifs <;> omega
  have key := ps_succ c (m % 12) (Nat.mod_lt _ (by norm_num))
  rw [h1, h2]
  split_ifs at key ⊢ with h
  · push_cast; linarith
  · push_cast; linarith

private lemma sx_eq (c : Fin 4) (m : ℕ) : ∑ j ∈ Ioc 0 m, Xchar c j = sx c m := by
  induction m with
  | zero => simp [sx_zero]
  | succ m ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, sx_succ]

private abbrev Coef := List (Fin 4 × ℕ × ℤ)

private def W (cs : Coef) (d n : ℕ) : ℤ :=
  (cs.map fun e => e.2.2 * (Xchar e.1 d * sx e.1 (n / e.2.1))).sum

private def cs : Coef :=
  [(0,1,1),(0,2,-2),(0,3,-1),(0,4,1),(0,5,-1),(0,6,1),(0,10,-1),(0,20,2),(0,30,2),(0,60,3),
   (1,1,-1),(1,2,1),(1,5,1),(1,6,-1),(1,15,-1),(1,20,1),(1,60,1),
   (2,1,-1),(2,2,1),(2,5,-1),(2,6,1),(2,20,-1),(2,30,1),
   (3,1,1),(3,2,-1),(3,5,1),(3,6,1),(3,10,-2),(3,20,1),(3,30,1),(3,60,-1)]

private lemma cs_dvd : ∀ e ∈ cs, e.2.1 ∣ 60 := by decide

private def corr (b : ℕ) : ℤ :=
  (cs.map fun e => e.2.2 * (Xchar e.1 b * (((60 / e.2.1 : ℕ) : ℤ) * tot e.1))).sum

private lemma corr_zero : ∀ b < 12, corr b = 0 := by decide +kernel

private def sx1 (m : ℕ) : ℤ := match m % 12 with
  | 0 | 11 => 0 | 5 | 6 => 2 | _ => 1

private def sx2 (m : ℕ) : ℤ := match m % 12 with
  | 0 | 5 | 6 | 11 => 0 | _ => 1

private def sx3 (m : ℕ) : ℤ := match m % 12 with
  | 1 | 2 | 3 | 4 => 1 | 7 | 8 | 9 | 10 => -1 | _ => 0

private lemma sx0_eq (m : ℕ) : sx 0 m = (m : ℤ) := by
  unfold sx
  rw [show tot 0 = 12 by decide]
  have hp : ∀ r < 12, ps 0 r = (r : ℤ) := by decide
  rw [hp _ (Nat.mod_lt m (by norm_num))]
  have h : (m / 12) * 12 + m % 12 = m := by
    have := Nat.div_add_mod m 12
    omega
  exact_mod_cast h

private lemma sx1_eq (m : ℕ) : sx 1 m = sx1 m := by
  unfold sx sx1
  rw [show tot 1 = 0 by decide, mul_zero, zero_add]
  have hp : ∀ r < 12, ps 1 r = match r with | 0 | 11 => 0 | 5 | 6 => 2 | _ => 1 := by decide
  exact hp _ (Nat.mod_lt m (by norm_num))

private lemma sx2_eq (m : ℕ) : sx 2 m = sx2 m := by
  unfold sx sx2
  rw [show tot 2 = 0 by decide, mul_zero, zero_add]
  have hp : ∀ r < 12, ps 2 r = match r with | 0 | 5 | 6 | 11 => 0 | _ => 1 := by decide
  exact hp _ (Nat.mod_lt m (by norm_num))

private lemma sx3_eq (m : ℕ) : sx 3 m = sx3 m := by
  unfold sx sx3
  rw [show tot 3 = 0 by decide, mul_zero, zero_add]
  have hp : ∀ r < 12, ps 3 r = match r with | 1 | 2 | 3 | 4 => 1 | 7 | 8 | 9 | 10 => -1 | _ => 0 := by
    decide
  exact hp _ (Nat.mod_lt m (by norm_num))

private def W0 (r : ℕ) : ℤ :=
  (r : ℤ) - 2 * (r / 2 : ℕ) - (r / 3 : ℕ) + (r / 4 : ℕ) - (r / 5 : ℕ) + (r / 6 : ℕ)
    - (r / 10 : ℕ) + 2 * (r / 20 : ℕ) + 2 * (r / 30 : ℕ) + 3 * (r / 60 : ℕ)

private def W1 (r : ℕ) : ℤ :=
  -sx1 r + sx1 (r / 2) + sx1 (r / 5) - sx1 (r / 6) - sx1 (r / 15) + sx1 (r / 20) + sx1 (r / 60)

private def W2 (r : ℕ) : ℤ :=
  -sx2 r + sx2 (r / 2) - sx2 (r / 5) + sx2 (r / 6) - sx2 (r / 20) + sx2 (r / 30)

private def W3 (r : ℕ) : ℤ :=
  sx3 r - sx3 (r / 2) + sx3 (r / 5) + sx3 (r / 6) - 2 * sx3 (r / 10)
    + sx3 (r / 20) + sx3 (r / 30) - sx3 (r / 60)

private lemma W_eq (b r : ℕ) :
    W cs b r = W0 r + Xchar 1 b * W1 r + Xchar 2 b * W2 r + Xchar 3 b * W3 r := by
  have hx0 : Xchar 0 b = 1 := by
    unfold Xchar
    exact (by decide : ∀ k < 12, tab 0 k = 1) _ (Nat.mod_lt b (by norm_num))
  unfold W cs W0 W1 W2 W3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.div_one, hx0, sx0_eq, sx1_eq, sx2_eq, sx3_eq]
  ring

private lemma W_fast_le : ∀ r < 720,
    W0 r ≤ 5 ∧
    W0 r + W1 r + W2 r + W3 r ≤ 5 ∧
    W0 r + W1 r - W2 r - W3 r ≤ 5 ∧
    W0 r - W1 r + W2 r - W3 r ≤ 5 ∧
    W0 r - W1 r - W2 r + W3 r ≤ 5 := by
  decide +kernel

private lemma Xchar_cases : ∀ b < 12,
    (Xchar 1 b = 0 ∧ Xchar 2 b = 0 ∧ Xchar 3 b = 0) ∨
    (Xchar 1 b = 1 ∧ Xchar 2 b = 1 ∧ Xchar 3 b = 1) ∨
    (Xchar 1 b = 1 ∧ Xchar 2 b = -1 ∧ Xchar 3 b = -1) ∨
    (Xchar 1 b = -1 ∧ Xchar 2 b = 1 ∧ Xchar 3 b = -1) ∨
    (Xchar 1 b = -1 ∧ Xchar 2 b = -1 ∧ Xchar 3 b = 1) := by
  decide +kernel

private lemma W_le_all : ∀ b < 12, ∀ r < 720, W cs b r ≤ 5 := by
  intro b hb r hr
  rw [W_eq]
  have hw := W_fast_le r hr
  rcases Xchar_cases b hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h1, h2, h3] <;> linarith

private lemma W_fast_small : ∀ n < 51, 0 < n →
    (W0 n + W1 n + W2 n + W3 n ≤ 0 ∧
     W0 n + W1 n - W2 n - W3 n ≤ 0 ∧
     W0 n - W1 n + W2 n - W3 n ≤ 0 ∧
     W0 n - W1 n - W2 n + W3 n ≤ if n = 1 then 4 else 0) := by
  decide +kernel

private lemma W_small_all : ∀ n < 51, 0 < n →
    (W cs 1 n ≤ 0 ∧ W cs 5 n ≤ 0 ∧ W cs 7 n ≤ 0 ∧ W cs 11 n ≤ if n = 1 then 4 else 0) := by
  intro n hn hn0
  have hw := W_fast_small n hn hn0
  have hx1 : Xchar 1 1 = 1 ∧ Xchar 2 1 = 1 ∧ Xchar 3 1 = 1 := by decide
  have hx5 : Xchar 1 5 = 1 ∧ Xchar 2 5 = -1 ∧ Xchar 3 5 = -1 := by decide
  have hx7 : Xchar 1 7 = -1 ∧ Xchar 2 7 = 1 ∧ Xchar 3 7 = -1 := by decide
  have hx11 : Xchar 1 11 = -1 ∧ Xchar 2 11 = -1 ∧ Xchar 3 11 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W_eq, hx1.1, hx1.2.1, hx1.2.2]; linarith [hw.1]
  · rw [W_eq, hx5.1, hx5.2.1, hx5.2.2]; linarith [hw.2.1]
  · rw [W_eq, hx7.1, hx7.2.1, hx7.2.2]; linarith [hw.2.2.1]
  · rw [W_eq, hx11.1, hx11.2.1, hx11.2.2]; linarith [hw.2.2.2]

private lemma sum_mul_log (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, g n * Real.log n
      = ∑ d ∈ Ioc 0 M, vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), g (d * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le M), ih]
    have h1 : ∑ d ∈ Ioc 0 (M + 1), vonMangoldt d * ∑ j ∈ Ioc 0 ((M + 1) / d), g (d * j)
        = ∑ d ∈ Ioc 0 (M + 1), (vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), g (d * j)
            + (if d ∣ M + 1 then vonMangoldt d else 0) * g (M + 1)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Nat.succ_div]
      split_ifs with h
      · rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
        have e : d * (M / d + 1) = M + 1 := by
          have h2 := Nat.mul_div_cancel' h
          rw [Nat.succ_div, if_pos h] at h2
          exact h2
        rw [e]
        ring
      · simp
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
      Finset.sum_Ioc_succ_top (Nat.zero_le M), Nat.div_eq_of_lt (Nat.lt_succ_self M)]
    have h3 : ∑ d ∈ Ioc 0 (M + 1) with d ∣ M + 1, vonMangoldt d = Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← ArithmeticFunction.vonMangoldt_sum]
      rfl
    rw [h3]
    simp
    ring

private noncomputable def F (c : Fin 4) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 M, (Xchar c n : ℝ) * Real.log n

private lemma F_eq (c : Fin 4) {M N : ℕ} (h : M ≤ N) :
    F c M = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((Xchar c d * sx c (M / d) : ℤ) : ℝ) := by
  unfold F
  rw [sum_mul_log]
  have h1 : ∀ d ∈ Ioc 0 M, vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), ((Xchar c (d * j) : ℤ) : ℝ)
      = vonMangoldt d * ((Xchar c d * sx c (M / d) : ℤ) : ℝ) := by
    intro d _
    congr 1
    rw [← sx_eq, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl (fun j _ => by rw [Xchar_mul]; push_cast; ring)
  rw [Finset.sum_congr rfl h1]
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right h)
  intro d hd hnd
  have hlt : M < d := by
    simp only [Finset.mem_Ioc] at hd hnd
    omega
  simp [Nat.div_eq_of_lt hlt, sx_zero]

private noncomputable def LHS (cs : Coef) (N : ℕ) : ℝ :=
  (cs.map fun e => (e.2.2 : ℝ) * F e.1 (N / e.2.1)).sum

private lemma LHS_eq (cs : Coef) (N : ℕ) :
    LHS cs N = ∑ d ∈ Ioc 0 N, vonMangoldt d * (W cs d (N / d) : ℝ) := by
  induction cs with
  | nil => simp [LHS, W]
  | cons e cs ih =>
    have e1 : LHS (e :: cs) N = (e.2.2 : ℝ) * F e.1 (N / e.2.1) + LHS cs N := by simp [LHS]
    have e2 : ∀ d n, W (e :: cs) d n = e.2.2 * (Xchar e.1 d * sx e.1 (n / e.2.1)) + W cs d n := by
      intro d n; simp [W]
    rw [e1, ih, F_eq e.1 (Nat.div_le_self N e.2.1), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [e2, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm e.2.1 d]
    push_cast
    ring

private lemma W_mod12 (cs : Coef) (d n : ℕ) : W cs d n = W cs (d % 12) n := by
  unfold W Xchar
  simp

private lemma sx_add (c : Fin 4) (m q : ℕ) : sx c (m + 12 * q) = sx c m + q * tot c := by
  unfold sx
  rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  push_cast
  ring

private lemma W_add (cs : Coef) (h : ∀ e ∈ cs, e.2.1 ∣ 60) (d n : ℕ) :
    W cs d (n + 720) = W cs d n
      + (cs.map fun e => e.2.2 * (Xchar e.1 d * (((60 / e.2.1 : ℕ) : ℤ) * tot e.1))).sum := by
  induction cs with
  | nil => simp [W]
  | cons e cs ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨m, hm⟩ := h e List.mem_cons_self
    have hk : 0 < e.2.1 := by
      rcases Nat.eq_zero_or_pos e.2.1 with h0 | h0
      · rw [h0] at hm; omega
      · exact h0
    have e1 : (n + 720) / e.2.1 = n / e.2.1 + 12 * m := by
      rw [show 720 = e.2.1 * (12 * m) by
        rw [show e.2.1 * (12 * m) = 12 * (e.2.1 * m) by ring, ← hm], Nat.add_mul_div_left _ _ hk]
    have e2 : 60 / e.2.1 = m := by rw [hm, Nat.mul_div_cancel_left _ hk]
    unfold W at ih' ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih', e1, sx_add, e2]
    ring

private lemma W_period (d n : ℕ) : W cs d (n + 720) = W cs d n := by
  rw [W_mod12 cs d (n + 720), W_mod12 cs d n, W_add cs cs_dvd]
  have h := corr_zero (d % 12) (Nat.mod_lt _ (by norm_num))
  unfold corr at h
  rw [h, add_zero]

private lemma W_le (d n : ℕ) : W cs d n ≤ 5 := by
  have h : ∀ q r : ℕ, W cs d (r + 720 * q) = W cs d r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, W_period, ih]
  rw [← Nat.mod_add_div n 720, h, W_mod12]
  exact W_le_all _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

private lemma prime_mod12 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

private lemma upper_sum {X : ℕ} (hX : 128 ≤ X) :
    LHS cs (2 * X) ≤ 5 * (Chebyshev.psi ((2 * X : ℕ) : ℝ) - Chebyshev.theta ((2 * X : ℕ) : ℝ))
      + 5 * Chebyshev.theta (((2 * X) / 51 : ℕ) : ℝ)
      + 4 * Real.log ((2 * X : ℕ) : ℝ) *
          ((((Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 12 = 11)).card : ℝ)) := by
  classical
  let N := 2 * X
  let S := (Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 12 = 11)
  have hN : 255 ≤ N := by omega
  change LHS cs N ≤ 5 * (Chebyshev.psi N - Chebyshev.theta N)
    + 5 * Chebyshev.theta ((N / 51 : ℕ) : ℝ)
    + 4 * Real.log (N : ℝ) * (S.card : ℝ)
  rw [LHS_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta, Nat.floor_natCast,
    Nat.floor_natCast, Finset.mul_sum, Finset.mul_sum]
  nth_rw 1 [Finset.sum_filter]
  have hsub : ∑ p ∈ Ioc 0 (N / 51) with p.Prime, 5 * Real.log (p : ℝ)
      = ∑ p ∈ Ioc 0 N, if p.Prime ∧ p ≤ N / 51 then 5 * Real.log (p : ℝ) else 0 := by
    rw [← Finset.sum_filter (p := fun p => p.Prime ∧ p ≤ N / 51)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have := Nat.div_le_self N 51
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3, h2⟩
    · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
  have hS_sum : 4 * Real.log (N : ℝ) * (S.card : ℝ)
      = ∑ d ∈ Ioc 0 N, if d ∈ S then 4 * Real.log (N : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    refine congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, S]
    constructor
    · intro h
      exact ⟨⟨by omega, h.1.2⟩, h⟩
    · rintro ⟨_, h⟩; exact h
  rw [hsub, hS_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
  have hW : (W cs d (N / d) : ℝ) ≤ 5 := by exact_mod_cast W_le d (N / d)
  have hL : 0 ≤ vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hp : d.Prime
  · rw [if_neg (not_not.mpr hp), ArithmeticFunction.vonMangoldt_apply_prime hp, zero_add]
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
    by_cases hle : d ≤ N / 51
    · have hdS : d ∉ S := by
        intro hmem
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1
        omega
      rw [if_pos ⟨hp, hle⟩, if_neg hdS, add_zero]
      calc Real.log (d : ℝ) * (W cs d (N / d) : ℝ)
          ≤ Real.log (d : ℝ) * 5 := mul_le_mul_of_nonneg_left hW hlog
        _ = 5 * Real.log (d : ℝ) := mul_comm _ _
    · rw [if_neg (fun h => hle h.2), zero_add]
      have h51 : N / d < 51 := by
        rw [Nat.div_lt_iff_lt_mul hd0]
        have hlt := Nat.lt_mul_div_succ N (show 0 < 51 by norm_num)
        have hle' := Nat.mul_le_mul_left 51 (show N / 51 + 1 ≤ d by omega)
        linarith
      have h1 : 0 < N / d := Nat.div_pos hdN hd0
      have h5 : 5 ≤ d := by
        by_contra hlt
        have := Nat.lt_mul_div_succ N (show 0 < 51 by norm_num)
        omega
      have hs := W_small_all (N / d) h51 h1
      by_cases hdS : d ∈ S
      · rw [if_pos hdS]
        have hmod : d % 12 = 11 := (Finset.mem_filter.mp hdS).2.2
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hdS).1
        have hdiv1 : N / d = 1 := by
          have a1 := Nat.div_mul_le_self N d
          have a2 := Nat.lt_mul_div_succ N hd0
          have : 0 < N / d := h1
          have : N / d < 2 := by
            by_contra! hge
            have := Nat.mul_le_mul_right d hge
            omega
          omega
        have hW4 : W cs d (N / d) ≤ 4 := by
          rw [W_mod12, hmod, hdiv1]
          have hs4 := hs.2.2.2
          rw [hdiv1] at hs4
          simpa using hs4
        have hW4' : (W cs d (N / d) : ℝ) ≤ 4 := by exact_mod_cast hW4
        have hlogd : Real.log (d : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast hd0) (by exact_mod_cast hdN)
        calc Real.log (d : ℝ) * (W cs d (N / d) : ℝ)
            ≤ Real.log (d : ℝ) * 4 := mul_le_mul_of_nonneg_left hW4' hlog
          _ ≤ Real.log (N : ℝ) * 4 := mul_le_mul_of_nonneg_right hlogd (by norm_num)
          _ = 4 * Real.log (N : ℝ) := mul_comm _ _
      · rw [if_neg hdS]
        have hW0 : W cs d (N / d) ≤ 0 := by
          rw [W_mod12]
          rcases prime_mod12 hp h5 with h | h | h | h
          · rw [h]; exact hs.1
          · rw [h]; exact hs.2.1
          · rw [h]; exact hs.2.2.1
          · rw [h]
            have hne1 : N / d ≠ 1 := by
              intro h1eq
              have a1 := Nat.div_mul_le_self N d
              have a2 := Nat.lt_mul_div_succ N hd0
              rw [h1eq] at a1 a2
              exact hdS (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp, h⟩)
            have := hs.2.2.2
            rwa [if_neg hne1] at this
        have hW0' : (W cs d (N / d) : ℝ) ≤ 0 := by exact_mod_cast hW0
        exact mul_nonpos_of_nonneg_of_nonpos hlog hW0'
  · have hdS : d ∉ S := fun hmem => hp (Finset.mem_filter.mp hmem).2.1
    rw [if_pos hp, if_neg (fun h => hp h.1), if_neg hdS, add_zero, add_zero]
    calc vonMangoldt d * (W cs d (N / d) : ℝ)
        ≤ vonMangoldt d * 5 := mul_le_mul_of_nonneg_left hW hL
      _ = 5 * vonMangoldt d := mul_comm _ _

private lemma stirling_formula {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) = n * Real.log n - n + (1/2) * (Real.log 2 + Real.log n)
      + Real.log (Stirling.stirlingSeq n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num) hn'] at h
  linarith

private lemma sigma_lower {n : ℕ} (hn : n ≠ 0) :
    (1/2) * Real.log 3 ≤ Real.log (Stirling.stirlingSeq n) := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hn
  have h1 : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
    Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) h
  rw [Real.log_sqrt Real.pi_pos.le] at h1
  have h2 : Real.log 3 ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) Real.pi_gt_three.le
  linarith

private lemma sigma_upper {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) ≤ 1 - (1/2) * Real.log 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq (0+1) :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [zero_add, Stirling.stirlingSeq_one] at h
  have h1 := Real.log_le_log (Stirling.stirlingSeq'_pos k) h
  rw [Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num)] at h1
  have : k.succ = k + 1 := rfl
  rw [this]
  linarith

private lemma logfac_lower {m : ℕ} (hm : m ≠ 0) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  rw [stirling_formula hm]
  have h1 := sigma_lower hm
  have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private lemma logfac_upper {m : ℕ} (hm : m ≠ 0) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m + (1/2) * Real.log m + 1 := by
  rw [stirling_formula hm]
  have h1 := sigma_upper hm
  linarith

private lemma tab_zero : ∀ r < 12, tab 0 r = 1 := by decide

private lemma F_zero (m : ℕ) : F 0 m = Real.log (m.factorial : ℝ) := by
  unfold F
  induction m with
  | zero => simp
  | succ m ih =>
    have hX : Xchar 0 (m + 1) = 1 := tab_zero _ (Nat.mod_lt _ (by norm_num))
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), hX]
    push_cast
    ring

private lemma sx_abs (c : Fin 4) (hc : c ≠ 0) (m : ℕ) : |sx c m| ≤ 2 := by
  unfold sx tot
  rw [if_neg hc, mul_zero, zero_add]
  exact ps_abs c hc _ (Nat.mod_lt _ (by norm_num))

private lemma abel (c : Fin 4) (hc : c ≠ 0) (m : ℕ) :
    |F c m - sx c m * Real.log m| ≤ 2 * Real.log m := by
  induction m with
  | zero => simp [F, sx_zero]
  | succ m ih =>
    have hF : F c (m + 1) = F c m + (Xchar c (m + 1) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      unfold F
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have hs : (sx c (m + 1) : ℝ) = sx c m + Xchar c (m + 1) := by exact_mod_cast sx_succ c m
    have hl : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Real.log_le_log (by exact_mod_cast hm) (by push_cast; linarith)
    have hsb : |(sx c m : ℝ)| ≤ 2 := by exact_mod_cast sx_abs c hc m
    rw [hF, hs]
    have e : F c m + (Xchar c (m + 1) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)
          - ((sx c m : ℝ) + Xchar c (m + 1)) * Real.log ((m + 1 : ℕ) : ℝ)
        = (F c m - sx c m * Real.log m)
          - sx c m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log m) := by ring
    rw [e]
    have h1 := abs_le.mp ih
    have h2 := abs_le.mp hsb
    have hd : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by linarith
    have p1 := mul_nonneg (sub_nonneg.mpr h2.2) hd
    have p2 := mul_nonneg (show (0:ℝ) ≤ (sx c m : ℝ) + 2 by linarith [h2.1]) hd
    rw [abs_le]
    constructor <;> nlinarith

private lemma F_abs (c : Fin 4) (hc : c ≠ 0) (m : ℕ) : |F c m| ≤ 4 * Real.log m := by
  have h1 := abs_le.mp (abel c hc m)
  have hsb : |(sx c m : ℝ)| ≤ 2 := by exact_mod_cast sx_abs c hc m
  have h2 := abs_le.mp hsb
  have hl : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  have p1 := mul_nonneg (sub_nonneg.mpr h2.2) hl
  have p2 := mul_nonneg (show (0:ℝ) ≤ (sx c m : ℝ) + 2 by linarith [h2.1]) hl
  rw [abs_le]
  constructor <;> nlinarith

private noncomputable def mainT (c : Fin 4) (k N : ℕ) : ℝ :=
  if c = 0 then (N : ℝ) / k * (Real.log N - Real.log k - 1) else 0

private lemma F_approx (c : Fin 4) {k N : ℕ} (hk : 1 ≤ k) (hkN : 3 * k ≤ N) :
    |F c (N / k) - mainT c k N| ≤ 4 * Real.log N + 1 := by
  have hN0 : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hm1 : 1 ≤ N / k := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have hmR : (1:ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hlm0 : 0 ≤ Real.log ((N / k : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hlmN : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self N k)
  by_cases hc : c = 0
  · subst hc
    rw [F_zero]
    unfold mainT
    rw [if_pos rfl]
    have hmx : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
    have hxm : (N : ℝ) / k < ((N / k : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hkR]
      have := Nat.lt_mul_div_succ N (show 0 < k by omega)
      have h' : ((N : ℕ) : ℝ) < ((k * (N / k + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have hx3 : (3:ℝ) ≤ (N : ℝ) / k := by
      rw [le_div_iff₀ hkR]
      exact_mod_cast hkN
    have hlogx : Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
      Real.log_div hNR.ne' hkR.ne'
    have hlx1 : 1 ≤ Real.log ((N : ℝ) / k) := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 3) hx3
      linarith [Real.log_three_gt_d9]
    have hlxN : Real.log ((N : ℝ) / k) ≤ Real.log N := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hkR]
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hlm : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / k) :=
      Real.log_le_log (by linarith) hmx
    have hlow := logfac_lower (show N / k ≠ 0 by omega)
    have hup := logfac_upper (show N / k ≠ 0 by omega)
    have hq := Real.log_le_sub_one_of_pos
      (show 0 < ((N : ℝ) / k) / ((N / k : ℕ) : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hq
    have hq' : ((N / k : ℕ) : ℝ) * (Real.log ((N : ℝ) / k) - Real.log ((N / k : ℕ) : ℝ))
        ≤ (N : ℝ) / k - ((N / k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ ((N / k : ℕ) : ℝ) by linarith)
      have e : ((N / k : ℕ) : ℝ) * ((N : ℝ) / k / ((N / k : ℕ) : ℝ) - 1)
          = (N : ℝ) / k - ((N / k : ℕ) : ℝ) := by
        field_simp
      linarith
    rw [← hlogx]
    generalize ((N / k : ℕ) : ℝ) = m at *
    generalize (N : ℝ) / k = x at *
    generalize Real.log x = lx at *
    generalize Real.log m = lm at *
    have a1 : 0 ≤ (x - m) * (lx - 1) := mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ (m + 1 - x) * lx := mul_nonneg (by linarith) (by linarith)
    have a3 : m * lm ≤ m * lx := mul_le_mul_of_nonneg_left hlm (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · unfold mainT
    rw [if_neg hc, sub_zero]
    have := F_abs c hc (N / k)
    linarith

private lemma LHS_lower (cs : Coef) {N : ℕ} (h : ∀ e ∈ cs, 1 ≤ e.2.1 ∧ 3 * e.2.1 ≤ N) :
    (cs.map fun e => (e.2.2 : ℝ) * mainT e.1 e.2.1 N).sum
      - (cs.map fun e => |(e.2.2 : ℝ)|).sum * (4 * Real.log N + 1) ≤ LHS cs N := by
  induction cs with
  | nil => simp [LHS]
  | cons e cs ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    have ha := F_approx e.1 h1 h2
    unfold LHS at ih' ⊢
    simp only [List.map_cons, List.sum_cons]
    have h3 : |(e.2.2 : ℝ) * (F e.1 (N / e.2.1) - mainT e.1 e.2.1 N)|
        ≤ |(e.2.2 : ℝ)| * (4 * Real.log N + 1) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have h4 := (abs_le.mp h3).1
    linarith

private lemma cs_range : ∀ e ∈ cs, 1 ≤ e.2.1 ∧ e.2.1 ≤ 60 := by decide

private lemma abs_sum : (cs.map fun e => |(e.2.2 : ℝ)|).sum = 37 := by
  simp [cs]
  norm_num

private lemma main_sum (N : ℕ) :
    (cs.map fun e => (e.2.2 : ℝ) * mainT e.1 e.2.1 N).sum
      = N * (Real.log 2 / 15 + Real.log 3 / 20 + Real.log 5 / 12) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20:ℝ) = 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 6 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h6]
  have h60 : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60:ℝ) = 2 * 30 by norm_num, Real.log_mul (by norm_num) (by norm_num), h30]
    ring
  simp [cs, mainT]
  rw [h4, h6, h10, h20, h30, h60]
  ring

theorem large_density (X : ℕ) (hX : 8388608 ≤ X) :
    (1 / 200 : ℝ) * X / Real.log X ≤
      (((Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)).card : ℝ) := by
  let S12 := (Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 12 = 11)
  let S4 := (Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
  have hS_sub : S12 ⊆ S4 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hp', h11⟩
    exact Finset.mem_filter.mpr ⟨hIoc, hp', by omega⟩
  have hS_card : (S12.card : ℝ) ≤ (S4.card : ℝ) := by exact_mod_cast Finset.card_le_card hS_sub
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * X := ⟨_, rfl⟩
  have hN : 16777216 ≤ N := by omega
  have hU : LHS cs N ≤ 5 * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))
      + 5 * Chebyshev.theta ((N / 51 : ℕ) : ℝ)
      + 4 * Real.log (N : ℝ) * (S12.card : ℝ) := by
    rw [hNdef]
    exact upper_sum (X := X) (by omega)
  have hL := LHS_lower cs (N := N) (fun e he => by
    have := cs_range e he
    omega)
  rw [main_sum, abs_sum] at hL
  have hNR : (16777216 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpsi := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by linarith)
  have hth := Chebyshev.theta_le_log4_mul_x (x := ((N / 51 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hdiv : ((N / 51 : ℕ) : ℝ) ≤ (N : ℝ) / 51 := Nat.cast_div_le
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9
  have hl5 := Real.log_five_gt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (N : ℝ) := ⟨_, rfl⟩
  rw [← hs] at hpsi
  have hs2 : s ^ 2 = N := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs0 : 4096 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hlogN : Real.log (N : ℝ) = 2 * Real.log s := by
    rw [← hs2, Real.log_pow]; norm_num
  have hlogs : Real.log s ≤ s / 4096 - 1 + 12 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 4096 by positivity)
    rw [Real.log_div (by linarith) (by norm_num), show (4096:ℝ) = 2 ^ 12 by norm_num,
      Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  rw [hlogN] at hL hpsi
  have hsq_eq : s * s = (N : ℝ) := by
    calc s * s = s ^ 2 := by ring
      _ = (N : ℝ) := hs2
  have hs_le : s ≤ (N : ℝ) / 4096 := by
    have h1 : 4096 * s ≤ s * s := mul_le_mul_of_nonneg_right hs0 (by linarith)
    clear hU hL hpsi hth hdiv hl4 hl2a hl2b hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X
    linarith
  have hslog : s * Real.log s ≤ (1 / 4096 + 12 * 0.6931471808 / 4096) * (N : ℝ) := by
    have h1 : s * Real.log s ≤ s * (s / 4096 - 1 + 12 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogs (by linarith)
    have h2 : s * Real.log 2 ≤ s * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hl2b.le (by linarith)
    have h3 : s * (s / 4096 - 1 + 12 * Real.log 2)
        = (s * s) / 4096 - s + 12 * (s * Real.log 2) := by ring
    clear hU hL hpsi hth hdiv hl4 hl2a hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X
    linarith
  have hlog_le : Real.log s ≤ (N : ℝ) / 16777216 - 1 + 12 * 0.6931471808 := by
    clear hU hL hpsi hth hdiv hl4 hl2a hl3 hl5 hlogN hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X hslog hsq_eq hs0
    linarith [hlogs, hs_le, hl2b]
  have hmain : 0.235 * (N : ℝ)
      ≤ (N : ℝ) * (Real.log 2 / 15 + Real.log 3 / 20 + Real.log 5 / 12) := by
    have q2a : (N : ℝ) * 0.6931471803 ≤ (N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2a.le (by linarith)
    have q3 : (N : ℝ) * 1.0986122885 ≤ (N : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left hl3.le (by linarith)
    have q5 : (N : ℝ) * 1.6094379123 ≤ (N : ℝ) * Real.log 5 :=
      mul_le_mul_of_nonneg_left hl5.le (by linarith)
    clear hU hL hpsi hth hdiv hl4 hl2a hl2b hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X hslog hlog_le hs_le hsq_eq hs0
    linarith
  have h5th : 5 * Chebyshev.theta ((N / 51 : ℕ) : ℝ) ≤ 0.136 * (N : ℝ) := by
    have q1 : Real.log 4 * ((N / 51 : ℕ) : ℝ) ≤ 2 * Real.log 2 * ((N : ℝ) / 51) := by
      rw [hl4]
      exact mul_le_mul_of_nonneg_left hdiv (by linarith)
    have q2b : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hl2b.le (by linarith)
    clear hU hL hpsi hl4 hl2a hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X hslog hlog_le hs_le hsq_eq hs0 hmain
    linarith
  have h37 : 37 * (4 * (2 * Real.log s) + 1) ≤ 0.001 * (N : ℝ) := by
    clear hU hL hpsi hth hdiv hl4 hl2a hl2b hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X hslog hs_le hsq_eq hs0 hmain h5th
    linarith
  have h5ps : 5 * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) ≤ 0.05 * (N : ℝ) := by
    clear hU hL hth hdiv hl4 hl2a hl2b hl3 hl5 hlogN hlogs hs hs2 hS_sub hS_card S12 S4 hX hNdef hN X hmain h5th h37 hsq_eq
    nlinarith
  have hboundN : (1 / 50 : ℝ) * (N : ℝ) ≤ 4 * Real.log (N : ℝ) * (S12.card : ℝ) := by
    clear hpsi hth hdiv hl4 hl2a hl2b hl3 hl5 hlogN hlogs hlogs0 hs hs2 hS_sub hS_card S4 hX hNdef hN hslog hlog_le hs_le hsq_eq
    linarith
  have hXR : (8388608 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have h2 : Real.log (2 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hNcast : (N : ℝ) = 2 * (X : ℝ) := by exact_mod_cast hNdef
    rw [hNcast, Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log (2 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hmul : (1 / 25 : ℝ) * (X : ℝ) ≤ 8 * Real.log (X : ℝ) * (S12.card : ℝ) := by
    have hNcast : (N : ℝ) = 2 * (X : ℝ) := by exact_mod_cast hNdef
    have hS12_nonneg : (0 : ℝ) ≤ (S12.card : ℝ) := Nat.cast_nonneg _
    have hmul_log : 4 * Real.log (N : ℝ) * (S12.card : ℝ) ≤ 8 * Real.log (X : ℝ) * (S12.card : ℝ) := by
      have h4 : 4 * Real.log (N : ℝ) ≤ 8 * Real.log (X : ℝ) := by linarith [hlogN_le]
      exact mul_le_mul_of_nonneg_right h4 hS12_nonneg
    clear hU hL hmain h5th h5ps h37 hpsi hth hdiv hl4 hl2a hl2b hl3 hl5 hs hs2 hs0 hlogN hlogs hlogs0 hs_le hslog hlog_le hsq_eq hS_sub hS_card S4 hN
    linarith
  have hdiv' : (1 / 200 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤ (S12.card : ℝ) := by
    rw [div_le_iff₀ hlogX_pos]
    linarith
  exact hdiv'.trans hS_card

end M301587

theorem OMA.solution : OMA.R_oeis_a301587_R1.H1 :=
  ⟨1 / 200, by norm_num, 8388608, M301587.large_density⟩
