import OMAStatements.S_oeis_a290072

open OMA.S_oeis_a290072 PowerSeries

private def pat (p : Bool) (x y : ℤ) : Bool :=
  decide ((p && x == 0 && y == 0) ∨ 2 ≤ |x| ∨ 2 ≤ |y|)

private lemma abs_nb {a : ℤ} {k : ℤ} (h : k + 1 ≤ |a|) : k ≤ |a - 1| ∧ k ≤ |a + 1| := by
  cases abs_cases a <;> cases abs_cases (a - 1) <;> cases abs_cases (a + 1) <;> omega

private lemma step_pat (p : Bool) (x y : ℤ) : step (pat p) x y = pat (!p) x y := by
  unfold step pat
  by_cases h : |x| ≤ 3 ∧ |y| ≤ 3
  · rcases abs_le.mp h.1 with ⟨_, _⟩; rcases abs_le.mp h.2 with ⟨_, _⟩
    cases p <;> interval_cases x <;> interval_cases y <;> decide +kernel
  · rcases show 4 ≤ |x| ∨ 4 ≤ |y| by omega with hx | hy
    · have ⟨h1, h2⟩ : 2 ≤ |x - 1| ∧ 2 ≤ |x + 1| := abs_nb (by omega)
      simp [show 2 ≤ |x| by omega, h1, h2]; decide
    · have ⟨h1, h2⟩ : 2 ≤ |y - 1| ∧ 2 ≤ |y + 1| := abs_nb (by omega)
      simp [show 2 ≤ |y| by omega, h1, h2]; decide

private lemma state_eq_pat (n : ℕ) (hn : 2 ≤ n) : state n = pat (n % 2 == 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h1 : n = 1
    · subst h1
      funext x y
      by_cases h : |x| ≤ 2 ∧ |y| ≤ 2
      · rcases abs_le.mp h.1 with ⟨_, _⟩; rcases abs_le.mp h.2 with ⟨_, _⟩
        interval_cases x <;> interval_cases y <;> decide +kernel
      · have h0 : ∀ u v : ℤ, ¬(u = 0 ∧ v = 0) → state 0 u v = false := by
          intro u v h; simp [state, h]
        have hst1 : ∀ u v : ℤ, 1 < |u| ∨ 1 < |v| → state 1 u v = true := by
          intro u v huv
          have hnz : ∀ a b : ℤ, 0 < |a| ∨ 0 < |b| → ¬(a = 0 ∧ b = 0) := by
            rintro a b (ha | hb) ⟨rfl, rfl⟩
            · simp at ha
            · simp at hb
          have ⟨hux, huy⟩ : (0 < |u - 1| ∨ 0 < |v|) ∧ (0 < |u + 1| ∨ 0 < |v|) := by
            rcases huv with hu | hv
            · have := abs_nb (a := u) (k := 1) (by omega); exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
            · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
          have ⟨hvx, hvy⟩ : (0 < |u| ∨ 0 < |v - 1|) ∧ (0 < |u| ∨ 0 < |v + 1|) := by
            rcases huv with hu | hv
            · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
            · have := abs_nb (a := v) (k := 1) (by omega); exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
          change step (state 0) u v = true; unfold step
          rw [h0 u v (hnz u v (by omega)), h0 (u - 1) v (hnz _ _ hux),
              h0 (u + 1) v (hnz _ _ huy), h0 u (v - 1) (hnz _ _ hvx), h0 u (v + 1) (hnz _ _ hvy)]
          decide
        have hfar : 2 < |x| ∨ 2 < |y| := by omega
        have ⟨hx1, hx2⟩ : (1 < |x - 1| ∨ 1 < |y|) ∧ (1 < |x + 1| ∨ 1 < |y|) := by
          rcases hfar with hx | hy
          · have := abs_nb (a := x) (k := 2) (by omega); exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
          · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
        have ⟨hy1, hy2⟩ : (1 < |x| ∨ 1 < |y - 1|) ∧ (1 < |x| ∨ 1 < |y + 1|) := by
          rcases hfar with hx | hy
          · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
          · have := abs_nb (a := y) (k := 2) (by omega); exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
        change step (state 1) x y = _; unfold step
        rw [hst1 x y (by omega), hst1 (x - 1) y hx1, hst1 (x + 1) y hx2,
            hst1 x (y - 1) hy1, hst1 x (y + 1) hy2]
        simp [pat, show 2 ≤ |x| ∨ 2 ≤ |y| by omega]; decide
    · rw [show state (n + 1) = step (state n) from rfl, ih (by omega)]
      funext x y; rw [step_pat]; congr 1
      cases hm : n % 2 == 0 <;> simp_all <;> omega

private lemma a_step2 (n : ℕ) (hn : 4 ≤ n) : a n = 100 * a (n - 2) + 11 := by
  have hst : ∀ m, 2 ≤ m → a m =
      (pat (m % 2 == 0) 0 0).toNat * 10 ^ m + ∑ j ∈ Finset.range (m - 1), 10 ^ j := by
    intro m hm
    unfold a; rw [state_eq_pat m hm, show m + 1 = 2 + (m - 1) by omega,
        Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : (pat (m % 2 == 0) 1 1).toNat = 0 := by cases m % 2 == 0 <;> decide
    have htail : ∑ x ∈ Finset.range (m - 1),
        (pat (m % 2 == 0) (2 + x : ℕ) (2 + x : ℕ)).toNat * 10 ^ (m - (2 + x)) =
        ∑ j ∈ Finset.range (m - 1), 10 ^ j := by
      have : ∑ x ∈ Finset.range (m - 1),
          (pat (m % 2 == 0) (2 + x : ℕ) (2 + x : ℕ)).toNat * 10 ^ (m - (2 + x)) =
          ∑ x ∈ Finset.range (m - 1), 10 ^ (m - 1 - 1 - x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hp : pat (m % 2 == 0) (2 + x : ℕ) (2 + x : ℕ) = true := by
          simp [pat, abs_of_nonneg (show (0 : ℤ) ≤ 2 + x by omega)]
        rw [hp, show m - (2 + x) = m - 1 - 1 - x by omega]; simp
      rw [this]; exact Finset.sum_range_reflect (fun j => 10 ^ j) (m - 1)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_zero, h1, zero_mul, add_zero, Nat.cast_add,
      Nat.cast_ofNat] at htail ⊢
    rw [htail]
  rw [hst n (by omega), hst (n - 2) (by omega)]
  have hp : n % 2 = (n - 2) % 2 := by omega
  have hpow : 10 ^ n = 100 * 10 ^ (n - 2) := by
    rw [show n = 2 + (n - 2) by omega, pow_add]; norm_num
  have hsum : ∑ j ∈ Finset.range (n - 1), 10 ^ j =
      11 + 100 * ∑ j ∈ Finset.range (n - 2 - 1), 10 ^ j := by
    rw [show n - 1 = 2 + (n - 2 - 1) by omega, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_one, Finset.mul_sum]
    have : ∑ x ∈ Finset.range (n - 2 - 1), 10 ^ (2 + x) =
        ∑ x ∈ Finset.range (n - 2 - 1), 100 * 10 ^ x :=
      Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
    rw [this]; omega
  rw [hp, hpow, hsum]; ring

private lemma rec_rel (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
  have h0 := a_step2 n (by omega)
  have h1 := a_step2 (n - 1) (by omega)
  rw [show n - 1 - 2 = n - 3 by omega] at h1
  omega

private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 - 90 * X ^ 3 + 100 * X ^ 4 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hd : s * ((1 - X) * (1 - 10 * X) * (1 + 10 * X)) =
      s * X ^ 0 + (-1 : ℤ) • (s * X ^ 1) + (-100 : ℤ) • (s * X ^ 2) +
      (100 : ℤ) • (s * X ^ 3) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hp : (1 - 90 * X ^ 3 + 100 * X ^ 4 : PowerSeries ℤ) =
      X ^ 0 + (-90 : ℤ) • X ^ 3 + (100 : ℤ) • X ^ 4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hd, hp]; ext n
  simp only [map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n < 5
  · interval_cases n <;>
      norm_num [zsmul_eq_mul, show a 0 = 1 by decide, show a 1 = 1 by decide,
        show a 2 = 101 by decide, show a 3 = 11 by decide, show a 4 = 10111 by decide]
  · have hr := rec_rel n (by omega)
    simp only [if_pos (show 0 ≤ n by omega), Nat.sub_zero, zsmul_eq_mul,
      if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega)]
    norm_num; linarith only [hr]

theorem OMA.solution : type_of% @OMA.S_oeis_a290072.main :=
  ⟨gf_eq, rec_rel, fun n hn => by
    unfold a A283505
    exact Finset.sum_congr rfl fun i _ => by rw [state_eq_pat n (by omega)]; cases n % 2 == 0 <;> simp [pat]⟩
