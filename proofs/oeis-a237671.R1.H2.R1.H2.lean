import OMAReductions.R_oeis_a237671_R1_H2_R1

private lemma filter_ne_zero_outside (l : List ℕ) (u v : ℕ)
    (h : ∀ j, u ≤ j → j < v → (l[j]?).getD 0 = 0) :
    (l.filter (· != 0)).length ≤ u + (l.length - v) := by
  induction l generalizing u v with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.length_cons]
    cases u with
    | succ u =>
      have := ih u (v - 1) (fun j hj hj' => h (j + 1) (by omega) (by omega))
      split
      · rw [List.length_cons]; omega
      · omega
    | zero =>
      cases v with
      | zero =>
        have := ih 0 0 (fun _ _ hj' => by omega)
        split
        · rw [List.length_cons]; omega
        · omega
      | succ v =>
        have ha : a = 0 := h 0 le_rfl (by omega)
        subst a
        have := ih 0 v (fun j _ hj' => h (j + 1) (by omega) (by omega))
        simpa using this

private lemma carry_le_one {B x y j : ℕ} (hb : 2 ≤ B) :
    (x + y) / B ^ j = x / B ^ j + y / B ^ j ∨
    (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 := by
  rw [Nat.add_div (show 0 < B ^ j by positivity)]
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a237671_R1_H2_R1.H2 := by
  open OMA.S_oeis_a237671 OMA.R_oeis_a237671_R1_H2_R1 in
  unfold OMA.R_oeis_a237671_R1_H2_R1.H2
  dsimp only
  intro B hb H E a c x y hxs hys hwide hx hy
  rcases hx with ⟨hx_len, hx_unit, hx_mid⟩
  rcases hy with ⟨hy_len, hy_unit, hy_mid⟩
  have hEpos : 1 ≤ E := by
    by_contra h
    have hE0 : E = 0 := by omega
    have := hx_mid 0 (by omega) (by omega)
    simp only [pow_zero, Nat.div_one] at this
    omega
  have hBpos : 0 < B := by omega
  have ha_lt : a < B - 1 := by
    have := Nat.mod_lt x hBpos
    omega
  have hc_lt : c < B - 1 := by
    have := Nat.mod_lt y hBpos
    omega
  have hx_ge : ∀ j, j + E < H → a ≤ x / B ^ j % B := by
    intro j hj
    by_cases hje : E ≤ j
    · rw [hx_mid j hje hj]
    · have hmono := columns_mono hb hxs (show j ≤ E by omega)
      change x / B ^ E % B ≤ x / B ^ j % B at hmono
      rw [hx_mid E le_rfl (by omega)] at hmono
      exact hmono
  have hy_ge : ∀ j, j + E < H → c ≤ y / B ^ j % B := by
    intro j hj
    by_cases hje : E ≤ j
    · rw [hy_mid j hje hj]
    · have hmono := columns_mono hb hys (show j ≤ E by omega)
      change y / B ^ E % B ≤ y / B ^ j % B at hmono
      rw [hy_mid E le_rfl (by omega)] at hmono
      exact hmono
  have hz_len_raw : (Nat.digits B (x + y)).length ≤ H + E + 1 :=
    total_width hb hx_len hy_len
  have hz_len : (Nat.digits B (sortDigits B (x + y))).length ≤ H + (3 * E + 2) := by
    have hp := (info hb (x + y)).2.length_eq
    have hf : ((Nat.digits B (x + y)).filter (· != 0)).length ≤ (Nat.digits B (x + y)).length :=
      List.length_filter_le _ _
    omega
  set d := (a + c) % (B - 1) with hd_def
  have hmid_and_peak :
      d < sortDigits B (x + y) % B ∧
      ∀ j, E + 1 ≤ j → j + E < H → (x + y) / B ^ j % B = d := by
    by_cases hac : a + c < B - 1
    · have hd_eq : d = a + c := by rw [hd_def, Nat.mod_eq_of_lt hac]
      rw [hd_eq]
      constructor
      · -- Peak in case a + c < B - 1
        by_cases h0 : x % B + y % B < B
        · have hlt : a + c < (x + y) / B ^ 0 % B := by
            simp only [pow_zero, Nat.div_one]
            rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
            omega
          exact hlt.trans_le (peak_dom hb (x + y) 0)
        · have hcarry1 : (x + y) / B ^ 1 = x / B ^ 1 + y / B ^ 1 + 1 := by
            apply carry_step hb
            exact next_carry hb (j := 0) (by simpa using Nat.le_of_not_lt h0)
          have find_peak : ∀ t j, j + t = E →
              (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 →
              ∃ m, a + c < (x + y) / B ^ m % B := by
            intro t
            induction t with
            | zero =>
              intro j hj hc1
              have hje : j = E := by omega
              refine ⟨j, ?_⟩
              rw [hc1, sum_rem, hx_mid j (by omega) (by omega), hy_mid j (by omega) (by omega),
                Nat.mod_eq_of_lt (by omega : a + c + 1 < B)]
              omega
            | succ t ih =>
              intro j hj hc1
              by_cases hsum : x / B ^ j % B + y / B ^ j % B + 1 < B
              · refine ⟨j, ?_⟩
                rw [hc1, sum_rem, Nat.mod_eq_of_lt hsum]
                have := hx_ge j (by omega)
                have := hy_ge j (by omega)
                omega
              · exact ih (j + 1) (by omega) (carry_adv hb hc1 (Nat.le_of_not_lt hsum))
          obtain ⟨m, hm⟩ := find_peak (E - 1) 1 (by omega) hcarry1
          exact hm.trans_le (peak_dom hb (x + y) m)
      · -- Middle in case a + c < B - 1
        have hcarry0_E1 : (x + y) / B ^ (E + 1) = x / B ^ (E + 1) + y / B ^ (E + 1) + 0 := by
          rcases carry_le_one (B := B) (x := x) (y := y) (j := E) hb with hc0 | hc1
          · rw [move_carry hb (c := 0) (by simpa using hc0), hx_mid E le_rfl (by omega), hy_mid E le_rfl (by omega)]
            have : (a + c + 0) / B = 0 := Nat.div_eq_of_lt (by omega)
            rw [this]
          · rw [move_carry hb hc1, hx_mid E le_rfl (by omega), hy_mid E le_rfl (by omega)]
            have : (a + c + 1) / B = 0 := Nat.div_eq_of_lt (by omega)
            rw [this]
        have hcarry0 : ∀ t j, j = E + 1 + t → j + E < H →
            (x + y) / B ^ j = x / B ^ j + y / B ^ j + 0 := by
          intro t
          induction t with
          | zero =>
            intro j hj _
            have : j = E + 1 := by omega
            subst this
            exact hcarry0_E1
          | succ t ih =>
            intro j hj hjt
            have prev := ih (E + 1 + t) rfl (by omega)
            have hje : j = (E + 1 + t) + 1 := by omega
            rw [hje, move_carry hb prev, hx_mid (E + 1 + t) (by omega) (by omega),
              hy_mid (E + 1 + t) (by omega) (by omega)]
            have : (a + c + 0) / B = 0 := Nat.div_eq_of_lt (by omega)
            rw [this]
        intro j hlo hhi
        have hc0 := hcarry0 (j - (E + 1)) j (by omega) hhi
        rw [hc0, sum_rem, hx_mid j (by omega) hhi, hy_mid j (by omega) hhi,
          Nat.add_zero, Nat.mod_eq_of_lt (by omega : a + c < B)]
    · -- Case B - 1 ≤ a + c
      have hge : B - 1 ≤ a + c := Nat.le_of_not_lt hac
      have hd_eq : d = a + c + 1 - B := by
        rw [hd_def, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hd_eq]
      have hcarry1_1 : (x + y) / B ^ 1 = x / B ^ 1 + y / B ^ 1 + 1 := by
        apply carry_step hb
        exact next_carry hb (j := 0) (by simp only [pow_zero, Nat.div_one]; omega)
      have hcarry1 : ∀ t j, j = 1 + t → j + E < H →
          (x + y) / B ^ j = x / B ^ j + y / B ^ j + 1 := by
        intro t
        induction t with
        | zero =>
          intro j hj _
          have : j = 1 := by omega
          subst this
          exact hcarry1_1
        | succ t ih =>
          intro j hj hjt
          have prev := ih (1 + t) rfl (by omega)
          have hje : j = (1 + t) + 1 := by omega
          rw [hje]
          have := hx_ge (1 + t) (by omega)
          have := hy_ge (1 + t) (by omega)
          exact carry_adv hb prev (by omega)
      constructor
      · -- Peak in case B - 1 ≤ a + c
        have hlt : a + c + 1 - B < (x + y) / B ^ 0 % B := by
          simp only [pow_zero, Nat.div_one]
          rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega : B ≤ x % B + y % B),
            Nat.mod_eq_of_lt (by
              have := Nat.mod_lt x hBpos
              have := Nat.mod_lt y hBpos
              omega)]
          omega
        exact hlt.trans_le (peak_dom hb (x + y) 0)
      · -- Middle in case B - 1 ≤ a + c
        intro j hlo hhi
        have hc1 := hcarry1 (j - 1) j (by omega) hhi
        rw [hc1, sum_rem, hx_mid j (by omega) hhi, hy_mid j (by omega) hhi,
          Nat.mod_eq_sub_mod (by omega : B ≤ a + c + 1),
          Nat.mod_eq_of_lt (by omega : a + c + 1 - B < B)]
  refine ⟨hz_len, hmid_and_peak.1, ?_⟩
  intro j hlo hhi
  by_cases hd0 : d = 0
  · rw [hd0]
    apply outside_zero hb
    have hp := (info hb (x + y)).2.length_eq
    have hf : ((Nat.digits B (x + y)).filter (· != 0)).length ≤ (E + 1) + ((Nat.digits B (x + y)).length - (H - E)) :=
      filter_ne_zero_outside _ (E + 1) (H - E) fun m hm1 hm2 => by
        rw [← column_get hb (x + y) m, hmid_and_peak.2 m hm1 (by omega), hd0]
    omega
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    have hn : 0 < H - 2 * E - 1 := by omega
    have hmany : H - 2 * E - 1 ≤ (Nat.digits B (sortDigits B (x + y))).count d :=
      many_at hb hdpos hn (i := E + 1) fun m hm1 hm2 =>
        hmid_and_peak.2 m hm1 (by omega)
    have hsort_len : (Nat.digits B (sortDigits B (x + y))).length ≤ (Nat.digits B (x + y)).length := by
      rw [(info hb (x + y)).2.length_eq]
      exact List.length_filter_le _ _
    exact restore_at hb (info hb (x + y)).1 hmany (by omega) (by omega)
