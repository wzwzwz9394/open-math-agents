import OMAReductions.R_oeis_a081086_R1_H2_R1


private def Pfn (a : ℕ → ℕ) (n : ℕ) : ℚ → ℚ :=
  Nat.rec (motive := fun _ => ℚ → ℚ) id (fun j H t => t + H (1 / ((a j : ℚ) + t))) n

private lemma p2_formula {a : ℕ → ℕ} (ha0 : a 0 = 2) (ha1 : a 1 = 2) (t : ℚ) :
    Pfn a 2 t = t + 1 / (2 + t) + 1 / (2 + 1 / (2 + t)) := by
  change t + ((1 / ((a 1 : ℚ) + t)) + 1 / ((a 0 : ℚ) + 1 / ((a 1 : ℚ) + t))) = _
  rw [ha0, ha1]
  ring

theorem OMA.solution : OMA.R_oeis_a081086_R1_H2_R1.H1 := by
  intro n hn2 a ha
  change ∀ j ≤ n, 2 ≤ a j ∧ Pfn a (j + 1) 0 < 1 ∧ 1 ≤ Pfn a j (1 / ((a j : ℚ) - 1)) at ha
  have h0 := ha 0 (by omega)
  have ha0 : a 0 = 2 := by
    have h0ge : (2 : ℚ) ≤ (a 0 : ℚ) := by exact_mod_cast h0.1
    have h0up : (1 : ℚ) ≤ 1 / ((a 0 : ℚ) - 1) := h0.2.2
    have hpos : (0 : ℚ) < (a 0 : ℚ) - 1 := by linarith
    have hle : (a 0 : ℚ) - 1 ≤ 1 := by
      have := (le_div_iff₀ hpos).mp h0up
      linarith
    have : a 0 ≤ 2 := by exact_mod_cast (show (a 0 : ℚ) ≤ 2 by linarith)
    omega
  have h1 := ha 1 (by omega)
  have ha1 : a 1 = 2 := by
    by_contra hne
    have hge3 : 3 ≤ a 1 := by omega
    have hge3Q : (3 : ℚ) ≤ (a 1 : ℚ) := by exact_mod_cast hge3
    set t : ℚ := 1 / ((a 1 : ℚ) - 1)
    have htpos : 0 < t := div_pos one_pos (by linarith)
    have htle : t ≤ 1 / 2 := by
      dsimp [t]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hp1 : (1 : ℚ) ≤ t + 1 / (2 + t) := by
      simpa [Pfn, ha0, t] using h1.2.2
    have hden : (0 : ℚ) < 2 + t := by linarith
    have hmul : 2 + t ≤ t * (2 + t) + 1 := by
      have h := (mul_le_mul_iff_right₀ hden).mpr hp1
      have : (t + 1 / (2 + t)) * (2 + t) = t * (2 + t) + 1 := by field_simp [hden.ne']
      linarith
    nlinarith
  have h2 := ha 2 hn2
  have ha2_gt8 : 9 ≤ a 2 := by
    by_contra hlt
    have hle8 : a 2 ≤ 8 := by omega
    have hge2 : 2 ≤ a 2 := h2.1
    have hp3 : Pfn a 2 (1 / (a 2 : ℚ)) < 1 := by
      simpa [Pfn] using h2.2.1
    rw [p2_formula ha0 ha1] at hp3
    interval_cases (a 2) <;> norm_num at hp3
  have ha2_le9 : a 2 ≤ 9 := by
    by_contra hgt
    have hge10 : 10 ≤ a 2 := by omega
    have hge10Q : (10 : ℚ) ≤ (a 2 : ℚ) := by exact_mod_cast hge10
    set t : ℚ := 1 / ((a 2 : ℚ) - 1)
    have htpos : 0 < t := div_pos one_pos (by linarith)
    have htle : t ≤ 1 / 9 := by
      dsimp [t]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hp2 : (1 : ℚ) ≤ t + 1 / (2 + t) + 1 / (2 + 1 / (2 + t)) := by
      have h := h2.2.2
      rw [p2_formula ha0 ha1] at h
      simpa [t] using h
    have hd1 : (0 : ℚ) < 2 + t := by linarith
    have hd2 : (0 : ℚ) < 5 + 2 * t := by linarith
    have hid : t + 1 / (2 + t) + 1 / (2 + 1 / (2 + t)) =
        (2 * t ^ 3 + 10 * t ^ 2 + 16 * t + 9) / ((2 + t) * (5 + 2 * t)) := by
      have h2t : 2 + 1 / (2 + t) = (5 + 2 * t) / (2 + t) := by field_simp [hd1.ne']; ring
      rw [h2t, one_div_div]
      field_simp [hd1.ne', hd2.ne']
      ring
    rw [hid, le_div_iff₀ (mul_pos hd1 hd2)] at hp2
    have hpoly : (1 : ℚ) ≤ 2 * t ^ 3 + 8 * t ^ 2 + 7 * t := by nlinarith
    have ht2 : t ^ 2 ≤ 1 / 81 := by nlinarith
    have ht3 : t ^ 3 ≤ 1 / 729 := by nlinarith
    linarith
  exact ⟨ha0, ha1, by omega⟩

