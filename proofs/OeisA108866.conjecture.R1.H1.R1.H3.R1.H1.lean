import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H3_R1

private def numerator : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * numerator n + n.factorial

private theorem scaled (n : ℕ) :
    harmonic n = (numerator n : ℚ) / (n.factorial : ℚ) := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    rw [harmonic_succ, ih, numerator, Nat.factorial_succ]
    push_cast
    have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem certificate : ∀ p : Fin 301, 17 < p.val → p.val.Prime →
    ¬ p.val ^ 3 ∣ numerator (p.val - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro p e h hp hl _ hv
  simp only [one_div, padicValRat_def, padicValInt] at hv
  change 3 ≤ (padicValNat p (harmonic (p - 1)).num.natAbs : ℤ) - padicValNat p (harmonic (p - 1)).den at hv
  exfalso
  apply certificate ⟨p, by omega⟩ hl hp
  change p ^ 3 ∣ numerator (p - 1)
  have hd : p ^ 3 ∣ (harmonic (p - 1)).num.natAbs :=
    (padicValNat_dvd_iff_of_ne_one hp.ne_one 3 _).2 (.inr (by omega))
  have ha : (harmonic (p - 1)).num ∣ (numerator (p - 1) : ℤ) := by
    rw [scaled, ← Int.cast_natCast (numerator (p - 1)), ← Int.cast_natCast (p - 1).factorial, ← Rat.divInt_eq_div]
    exact Rat.num_dvd _ (by exact_mod_cast Nat.factorial_ne_zero (p - 1))
  exact hd.trans (by simpa using Int.natAbs_dvd_natAbs.mpr ha)
