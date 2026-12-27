import OMAStatements.S_oeis_a300448

def cs : List ℕ := [7, 11, 19, 23, 31, 43, 59, 67, 71, 79, 83, 103, 127, 139, 151, 199, 271, 307, 443, 467, 499, 599, 619, 863, 1103, 1259, 1283, 1951, 2851, 2927, 4211, 5099, 8219, 12919, 19259, 28219, 29287, 40031, 130171, 132527, 426311, 805859, 1092191, 47938931, 151319099, 239694527]

def f (k m : ℕ) := 239694783 ^ 2 - 4 ^ k * m

set_option maxRecDepth 8192 in
theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-1) p = -1 := λ p h ↦ by
  fin_cases h <;> norm_num

theorem rz : ∀ a b : ZMod 64, (a ^ 2 + b ^ 2).val ∉ [48,60] := by decide +kernel

theorem tb : ∀ k : Fin 28, ∀ m ∈ ({1, 5, 17} : Finset ℕ), 4 ^ (k : ℕ) * m ≤ 239694783 ^ 2 →
    f k m % 64 ∈ [48,60] ∨ ∃ p ∈ cs, p ∣ f k m ∧ ¬ p ^ 2 ∣ f k m := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300448.main) := fun h => by
  obtain ⟨m, hm, k, x, y, hl, e⟩ := h.2.1 239694783 (by norm_num)
  have hkm := Nat.le_mul_of_pos_right (4^k) (show 0 < m by fin_cases hm <;> decide)
  have hk : k < 28 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (by omega)
  have hf : f k m = x ^ 2 + y ^ 2 := by unfold f; omega
  obtain hr | ⟨p, hp, h1, h2⟩ := tb ⟨k, hk⟩ m hm hl
  · rw [hf, ← ZMod.val_natCast] at hr
    push_cast at hr
    exact rz x y hr
  · rw [hf] at h1 h2
    have := Fact.mk (pr p hp).1
    obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := x) (y := y)
      (by simpa using Int.natCast_dvd_natCast.2 h1)
    exact h2 (dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hx) 2)
      (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hy) 2))
