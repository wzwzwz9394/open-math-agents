import OMAStatements.S_oeis_a243926

namespace OMA.S_oeis_a243926

def R (x : ℚ) : Prop := ∃ k, x ∈ seen 2 k

variable {x : ℚ}

theorem R.p (h : R x) : R (x + 1) := h.elim fun n hn => ⟨n + 1, .inl (.inr ⟨x, hn, rfl⟩)⟩

theorem R.a (h : R x) (n : ℕ) : R (x + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [add_assoc] using ih.p

theorem R.a2 (h : R x) : R (x + 2) := by simpa using h.a 2

theorem z : R 0 := by simpa using (R.a2 ⟨1, .inr ⟨1, ⟨rfl, one_ne_zero⟩, div_one _⟩⟩ : R (-2 + 2))

theorem R.s (h : R x) : R (-2 / x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using z
  · exact h.elim fun n hn => ⟨n + 1, .inr ⟨x, ⟨hn, hx⟩, rfl⟩⟩

theorem R.b (h : R x) : R (x - 1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using z.a2.s
  rcases eq_or_ne x 1 with rfl | h1
  · simpa using z
  rcases eq_or_ne x 2 with rfl | h2
  · norm_num; exact ⟨0, rfl⟩
  have h1' := sub_ne_zero.mpr h1
  have h2' := sub_ne_zero.mpr h2
  have e1 : -2 / x + 2 = 2 * (x - 1) / x := by field_simp; ring
  have e2 : -2 / (2 * (x - 1) / x) + 2 = (x - 2) / (x - 1) := by field_simp; ring
  convert (e2 ▸ (e1 ▸ h.s.a2).s.a2).s.a2.s.p using 1
  field_simp; ring

theorem R.t (h : R x) (q : ℤ) : R (x + q) := by
  induction q using Int.induction_on with
  | zero => simpa using h
  | succ n ih => convert ih.p using 1; push_cast; ring
  | pred n ih => convert ih.b using 1; push_cast; ring

theorem all (b : ℕ) : ∀ a : ℤ, 0 < b → R (a / b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a (by omega : (b : ℤ) ≠ 0))
    have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < b)
    have e := Int.emod_add_mul_ediv a b
    rw [hr] at hlt e
    have hz : R ((r : ℚ) / b) := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · simpa using z
      · have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
        convert (ih r (by omega) (-(2 * b)) h0).s using 1
        push_cast; field_simp
    convert hz.t (a / b) using 1
    rw [show (a : ℚ) = r + b * (a / b : ℤ) by exact_mod_cast e.symm]
    field_simp

theorem key (x : ℚ) : ∃! n, x ∈ row 2 n := by
  have h := all x.den x.num x.den_pos
  rw [Rat.num_div_den] at h
  classical
  have hl : IsLeast {k | x ∈ seen 2 k} (Nat.find h) := ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩
  exact ⟨_, hl, fun n hn => hn.unique hl⟩

end OMA.S_oeis_a243926

theorem OMA.solution : type_of% @OMA.S_oeis_a243926.main := OMA.S_oeis_a243926.key
