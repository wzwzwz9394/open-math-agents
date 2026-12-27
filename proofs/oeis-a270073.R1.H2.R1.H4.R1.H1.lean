import OMAReductions.R_oeis_a270073_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @Zihanbubu, @pankajarm
-- Source: https://oeis.org/A270073

private theorem noSix (x y z : ℤ) :
    (9 : ℤ) ∣ x^2+x*y+y^2+z^2 → 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  have h : ∀ x y z : ZMod 9, x^2+x*y+y^2+z^2 = 0 →
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) x = 0 ∧
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) y = 0 ∧
      ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) z = 0 := by decide
  intro hd
  have hh : (x : ZMod 9)^2+x*y+(y:ZMod 9)^2+(z:ZMod 9)^2 = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hd
  obtain ⟨hx,hy,hz⟩ := h x y z hh
  have aux (a : ℤ) (ha : ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (a : ZMod 9) = 0) :
      (3 : ℤ) ∣ a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa using ha
  exact ⟨aux _ hx, aux _ hy, aux _ hz⟩

private theorem obstruction (a b : ℕ) (x y z : ℤ) :
    x^2+x*y+y^2+z^2 ≠ (9:ℤ)^a * (9*(b:ℤ)+6) := by
  induction a generalizing x y z with
  | zero =>
    intro he
    have hh : (x : ZMod 9)^2+x*y+(y:ZMod 9)^2+(z:ZMod 9)^2 = 6 := by
      have hh := congrArg (fun n : ℤ => (n : ZMod 9)) he
      simpa only [pow_zero, one_mul, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, show (9 : ZMod 9) = 0 from by decide, zero_mul, zero_add] using hh
    exact (by decide : ∀ x y z : ZMod 9, x^2+x*y+y^2+z^2 ≠ 6) x y z hh
  | succ a ih =>
    intro he
    have hd : (9:ℤ) ∣ x^2+x*y+y^2+z^2 := by
      rw [he, pow_succ]
      exact ⟨9^a * (9*(b:ℤ)+6), by ring⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := noSix x y z hd
    apply ih u v w
    rw [hu, hv, hw, pow_succ] at he
    apply mul_left_cancel₀ (by norm_num : (9:ℤ) ≠ 0)
    linear_combination he

theorem OMA.solution : OMA.R_oeis_a270073_R1_H2_R1_H4_R1.H1 := by
  intro x y z a b
  exact obstruction a b x y z
