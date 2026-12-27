import OMAReductions.R_mo_509588_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_509588_R1_H1_R1.H3 := by
  intro d a j r hr hEarlier
  letI : Fact r.Prime := ⟨hr⟩
  let x (i : ℕ) : ZMod r := (a ^ i).x
  let y (i : ℕ) : ZMod r := (a ^ i).y
  let slope (i : Fin j) : Option (ZMod r) :=
    if x i = 0 then none else some (y i / x i)
  have hDistinct (i l : Fin j) (h : i < l) : slope i ≠ slope l := by
    intro hs
    have hCross : y l * x i = y i * x l := by
      by_cases hi : x i = 0 <;> by_cases hl : x l = 0
      · simp [hi, hl]
      · simp [slope, hi, hl] at hs
      · simp [slope, hi, hl] at hs
      · simp only [slope, if_neg hi, if_neg hl, Option.some.injEq] at hs
        exact ((div_eq_div_iff hi hl).mp hs).symm
    have hPow : a ^ ((l : ℕ) - i) = a ^ (l : ℕ) * (a ^ (i : ℕ))⁻¹ := by
      apply (eq_mul_inv_iff_mul_eq).mpr
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]
    have hZero : ((a ^ ((l : ℕ) - i)).y : ZMod r) = 0 := by
      rw [hPow, Pell.Solution₁.y_mul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
      push_cast
      change x l * -y i + y l * x i = 0
      rw [hCross]
      ring
    exact hEarlier ((l : ℕ) - i) (Nat.sub_pos_of_lt h)
      (lt_of_le_of_lt (Nat.sub_le ..) l.isLt)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZero)
  have hInj : Function.Injective slope := by
    intro i l hs
    rcases lt_trichotomy i l with h | h | h
    · exact (hDistinct i l h hs).elim
    · exact h
    · exact (hDistinct l i h hs.symm).elim
  simpa [Fintype.card_option, ZMod.card] using Fintype.card_le_of_injective slope hInj
