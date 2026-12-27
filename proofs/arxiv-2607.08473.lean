import OMAStatements.S_arxiv_2607_08473
import Mathlib

open OMA.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have r3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) = (x - 1) * (z - 1) / (1 - y) := by
    field_simp
  have r2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) =
      (1 - y) / (x * z * y ^ 2 * (1 - x) * (1 - z)) := by
    field_simp; ring
  have hden : x * z * y ^ 2 * (1 - x) * (1 - z) ≠ 0 := by grind
  constructor
  · constructor
    · rintro ⟨e1, _, e3⟩
      rw [r3, div_eq_one_iff_eq h1y] at e3
      grind
    · rintro ⟨e1, e4⟩
      refine ⟨e1, ?_, ?_⟩
      · grind
      · grind
  · intro e1 e4 a b l1 l2 l3
    have hb : b = -(a * (2 * x * z)) := by linear_combination l2
    suffices ha : a = 0 by
      refine ⟨ha, ?_⟩; rw [hb, ha]; simp
    by_contra ha
    have q1 : (a * z) * (y - 2 * x * (z - 1)) = 0 := by grind
    have q2 : (a * x) * (y - 2 * z * (x - 1)) = 0 := by grind
    have y1 : y = 2 * x * (z - 1) := by grind
    have y2 : y = 2 * z * (x - 1) := by grind
    have xz : z = x := by grind
    subst xz
    have q3 : z * (3 * z - 4) = 0 := by grind
    have z43 : z = 4 / 3 := by grind
    subst z43
    have : y = 8 / 9 := by rw [y1]; norm_num
    subst this
    norm_num at e1
