import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.BoxArithmetic

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

/-- The positive null vector of the affine Cartan matrix, with affine entry one. -/
private def mark (d : AffineType) (i : ℕ) : ℤ :=
  match d with
  | .A _ => 1
  | .B _ => if i ≤ 1 then 1 else 2
  | .C k => if i = 0 ∨ i = k + 2 then 1 else 2
  | .D k => if i ≤ 1 ∨ k + 3 ≤ i then 1 else 2
  | .E6 => [1, 1, 2, 2, 3, 2, 1][i]?.getD 0
  | .E7 => [1, 2, 2, 3, 4, 3, 2, 1][i]?.getD 0
  | .E8 => [1, 2, 3, 4, 6, 5, 4, 3, 2][i]?.getD 0
  | .F4 => [1, 2, 3, 4, 2][i]?.getD 0
  | .G2 => [1, 3, 2][i]?.getD 0

private def level (d : AffineType) : ℤ :=
  ∑ j : Fin (d.rank + 1), mark d j.val

private noncomputable def coords (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (x : M.Group) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) (fun _ => 1)

/-- The finite diagram involution induced by the longest element. -/
private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

/-- Reflection in the upper corner of the box containing the first alcove. -/
private def Reflected (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (y z : M.Group) : Prop :=
  ∀ i, i.val ≠ 0 →
    0 ≤ coords d M y i ∧
    coords d M z i =
      (coords d M y i / level d + 2) * level d - coords d M y (opposite d i) % level d

private noncomputable def boxFloor (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (z : M.Group) (i : Fin (d.rank + 1)) : ℤ :=
  if i.val = 0 then 0 else (coords d M z i - 1) / level d

private noncomputable def finiteAction (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g : M.Group) (v : Fin (d.rank + 1) → ℤ) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced g)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) v

private theorem finiteAction_one (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (v : Fin (d.rank + 1) → ℤ) : finiteAction d M 1 v = v := by
  let h := M.toCoxeterSystem.exists_isReduced (1 : M.Group)
  have hw := Classical.choose_spec h
  have hwlen := hw.1.eq
  rw [← hw.2, M.toCoxeterSystem.length_one] at hwlen
  have hn := List.eq_nil_of_length_eq_zero hwlen.symm
  unfold finiteAction
  change (Classical.choose h).foldr _ v = v
  simp [hn]

/-- The leading alcove of the periodic column when the lower box corner of z is acted on by g.
Use residues in the interval from one through the level, so the division works at endpoints. -/
private def AtCorner (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g z u : M.Group) : Prop :=
  ∀ i, i.val ≠ 0 →
    coords d M u (opposite d i) =
      finiteAction d M g (boxFloor d M z) (opposite d i) * level d -
        ((coords d M z i - 1) % level d + 1)

private theorem level_pos (d : AffineType) : 0 < level d := by
  have hmark (j : Fin (d.rank + 1)) : 0 ≤ mark d j.val := by
    cases d with
    | A k => simp [mark]
    | B k => simp only [mark]; split_ifs <;> norm_num
    | C k => simp only [mark]; split_ifs <;> norm_num
    | D k => simp only [mark]; split_ifs <;> norm_num
    | E6 => change Fin 7 at j; fin_cases j <;> decide +kernel
    | E7 => change Fin 8 at j; fin_cases j <;> decide +kernel
    | E8 => change Fin 9 at j; fin_cases j <;> decide +kernel
    | F4 => change Fin 5 at j; fin_cases j <;> decide +kernel
    | G2 => change Fin 3 at j; fin_cases j <;> decide +kernel
  have hone : mark d (0 : Fin (d.rank + 1)).val = 1 := by
    cases d <;> simp [mark]
  have hs : mark d (0 : Fin (d.rank + 1)).val ≤ level d :=
    Finset.single_le_sum (f := fun j : Fin (d.rank + 1) => mark d j.val)
      (fun j _ => hmark j) (Finset.mem_univ 0)
  omega

private theorem opposite_finite (d : AffineType) (i : Fin (d.rank + 1)) (hi : i.val ≠ 0) :
    (opposite d i).val ≠ 0 := by
  cases d with
  | A k =>
    have him : i.val < k + 2 := i.isLt
    change (k + 2 - i.val) % (k + 2) ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | D k =>
    have him : i.val < k + 5 := i.isLt
    unfold opposite
    change (if k % 2 = 1 ∧ i.val = k + 3 then k + 4
      else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val) % (k + 5) ≠ 0
    split_ifs <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  | E6 =>
    change Fin 7 at i
    fin_cases i <;> norm_num [opposite, Fin.ofNat, AffineType.rank] at *
  | B k => simp [opposite, hi]
  | C k => simp [opposite, hi]
  | E7 => simp [opposite, hi]
  | E8 => simp [opposite, hi]
  | F4 => simp [opposite, hi]
  | G2 => simp [opposite, hi]

theorem solution : H1 := by
  intro d M y z h
  change Reflected d M y z at h
  change (∀ i, i.val ≠ 0 → level d < coords d M z i) ∧ AtCorner d M 1 z y
  have hp := level_pos d
  have splitCoord (i : Fin (d.rank + 1)) (hi : i.val ≠ 0) :
      (coords d M z i - 1) / level d = coords d M y i / level d + 1 ∧
      (coords d M z i - 1) % level d =
        level d - coords d M y (opposite d i) % level d - 1 := by
    have hmin := Int.emod_nonneg (coords d M y (opposite d i)) hp.ne'
    have hmax := Int.emod_lt_of_pos (coords d M y (opposite d i)) hp
    apply (Int.ediv_emod_unique hp).2
    refine ⟨?_, by omega, by omega⟩
    rw [(h i hi).2]
    ring
  constructor
  · intro i hi
    obtain ⟨hy, hz⟩ := h i hi
    have hq := Int.ediv_nonneg hy hp.le
    have hrem := Int.emod_lt_of_pos (coords d M y (opposite d i)) hp
    have hmul := mul_nonneg hq hp.le
    rw [hz, add_mul, two_mul]
    linarith
  · intro i hi
    have hop := opposite_finite d i hi
    rw [finiteAction_one, boxFloor, if_neg hop, (splitCoord _ hop).1, (splitCoord i hi).2]
    have he := Int.emod_add_mul_ediv (coords d M y (opposite d i)) (level d)
    linear_combination -he

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.BoxArithmetic

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 :=
  OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.BoxArithmetic.solution
