import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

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

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def PairData (m : ℕ) (a b : ℤ) : Prop :=
  (m = 2 ∧ a = 0 ∧ b = 0) ∨
  (m = 3 ∧ a = -1 ∧ b = -1) ∨
  (m = 4 ∧ a = -1 ∧ b = -2) ∨
  (m = 4 ∧ a = -2 ∧ b = -1) ∨
  (m = 6 ∧ a = -1 ∧ b = -3) ∨
  (m = 6 ∧ a = -3 ∧ b = -1)

private theorem PairData.swap {m a b} (h : PairData m a b) : PairData m b a := by
  unfold PairData at *
  tauto

private theorem exponent_symm (d : AffineType) (i j : Node d) :
    d.exponent i j = d.exponent j i := by
  by_cases h : i = j
  · rw [h]
  · simp [AffineType.exponent, h, Ne.symm h, min_comm, max_comm]

private theorem cartan_diag (d : AffineType) (i : Node d) : cartan d i i = 2 := by
  simp [cartan, AffineType.exponent]

private theorem edges (d : AffineType) (hd : d ≠ .A 0) {i j : ℕ}
    (h : i < j) (hj : j ≤ d.rank) :
    let m := d.edgeLabel i j
    let value := fun s => match m with
      | 1 => (2 : ℤ)
      | 3 => -1
      | 4 => if isShort d s then -2 else -1
      | 6 => if isShort d s then -3 else -1
      | _ => 0
    PairData m (value i) (value j) := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k =>
      simp only [AffineType.edgeLabel]
      split_ifs <;> simp [PairData]
  | B k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | C k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | D k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp [PairData]
  | E6 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E7 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E8 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | F4 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | G2 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]

private theorem pairData (d : AffineType) (hd : d ≠ .A 0) (i j : Node d) (h : i ≠ j) :
    PairData (d.exponent i j) (cartan d i j) (cartan d j i) := by
  have forward (s t : Node d) (hst : s.val < t.val) :
      PairData (d.exponent s t) (cartan d s t) (cartan d t s) := by
    have hne : s ≠ t := fun he => (Nat.ne_of_lt hst) (congrArg Fin.val he)
    have he : d.exponent s t = d.edgeLabel s.val t.val := by
      simp [AffineType.exponent, hne, min_eq_left hst.le, max_eq_right hst.le]
    simpa only [cartan, ← exponent_symm d s t, he] using
      edges d hd hst (Nat.le_of_lt_succ t.isLt)
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
  · exact forward i j hlt
  · rw [exponent_symm]
    exact (forward j i hgt).swap

private def reflection (d : AffineType) (i : Node d) : Equiv.Perm (Point d) where
  toFun := reflect d i
  invFun := reflect d i
  left_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring
  right_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring

private theorem reflection_apply (d : AffineType) (s : Node d) (v : Point d) (i : Node d) :
    reflection d s v i = v i - cartan d s i * v s := rfl

private theorem pair_power (d : AffineType) {i j : Node d} {m : ℕ}
    (h : PairData m (cartan d i j) (cartan d j i)) :
    (reflection d i * reflection d j) ^ m = 1 := by
  apply Equiv.ext
  intro v
  funext k
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ |
    ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  all_goals
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      reflection_apply, cartan_diag, ha, hb]
    ring

private theorem action_exists : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro d hd M hm
  have h : M.IsLiftable (reflection d) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hm, AffineType.exponent, if_pos rfl, pow_one]
      apply Equiv.ext
      intro v
      exact (reflection d i).left_inv v
    · rw [hm]
      exact pair_power d (pairData d hd i j hij)
  refine ⟨M.toCoxeterSystem.lift ⟨reflection d, h⟩, ?_⟩
  intro s v
  rw [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
  rfl

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2.action_exists
