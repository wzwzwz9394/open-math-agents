import OMAReductions.R_mo_199861_R1_H1_R1_H2_R1

open OMA.S_mo_199861

/-- After `2 * k` steps from `(0, 0)` heading `(0, 1)`, the ant heads vertically
and its `y`-coordinate in `ZMod 6` has the same parity as `k`. -/
private lemma even_step_parity (k : ℕ) :
    ((st 0 (0, 1) (2 * k)).dir = (0, 1) ∨ (st 0 (0, 1) (2 * k)).dir = (0, -1)) ∧
    (st 0 (0, 1) (2 * k)).pos.2.val % 2 = k % 2 := by
  induction k with
  | zero =>
    simp [st]
  | succ k ih =>
    rcases ih with ⟨hdir, hpar⟩
    have hstep : st 0 (0, 1) (2 * (k + 1)) = step (step (st 0 (0, 1) (2 * k))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp [st, Function.iterate_succ_apply']
    rw [hstep]
    set s := st 0 (0, 1) (2 * k) with hs_def
    have hy : (step (step s)).pos.2 = s.pos.2 + 1 ∨ (step (step s)).pos.2 = s.pos.2 + (-1) := by
      rcases hdir with hd | hd <;>
        cases hb1 : s.black s.pos <;>
        simp only [step, hd, hb1, Bool.false_eq_true, ↓reduceIte, Prod.snd_add,
          Int.cast_zero, add_zero] <;>
        split <;> simp
    have hd' : (step (step s)).dir = (0, 1) ∨ (step (step s)).dir = (0, -1) := by
      rcases hdir with hd | hd <;>
        cases hb1 : s.black s.pos <;>
        simp only [step, hd, hb1, Bool.false_eq_true, ↓reduceIte] <;>
        split <;> simp
    refine ⟨hd', ?_⟩
    rcases hy with hy | hy
    · rw [hy, ZMod.val_add]
      change (s.pos.2.val + 1) % 6 % 2 = (k + 1) % 2
      omega
    · rw [hy, ZMod.val_add]
      change (s.pos.2.val + 5) % 6 % 2 = (k + 1) % 2
      omega

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H2_R1.H2 := by
  intro t ht hsym
  exfalso
  let k := t / 2
  have hk_eq : t = 2 * k := by omega
  have hk_odd : k % 2 = 1 := by omega
  rw [hk_eq] at hsym
  have hpos : (st 0 (0, 1) (2 * k)).pos = 0 :=
    OMA.R_mo_199861_R1_H1_R1.position_of_symmetry (0, 1) (Or.inr rfl) k hsym
  have hy0 : (st 0 (0, 1) (2 * k)).pos.2.val = 0 := by
    rw [hpos]
    rfl
  have hpar := (even_step_parity k).2
  omega
