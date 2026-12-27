import OMAReductions.R_mo_199861_R1_H1_R1_H1_R2

open OMA.S_mo_199861

/-- After `2 * k` steps from `(0, 0)` heading `(1, 0)`, the ant heads horizontally
and its `x`-coordinate has the same parity as `k`. -/
private lemma even_step_parity (k : ℕ) :
    ((st 0 (1, 0) (2 * k)).dir = (1, 0) ∨ (st 0 (1, 0) (2 * k)).dir = (-1, 0)) ∧
    ZMod.cast ((st 0 (1, 0) (2 * k)).pos.1) % (2 : ℤ) = (k : ℤ) % 2 := by
  induction k with
  | zero =>
    simp [st]
  | succ k ih =>
    rcases ih with ⟨hdir, hpar⟩
    have hstep : st 0 (1, 0) (2 * (k + 1)) = step (step (st 0 (1, 0) (2 * k))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      simp [st, Function.iterate_succ_apply']
    rw [hstep]
    set s := st 0 (1, 0) (2 * k) with hs_def
    have hx : (step (step s)).pos.1 = s.pos.1 + 1 ∨ (step (step s)).pos.1 = s.pos.1 + (-1) := by
      rcases hdir with hd | hd <;>
        cases hb1 : s.black s.pos <;>
        simp only [step, hd, hb1, Bool.false_eq_true, ↓reduceIte, Prod.fst_add,
          Int.cast_zero, add_zero] <;>
        split <;> simp
    have hd' : (step (step s)).dir = (1, 0) ∨ (step (step s)).dir = (-1, 0) := by
      rcases hdir with hd | hd <;>
        cases hb1 : s.black s.pos <;>
        simp only [step, hd, hb1, Bool.false_eq_true, ↓reduceIte] <;>
        split <;> simp
    refine ⟨hd', ?_⟩
    rcases hx with hx | hx
    · have hxz : ZMod.cast (step (step s)).pos.1 = ZMod.cast s.pos.1 + (1 : ℤ) := by
        simpa [map_add, map_one] using congrArg (ZMod.castHom (dvd_zero 0) ℤ) hx
      omega
    · have hxz : ZMod.cast (step (step s)).pos.1 = ZMod.cast s.pos.1 + (-1 : ℤ) := by
        simpa [map_add, map_neg, map_one] using congrArg (ZMod.castHom (dvd_zero 0) ℤ) hx
      omega

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H1_R2.H2 := by
  intro t ht hsym
  exfalso
  let k := t / 2
  have hk_eq : t = 2 * k := by omega
  have hk_odd : k % 2 = 1 := by omega
  rw [hk_eq] at hsym
  have hpos : (st 0 (1, 0) (2 * k)).pos = 0 :=
    OMA.R_mo_199861_R1_H1_R1.position_of_symmetry (1, 0) (Or.inl rfl) k hsym
  have hx0 : ZMod.cast (st 0 (1, 0) (2 * k)).pos.1 = (0 : ℤ) := by
    have := congrArg Prod.fst hpos
    simpa using congrArg (ZMod.castHom (dvd_zero 0) ℤ) this
  have hpar := (even_step_parity k).2
  omega
