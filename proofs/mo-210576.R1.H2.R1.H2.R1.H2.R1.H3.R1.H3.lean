import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step mo-210576.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3: hypothesis H3 of reduction mo-210576.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @amp2600
-- H3 := ∀ (V : Type) (n : Equiv.Perm V) (m : V → V) (y a : V → ZMod 3),     (∀ v, y (m v) = -y v) →     (∀ v, ((y v = 1 → a v = 0) ∧ (y v = 2 → a v ≠ 2)) ∧       a (n v) = a v + (1 - y v)) →     ∃ r : V → Fin 8, ∀ v,       (r v = 0 ↔ r (n v) = 1) ∧ (r v = 1 ↔ r (n v) = 2) ∧       (r v = 3 ↔ r (n v) = 4) ∧ (r v = 6 ↔ r (n v) = 5) ∧       (r v = 7 ↔ r (m v) = 3 ∨ r (m v) = 5)

-- The possible blocks from zero to zero have labels 1, 02, 20 and 000.
private def pathRole (l y r a : ZMod 3) : Fin 8 :=
  if y = 1 then 7
  else if y = 2 then (if a = 0 then 3 else 5)
  else if a = 0 then (if r = 2 then 6 else 0)
  else if a = 1 then 1
  else (if l = 2 then 4 else 2)

set_option maxHeartbeats 1500000 in
private lemma consecutive : ∀ (a y z : ZMod 3),
    let b := a + (1 - y)
    ((y = 1 → a = 0) ∧ (y = 2 → a ≠ 2)) →
    ((z = 1 → b = 0) ∧ (z = 2 → b ≠ 2)) →
    ∀ l r : ZMod 3,
    let i := pathRole l y z a
    let j := pathRole y z r b
    (i = 0 ↔ j = 1) ∧ (i = 1 ↔ j = 2) ∧ (i = 3 ↔ j = 4) ∧ (i = 6 ↔ j = 5) := by
  decide +kernel

private lemma across : ∀ l y r a : ZMod 3,
    (pathRole l y r a = 7 ↔ y = 1) ∧
    (pathRole l y r a = 3 ∨ pathRole l y r a = 5 ↔ -y = 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro V n m y a hm ha
  let role := fun v => pathRole (y (n.symm v)) (y v) (y (n v)) (a v)
  refine ⟨role, fun v => ?_⟩
  have edge := (ha v).2
  have valid := (ha (n v)).1
  rw [edge] at valid
  have pair := consecutive (a v) (y v) (y (n v)) (ha v).1 valid (y (n.symm v)) (y (n (n v)))
  have step : role (n v) = pathRole (y v) (y (n v)) (y (n (n v))) (a v + (1 - y v)) := by
    simp only [role, Equiv.symm_apply_apply, edge]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [step]; exact pair.1
  · rw [step]; exact pair.2.1
  · rw [step]; exact pair.2.2.1
  · rw [step]; exact pair.2.2.2
  · unfold role
    rw [(across _ _ _ _).1, (across _ _ _ _).2, hm, neg_neg]
