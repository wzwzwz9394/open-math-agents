import OMAReductions.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R9.H3.R1.H2.R1.H2.R1.H2`

We construct two explicit `FinTM2` machines in polynomial time:
1. `reassocTM`: parses `bitEncode z` into reversed `(x, w1, w2)` stacks and emits
   `bitEncode (delimit (delimit x ++ w1) ++ w2)` directly onto the output stack from back to front
   in linear time.
2. `pairGuardTM p1 p2`: parses `bitEncode z` into unary length stacks for `x`, `w1`, `w2`, and
   `delimit x ++ w1`, evaluates `p1.eval x.length` and `p2.eval (delimit x ++ w1).length` in unary
   via Horner's method, compares them against `w1.length` and `w2.length`, and cleans up all
   auxiliary stacks in polynomial time.
-/

namespace ReassocAndPairGuard

open ComplexityTheory BitstringEncoding Turing StateTransition

-- ============================================================================
-- Section 0: BitstringEncoding and StateTransition helpers
-- ============================================================================

private lemma bitEncode_list_nil :
    bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

private lemma bitEncode_list_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]

private lemma bitEncode_list_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [bitEncode_list_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) :
    bitEncode b = [b] := rfl

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def RunsIn (tm : FinTM2) (a : tm.Cfg) (b : Option tm.Cfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime tm.step a b m)

private lemma runsIn_refl (tm : FinTM2) (a : tm.Cfg) : RunsIn tm a (some a) 0 :=
  ⟨EvalsToInTime.refl tm.step a⟩

private lemma runsIn_trans {tm : FinTM2} {a b : tm.Cfg} {c : Option tm.Cfg} {m₁ m₂ : ℕ}
    (h₁ : RunsIn tm a (some b) m₁) (h₂ : RunsIn tm b c m₂) :
    RunsIn tm a c (m₂ + m₁) := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  exact ⟨EvalsToInTime.trans tm.step m₁ m₂ a b c e₁ e₂⟩

private lemma evalsToInTime_weaken {tm : FinTM2} {a : tm.Cfg} {b : Option tm.Cfg}
    {m₁ m₂ : ℕ} (h : RunsIn tm a b m₁) (hle : m₁ ≤ m₂) :
    RunsIn tm a b m₂ := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩⟩

private lemma evalsToInTime_one {tm : FinTM2} {a b : tm.Cfg}
    (hstep : tm.step a = some b) :
    RunsIn tm a (some b) 1 :=
  ⟨⟨⟨1, hstep⟩, le_rfl⟩⟩

private lemma evalsToInTime_step {tm : FinTM2} {a b : tm.Cfg} {c : Option tm.Cfg}
    {m : ℕ} (hstep : tm.step a = some b) (hrest : RunsIn tm b c m) :
    RunsIn tm a c (m + 1) :=
  runsIn_trans (evalsToInTime_one hstep) hrest

-- ============================================================================
-- Section 1: Polynomial-time TM2 for `reassoc`
-- ============================================================================

private inductive ReassocΛ : Type
  | parseX
  | parseW1
  | parseW2
  | emitW2
  | emitW1
  | emitX
  | cleanIn
  | cleanX
  | cleanW1
  deriving DecidableEq

private instance : Fintype ReassocΛ where
  elems := {.parseX, .parseW1, .parseW2, .emitW2, .emitW1, .emitX, .cleanIn, .cleanX, .cleanW1}
  complete := by intro x; cases x <;> simp

private abbrev ReassocK := Fin 5

private abbrev rkIn : ReassocK := 0
private abbrev rkX : ReassocK := 1
private abbrev rkW1 : ReassocK := 2
private abbrev rkW2 : ReassocK := 3
private abbrev rkOut : ReassocK := 4

private def reassocStmt : ReassocΛ → TM2.Stmt (fun _ : ReassocK => Bool) ReassocΛ (Option Bool)
  | .parseX =>
    .pop rkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop rkIn (fun _ o => o)
          (.pop rkIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop rkIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop rkIn (fun _ o => o)
                    (.pop rkIn (fun v _ => v)
                      (.push rkX (fun v => v.getD false) (.goto fun _ => .parseX))))
                  (.goto fun _ => .cleanIn)))
              (.goto fun _ => .parseW1))))
        (.goto fun _ => .cleanIn))
  | .parseW1 =>
    .pop rkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop rkIn (fun _ o => o)
          (.pop rkIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop rkIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop rkIn (fun _ o => o)
                    (.pop rkIn (fun v _ => v)
                      (.push rkW1 (fun v => v.getD false) (.goto fun _ => .parseW1))))
                  (.goto fun _ => .cleanIn)))
              (.goto fun _ => .parseW2))))
        (.goto fun _ => .cleanIn))
  | .parseW2 =>
    .pop rkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop rkIn (fun _ o => o)
          (.pop rkIn (fun v _ => v)
            (.push rkW2 (fun v => v.getD false) (.goto fun _ => .parseW2))))
        (.goto fun _ => .emitW2))
  | .emitW2 =>
    .pop rkW2 (fun _ o => o)
      (.branch Option.isSome
        (.push rkOut (fun _ => false)
          (.push rkOut (fun v => v.getD false)
            (.push rkOut (fun _ => true) (.goto fun _ => .emitW2))))
        (.push rkOut (fun _ => false)
          (.push rkOut (fun _ => false)
            (.push rkOut (fun _ => true) (.goto fun _ => .emitW1)))))
  | .emitW1 =>
    .pop rkW1 (fun _ o => o)
      (.branch Option.isSome
        (.push rkOut (fun _ => false)
          (.push rkOut (fun v => v.getD false)
            (.push rkOut (fun _ => true)
              (.push rkOut (fun _ => false)
                (.push rkOut (fun _ => true)
                  (.push rkOut (fun _ => true) (.goto fun _ => .emitW1)))))))
        (.push rkOut (fun _ => false)
          (.push rkOut (fun _ => false)
            (.push rkOut (fun _ => true)
              (.push rkOut (fun _ => false)
                (.push rkOut (fun _ => true)
                  (.push rkOut (fun _ => true) (.goto fun _ => .emitX))))))))
  | .emitX =>
    .pop rkX (fun _ o => o)
      (.branch Option.isSome
        (.push rkOut (fun _ => false)
          (.push rkOut (fun v => v.getD false)
            (.push rkOut (fun _ => true)
              (.push rkOut (fun _ => false)
                (.push rkOut (fun _ => true)
                  (.push rkOut (fun _ => true)
                    (.push rkOut (fun _ => false)
                      (.push rkOut (fun _ => true)
                        (.push rkOut (fun _ => true)
                          (.push rkOut (fun _ => false)
                            (.push rkOut (fun _ => true)
                              (.push rkOut (fun _ => true) (.goto fun _ => .emitX)))))))))))))
        .halt)
  | .cleanIn =>
    .pop rkIn (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .cleanIn) (.goto fun _ => .cleanX))
  | .cleanX =>
    .pop rkX (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .cleanX) (.goto fun _ => .cleanW1))
  | .cleanW1 =>
    .pop rkW1 (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .cleanW1) .halt)

private def reassocTM : FinTM2 where
  K := ReassocK
  k₀ := rkIn
  k₁ := rkOut
  Γ := fun _ => Bool
  Λ := ReassocΛ
  main := .parseX
  σ := Option Bool
  initialState := none
  m := reassocStmt

private def mkRStk (sIn sX sW1 sW2 sOut : List Bool) : ∀ _ : ReassocK, List Bool
  | ⟨0, _⟩ => sIn
  | ⟨1, _⟩ => sX
  | ⟨2, _⟩ => sW1
  | ⟨3, _⟩ => sW2
  | ⟨4, _⟩ => sOut

private lemma mkRStk_update_in (sIn sX sW1 sW2 sOut s' : List Bool) :
    Function.update (mkRStk sIn sX sW1 sW2 sOut) rkIn s' = mkRStk s' sX sW1 sW2 sOut := by
  funext k; fin_cases k <;> rfl

private lemma mkRStk_update_x (sIn sX sW1 sW2 sOut s' : List Bool) :
    Function.update (mkRStk sIn sX sW1 sW2 sOut) rkX s' = mkRStk sIn s' sW1 sW2 sOut := by
  funext k; fin_cases k <;> rfl

private lemma mkRStk_update_w1 (sIn sX sW1 sW2 sOut s' : List Bool) :
    Function.update (mkRStk sIn sX sW1 sW2 sOut) rkW1 s' = mkRStk sIn sX s' sW2 sOut := by
  funext k; fin_cases k <;> rfl

private lemma mkRStk_update_w2 (sIn sX sW1 sW2 sOut s' : List Bool) :
    Function.update (mkRStk sIn sX sW1 sW2 sOut) rkW2 s' = mkRStk sIn sX sW1 s' sOut := by
  funext k; fin_cases k <;> rfl

private lemma mkRStk_update_out (sIn sX sW1 sW2 sOut s' : List Bool) :
    Function.update (mkRStk sIn sX sW1 sW2 sOut) rkOut s' = mkRStk sIn sX sW1 sW2 s' := by
  funext k; fin_cases k <;> rfl

private lemma initList_reassoc (l : List Bool) :
    initList reassocTM l = ⟨some .parseX, none, mkRStk l [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext (k : Fin 5)
  fin_cases k <;> rfl

private lemma haltList_reassoc (l : List Bool) :
    haltList reassocTM l = ⟨none, none, mkRStk [] [] [] [] l⟩ := by
  unfold haltList
  congr 1
  funext (k : Fin 5)
  fin_cases k <;> rfl

private lemma cleanW1_run (sW1 : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .cleanW1, v, mkRStk [] [] sW1 [] []⟩
      (some (haltList reassocTM []))
      (sW1.length + 1) := by
  induction sW1 generalizing v with
  | nil =>
    exact (congrArg (fun c => RunsIn reassocTM
      ⟨some .cleanW1, v, mkRStk [] [] [] [] []⟩ (some c) 1) (haltList_reassoc []).symm).mp
      (evalsToInTime_one (by simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)))
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .cleanW1, v, mkRStk [] [] (b :: t) [] []⟩ =
        some ⟨some .cleanW1, some b, mkRStk [] [] t [] []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (ih (some b))) (by simp)

private lemma cleanX_run (sX sW1 : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .cleanX, v, mkRStk [] sX sW1 [] []⟩
      (some (haltList reassocTM []))
      (sX.length + sW1.length + 2) := by
  induction sX generalizing v with
  | nil =>
    have hstep : reassocTM.step ⟨some .cleanX, v, mkRStk [] [] sW1 [] []⟩ =
        some ⟨some .cleanW1, none, mkRStk [] [] sW1 [] []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanW1_run sW1 none)) (by simp)
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .cleanX, v, mkRStk [] (b :: t) sW1 [] []⟩ =
        some ⟨some .cleanX, some b, mkRStk [] t sW1 [] []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (ih (some b))) (by simp; try omega)

private lemma cleanIn_run (sIn sX sW1 : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .cleanIn, v, mkRStk sIn sX sW1 [] []⟩
      (some (haltList reassocTM []))
      (sIn.length + sX.length + sW1.length + 3) := by
  induction sIn generalizing v with
  | nil =>
    have hstep : reassocTM.step ⟨some .cleanIn, v, mkRStk [] sX sW1 [] []⟩ =
        some ⟨some .cleanX, none, mkRStk [] sX sW1 [] []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanX_run sX sW1 none)) (by simp)
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .cleanIn, v, mkRStk (b :: t) sX sW1 [] []⟩ =
        some ⟨some .cleanIn, some b, mkRStk t sX sW1 [] []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (ih (some b))) (by simp; try omega)

private def dblDelimitPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: dblDelimitPrefix t

private lemma dblDelimitPrefix_append (x₁ x₂ : List Bool) :
    dblDelimitPrefix (x₁ ++ x₂) = dblDelimitPrefix x₁ ++ dblDelimitPrefix x₂ := by
  induction x₁ with
  | nil => rfl
  | cons b t ih => simp [dblDelimitPrefix, ih]

private lemma dblDelimitPrefix_eq (x w1 w2 : List Bool) :
    dblDelimitPrefix x ++ (true :: false :: delimit w1 ++ w2) =
      delimit (delimit x ++ w1) ++ w2 := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change true :: true :: true :: b :: (dblDelimitPrefix t ++ (true :: false :: delimit w1 ++ w2)) =
      true :: true :: true :: b :: (delimit (delimit t ++ w1) ++ w2)
    rw [ih]

private def delimitPrefix : List Bool → List Bool
  | [] => []
  | b :: t => true :: b :: delimitPrefix t

private lemma delimitPrefix_append (l₁ l₂ : List Bool) :
    delimitPrefix (l₁ ++ l₂) = delimitPrefix l₁ ++ delimitPrefix l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih => simp [delimitPrefix, ih]

private lemma delimitPrefix_eq (w1 w2 : List Bool) :
    delimitPrefix w1 ++ (false :: w2) = delimit w1 ++ w2 := by
  induction w1 with
  | nil => rfl
  | cons b t ih =>
    change true :: b :: (delimitPrefix t ++ (false :: w2)) = true :: b :: (delimit t ++ w2)
    rw [ih]

private lemma emitX_run (sX tail : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .emitX, v, mkRStk [] sX [] [] (bitEncode tail)⟩
      (some (haltList reassocTM (bitEncode (dblDelimitPrefix sX.reverse ++ tail))))
      (sX.length + 1) := by
  induction sX generalizing tail v with
  | nil =>
    rw [haltList_reassoc]
    simpa [dblDelimitPrefix] using
      evalsToInTime_one (by simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl))
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .emitX, v, mkRStk [] (b :: t) [] [] (bitEncode tail)⟩ =
        some ⟨some .emitX, some b,
          mkRStk [] t [] [] (bitEncode (true :: true :: true :: b :: tail))⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := ih (true :: true :: true :: b :: tail) (some b)
    have heq : dblDelimitPrefix t.reverse ++ (true :: true :: true :: b :: tail) =
        dblDelimitPrefix (b :: t).reverse ++ tail := by
      rw [List.reverse_cons, dblDelimitPrefix_append]
      simp [dblDelimitPrefix, List.append_assoc]
    rw [heq] at hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)

private lemma emitW1_run (sX sW1 tail : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .emitW1, v, mkRStk [] sX sW1 [] (bitEncode tail)⟩
      (some (haltList reassocTM
        (bitEncode (dblDelimitPrefix sX.reverse ++ (true :: false :: delimitPrefix sW1.reverse ++ tail)))))
      (sW1.length + sX.length + 2) := by
  induction sW1 generalizing tail v with
  | nil =>
    have hstep : reassocTM.step ⟨some .emitW1, v, mkRStk [] sX [] [] (bitEncode tail)⟩ =
        some ⟨some .emitX, none, mkRStk [] sX [] [] (bitEncode (true :: false :: tail))⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    simpa [delimitPrefix] using
      evalsToInTime_weaken (evalsToInTime_step hstep (emitX_run sX (true :: false :: tail) none))
        (by omega)
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .emitW1, v, mkRStk [] sX (b :: t) [] (bitEncode tail)⟩ =
        some ⟨some .emitW1, some b, mkRStk [] sX t [] (bitEncode (true :: b :: tail))⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := ih (true :: b :: tail) (some b)
    have heq : dblDelimitPrefix sX.reverse ++ (true :: false :: delimitPrefix t.reverse ++ (true :: b :: tail)) =
        dblDelimitPrefix sX.reverse ++ (true :: false :: delimitPrefix (b :: t).reverse ++ tail) := by
      rw [List.reverse_cons, delimitPrefix_append]
      simp [delimitPrefix, List.append_assoc]
    have hrest' := (congrArg (fun l => RunsIn reassocTM
      ⟨some .emitW1, some b, mkRStk [] sX t [] (bitEncode (true :: b :: tail))⟩
      (some (haltList reassocTM (bitEncode l)))
      (t.length + sX.length + 2)) heq).mp hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private lemma emitW2_run (sX sW1 sW2 tail : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .emitW2, v, mkRStk [] sX sW1 sW2 (bitEncode tail)⟩
      (some (haltList reassocTM
        (bitEncode (delimit (delimit sX.reverse ++ sW1.reverse) ++ (sW2.reverse ++ tail)))))
      (sW2.length + sW1.length + sX.length + 3) := by
  induction sW2 generalizing tail v with
  | nil =>
    have hstep : reassocTM.step ⟨some .emitW2, v, mkRStk [] sX sW1 [] (bitEncode tail)⟩ =
        some ⟨some .emitW1, none, mkRStk [] sX sW1 [] (bitEncode (false :: tail))⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := emitW1_run sX sW1 (false :: tail) none
    have heq : dblDelimitPrefix sX.reverse ++
        (true :: false :: delimitPrefix sW1.reverse ++ (false :: tail)) =
        delimit (delimit sX.reverse ++ sW1.reverse) ++ tail := by
      have h1 : (true :: false :: delimitPrefix sW1.reverse) ++ (false :: tail) =
          true :: false :: (delimitPrefix sW1.reverse ++ (false :: tail)) := rfl
      rw [h1, delimitPrefix_eq]
      exact dblDelimitPrefix_eq sX.reverse sW1.reverse tail
    simp only [List.reverse_nil, List.nil_append]
    rw [← heq]
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by omega)
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .emitW2, v, mkRStk [] sX sW1 (b :: t) (bitEncode tail)⟩ =
        some ⟨some .emitW2, some b, mkRStk [] sX sW1 t (bitEncode (b :: tail))⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := ih (b :: tail) (some b)
    have heq : t.reverse ++ (b :: tail) = (b :: t).reverse ++ tail := by
      simp [List.reverse_cons, List.append_assoc]
    rw [heq] at hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)

private lemma parseW2_run (w2 sX sW1 sW2 : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .parseW2, v, mkRStk (bitEncode w2) sX sW1 sW2 []⟩
      (some (haltList reassocTM
        (bitEncode (delimit (delimit sX.reverse ++ sW1.reverse) ++ (sW2.reverse ++ w2)))))
      (2 * w2.length + sW2.length + sW1.length + sX.length + 4) := by
  induction w2 generalizing sW2 v with
  | nil =>
    have hstep : reassocTM.step ⟨some .parseW2, v, mkRStk [] sX sW1 sW2 []⟩ =
        some ⟨some .emitW2, none, mkRStk [] sX sW1 sW2 []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := emitW2_run sX sW1 sW2 [] none
    simp only [bitEncode_list_nil, List.append_nil] at hrest ⊢
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by omega)
  | cons b t ih =>
    have hstep : reassocTM.step ⟨some .parseW2, v, mkRStk (bitEncode (b :: t)) sX sW1 sW2 []⟩ =
        some ⟨some .parseW2, some b, mkRStk (bitEncode t) sX sW1 (b :: sW2) []⟩ := by
      simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := ih (b :: sW2) (some b)
    have heq : (b :: sW2).reverse ++ t = sW2.reverse ++ (b :: t) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [heq] at hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)

private lemma parseW1_run (w sX sW1 : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .parseW1, v, mkRStk (bitEncode w) sX sW1 [] []⟩
      (some (haltList reassocTM (bitEncode (match undelimit w with
        | none => []
        | some (w1, w2) => delimit (delimit sX.reverse ++ (sW1.reverse ++ w1)) ++ w2))))
      (3 * w.length + sW1.length + sX.length + 5) := by
  generalize hlen_w : w.length = len_w
  induction len_w using Nat.strongRecOn generalizing w sW1 v with
  | ind len_w ih =>
    subst hlen_w
    match w with
    | [] =>
      have hstep : reassocTM.step ⟨some .parseW1, v, mkRStk [] sX sW1 [] []⟩ =
          some ⟨some .cleanIn, none, mkRStk [] sX sW1 [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanIn_run [] sX sW1 none)) (by simp; try omega)
    | false :: rest =>
      have hstep : reassocTM.step
          ⟨some .parseW1, v, mkRStk (bitEncode (false :: rest)) sX sW1 [] []⟩ =
          some ⟨some .parseW2, some false, mkRStk (bitEncode rest) sX sW1 [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := parseW2_run rest sX sW1 [] (some false)
      have hheq : delimit (delimit sX.reverse ++ sW1.reverse) ++ (([] : List Bool).reverse ++ rest) =
          delimit (delimit sX.reverse ++ (sW1.reverse ++ [])) ++ rest := by simp
      have hrest' := (congrArg (fun l => RunsIn reassocTM
        ⟨some .parseW2, some false, mkRStk (bitEncode rest) sX sW1 [] []⟩
        (some (haltList reassocTM (bitEncode l)))
        (2 * rest.length + ([] : List Bool).length + sW1.length + sX.length + 4)) hheq).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)
    | [true] =>
      have hstep : reassocTM.step
          ⟨some .parseW1, v, mkRStk (bitEncode [true]) sX sW1 [] []⟩ =
          some ⟨some .cleanIn, none, mkRStk [] sX sW1 [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanIn_run [] sX sW1 none)) (by simp; try omega)
    | true :: b :: rest =>
      have hstep : reassocTM.step
          ⟨some .parseW1, v, mkRStk (bitEncode (true :: b :: rest)) sX sW1 [] []⟩ =
          some ⟨some .parseW1, some b, mkRStk (bitEncode rest) sX (b :: sW1) [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := ih rest.length (by simp) rest (b :: sW1) (some b) rfl
      have heq : (match undelimit rest with
          | none => []
          | some (w1, w2) => delimit (delimit sX.reverse ++ ((b :: sW1).reverse ++ w1)) ++ w2) =
          (match undelimit (true :: b :: rest) with
          | none => []
          | some (w1, w2) => delimit (delimit sX.reverse ++ (sW1.reverse ++ w1)) ++ w2) := by
        simp only [undelimit]
        cases h : undelimit rest with
        | none => rfl
        | some p => simp [List.reverse_cons, List.append_assoc]
      have hrest' := (congrArg (fun l => RunsIn reassocTM
        ⟨some .parseW1, some b, mkRStk (bitEncode rest) sX (b :: sW1) [] []⟩
        (some (haltList reassocTM (bitEncode l)))
        (3 * rest.length + (b :: sW1).length + sX.length + 5)) heq).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private lemma parseX_run (z sX : List Bool) (v : Option Bool) :
    RunsIn reassocTM
      ⟨some .parseX, v, mkRStk (bitEncode z) sX [] [] []⟩
      (some (haltList reassocTM (bitEncode (match undelimit z with
        | none => []
        | some (x, w) =>
          match undelimit w with
          | none => []
          | some (w1, w2) => delimit (delimit (sX.reverse ++ x) ++ w1) ++ w2))))
      (3 * z.length + sX.length + 6) := by
  generalize hlen_z : z.length = len_z
  induction len_z using Nat.strongRecOn generalizing z sX v with
  | ind len_z ih =>
    subst hlen_z
    match z with
    | [] =>
      have hstep : reassocTM.step ⟨some .parseX, v, mkRStk [] sX [] [] []⟩ =
          some ⟨some .cleanIn, none, mkRStk [] sX [] [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanIn_run [] sX [] none)) (by simp; try omega)
    | false :: rest =>
      have hstep : reassocTM.step
          ⟨some .parseX, v, mkRStk (bitEncode (false :: rest)) sX [] [] []⟩ =
          some ⟨some .parseW1, some false, mkRStk (bitEncode rest) sX [] [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := parseW1_run rest sX [] (some false)
      have hheq : (match undelimit rest with
          | none => []
          | some (w1, w2) => delimit (delimit sX.reverse ++ (([] : List Bool).reverse ++ w1)) ++ w2) =
          (match undelimit (false :: rest) with
          | none => []
          | some (x, w) =>
            match undelimit w with
            | none => []
            | some (w1, w2) => delimit (delimit (sX.reverse ++ x) ++ w1) ++ w2) := by
        simp only [undelimit]
        cases undelimit rest <;> simp
      have hrest' := (congrArg (fun l => RunsIn reassocTM
        ⟨some .parseW1, some false, mkRStk (bitEncode rest) sX [] [] []⟩
        (some (haltList reassocTM (bitEncode l)))
        (3 * rest.length + ([] : List Bool).length + sX.length + 5)) hheq).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)
    | [true] =>
      have hstep : reassocTM.step
          ⟨some .parseX, v, mkRStk (bitEncode [true]) sX [] [] []⟩ =
          some ⟨some .cleanIn, none, mkRStk [] sX [] [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      exact evalsToInTime_weaken (evalsToInTime_step hstep (cleanIn_run [] sX [] none)) (by simp; try omega)
    | true :: b :: rest =>
      have hstep : reassocTM.step
          ⟨some .parseX, v, mkRStk (bitEncode (true :: b :: rest)) sX [] [] []⟩ =
          some ⟨some .parseX, some b, mkRStk (bitEncode rest) (b :: sX) [] [] []⟩ := by
        simp [reassocTM, FinTM2.step, TM2.step, reassocStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkRStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := ih rest.length (by simp) rest (b :: sX) (some b) rfl
      have heq : (match undelimit rest with
          | none => []
          | some (x, w) =>
            match undelimit w with
            | none => []
            | some (w1, w2) => delimit (delimit ((b :: sX).reverse ++ x) ++ w1) ++ w2) =
          (match undelimit (true :: b :: rest) with
          | none => []
          | some (x, w) =>
            match undelimit w with
            | none => []
            | some (w1, w2) => delimit (delimit (sX.reverse ++ x) ++ w1) ++ w2) := by
        simp only [undelimit]
        cases h : undelimit rest with
        | none => rfl
        | some p =>
          simp only [Option.map_some]
          cases h2 : undelimit p.2 with
          | none => rfl
          | some q => simp [List.reverse_cons, List.append_assoc]
      have hrest' := (congrArg (fun l => RunsIn reassocTM
        ⟨some .parseX, some b, mkRStk (bitEncode rest) (b :: sX) [] [] []⟩
        (some (haltList reassocTM (bitEncode l)))
        (3 * rest.length + (b :: sX).length + 6)) heq).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private theorem reassoc_isPolyTime :
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => []
      | some (x, w) =>
        match undelimit w with
        | none => []
        | some (w1, w2) => delimit (delimit x ++ w1) ++ w2) := by
  refine ⟨{
    tm := reassocTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 6
    outputsFun := fun z => by
      have hgoal : RunsIn reassocTM (initList reassocTM (bitEncode z))
          (some (haltList reassocTM (bitEncode (match undelimit z with
            | none => []
            | some (x, w) =>
              match undelimit w with
              | none => []
              | some (w1, w2) => delimit (delimit x ++ w1) ++ w2))))
          ((Polynomial.X + Polynomial.C 6).eval (bitEncode z).length) := by
        rw [initList_reassoc]
        have h := parseX_run z [] none
        have hheq : (match undelimit z with
            | none => []
            | some (x, w) =>
              match undelimit w with
              | none => []
              | some (w1, w2) => delimit (delimit (([] : List Bool).reverse ++ x) ++ w1) ++ w2) =
            (match undelimit z with
            | none => []
            | some (x, w) =>
              match undelimit w with
              | none => []
              | some (w1, w2) => delimit (delimit x ++ w1) ++ w2) := by
          cases undelimit z with
          | none => rfl
          | some p =>
            rcases p with ⟨x, w⟩
            dsimp only
            cases undelimit w <;> simp
        have h' := (congrArg (fun l => RunsIn reassocTM
          ⟨some .parseX, none, mkRStk (bitEncode z) [] [] [] []⟩
          (some (haltList reassocTM (bitEncode l)))
          (3 * z.length + ([] : List Bool).length + 6)) hheq).mp h
        refine evalsToInTime_weaken h' ?_
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          bitEncode_list_length, List.length_nil, add_zero, le_refl]
      have hfin := Classical.choice hgoal
      have heq1 : initList reassocTM (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
          initList reassocTM (bitEncode z) :=
        congrArg (initList reassocTM) (List.map_id (bitEncode z))
      have heq2 : Option.map (haltList reassocTM)
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (match undelimit z with
              | none => []
              | some (x, w) =>
                match undelimit w with
                | none => []
                | some (w1, w2) => delimit (delimit x ++ w1) ++ w2)))) =
          some (haltList reassocTM (bitEncode (match undelimit z with
            | none => []
            | some (x, w) =>
              match undelimit w with
              | none => []
              | some (w1, w2) => delimit (delimit x ++ w1) ++ w2))) := by
        simp only [Option.map_some]
        exact congrArg (some ∘ haltList reassocTM) (List.map_id _)
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode z = bitEncode z from rfl]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

-- ============================================================================
-- Section 2: Polynomial-time TM2 for `pairGuard p1 p2`
-- ============================================================================

private def polyMaxCoeff (p : Polynomial ℕ) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup (fun i => p.coeff i)

private lemma coeff_le_polyMaxCoeff (p : Polynomial ℕ) (i : ℕ) (hi : i ≤ p.natDegree) :
    p.coeff i ≤ polyMaxCoeff p :=
  Finset.le_sup (f := fun j => p.coeff j) (Finset.mem_range.mpr (by omega))

private inductive GuardΛ (d₁ M₁ d₂ M₂ : ℕ) : Type
  | parseX
  | parseW1
  | parseW2
  -- Phase 1: evaluate p1 on sX into sAcc, remaining degree k from d₁ down to 0
  | addC1 (k : Fin (d₁ + 1)) (rem : Fin (M₁ + 1))
  | mul1 (k : Fin d₁)
  | copy1 (k : Fin d₁)
  | rest1 (k : Fin d₁)
  | move1 (k : Fin d₁)
  | cmp1
  | clearAcc
  -- Phase 2: evaluate p2 on sU into sAcc, remaining degree k from d₂ down to 0
  | addC2 (k : Fin (d₂ + 1)) (rem : Fin (M₂ + 1))
  | mul2 (k : Fin d₂)
  | copy2 (k : Fin d₂)
  | rest2 (k : Fin d₂)
  | move2 (k : Fin d₂)
  | cmp2
  -- Cleanup stacks 0..7
  | clean (idx : Fin 8)
  deriving DecidableEq

private instance (d₁ M₁ d₂ M₂ : ℕ) : Fintype (GuardΛ d₁ M₁ d₂ M₂) := by
  let e : GuardΛ d₁ M₁ d₂ M₂ ≃
      (Fin 6 ⊕ (Fin (d₁ + 1) × Fin (M₁ + 1)) ⊕ (Fin 4 × Fin d₁) ⊕
        (Fin (d₂ + 1) × Fin (M₂ + 1)) ⊕ (Fin 4 × Fin d₂) ⊕ Fin 8) :=
    { toFun := fun
        | .parseX => Sum.inl 0
        | .parseW1 => Sum.inl 1
        | .parseW2 => Sum.inl 2
        | .cmp1 => Sum.inl 3
        | .clearAcc => Sum.inl 4
        | .cmp2 => Sum.inl 5
        | .addC1 k r => Sum.inr (Sum.inl (k, r))
        | .mul1 k => Sum.inr (Sum.inr (Sum.inl (0, k)))
        | .copy1 k => Sum.inr (Sum.inr (Sum.inl (1, k)))
        | .rest1 k => Sum.inr (Sum.inr (Sum.inl (2, k)))
        | .move1 k => Sum.inr (Sum.inr (Sum.inl (3, k)))
        | .addC2 k r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, r))))
        | .mul2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k)))))
        | .copy2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, k)))))
        | .rest2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, k)))))
        | .move2 k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, k)))))
        | .clean idx => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr idx))))
      invFun := fun
        | Sum.inl ⟨0, _⟩ => .parseX
        | Sum.inl ⟨1, _⟩ => .parseW1
        | Sum.inl ⟨2, _⟩ => .parseW2
        | Sum.inl ⟨3, _⟩ => .cmp1
        | Sum.inl ⟨4, _⟩ => .clearAcc
        | Sum.inl ⟨5, _⟩ => .cmp2
        | Sum.inr (Sum.inl (k, r)) => .addC1 k r
        | Sum.inr (Sum.inr (Sum.inl (⟨0, _⟩, k))) => .mul1 k
        | Sum.inr (Sum.inr (Sum.inl (⟨1, _⟩, k))) => .copy1 k
        | Sum.inr (Sum.inr (Sum.inl (⟨2, _⟩, k))) => .rest1 k
        | Sum.inr (Sum.inr (Sum.inl (⟨3, _⟩, k))) => .move1 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, r)))) => .addC2 k r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨0, _⟩, k))))) => .mul2 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨1, _⟩, k))))) => .copy2 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨2, _⟩, k))))) => .rest2 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨3, _⟩, k))))) => .move2 k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr idx)))) => .clean idx
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with i | (p | (⟨i, k⟩ | (p | (⟨i, k⟩ | idx))))
        · fin_cases i <;> rfl
        · rfl
        · fin_cases i <;> rfl
        · rfl
        · fin_cases i <;> rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

private abbrev GuardK := Fin 9

private abbrev gkIn : GuardK := 0
private abbrev gkX : GuardK := 1
private abbrev gkW1 : GuardK := 2
private abbrev gkW2 : GuardK := 3
private abbrev gkU : GuardK := 4
private abbrev gkAcc : GuardK := 5
private abbrev gkTmp : GuardK := 6
private abbrev gkBak : GuardK := 7
private abbrev gkOut : GuardK := 8

private abbrev cleanStack (idx : Fin 8) : GuardK := ⟨idx.1, by omega⟩

private def guardStmt (p1 p2 : Polynomial ℕ) :
    GuardΛ p1.natDegree (polyMaxCoeff p1) p2.natDegree (polyMaxCoeff p2) →
      TM2.Stmt (fun _ : GuardK => Bool)
        (GuardΛ p1.natDegree (polyMaxCoeff p1) p2.natDegree (polyMaxCoeff p2)) (Option Bool)
  | .parseX =>
    .pop gkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop gkIn (fun _ o => o)
          (.pop gkIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop gkIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop gkIn (fun _ o => o)
                    (.pop gkIn (fun v _ => v)
                      (.push gkX (fun _ => true)
                        (.push gkU (fun _ => true)
                          (.push gkU (fun _ => true) (.goto fun _ => .parseX))))))
                  (.push gkOut (fun _ => false) (.goto fun _ => .clean 0))))
              (.push gkU (fun _ => true) (.goto fun _ => .parseW1)))))
        (.push gkOut (fun _ => false) (.goto fun _ => .clean 0)))
  | .parseW1 =>
    .pop gkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop gkIn (fun _ o => o)
          (.pop gkIn (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.pop gkIn (fun _ o => o)
                (.branch Option.isSome
                  (.pop gkIn (fun _ o => o)
                    (.pop gkIn (fun v _ => v)
                      (.push gkW1 (fun _ => true)
                        (.push gkU (fun _ => true) (.goto fun _ => .parseW1)))))
                  (.push gkOut (fun _ => false) (.goto fun _ => .clean 0))))
              (.goto fun _ => .parseW2))))
        (.push gkOut (fun _ => false) (.goto fun _ => .clean 0)))
  | .parseW2 =>
    .pop gkIn (fun _ o => o)
      (.branch Option.isSome
        (.pop gkIn (fun _ o => o)
          (.pop gkIn (fun v _ => v)
            (.push gkW2 (fun _ => true) (.goto fun _ => .parseW2))))
        (.goto fun _ => .addC1 ⟨p1.natDegree, by omega⟩
          ⟨p1.coeff p1.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 p1.natDegree le_rfl)⟩))
  | .addC1 k rem =>
    match hrem : rem.1 with
    | 0 =>
      match hk : k.1 with
      | 0 => .goto fun _ => .cmp1
      | k' + 1 => .goto fun _ => .mul1 ⟨k', by omega⟩
    | r' + 1 =>
      .push gkAcc (fun _ => true) (.goto fun _ => .addC1 k ⟨r', by omega⟩)
  | .mul1 k =>
    .pop gkAcc (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .copy1 k) (.goto fun _ => .move1 k))
  | .copy1 k =>
    .pop gkX (fun _ o => o)
      (.branch Option.isSome
        (.push gkBak (fun _ => true) (.push gkTmp (fun _ => true) (.goto fun _ => .copy1 k)))
        (.goto fun _ => .rest1 k))
  | .rest1 k =>
    .pop gkBak (fun _ o => o)
      (.branch Option.isSome
        (.push gkX (fun _ => true) (.goto fun _ => .rest1 k))
        (.goto fun _ => .mul1 k))
  | .move1 k =>
    .pop gkTmp (fun _ o => o)
      (.branch Option.isSome
        (.push gkAcc (fun _ => true) (.goto fun _ => .move1 k))
        (.goto fun _ => .addC1 ⟨k.1, by omega⟩
          ⟨p1.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 k.1 (by omega))⟩))
  | .cmp1 =>
    .pop gkW1 (fun _ o => o)
      (.branch Option.isSome
        (.pop gkAcc (fun _ o => o)
          (.branch Option.isSome
            (.goto fun _ => .cmp1)
            (.push gkOut (fun _ => false) (.goto fun _ => .clean 0))))
        (.goto fun _ => .clearAcc))
  | .clearAcc =>
    .pop gkAcc (fun _ o => o)
      (.branch Option.isSome
        (.goto fun _ => .clearAcc)
        (.goto fun _ => .addC2 ⟨p2.natDegree, by omega⟩
          ⟨p2.coeff p2.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 p2.natDegree le_rfl)⟩))
  | .addC2 k rem =>
    match hrem : rem.1 with
    | 0 =>
      match hk : k.1 with
      | 0 => .goto fun _ => .cmp2
      | k' + 1 => .goto fun _ => .mul2 ⟨k', by omega⟩
    | r' + 1 =>
      .push gkAcc (fun _ => true) (.goto fun _ => .addC2 k ⟨r', by omega⟩)
  | .mul2 k =>
    .pop gkAcc (fun _ o => o)
      (.branch Option.isSome (.goto fun _ => .copy2 k) (.goto fun _ => .move2 k))
  | .copy2 k =>
    .pop gkU (fun _ o => o)
      (.branch Option.isSome
        (.push gkBak (fun _ => true) (.push gkTmp (fun _ => true) (.goto fun _ => .copy2 k)))
        (.goto fun _ => .rest2 k))
  | .rest2 k =>
    .pop gkBak (fun _ o => o)
      (.branch Option.isSome
        (.push gkU (fun _ => true) (.goto fun _ => .rest2 k))
        (.goto fun _ => .mul2 k))
  | .move2 k =>
    .pop gkTmp (fun _ o => o)
      (.branch Option.isSome
        (.push gkAcc (fun _ => true) (.goto fun _ => .move2 k))
        (.goto fun _ => .addC2 ⟨k.1, by omega⟩
          ⟨p2.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 k.1 (by omega))⟩))
  | .cmp2 =>
    .pop gkW2 (fun _ o => o)
      (.branch Option.isSome
        (.pop gkAcc (fun _ o => o)
          (.branch Option.isSome
            (.goto fun _ => .cmp2)
            (.push gkOut (fun _ => false) (.goto fun _ => .clean 0))))
        (.push gkOut (fun _ => true) (.goto fun _ => .clean 0)))
  | .clean idx =>
    .pop (cleanStack idx) (fun _ o => o)
      (.branch Option.isSome
        (.goto fun _ => .clean idx)
        (if h : idx.1 + 1 < 8 then
          .goto fun _ => .clean ⟨idx.1 + 1, h⟩
        else
          .halt))

private def guardTM (p1 p2 : Polynomial ℕ) : FinTM2 where
  K := GuardK
  k₀ := gkIn
  k₁ := gkOut
  Γ := fun _ => Bool
  Λ := GuardΛ p1.natDegree (polyMaxCoeff p1) p2.natDegree (polyMaxCoeff p2)
  main := .parseX
  σ := Option Bool
  initialState := none
  m := guardStmt p1 p2

private def mkGStk (sIn sX sW1 sW2 sU sAcc sTmp sBak sOut : List Bool) : ∀ _ : GuardK, List Bool
  | ⟨0, _⟩ => sIn
  | ⟨1, _⟩ => sX
  | ⟨2, _⟩ => sW1
  | ⟨3, _⟩ => sW2
  | ⟨4, _⟩ => sU
  | ⟨5, _⟩ => sAcc
  | ⟨6, _⟩ => sTmp
  | ⟨7, _⟩ => sBak
  | ⟨8, _⟩ => sOut

private lemma mkGStk_update_in (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkIn s' =
      mkGStk s' s1 s2 s3 s4 s5 s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_x (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkX s' =
      mkGStk s0 s' s2 s3 s4 s5 s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_w1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkW1 s' =
      mkGStk s0 s1 s' s3 s4 s5 s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_w2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkW2 s' =
      mkGStk s0 s1 s2 s' s4 s5 s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_u (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkU s' =
      mkGStk s0 s1 s2 s3 s' s5 s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_acc (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkAcc s' =
      mkGStk s0 s1 s2 s3 s4 s' s6 s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_tmp (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkTmp s' =
      mkGStk s0 s1 s2 s3 s4 s5 s' s7 s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_bak (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkBak s' =
      mkGStk s0 s1 s2 s3 s4 s5 s6 s' s8 := by funext k; fin_cases k <;> rfl
private lemma mkGStk_update_out (s0 s1 s2 s3 s4 s5 s6 s7 s8 s' : List Bool) :
    Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s8) gkOut s' =
      mkGStk s0 s1 s2 s3 s4 s5 s6 s7 s' := by funext k; fin_cases k <;> rfl

private lemma initList_guard (p1 p2 : Polynomial ℕ) (l : List Bool) :
    initList (guardTM p1 p2) l = ⟨some .parseX, none, mkGStk l [] [] [] [] [] [] [] []⟩ := by
  unfold initList; congr 1; funext (k : Fin 9); fin_cases k <;> rfl

private lemma haltList_guard (p1 p2 : Polynomial ℕ) (l : List Bool) :
    haltList (guardTM p1 p2) l = ⟨none, none, mkGStk [] [] [] [] [] [] [] [] l⟩ := by
  unfold haltList; congr 1; funext (k : Fin 9); fin_cases k <;> rfl

-- Generic cleanup from `clean idx`
private lemma clean_stack_drain (p1 p2 : Polynomial ℕ) (idx : Fin 8) (v : Option Bool)
    (S : ∀ _ : GuardK, List Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some (.clean idx), v, S⟩
      (some (if h : idx.1 + 1 < 8 then
        ⟨some (.clean ⟨idx.1 + 1, h⟩), none, Function.update S (cleanStack idx) []⟩
       else
        ⟨none, none, Function.update S (cleanStack idx) []⟩))
      ((S (cleanStack idx)).length + 1) := by
  generalize hL : S (cleanStack idx) = L
  induction L generalizing S v with
  | nil =>
    have hupd : Function.update S (cleanStack idx) [] = S := by
      funext k
      by_cases hk : k = cleanStack idx
      · subst hk; simp [hL]
      · simp [Function.update_of_ne hk]
    have hstep : (guardTM p1 p2).step ⟨some (.clean idx), v, S⟩ =
        some (if h : idx.1 + 1 < 8 then
          ⟨some (.clean ⟨idx.1 + 1, h⟩), none, Function.update S (cleanStack idx) []⟩
         else
          ⟨none, none, Function.update S (cleanStack idx) []⟩) := by
      split_ifs with h
      · dsimp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]
        rw [hL]
        simp only [h, ↓reduceDIte, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        rfl
      · dsimp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]
        rw [hL]
        simp only [h, ↓reduceDIte, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
        rfl
    exact evalsToInTime_one hstep
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step ⟨some (.clean idx), v, S⟩ =
        some ⟨some (.clean idx), some b, Function.update S (cleanStack idx) t⟩ := by
      dsimp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]
      rw [hL]
      simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
      rfl
    have hrest := ih (some b) (Function.update S (cleanStack idx) t) (by simp)
    have hidem : Function.update (Function.update S (cleanStack idx) t) (cleanStack idx) [] =
        Function.update S (cleanStack idx) [] := Function.update_idem _ _ _
    have hrest' := (congrArg (fun S' => RunsIn (guardTM p1 p2)
      ⟨some (.clean idx), some b, Function.update S (cleanStack idx) t⟩
      (some (if h : idx.1 + 1 < 8 then
        ⟨some (.clean ⟨idx.1 + 1, h⟩), none, S'⟩
       else
        ⟨none, none, S'⟩))
      (t.length + 1)) hidem).mp hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private lemma clean_all_run (p1 p2 : Polynomial ℕ) (s0 s1 s2 s3 s4 s5 s6 s7 sOut : List Bool)
    (v : Option Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some (.clean 0), v, mkGStk s0 s1 s2 s3 s4 s5 s6 s7 sOut⟩
      (some (haltList (guardTM p1 p2) sOut))
      (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + s6.length + s7.length + 8) := by
  have h0 := clean_stack_drain p1 p2 0 v (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 sOut)
  simp only [show (0 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h0
  have h0' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 0), v, mkGStk s0 s1 s2 s3 s4 s5 s6 s7 sOut⟩
    (some ⟨some (.clean 1), none, S⟩) (s0.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk s0 s1 s2 s3 s4 s5 s6 s7 sOut) (cleanStack 0) [] =
      mkGStk [] s1 s2 s3 s4 s5 s6 s7 sOut)).mp h0
  have h1 := clean_stack_drain p1 p2 1 none (mkGStk [] s1 s2 s3 s4 s5 s6 s7 sOut)
  simp only [show (1 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h1
  have h1' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 1), none, mkGStk [] s1 s2 s3 s4 s5 s6 s7 sOut⟩
    (some ⟨some (.clean 2), none, S⟩) (s1.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] s1 s2 s3 s4 s5 s6 s7 sOut) (cleanStack 1) [] =
      mkGStk [] [] s2 s3 s4 s5 s6 s7 sOut)).mp h1
  have h2 := clean_stack_drain p1 p2 2 none (mkGStk [] [] s2 s3 s4 s5 s6 s7 sOut)
  simp only [show (2 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h2
  have h2' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 2), none, mkGStk [] [] s2 s3 s4 s5 s6 s7 sOut⟩
    (some ⟨some (.clean 3), none, S⟩) (s2.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] [] s2 s3 s4 s5 s6 s7 sOut) (cleanStack 2) [] =
      mkGStk [] [] [] s3 s4 s5 s6 s7 sOut)).mp h2
  have h3 := clean_stack_drain p1 p2 3 none (mkGStk [] [] [] s3 s4 s5 s6 s7 sOut)
  simp only [show (3 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h3
  have h3' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 3), none, mkGStk [] [] [] s3 s4 s5 s6 s7 sOut⟩
    (some ⟨some (.clean 4), none, S⟩) (s3.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] [] [] s3 s4 s5 s6 s7 sOut) (cleanStack 3) [] =
      mkGStk [] [] [] [] s4 s5 s6 s7 sOut)).mp h3
  have h4 := clean_stack_drain p1 p2 4 none (mkGStk [] [] [] [] s4 s5 s6 s7 sOut)
  simp only [show (4 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h4
  have h4' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 4), none, mkGStk [] [] [] [] s4 s5 s6 s7 sOut⟩
    (some ⟨some (.clean 5), none, S⟩) (s4.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] [] [] [] s4 s5 s6 s7 sOut) (cleanStack 4) [] =
      mkGStk [] [] [] [] [] s5 s6 s7 sOut)).mp h4
  have h5 := clean_stack_drain p1 p2 5 none (mkGStk [] [] [] [] [] s5 s6 s7 sOut)
  simp only [show (5 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h5
  have h5' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 5), none, mkGStk [] [] [] [] [] s5 s6 s7 sOut⟩
    (some ⟨some (.clean 6), none, S⟩) (s5.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] [] [] [] [] s5 s6 s7 sOut) (cleanStack 5) [] =
      mkGStk [] [] [] [] [] [] s6 s7 sOut)).mp h5
  have h6 := clean_stack_drain p1 p2 6 none (mkGStk [] [] [] [] [] [] s6 s7 sOut)
  simp only [show (6 : Fin 8).1 + 1 < 8 by decide, ↓reduceDIte] at h6
  have h6' := (congrArg (fun S => RunsIn (guardTM p1 p2)
    ⟨some (.clean 6), none, mkGStk [] [] [] [] [] [] s6 s7 sOut⟩
    (some ⟨some (.clean 7), none, S⟩) (s6.length + 1))
    (by funext (k : Fin 9); fin_cases k <;> rfl :
      Function.update (mkGStk [] [] [] [] [] [] s6 s7 sOut) (cleanStack 6) [] =
      mkGStk [] [] [] [] [] [] [] s7 sOut)).mp h6
  have h7 := clean_stack_drain p1 p2 7 none (mkGStk [] [] [] [] [] [] [] s7 sOut)
  simp only [show ¬ ((7 : Fin 8).1 + 1 < 8) by decide, ↓reduceDIte] at h7
  have h7eq : (⟨none, none, Function.update (mkGStk [] [] [] [] [] [] [] s7 sOut) (cleanStack 7) []⟩ : (guardTM p1 p2).Cfg) =
      haltList (guardTM p1 p2) sOut := by
    rw [haltList_guard]
    congr 1; funext (k : Fin 9); fin_cases k <;> rfl
  have h7' := (congrArg (fun c => RunsIn (guardTM p1 p2)
    ⟨some (.clean 7), none, mkGStk [] [] [] [] [] [] [] s7 sOut⟩ (some c) (s7.length + 1)) h7eq).mp h7
  have hall := runsIn_trans (runsIn_trans (runsIn_trans (runsIn_trans (runsIn_trans (runsIn_trans (runsIn_trans h0' h1') h2') h3') h4') h5') h6') h7'
  exact evalsToInTime_weaken hall (by omega)

-- Horner arithmetic helpers
private def hornerRem (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc + p.coeff 0
  | k + 1, acc => hornerRem p n k ((acc + p.coeff (k + 1)) * n)

private lemma hornerRem_eq (p : Polynomial ℕ) (n k acc : ℕ) :
    hornerRem p n k acc = acc * n ^ k + ∑ j ∈ Finset.range (k + 1), p.coeff j * n ^ j := by
  induction k generalizing acc with
  | zero => simp [hornerRem]
  | succ k ih =>
    simp only [hornerRem, ih, Finset.sum_range_succ, pow_succ]
    ring

private lemma hornerRem_natDegree (p : Polynomial ℕ) (n : ℕ) :
    hornerRem p n p.natDegree 0 = p.eval n := by
  rw [hornerRem_eq, zero_mul, zero_add, Polynomial.eval_eq_sum_range]

-- Phase 2: cmp2, move2, rest2, copy2, mul2, addC2
private lemma cmp2_run (p1 p2 : Polynomial ℕ) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some .cmp2, v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
      (some (haltList (guardTM p1 p2) [decide (sW2.length ≤ sAcc.length)]))
      (sX.length + sW1.length + 2 * sW2.length + sU.length + 2 * sAcc.length + 10) := by
  induction sW2 generalizing sAcc v with
  | nil =>
    have hstep : (guardTM p1 p2).step ⟨some .cmp2, v, mkGStk [] sX sW1 [] sU sAcc [] [] []⟩ =
        some ⟨some (.clean 0), none, mkGStk [] sX sW1 [] sU sAcc [] [] [true]⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hclean := clean_all_run p1 p2 [] sX sW1 [] sU sAcc [] [] [true] none
    exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp; try omega)
  | cons b2 t2 ih =>
    cases sAcc with
    | nil =>
      have hstep : (guardTM p1 p2).step
          ⟨some .cmp2, v, mkGStk [] sX sW1 (b2 :: t2) sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX sW1 t2 sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, mkGStk, Function.update,
          show gkAcc ≠ gkW2 by decide, show gkAcc ≠ gkW1 by decide]
        try (congr 1; congr 1; funext (k : Fin 9); fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX sW1 t2 sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp; try omega)
    | cons ba ta =>
      have hstep : (guardTM p1 p2).step
          ⟨some .cmp2, v, mkGStk [] sX sW1 (b2 :: t2) sU (ba :: ta) [] [] []⟩ =
          some ⟨some .cmp2, some ba, mkGStk [] sX sW1 t2 sU ta [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, mkGStk, Function.update,
          show gkAcc ≠ gkW2 by decide, show gkAcc ≠ gkW1 by decide]
        try (congr 1; congr 1; funext (k : Fin 9); fin_cases k <;> rfl)
      have hrest := ih ta (some ba)
      have hdec : decide ((b2 :: t2).length ≤ (ba :: ta).length) = decide (t2.length ≤ ta.length) := by
        simp
      have hrest' := (congrArg (fun b => RunsIn (guardTM p1 p2)
        ⟨some .cmp2, some ba, mkGStk [] sX sW1 t2 sU ta [] [] []⟩
        (some (haltList (guardTM p1 p2) [b]))
        (sX.length + sW1.length + 2 * t2.length + sU.length + 2 * ta.length + 10)) hdec.symm).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private lemma copy2_run (p1 p2 : Polynomial ℕ) (k : Fin p2.natDegree)
    (sX sW1 sW2 sU sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sTmp' sBak' v',
      sTmp'.length = sTmp.length + sU.length ∧
      sBak'.length = sBak.length + sU.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.copy2 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp sBak []⟩
        (some ⟨some (.rest2 k), v', mkGStk [] sX sW1 sW2 [] sAcc sTmp' sBak' []⟩)
        (sU.length + 1) := by
  induction sU generalizing sTmp sBak v with
  | nil =>
    refine ⟨sTmp, sBak, none, by simp, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.copy2 k), v, mkGStk [] sX sW1 sW2 (b :: t) sAcc sTmp sBak []⟩ =
        some ⟨some (.copy2 k), some b,
          mkGStk [] sX sW1 sW2 t sAcc (true :: sTmp) (true :: sBak) []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sTmp', sBak', v', h1, h2, hrest⟩ := ih (true :: sTmp) (true :: sBak) (some b)
    exact ⟨sTmp', sBak', v', by simp [h1]; omega, by simp [h2]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma rest2_run (p1 p2 : Polynomial ℕ) (k : Fin p2.natDegree)
    (sX sW1 sW2 sU sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sU' v',
      sU'.length = sU.length + sBak.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.rest2 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp sBak []⟩
        (some ⟨some (.mul2 k), v', mkGStk [] sX sW1 sW2 sU' sAcc sTmp [] []⟩)
        (sBak.length + 1) := by
  induction sBak generalizing sU v with
  | nil =>
    refine ⟨sU, none, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.rest2 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp (b :: t) []⟩ =
        some ⟨some (.rest2 k), some b,
          mkGStk [] sX sW1 sW2 (true :: sU) sAcc sTmp t []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sU', v', h1, hrest⟩ := ih (true :: sU) (some b)
    exact ⟨sU', v', by simp [h1]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma move2_run (p1 p2 : Polynomial ℕ) (k : Fin p2.natDegree)
    (sX sW1 sW2 sU sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sAcc' v',
      sAcc'.length = sAcc.length + sTmp.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.move2 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp [] []⟩
        (some ⟨some (.addC2 ⟨k.1, by omega⟩
          ⟨p2.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 k.1 (by omega))⟩),
          v', mkGStk [] sX sW1 sW2 sU sAcc' [] [] []⟩)
        (sTmp.length + 1) := by
  induction sTmp generalizing sAcc v with
  | nil =>
    refine ⟨sAcc, none, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.move2 k), v, mkGStk [] sX sW1 sW2 sU sAcc (b :: t) [] []⟩ =
        some ⟨some (.move2 k), some b,
          mkGStk [] sX sW1 sW2 sU (true :: sAcc) t [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', v', h1, hrest⟩ := ih (true :: sAcc) (some b)
    exact ⟨sAcc', v', by simp [h1]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma mul2_run (p1 p2 : Polynomial ℕ) (k : Fin p2.natDegree)
    (sX sW1 sW2 sU sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sU' sAcc' v',
      sU'.length = sU.length ∧
      sAcc'.length = sTmp.length + sAcc.length * sU.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.mul2 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp [] []⟩
        (some ⟨some (.addC2 ⟨k.1, by omega⟩
          ⟨p2.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 k.1 (by omega))⟩),
          v', mkGStk [] sX sW1 sW2 sU' sAcc' [] [] []⟩)
        (sAcc.length * (2 * sU.length + 3) + (sTmp.length + sAcc.length * sU.length) + 2) := by
  induction sAcc generalizing sU sTmp v with
  | nil =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.mul2 k), v, mkGStk [] sX sW1 sW2 sU [] sTmp [] []⟩ =
        some ⟨some (.move2 k), none, mkGStk [] sX sW1 sW2 sU [] sTmp [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', v', hlen, hmove⟩ := move2_run p1 p2 k sX sW1 sW2 sU [] sTmp none
    exact ⟨sU, sAcc', v', rfl, by simpa using hlen,
      evalsToInTime_weaken (evalsToInTime_step hstep hmove) (by simp; try omega)⟩
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.mul2 k), v, mkGStk [] sX sW1 sW2 sU (b :: t) sTmp [] []⟩ =
        some ⟨some (.copy2 k), some b, mkGStk [] sX sW1 sW2 sU t sTmp [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sTmp₁, sBak₁, v₁, htmp₁, hbak₁, hcopy⟩ := copy2_run p1 p2 k sX sW1 sW2 sU t sTmp [] (some b)
    obtain ⟨sU₁, v₂, hu₁, hrest⟩ := rest2_run p1 p2 k sX sW1 sW2 [] t sTmp₁ sBak₁ v₁
    obtain ⟨sU', sAcc', v', hu', hacc', hrec⟩ := ih sU₁ sTmp₁ v₂
    have hu1_eq : sU₁.length = sU.length := by simp at hu₁ hbak₁; omega
    have hacc_eq : sAcc'.length = sTmp.length + (t.length + 1) * sU.length := by
      rw [hacc', htmp₁, hu1_eq]; ring
    have hall := runsIn_trans (runsIn_trans (evalsToInTime_one hstep) hcopy) (runsIn_trans hrest hrec)
    refine ⟨sU', sAcc', v', by omega, by simpa using hacc_eq, evalsToInTime_weaken hall ?_⟩
    simp only [List.length_cons]
    rw [hu1_eq, htmp₁]
    have hbak_eq : sBak₁.length = sU.length := by simpa using hbak₁
    rw [hbak_eq]
    nlinarith

private lemma addC2_rem_run (p1 p2 : Polynomial ℕ) (k : Fin (p2.natDegree + 1))
    (rem : Fin (polyMaxCoeff p2 + 1)) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool) :
    ∃ sAcc',
      sAcc'.length = sAcc.length + rem.1 ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.addC2 k rem), v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
        (some ⟨some (.addC2 k ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc' [] [] []⟩)
        rem.1 := by
  obtain ⟨r, hr⟩ := rem
  induction r generalizing sAcc with
  | zero => exact ⟨sAcc, by simp, runsIn_refl _ _⟩
  | succ r ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC2 k ⟨r + 1, hr⟩), v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩ =
        some ⟨some (.addC2 k ⟨r, by omega⟩), v, mkGStk [] sX sW1 sW2 sU (true :: sAcc) [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', hlen, hrest⟩ := ih (true :: sAcc) (by omega)
    exact ⟨sAcc', by simp [hlen]; omega, evalsToInTime_step hstep hrest⟩

private def hornerTime (M n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => M + 1
  | k + 1, acc =>
      (acc + M) * (3 * n + 3) + M + 3 + hornerTime M n k ((acc + M) * n)

private lemma hornerTime_mono_acc (M n k : ℕ) {a b : ℕ} (h : a ≤ b) :
    hornerTime M n k a ≤ hornerTime M n k b := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [hornerTime]
    have h1 : (a + M) * (3 * n + 3) ≤ (b + M) * (3 * n + 3) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right h M)
    have h2 : (a + M) * n ≤ (b + M) * n :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right h M)
    have h3 := ih h2
    omega

private lemma hornerTime_le_poly (M n k acc : ℕ) :
    hornerTime M n k acc ≤ (acc + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k := by
  induction k generalizing acc with
  | zero =>
    simp only [hornerTime, pow_zero, mul_one, zero_add, one_mul]
    nlinarith
  | succ k ih =>
    simp only [hornerTime]
    have hrec := ih ((acc + M) * n)
    have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
    have hacc_le : (acc + M) * n + (k + 1) * M + 1 ≤ (acc + (k + 2) * M + 1) * (n + 1) := by
      have : (k + 1) * M ≤ (k + 1) * M * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have hstep1 : ((acc + M) * n + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k ≤
        (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ (k + 1) := by
      rw [pow_succ']
      calc ((acc + M) * n + (k + 1) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ k
          ≤ ((acc + (k + 2) * M + 1) * (n + 1)) * (k + 1) * (3 * n + 4) * (n + 1) ^ k := by
            gcongr
        _ = (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * ((n + 1) * (n + 1) ^ k) := by ring
    have hstep2 : (acc + M) * (3 * n + 3) + M + 3 ≤
        (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) := by
      have hpow1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 1) (by omega)
      have h0 : (acc + M) * (3 * n + 3) + M + 3 ≤ (acc + (k + 2) * M + 1) * (3 * n + 4) := by
        have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (by omega)
        nlinarith
      calc (acc + M) * (3 * n + 3) + M + 3
          ≤ (acc + (k + 2) * M + 1) * (3 * n + 4) := h0
        _ = (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * 1 := by ring
        _ ≤ (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) :=
            Nat.mul_le_mul_left _ hpow1
    have hsum : (acc + (k + 2) * M + 1) * 1 * (3 * n + 4) * (n + 1) ^ (k + 1) +
        (acc + (k + 2) * M + 1) * (k + 1) * (3 * n + 4) * (n + 1) ^ (k + 1) =
        (acc + (k + 2) * M + 1) * (k + 2) * (3 * n + 4) * (n + 1) ^ (k + 1) := by ring
    exact le_trans (Nat.add_le_add hstep2 (le_trans hrec hstep1)) (le_of_eq hsum)

private lemma horner2_run (p1 p2 : Polynomial ℕ) :
    ∀ (k : ℕ) (hk : k ≤ p2.natDegree) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool),
    ∃ sU' sAcc' v',
      sU'.length = sU.length ∧
      sAcc'.length = hornerRem p2 sU.length k sAcc.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.addC2 ⟨k, by omega⟩
          ⟨p2.coeff k, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 k hk)⟩),
          v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
        (some ⟨some .cmp2, v', mkGStk [] sX sW1 sW2 sU' sAcc' [] [] []⟩)
        (hornerTime (polyMaxCoeff p2) sU.length k sAcc.length) := by
  intro k
  induction k with
  | zero =>
    intro hk sX sW1 sW2 sU sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := addC2_rem_run p1 p2 ⟨0, by omega⟩
      ⟨p2.coeff 0, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 0 hk)⟩ sX sW1 sW2 sU sAcc v
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC2 ⟨0, by omega⟩ ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ =
        some ⟨some .cmp2, v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ := by
      simp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]; rfl
    have hcoeff : p2.coeff 0 ≤ polyMaxCoeff p2 := coeff_le_polyMaxCoeff p2 0 hk
    refine ⟨sU, sAcc₁, v, rfl, by simpa [hornerRem] using hlen₁,
      evalsToInTime_weaken (runsIn_trans hadd (evalsToInTime_one hstep)) ?_⟩
    simp only [hornerTime]; omega
  | succ k ih =>
    intro hk sX sW1 sW2 sU sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := addC2_rem_run p1 p2 ⟨k + 1, by omega⟩
      ⟨p2.coeff (k + 1), Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 (k + 1) hk)⟩ sX sW1 sW2 sU sAcc v
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC2 ⟨k + 1, by omega⟩ ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ =
        some ⟨some (.mul2 ⟨k, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ := by
      simp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]; rfl
    obtain ⟨sU₁, sAcc₂, v₁, hu₁, hacc₂, hmul⟩ := mul2_run p1 p2 ⟨k, by omega⟩ sX sW1 sW2 sU sAcc₁ [] v
    obtain ⟨sU', sAcc', v', hu', hacc', hrec⟩ := ih (by omega) sX sW1 sW2 sU₁ sAcc₂ v₁
    have hlen_acc₂ : sAcc₂.length = (sAcc.length + p2.coeff (k + 1)) * sU.length := by
      simpa [hlen₁] using hacc₂
    have hfinal_len : sAcc'.length = hornerRem p2 sU.length (k + 1) sAcc.length := by
      rw [hacc', hu₁, hlen_acc₂]; rfl
    have hall := runsIn_trans (runsIn_trans (runsIn_trans hadd (evalsToInTime_one hstep)) hmul) hrec
    refine ⟨sU', sAcc', v', by omega, hfinal_len, evalsToInTime_weaken hall ?_⟩
    rw [hu₁, hlen₁, hlen_acc₂]
    have hcoeff : p2.coeff (k + 1) ≤ polyMaxCoeff p2 := coeff_le_polyMaxCoeff p2 (k + 1) hk
    have hmono : hornerTime (polyMaxCoeff p2) sU.length k
        ((sAcc.length + p2.coeff (k + 1)) * sU.length) ≤
        hornerTime (polyMaxCoeff p2) sU.length k ((sAcc.length + polyMaxCoeff p2) * sU.length) :=
      hornerTime_mono_acc _ _ _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hcoeff _))
    simp only [hornerTime]
    nlinarith

-- Phase 1: clearAcc, cmp1, copy1, rest1, move1, mul1, addC1, horner1
private lemma clearAcc_run (p1 p2 : Polynomial ℕ) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some .clearAcc, v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
      (some (haltList (guardTM p1 p2) [decide (sW2.length ≤ p2.eval sU.length)]))
      (sAcc.length + hornerTime (polyMaxCoeff p2) sU.length p2.natDegree 0 +
        sX.length + sW1.length + 2 * sW2.length + sU.length + 2 * p2.eval sU.length + 12) := by
  induction sAcc generalizing v with
  | nil =>
    have hstep : (guardTM p1 p2).step
        ⟨some .clearAcc, v, mkGStk [] sX sW1 sW2 sU [] [] [] []⟩ =
        some ⟨some (.addC2 ⟨p2.natDegree, by omega⟩
          ⟨p2.coeff p2.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p2 p2.natDegree le_rfl)⟩),
          none, mkGStk [] sX sW1 sW2 sU [] [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sU', sAcc', v', hu', hacc', hhorner⟩ :=
      horner2_run p1 p2 p2.natDegree le_rfl sX sW1 sW2 sU [] none
    have hcmp := cmp2_run p1 p2 sX sW1 sW2 sU' sAcc' v'
    have hacc_eval : sAcc'.length = p2.eval sU.length := by
      simpa [hornerRem_natDegree] using hacc'
    rw [hacc_eval, hu'] at hcmp
    exact evalsToInTime_weaken (runsIn_trans (evalsToInTime_one hstep) (runsIn_trans hhorner hcmp)) (by simp; try omega)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some .clearAcc, v, mkGStk [] sX sW1 sW2 sU (b :: t) [] [] []⟩ =
        some ⟨some .clearAcc, some b, mkGStk [] sX sW1 sW2 sU t [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    exact evalsToInTime_weaken (evalsToInTime_step hstep (ih (some b))) (by simp; try omega)

private lemma cmp1_run (p1 p2 : Polynomial ℕ) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some .cmp1, v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
      (some (haltList (guardTM p1 p2)
        [decide (sW1.length ≤ sAcc.length) && decide (sW2.length ≤ p2.eval sU.length)]))
      (hornerTime (polyMaxCoeff p2) sU.length p2.natDegree 0 +
        sX.length + 2 * sW1.length + 2 * sW2.length + sU.length +
        2 * sAcc.length + 2 * p2.eval sU.length + 14) := by
  induction sW1 generalizing sAcc v with
  | nil =>
    have hstep : (guardTM p1 p2).step ⟨some .cmp1, v, mkGStk [] sX [] sW2 sU sAcc [] [] []⟩ =
        some ⟨some .clearAcc, none, mkGStk [] sX [] sW2 sU sAcc [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hclear := clearAcc_run p1 p2 sX [] sW2 sU sAcc none
    exact evalsToInTime_weaken (evalsToInTime_step hstep hclear) (by simp; try omega)
  | cons b1 t1 ih =>
    cases sAcc with
    | nil =>
      have hstep : (guardTM p1 p2).step
          ⟨some .cmp1, v, mkGStk [] sX (b1 :: t1) sW2 sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX t1 sW2 sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, mkGStk, Function.update,
          show gkAcc ≠ gkW2 by decide, show gkAcc ≠ gkW1 by decide]
        try (congr 1; congr 1; funext (k : Fin 9); fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX t1 sW2 sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp; try omega)
    | cons ba ta =>
      have hstep : (guardTM p1 p2).step
          ⟨some .cmp1, v, mkGStk [] sX (b1 :: t1) sW2 sU (ba :: ta) [] [] []⟩ =
          some ⟨some .cmp1, some ba, mkGStk [] sX t1 sW2 sU ta [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, mkGStk, Function.update,
          show gkAcc ≠ gkW2 by decide, show gkAcc ≠ gkW1 by decide]
        try (congr 1; congr 1; funext (k : Fin 9); fin_cases k <;> rfl)
      have hrest := ih ta (some ba)
      have hdec : decide ((b1 :: t1).length ≤ (ba :: ta).length) = decide (t1.length ≤ ta.length) := by
        simp
      have hrest' := (congrArg (fun b => RunsIn (guardTM p1 p2)
        ⟨some .cmp1, some ba, mkGStk [] sX t1 sW2 sU ta [] [] []⟩
        (some (haltList (guardTM p1 p2) [b && decide (sW2.length ≤ p2.eval sU.length)]))
        (hornerTime (polyMaxCoeff p2) sU.length p2.natDegree 0 +
          sX.length + 2 * t1.length + 2 * sW2.length + sU.length +
          2 * ta.length + 2 * p2.eval sU.length + 14)) hdec.symm).mp hrest
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp; try omega)

private lemma copy1_run (p1 p2 : Polynomial ℕ) (k : Fin p1.natDegree)
    (sX sW1 sW2 sU sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sTmp' sBak' v',
      sTmp'.length = sTmp.length + sX.length ∧
      sBak'.length = sBak.length + sX.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.copy1 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp sBak []⟩
        (some ⟨some (.rest1 k), v', mkGStk [] [] sW1 sW2 sU sAcc sTmp' sBak' []⟩)
        (sX.length + 1) := by
  induction sX generalizing sTmp sBak v with
  | nil =>
    refine ⟨sTmp, sBak, none, by simp, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.copy1 k), v, mkGStk [] (b :: t) sW1 sW2 sU sAcc sTmp sBak []⟩ =
        some ⟨some (.copy1 k), some b,
          mkGStk [] t sW1 sW2 sU sAcc (true :: sTmp) (true :: sBak) []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sTmp', sBak', v', h1, h2, hrest⟩ := ih (true :: sTmp) (true :: sBak) (some b)
    exact ⟨sTmp', sBak', v', by simp [h1]; omega, by simp [h2]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma rest1_run (p1 p2 : Polynomial ℕ) (k : Fin p1.natDegree)
    (sX sW1 sW2 sU sAcc sTmp sBak : List Bool) (v : Option Bool) :
    ∃ sX' v',
      sX'.length = sX.length + sBak.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.rest1 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp sBak []⟩
        (some ⟨some (.mul1 k), v', mkGStk [] sX' sW1 sW2 sU sAcc sTmp [] []⟩)
        (sBak.length + 1) := by
  induction sBak generalizing sX v with
  | nil =>
    refine ⟨sX, none, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.rest1 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp (b :: t) []⟩ =
        some ⟨some (.rest1 k), some b,
          mkGStk [] (true :: sX) sW1 sW2 sU sAcc sTmp t []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sX', v', h1, hrest⟩ := ih (true :: sX) (some b)
    exact ⟨sX', v', by simp [h1]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma move1_run (p1 p2 : Polynomial ℕ) (k : Fin p1.natDegree)
    (sX sW1 sW2 sU sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sAcc' v',
      sAcc'.length = sAcc.length + sTmp.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.move1 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp [] []⟩
        (some ⟨some (.addC1 ⟨k.1, by omega⟩
          ⟨p1.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 k.1 (by omega))⟩),
          v', mkGStk [] sX sW1 sW2 sU sAcc' [] [] []⟩)
        (sTmp.length + 1) := by
  induction sTmp generalizing sAcc v with
  | nil =>
    refine ⟨sAcc, none, by simp, evalsToInTime_one ?_⟩
    simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.move1 k), v, mkGStk [] sX sW1 sW2 sU sAcc (b :: t) [] []⟩ =
        some ⟨some (.move1 k), some b,
          mkGStk [] sX sW1 sW2 sU (true :: sAcc) t [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', v', h1, hrest⟩ := ih (true :: sAcc) (some b)
    exact ⟨sAcc', v', by simp [h1]; omega,
      evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)⟩

private lemma mul1_run (p1 p2 : Polynomial ℕ) (k : Fin p1.natDegree)
    (sX sW1 sW2 sU sAcc sTmp : List Bool) (v : Option Bool) :
    ∃ sX' sAcc' v',
      sX'.length = sX.length ∧
      sAcc'.length = sTmp.length + sAcc.length * sX.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.mul1 k), v, mkGStk [] sX sW1 sW2 sU sAcc sTmp [] []⟩
        (some ⟨some (.addC1 ⟨k.1, by omega⟩
          ⟨p1.coeff k.1, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 k.1 (by omega))⟩),
          v', mkGStk [] sX' sW1 sW2 sU sAcc' [] [] []⟩)
        (sAcc.length * (2 * sX.length + 3) + (sTmp.length + sAcc.length * sX.length) + 2) := by
  induction sAcc generalizing sX sTmp v with
  | nil =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.mul1 k), v, mkGStk [] sX sW1 sW2 sU [] sTmp [] []⟩ =
        some ⟨some (.move1 k), none, mkGStk [] sX sW1 sW2 sU [] sTmp [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', v', hlen, hmove⟩ := move1_run p1 p2 k sX sW1 sW2 sU [] sTmp none
    exact ⟨sX, sAcc', v', rfl, by simpa using hlen,
      evalsToInTime_weaken (evalsToInTime_step hstep hmove) (by simp; try omega)⟩
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.mul1 k), v, mkGStk [] sX sW1 sW2 sU (b :: t) sTmp [] []⟩ =
        some ⟨some (.copy1 k), some b, mkGStk [] sX sW1 sW2 sU t sTmp [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sTmp₁, sBak₁, v₁, htmp₁, hbak₁, hcopy⟩ := copy1_run p1 p2 k sX sW1 sW2 sU t sTmp [] (some b)
    obtain ⟨sX₁, v₂, hx₁, hrest⟩ := rest1_run p1 p2 k [] sW1 sW2 sU t sTmp₁ sBak₁ v₁
    obtain ⟨sX', sAcc', v', hx', hacc', hrec⟩ := ih sX₁ sTmp₁ v₂
    have hx1_eq : sX₁.length = sX.length := by simp at hx₁ hbak₁; omega
    have hacc_eq : sAcc'.length = sTmp.length + (t.length + 1) * sX.length := by
      rw [hacc', htmp₁, hx1_eq]; ring
    have hall := runsIn_trans (runsIn_trans (evalsToInTime_one hstep) hcopy) (runsIn_trans hrest hrec)
    refine ⟨sX', sAcc', v', by omega, by simpa using hacc_eq, evalsToInTime_weaken hall ?_⟩
    simp only [List.length_cons]
    rw [hx1_eq, htmp₁]
    have hbak_eq : sBak₁.length = sX.length := by simpa using hbak₁
    rw [hbak_eq]
    nlinarith

private lemma addC1_rem_run (p1 p2 : Polynomial ℕ) (k : Fin (p1.natDegree + 1))
    (rem : Fin (polyMaxCoeff p1 + 1)) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool) :
    ∃ sAcc',
      sAcc'.length = sAcc.length + rem.1 ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.addC1 k rem), v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
        (some ⟨some (.addC1 k ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc' [] [] []⟩)
        rem.1 := by
  obtain ⟨r, hr⟩ := rem
  induction r generalizing sAcc with
  | zero => exact ⟨sAcc, by simp, runsIn_refl _ _⟩
  | succ r ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC1 k ⟨r + 1, hr⟩), v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩ =
        some ⟨some (.addC1 k ⟨r, by omega⟩), v, mkGStk [] sX sW1 sW2 sU (true :: sAcc) [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sAcc', hlen, hrest⟩ := ih (true :: sAcc) (by omega)
    exact ⟨sAcc', by simp [hlen]; omega, evalsToInTime_step hstep hrest⟩

private lemma horner1_run (p1 p2 : Polynomial ℕ) :
    ∀ (k : ℕ) (hk : k ≤ p1.natDegree) (sX sW1 sW2 sU sAcc : List Bool) (v : Option Bool),
    ∃ sX' sAcc' v',
      sX'.length = sX.length ∧
      sAcc'.length = hornerRem p1 sX.length k sAcc.length ∧
      RunsIn (guardTM p1 p2)
        ⟨some (.addC1 ⟨k, by omega⟩
          ⟨p1.coeff k, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 k hk)⟩),
          v, mkGStk [] sX sW1 sW2 sU sAcc [] [] []⟩
        (some ⟨some .cmp1, v', mkGStk [] sX' sW1 sW2 sU sAcc' [] [] []⟩)
        (hornerTime (polyMaxCoeff p1) sX.length k sAcc.length) := by
  intro k
  induction k with
  | zero =>
    intro hk sX sW1 sW2 sU sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := addC1_rem_run p1 p2 ⟨0, by omega⟩
      ⟨p1.coeff 0, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 0 hk)⟩ sX sW1 sW2 sU sAcc v
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC1 ⟨0, by omega⟩ ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ =
        some ⟨some .cmp1, v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ := by
      simp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]; rfl
    have hcoeff : p1.coeff 0 ≤ polyMaxCoeff p1 := coeff_le_polyMaxCoeff p1 0 hk
    refine ⟨sX, sAcc₁, v, rfl, by simpa [hornerRem] using hlen₁,
      evalsToInTime_weaken (runsIn_trans hadd (evalsToInTime_one hstep)) ?_⟩
    simp only [hornerTime]; omega
  | succ k ih =>
    intro hk sX sW1 sW2 sU sAcc v
    obtain ⟨sAcc₁, hlen₁, hadd⟩ := addC1_rem_run p1 p2 ⟨k + 1, by omega⟩
      ⟨p1.coeff (k + 1), Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 (k + 1) hk)⟩ sX sW1 sW2 sU sAcc v
    have hstep : (guardTM p1 p2).step
        ⟨some (.addC1 ⟨k + 1, by omega⟩ ⟨0, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ =
        some ⟨some (.mul1 ⟨k, by omega⟩), v, mkGStk [] sX sW1 sW2 sU sAcc₁ [] [] []⟩ := by
      simp only [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux]; rfl
    obtain ⟨sX₁, sAcc₂, v₁, hx₁, hacc₂, hmul⟩ := mul1_run p1 p2 ⟨k, by omega⟩ sX sW1 sW2 sU sAcc₁ [] v
    obtain ⟨sX', sAcc', v', hx', hacc', hrec⟩ := ih (by omega) sX₁ sW1 sW2 sU sAcc₂ v₁
    have hlen_acc₂ : sAcc₂.length = (sAcc.length + p1.coeff (k + 1)) * sX.length := by
      simpa [hlen₁] using hacc₂
    have hfinal_len : sAcc'.length = hornerRem p1 sX.length (k + 1) sAcc.length := by
      rw [hacc', hx₁, hlen_acc₂]; rfl
    have hall := runsIn_trans (runsIn_trans (runsIn_trans hadd (evalsToInTime_one hstep)) hmul) hrec
    refine ⟨sX', sAcc', v', by omega, hfinal_len, evalsToInTime_weaken hall ?_⟩
    rw [hx₁, hlen₁, hlen_acc₂]
    have hcoeff : p1.coeff (k + 1) ≤ polyMaxCoeff p1 := coeff_le_polyMaxCoeff p1 (k + 1) hk
    have hmono : hornerTime (polyMaxCoeff p1) sX.length k
        ((sAcc.length + p1.coeff (k + 1)) * sX.length) ≤
        hornerTime (polyMaxCoeff p1) sX.length k ((sAcc.length + polyMaxCoeff p1) * sX.length) :=
      hornerTime_mono_acc _ _ _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hcoeff _))
    simp only [hornerTime]
    nlinarith

-- Combined post-parse time bound
private def guardEvalBound (p1 p2 : Polynomial ℕ) (nX nW1 nW2 nU : ℕ) : ℕ :=
  hornerTime (polyMaxCoeff p1) nX p1.natDegree 0 +
  hornerTime (polyMaxCoeff p2) nU p2.natDegree 0 +
  nX + 2 * nW1 + 2 * nW2 + nU + 2 * p1.eval nX + 2 * p2.eval nU + 20

private lemma parseW2_guard_run (p1 p2 : Polynomial ℕ) (w2 sX sW1 sW2 sU : List Bool)
    (v : Option Bool) :
    RunsIn (guardTM p1 p2)
      ⟨some .parseW2, v, mkGStk (bitEncode w2) sX sW1 sW2 sU [] [] [] []⟩
      (some (haltList (guardTM p1 p2)
        [decide (sW1.length ≤ p1.eval sX.length) &&
         decide (sW2.length + w2.length ≤ p2.eval sU.length)]))
      (w2.length + guardEvalBound p1 p2 sX.length sW1.length (sW2.length + w2.length) sU.length) := by
  induction w2 generalizing sW2 v with
  | nil =>
    have hstep : (guardTM p1 p2).step
        ⟨some .parseW2, v, mkGStk [] sX sW1 sW2 sU [] [] [] []⟩ =
        some ⟨some (.addC1 ⟨p1.natDegree, by omega⟩
          ⟨p1.coeff p1.natDegree, Nat.lt_succ_of_le (coeff_le_polyMaxCoeff p1 p1.natDegree le_rfl)⟩),
          none, mkGStk [] sX sW1 sW2 sU [] [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    obtain ⟨sX', sAcc', v', hx', hacc', hhorner⟩ :=
      horner1_run p1 p2 p1.natDegree le_rfl sX sW1 sW2 sU [] none
    have hcmp := cmp1_run p1 p2 sX' sW1 sW2 sU sAcc' v'
    have hacc_eval : sAcc'.length = p1.eval sX.length := by
      simpa [hornerRem_natDegree] using hacc'
    rw [hacc_eval, hx'] at hcmp
    exact evalsToInTime_weaken (runsIn_trans (evalsToInTime_one hstep) (runsIn_trans hhorner hcmp))
      (by simp [guardEvalBound]; omega)
  | cons b t ih =>
    have hstep : (guardTM p1 p2).step
        ⟨some .parseW2, v, mkGStk (bitEncode (b :: t)) sX sW1 sW2 sU [] [] [] []⟩ =
        some ⟨some .parseW2, some b, mkGStk (bitEncode t) sX sW1 (true :: sW2) sU [] [] [] []⟩ := by
      simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
    have hrest := ih (true :: sW2) (some b)
    have hlen : (true :: sW2).length + t.length = sW2.length + (b :: t).length := by simp; omega
    rw [hlen] at hrest
    exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp; try omega)

private lemma hornerTime_mono_n (M : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k a, hornerTime M n₁ k a ≤ hornerTime M n₂ k a
  | 0, _ => le_rfl
  | k + 1, a => by
    simp only [hornerTime]
    have h1 : (a + M) * (3 * n₁ + 3) ≤ (a + M) * (3 * n₂ + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : hornerTime M n₁ k ((a + M) * n₁) ≤ hornerTime M n₂ k ((a + M) * n₁) :=
      hornerTime_mono_n M h k _
    have h3 : hornerTime M n₂ k ((a + M) * n₁) ≤ hornerTime M n₂ k ((a + M) * n₂) :=
      hornerTime_mono_acc M n₂ k (Nat.mul_le_mul_left _ h)
    omega

private lemma guardEvalBound_mono (p1 p2 : Polynomial ℕ)
    {x₁ x₂ w1₁ w1₂ w2₁ w2₂ u₁ u₂ : ℕ}
    (hx : x₁ ≤ x₂) (hw1 : w1₁ ≤ w1₂) (hw2 : w2₁ ≤ w2₂) (hu : u₁ ≤ u₂) :
    guardEvalBound p1 p2 x₁ w1₁ w2₁ u₁ ≤ guardEvalBound p1 p2 x₂ w1₂ w2₂ u₂ := by
  unfold guardEvalBound
  have h1 := hornerTime_mono_n (polyMaxCoeff p1) hx p1.natDegree 0
  have h2 := hornerTime_mono_n (polyMaxCoeff p2) hu p2.natDegree 0
  have h3 := poly_eval_mono p1 hx
  have h4 := poly_eval_mono p2 hu
  omega

private lemma parseW1_guard_run (p1 p2 : Polynomial ℕ) (w sX sW1 sU : List Bool) (v : Option Bool)
    (hsU : sU.length = 2 * sX.length + 1 + sW1.length) :
    RunsIn (guardTM p1 p2)
      ⟨some .parseW1, v, mkGStk (bitEncode w) sX sW1 [] sU [] [] [] []⟩
      (some (haltList (guardTM p1 p2) [match undelimit w with
        | none => false
        | some (w1, w2) =>
          decide (sW1.length + w1.length ≤ p1.eval sX.length) &&
          decide (w2.length ≤ p2.eval (2 * sX.length + 1 + (sW1.length + w1.length)))]))
      (w.length + guardEvalBound p1 p2 sX.length (sW1.length + w.length) w.length
        (2 * sX.length + 1 + sW1.length + w.length)) := by
  generalize hlen_w : w.length = len_w
  induction len_w using Nat.strongRecOn generalizing w sW1 sU v with
  | ind len_w ih =>
    subst hlen_w
    match w with
    | [] =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseW1, v, mkGStk [] sX sW1 [] sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX sW1 [] sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX sW1 [] sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp [guardEvalBound, hsU]; omega)
    | false :: rest =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseW1, v, mkGStk (bitEncode (false :: rest)) sX sW1 [] sU [] [] [] []⟩ =
          some ⟨some .parseW2, some false, mkGStk (bitEncode rest) sX sW1 [] sU [] [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := parseW2_guard_run p1 p2 rest sX sW1 [] sU (some false)
      have hmono := guardEvalBound_mono p1 p2 (le_rfl (a := sX.length))
        (show sW1.length ≤ sW1.length + (false :: rest).length by simp)
        (show 0 + rest.length ≤ (false :: rest).length by simp)
        (show sU.length ≤ 2 * sX.length + 1 + sW1.length + (false :: rest).length by omega)
      simp only [undelimit, List.length_nil, add_zero, zero_add] at hrest hmono ⊢
      rw [hsU] at hrest hmono
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp at hmono ⊢; omega)
    | [true] =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseW1, v, mkGStk (bitEncode [true]) sX sW1 [] sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX sW1 [] sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX sW1 [] sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp [guardEvalBound, hsU]; omega)
    | true :: b :: rest =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseW1, v, mkGStk (bitEncode (true :: b :: rest)) sX sW1 [] sU [] [] [] []⟩ =
          some ⟨some .parseW1, some b,
            mkGStk (bitEncode rest) sX (true :: sW1) [] (true :: sU) [] [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := ih rest.length (by simp) rest (true :: sW1) (true :: sU) (some b) (by simp [hsU]; omega) rfl
      have heq : (match undelimit rest with
          | none => false
          | some (w1, w2) =>
            decide ((true :: sW1).length + w1.length ≤ p1.eval sX.length) &&
            decide (w2.length ≤ p2.eval (2 * sX.length + 1 + ((true :: sW1).length + w1.length)))) =
          (match undelimit (true :: b :: rest) with
          | none => false
          | some (w1, w2) =>
            decide (sW1.length + w1.length ≤ p1.eval sX.length) &&
            decide (w2.length ≤ p2.eval (2 * sX.length + 1 + (sW1.length + w1.length)))) := by
        simp only [undelimit]
        cases h : undelimit rest with
        | none => rfl
        | some p =>
          rcases p with ⟨w1, w2⟩
          have h1 : sW1.length + 1 + w1.length = sW1.length + (w1.length + 1) := by omega
          simp only [Option.map_some, List.length_cons, h1]
      have hrest' : RunsIn (guardTM p1 p2)
          ⟨some .parseW1, some b,
            mkGStk (bitEncode rest) sX (true :: sW1) [] (true :: sU) [] [] [] []⟩
          (some (haltList (guardTM p1 p2) [match undelimit (true :: b :: rest) with
            | none => false
            | some (w1, w2) =>
              decide (sW1.length + w1.length ≤ p1.eval sX.length) &&
              decide (w2.length ≤ p2.eval (2 * sX.length + 1 + (sW1.length + w1.length)))]))
          (rest.length + guardEvalBound p1 p2 sX.length ((true :: sW1).length + rest.length)
            rest.length (2 * sX.length + 1 + (true :: sW1).length + rest.length)) :=
        (congrArg (fun c => RunsIn (guardTM p1 p2)
          ⟨some .parseW1, some b,
            mkGStk (bitEncode rest) sX (true :: sW1) [] (true :: sU) [] [] [] []⟩
          (some (haltList (guardTM p1 p2) [c]))
          (rest.length + guardEvalBound p1 p2 sX.length ((true :: sW1).length + rest.length)
            rest.length (2 * sX.length + 1 + (true :: sW1).length + rest.length))) heq).mp hrest
      have hmono := guardEvalBound_mono p1 p2 (le_rfl (a := sX.length))
        (show (true :: sW1).length + rest.length ≤ sW1.length + (true :: b :: rest).length by simp; omega)
        (show rest.length ≤ (true :: b :: rest).length by simp; omega)
        (show 2 * sX.length + 1 + (true :: sW1).length + rest.length ≤
          2 * sX.length + 1 + sW1.length + (true :: b :: rest).length by simp; omega)
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp at hmono ⊢; omega)

private lemma parseX_guard_run (p1 p2 : Polynomial ℕ) (z sX sU : List Bool) (v : Option Bool)
    (hsU : sU.length = 2 * sX.length) :
    RunsIn (guardTM p1 p2)
      ⟨some .parseX, v, mkGStk (bitEncode z) sX [] [] sU [] [] [] []⟩
      (some (haltList (guardTM p1 p2) [match undelimit z with
        | none => false
        | some (x, w) =>
          match undelimit w with
          | none => false
          | some (w1, w2) =>
            decide (w1.length ≤ p1.eval (sX.length + x.length)) &&
            decide (w2.length ≤ p2.eval (2 * (sX.length + x.length) + 1 + w1.length))]))
      (z.length + guardEvalBound p1 p2 (sX.length + z.length) z.length z.length
        (2 * sX.length + 2 * z.length + 1)) := by
  generalize hlen_z : z.length = len_z
  induction len_z using Nat.strongRecOn generalizing z sX sU v with
  | ind len_z ih =>
    subst hlen_z
    match z with
    | [] =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseX, v, mkGStk [] sX [] [] sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX [] [] sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX [] [] sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp [guardEvalBound, hsU]; omega)
    | false :: rest =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseX, v, mkGStk (bitEncode (false :: rest)) sX [] [] sU [] [] [] []⟩ =
          some ⟨some .parseW1, some false,
            mkGStk (bitEncode rest) sX [] [] (true :: sU) [] [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := parseW1_guard_run p1 p2 rest sX [] (true :: sU) (some false) (by simp [hsU])
      have hmono := guardEvalBound_mono p1 p2
        (show sX.length ≤ sX.length + (false :: rest).length by simp)
        (show 0 + rest.length ≤ (false :: rest).length by simp)
        (show rest.length ≤ (false :: rest).length by simp)
        (show 2 * sX.length + 1 + 0 + rest.length ≤ 2 * sX.length + 2 * (false :: rest).length + 1 by simp; omega)
      simp only [undelimit, List.length_nil, add_zero, zero_add] at hrest ⊢
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest) (by simp at hmono ⊢; omega)
    | [true] =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseX, v, mkGStk (bitEncode [true]) sX [] [] sU [] [] [] []⟩ =
          some ⟨some (.clean 0), none, mkGStk [] sX [] [] sU [] [] [] [false]⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hclean := clean_all_run p1 p2 [] sX [] [] sU [] [] [] [false] none
      exact evalsToInTime_weaken (evalsToInTime_step hstep hclean) (by simp [guardEvalBound, hsU]; omega)
    | true :: b :: rest =>
      have hstep : (guardTM p1 p2).step
          ⟨some .parseX, v, mkGStk (bitEncode (true :: b :: rest)) sX [] [] sU [] [] [] []⟩ =
          some ⟨some .parseX, some b,
            mkGStk (bitEncode rest) (true :: sX) [] [] (true :: true :: sU) [] [] [] []⟩ := by
        simp [guardTM, FinTM2.step, TM2.step, guardStmt, TM2.stepAux, bitEncode_list_cons, bitEncode_list_nil, mkGStk, Function.update]; try (congr 1; congr 1; funext k; fin_cases k <;> rfl)
      have hrest := ih rest.length (by simp) rest (true :: sX) (true :: true :: sU) (some b) (by simp [hsU]; omega) rfl
      have heq : (match undelimit rest with
          | none => false
          | some (x, w) =>
            match undelimit w with
            | none => false
            | some (w1, w2) =>
              decide (w1.length ≤ p1.eval ((true :: sX).length + x.length)) &&
              decide (w2.length ≤ p2.eval (2 * ((true :: sX).length + x.length) + 1 + w1.length))) =
          (match undelimit (true :: b :: rest) with
          | none => false
          | some (x, w) =>
            match undelimit w with
            | none => false
            | some (w1, w2) =>
              decide (w1.length ≤ p1.eval (sX.length + x.length)) &&
              decide (w2.length ≤ p2.eval (2 * (sX.length + x.length) + 1 + w1.length))) := by
        simp only [undelimit]
        cases h : undelimit rest with
        | none => rfl
        | some p =>
          rcases p with ⟨x, w⟩
          simp only [Option.map_some]
          cases h2 : undelimit w with
          | none => rfl
          | some q =>
            rcases q with ⟨w1, w2⟩
            have h1 : sX.length + 1 + x.length = sX.length + (x.length + 1) := by omega
            simp only [List.length_cons, h1]
      have hrest' : RunsIn (guardTM p1 p2)
          ⟨some .parseX, some b,
            mkGStk (bitEncode rest) (true :: sX) [] [] (true :: true :: sU) [] [] [] []⟩
          (some (haltList (guardTM p1 p2) [match undelimit (true :: b :: rest) with
            | none => false
            | some (x, w) =>
              match undelimit w with
              | none => false
              | some (w1, w2) =>
                decide (w1.length ≤ p1.eval (sX.length + x.length)) &&
                decide (w2.length ≤ p2.eval (2 * (sX.length + x.length) + 1 + w1.length))]))
          (rest.length + guardEvalBound p1 p2 ((true :: sX).length + rest.length) rest.length
            rest.length (2 * (true :: sX).length + 2 * rest.length + 1)) :=
        (congrArg (fun c => RunsIn (guardTM p1 p2)
          ⟨some .parseX, some b,
            mkGStk (bitEncode rest) (true :: sX) [] [] (true :: true :: sU) [] [] [] []⟩
          (some (haltList (guardTM p1 p2) [c]))
          (rest.length + guardEvalBound p1 p2 ((true :: sX).length + rest.length) rest.length
            rest.length (2 * (true :: sX).length + 2 * rest.length + 1))) heq).mp hrest
      have hmono := guardEvalBound_mono p1 p2
        (show (true :: sX).length + rest.length ≤ sX.length + (true :: b :: rest).length by simp; omega)
        (show rest.length ≤ (true :: b :: rest).length by simp; omega)
        (show rest.length ≤ (true :: b :: rest).length by simp; omega)
        (show 2 * (true :: sX).length + 2 * rest.length + 1 ≤
          2 * sX.length + 2 * (true :: b :: rest).length + 1 by simp; omega)
      exact evalsToInTime_weaken (evalsToInTime_step hstep hrest') (by simp at hmono ⊢; omega)

private theorem pairGuard_isPolyTime (p1 p2 : Polynomial ℕ) :
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => false
      | some (x, w) =>
        match undelimit w with
        | none => false
        | some (w1, w2) =>
          decide (w1.length ≤ p1.eval x.length) &&
          decide (w2.length ≤ p2.eval (delimit x ++ w1).length)) := by
  let M1 := polyMaxCoeff p1
  let d1 := p1.natDegree
  let M2 := polyMaxCoeff p2
  let d2 := p2.natDegree
  -- Polynomial upper bound in `N = (bitEncode z).length = 3 * z.length`
  -- Note `z.length ≤ N` and `2 * z.length + 1 ≤ N + 1`!
  let polyH1 : Polynomial ℕ :=
    Polynomial.C (((d1 + 1) * M1 + 1) * (d1 + 1)) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 4) *
      (Polynomial.X + Polynomial.C 1) ^ d1
  let polyH2 : Polynomial ℕ :=
    Polynomial.C (((d2 + 1) * M2 + 1) * (d2 + 1)) *
      (Polynomial.C 3 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 4) *
      (Polynomial.X + Polynomial.C 2) ^ d2
  let T : Polynomial ℕ :=
    polyH1 + polyH2 + Polynomial.C 2 * p1 + Polynomial.C 2 * p2.comp (Polynomial.X + Polynomial.C 1) +
      Polynomial.C 10 * Polynomial.X + Polynomial.C 30
  refine ⟨{
    tm := guardTM p1 p2
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun z => by
      have hgoal : RunsIn (guardTM p1 p2) (initList (guardTM p1 p2) (bitEncode z))
          (some (haltList (guardTM p1 p2) [match undelimit z with
            | none => false
            | some (x, w) =>
              match undelimit w with
              | none => false
              | some (w1, w2) =>
                decide (w1.length ≤ p1.eval x.length) &&
                decide (w2.length ≤ p2.eval (delimit x ++ w1).length)]))
          (T.eval (bitEncode z).length) := by
        rw [initList_guard]
        have hrun := parseX_guard_run p1 p2 z [] [] none rfl
        have hmatch : (match undelimit z with
            | none => false
            | some (x, w) =>
              match undelimit w with
              | none => false
              | some (w1, w2) =>
                decide (w1.length ≤ p1.eval (([] : List Bool).length + x.length)) &&
                decide (w2.length ≤ p2.eval (2 * (([] : List Bool).length + x.length) + 1 + w1.length))) =
            (match undelimit z with
            | none => false
            | some (x, w) =>
              match undelimit w with
              | none => false
              | some (w1, w2) =>
                decide (w1.length ≤ p1.eval x.length) &&
                decide (w2.length ≤ p2.eval (delimit x ++ w1).length)) := by
          cases undelimit z with
          | none => rfl
          | some p =>
            rcases p with ⟨x, w⟩
            dsimp only
            cases undelimit w with
            | none => rfl
            | some q =>
              rcases q with ⟨w1, w2⟩
              simp only [List.length_nil, zero_add, List.length_append, length_delimit]
        have hrun' : RunsIn (guardTM p1 p2)
            ⟨some .parseX, none, mkGStk (bitEncode z) [] [] [] [] [] [] [] []⟩
            (some (haltList (guardTM p1 p2) [match undelimit z with
              | none => false
              | some (x, w) =>
                match undelimit w with
                | none => false
                | some (w1, w2) =>
                  decide (w1.length ≤ p1.eval x.length) &&
                  decide (w2.length ≤ p2.eval (delimit x ++ w1).length)]))
            (z.length + guardEvalBound p1 p2 (([] : List Bool).length + z.length) z.length z.length
              (2 * ([] : List Bool).length + 2 * z.length + 1)) :=
          (congrArg (fun b => RunsIn (guardTM p1 p2)
            ⟨some .parseX, none, mkGStk (bitEncode z) [] [] [] [] [] [] [] []⟩
            (some (haltList (guardTM p1 p2) [b]))
            (z.length + guardEvalBound p1 p2 (([] : List Bool).length + z.length) z.length z.length
              (2 * ([] : List Bool).length + 2 * z.length + 1))) hmatch).mp hrun
        refine evalsToInTime_weaken hrun' ?_
        have hN : (bitEncode z).length = 3 * z.length := bitEncode_list_length z
        set N := (bitEncode z).length
        have hz_le : z.length ≤ N := by omega
        have h2z_le : 2 * z.length + 1 ≤ N + 1 := by omega
        have hH1 : hornerTime M1 z.length d1 0 ≤ polyH1.eval N := by
          have h1 := hornerTime_mono_n M1 hz_le d1 0
          have h2 := hornerTime_le_poly M1 N d1 0
          simp only [polyH1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, zero_add] at h2 ⊢
          omega
        have hH2 : hornerTime M2 (2 * z.length + 1) d2 0 ≤ polyH2.eval N := by
          have h1 := hornerTime_mono_n M2 h2z_le d2 0
          have h2 := hornerTime_le_poly M2 (N + 1) d2 0
          simp only [polyH2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, zero_add] at h2 ⊢
          have hN2 : N + 1 + 1 = N + 2 := by omega
          rw [hN2] at h2
          omega
        have hp1_le : p1.eval z.length ≤ p1.eval N := poly_eval_mono p1 hz_le
        have hp2_le : p2.eval (2 * z.length + 1) ≤ (p2.comp (Polynomial.X + Polynomial.C 1)).eval N := by
          rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          exact poly_eval_mono p2 h2z_le
        dsimp only [M1, d1] at hH1
        dsimp only [M2, d2] at hH2
        simp only [List.length_nil, zero_add, mul_zero, guardEvalBound, T,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hfin := Classical.choice hgoal
      have heq1 : initList (guardTM p1 p2) (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
          initList (guardTM p1 p2) (bitEncode z) :=
        congrArg (initList (guardTM p1 p2)) (List.map_id (bitEncode z))
      have heq2 : Option.map (haltList (guardTM p1 p2))
            (some (List.map (Equiv.refl Bool).invFun (bitEncode (match undelimit z with
              | none => false
              | some (x, w) =>
                match undelimit w with
                | none => false
                | some (w1, w2) =>
                  decide (w1.length ≤ p1.eval x.length) &&
                  decide (w2.length ≤ p2.eval (delimit x ++ w1).length))))) =
          some (haltList (guardTM p1 p2) [match undelimit z with
            | none => false
            | some (x, w) =>
              match undelimit w with
              | none => false
              | some (w1, w2) =>
                decide (w1.length ≤ p1.eval x.length) &&
                decide (w2.length ≤ p2.eval (delimit x ++ w1).length)]) := rfl
      dsimp only [TM2OutputsInTime]
      rw [show (BitstringEncoding.toEncoding (α := List Bool)).encode z = bitEncode z from rfl]
      rw [show (BitstringEncoding.toEncoding (α := Bool)).encode _ = bitEncode _ from rfl]
      rw [heq1, heq2]
      exact hfin
  }⟩

end ReassocAndPairGuard

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R9_H3_R1_H2_R1_H2_R1.H2 :=
  ⟨ReassocAndPairGuard.reassoc_isPolyTime, ReassocAndPairGuard.pairGuard_isPolyTime⟩


