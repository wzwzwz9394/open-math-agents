import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2

/-! Polynomial-time construction of the constant-prefix 4-bit output policy. -/

open ComplexityTheory Turing StateTransition

namespace OMA.Slot2H3

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ σ' : Type}

private def liftStmt (post : TM2.Stmt Γ Λ (σ × σ')) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ (σ × σ')
  | .push k f q => .push k (fun v => f v.1) (liftStmt post q)
  | .peek k f q => .peek k (fun v o => (f v.1 o, v.2)) (liftStmt post q)
  | .pop k f q => .pop k (fun v o => (f v.1 o, v.2)) (liftStmt post q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt post q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt post q₁) (liftStmt post q₂)
  | .goto f => .goto (fun v => f v.1)
  | .halt => post

private lemma stepAux_liftStmt (post : TM2.Stmt Γ Λ (σ × σ'))
    (q : TM2.Stmt Γ Λ σ) (v : σ) (b : σ') (S : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStmt post q) (v, b) S =
      match TM2.stepAux q v S with
      | ⟨some l', v', S'⟩ => ⟨some l', (v', b), S'⟩
      | ⟨none, v', S'⟩ => TM2.stepAux post (v', b) S' := by
  induction q generalizing v S with
  | push k f q ih => exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih => exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih => exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto _ => rfl
  | halt => rfl

private lemma iter_lift (m : Λ → TM2.Stmt Γ Λ σ) (post : TM2.Stmt Γ Λ (σ × σ'))
    (b₀ : σ') (v₀ : σ) (S₀ : ∀ k, List (Γ k))
    (n : ℕ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (c : TM2.Cfg Γ Λ σ)
    (heq : (flip bind (TM2.step m))^[n] (some ⟨some l, v, S⟩) = some c)
    (hl : c.l = none)
    (hfinal : TM2.stepAux post (c.var, b₀) c.stk = ⟨none, (v₀, b₀), S₀⟩) :
    (flip bind (TM2.step fun x => liftStmt post (m x)))^[n] (some ⟨some l, (v, b₀), S⟩) =
      some ⟨none, (v₀, b₀), S₀⟩ := by
  induction n generalizing l v S with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst c
    exact (Option.some_ne_none _ hl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heq ⊢
    change (flip bind (TM2.step m))^[n] (some (TM2.stepAux (m l) v S)) = some c at heq
    have hs := stepAux_liftStmt post (m l) v b₀ S
    change (flip bind (TM2.step fun x => liftStmt post (m x)))^[n]
      (some (TM2.stepAux (liftStmt post (m l)) (v, b₀) S)) = some ⟨none, (v₀, b₀), S₀⟩
    rw [hs]
    cases hst : TM2.stepAux (m l) v S with
    | mk l' v' S' =>
      rw [hst] at heq
      cases l' with
      | some l'' => exact ih l'' v' S' heq
      | none =>
        have hn : n = 0 := by
          cases n with
          | zero => rfl
          | succ n' =>
            rw [Function.iterate_succ_apply] at heq
            change (flip bind (TM2.step m))^[n'] none = some c at heq
            have : ∀ k, (flip bind (TM2.step m))^[k] none = none := by
              intro k; induction k with
              | zero => rfl
              | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
            rw [this] at heq
            exact (Option.some_ne_none c heq.symm).elim
        subst hn
        simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
        subst c
        simpa using congrArg some hfinal

private def postStmt {k₁ : K} (e : Γ k₁ ≃ Bool) :
    TM2.Stmt Γ Λ (σ × Option Bool) :=
  .pop k₁ (fun v o => (v.1, o.map e)) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun v => e.symm (v.2.getD false)) <|
  .push k₁ (fun _ => e.symm true) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun v => e.symm (!(v.2.getD false))) <|
  .push k₁ (fun _ => e.symm true) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun _ => e.symm true) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun _ => e.symm false) <|
  .push k₁ (fun _ => e.symm true) <|
  .load (fun v => (v.1, none)) <|
  .halt

private lemma bitEncode_quad (c : Bool) :
    BitstringEncoding.bitEncode [false, false, !c, c] =
      [true, false, false, true, false, false, true, !c, false, true, c, false] := by
  cases c <;> decide

end OMA.Slot2H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2.H3 := by
  intro p hp
  obtain ⟨M⟩ := hp
  let := M.tm.kDecidableEq
  let := M.tm.kFin
  let := M.tm.ΛFin
  let := M.tm.σFin
  let := M.tm.Γk₀Fin
  let post : TM2.Stmt M.tm.Γ M.tm.Λ (M.tm.σ × Option Bool) :=
    OMA.Slot2H3.postStmt (k₁ := M.tm.k₁) M.outputAlphabet
  let N : FinTM2 :=
    { K := M.tm.K
      kDecidableEq := M.tm.kDecidableEq
      kFin := M.tm.kFin
      k₀ := M.tm.k₀
      k₁ := M.tm.k₁
      Γ := M.tm.Γ
      Λ := M.tm.Λ
      main := M.tm.main
      ΛFin := M.tm.ΛFin
      σ := M.tm.σ × Option Bool
      initialState := (M.tm.initialState, none)
      σFin := inferInstance
      Γk₀Fin := M.tm.Γk₀Fin
      m := fun l => OMA.Slot2H3.liftStmt post (M.tm.m l) }
  refine ⟨{
    tm := N
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun y => ?_ }⟩
  have hrun := M.outputsFun y
  have hfinal :
      TM2.stepAux post ((haltList M.tm (List.map M.outputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode (p y)))).var, none)
        (haltList M.tm (List.map M.outputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode (p y)))).stk =
      ⟨none, (M.tm.initialState, none),
        (haltList N (List.map M.outputAlphabet.invFun
          (BitstringEncoding.toEncoding.encode [false, false, !(p y), p y]))).stk⟩ := by
    change TM2.stepAux post (M.tm.initialState, none)
        (haltList M.tm [M.outputAlphabet.symm (p y)]).stk = _
    have hstk1 : (haltList M.tm [M.outputAlphabet.symm (p y)]).stk M.tm.k₁ =
        [M.outputAlphabet.symm (p y)] := by
      simp [haltList]
    simp only [post, OMA.Slot2H3.postStmt, TM2.stepAux, hstk1, List.head?_cons,
      List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.getD_some,
      Function.update_self, Function.update_idem]
    congr 1
    funext k
    by_cases hk : k = M.tm.k₁
    · subst k
      have hquad := OMA.Slot2H3.bitEncode_quad (p y)
      change _ = (haltList N (List.map M.outputAlphabet.symm
        (BitstringEncoding.bitEncode [false, false, !(p y), p y]))).stk M.tm.k₁
      rw [hquad]
      simp [haltList, N]
    · simp [haltList, hk, N]
  have hres := OMA.Slot2H3.iter_lift M.tm.m post none M.tm.initialState
    (haltList N (List.map M.outputAlphabet.invFun
      (BitstringEncoding.toEncoding.encode [false, false, !(p y), p y]))).stk
    hrun.steps M.tm.main M.tm.initialState
    (initList M.tm (List.map M.inputAlphabet.invFun
      (BitstringEncoding.toEncoding.encode y))).stk
    (haltList M.tm (List.map M.outputAlphabet.invFun
      (BitstringEncoding.toEncoding.encode (p y))))
    hrun.evals_in_steps rfl hfinal
  refine ⟨⟨hrun.steps, ?_⟩, hrun.steps_le_m⟩
  dsimp only [FinTM2.step, FinTM2.Cfg, initList, haltList, Option.map_some, N] at hres ⊢
  exact hres
