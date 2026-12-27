import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2

/-! Polynomial-time projections of the leading two bits and tail from a list output. -/

open ComplexityTheory Turing StateTransition

namespace OMA.Slot1H2

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

omit [DecidableEq K] in
private lemma iter_bind_none (f : TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma halted_steps_zero (m : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (v : σ) (S : ∀ k, List (Γ k)) (c : TM2.Cfg Γ Λ σ)
    (h : (flip bind (TM2.step m))^[n] (some ⟨none, v, S⟩) = some c) :
    n = 0 ∧ (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ) = c := by
  cases n with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    exact ⟨rfl, h⟩
  | succ n =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step m))^[n] none = some c at h
    rw [iter_bind_none] at h
    exact (Option.some_ne_none c h.symm).elim

private def liftStmtSame (post : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push k f q => .push k f (liftStmtSame post q)
  | .peek k f q => .peek k f (liftStmtSame post q)
  | .pop k f q => .pop k f (liftStmtSame post q)
  | .load a q => .load a (liftStmtSame post q)
  | .branch f q₁ q₂ => .branch f (liftStmtSame post q₁) (liftStmtSame post q₂)
  | .goto f => .goto f
  | .halt => post

private lemma stepAux_liftStmtSame (post : TM2.Stmt Γ Λ σ)
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStmtSame post q) v S =
      match TM2.stepAux q v S with
      | ⟨some l', v', S'⟩ => ⟨some l', v', S'⟩
      | ⟨none, v', S'⟩ => TM2.stepAux post v' S' := by
  induction q generalizing v S with
  | push k f q ih => exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih => exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih => exact ih (a v) S
  | branch f _ _ ih₁ ih₂ =>
    simp only [liftStmtSame, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto _ => rfl
  | halt => rfl

private lemma iter_liftSame (m : Λ → TM2.Stmt Γ Λ σ) (post : TM2.Stmt Γ Λ σ)
    (v₀ : σ) (S₀ : ∀ k, List (Γ k))
    (n : ℕ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (c : TM2.Cfg Γ Λ σ)
    (heq : (flip bind (TM2.step m))^[n] (some ⟨some l, v, S⟩) = some c)
    (hl : c.l = none)
    (hfinal : TM2.stepAux post c.var c.stk = ⟨none, v₀, S₀⟩) :
    (flip bind (TM2.step fun x => liftStmtSame post (m x)))^[n] (some ⟨some l, v, S⟩) =
      some ⟨none, v₀, S₀⟩ := by
  induction n generalizing l v S with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst c
    exact (Option.some_ne_none _ hl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heq ⊢
    change (flip bind (TM2.step m))^[n] (some (TM2.stepAux (m l) v S)) = some c at heq
    have hs := stepAux_liftStmtSame post (m l) v S
    change (flip bind (TM2.step fun x => liftStmtSame post (m x)))^[n]
      (some (TM2.stepAux (liftStmtSame post (m l)) v S)) = some ⟨none, v₀, S₀⟩
    rw [hs]
    cases hst : TM2.stepAux (m l) v S with
    | mk l' v' S' =>
      rw [hst] at heq
      cases l' with
      | some l'' => exact ih l'' v' S' heq
      | none =>
        obtain ⟨hn, hc⟩ := halted_steps_zero m n v' S' c heq
        subst hn; subst c
        simpa using congrArg some hfinal

private def maxPush : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => maxPush q + 1
  | .peek _ _ q => maxPush q
  | .pop _ _ q => maxPush q
  | .load _ q => maxPush q
  | .branch _ q₁ q₂ => max (maxPush q₁) (maxPush q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    change ((TM2.stepAux q v (Function.update S k' (f v :: S k'))).stk k).length ≤
      (S k).length + (maxPush q + 1)
    by_cases hk : k = k'
    · subst k; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek _ f q ih =>
    exact ih (f v _) S
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    change ((TM2.stepAux q (f v (S k').head?) (Function.update S k' (S k').tail)).stk k).length ≤
      (S k).length + maxPush q
    by_cases hk : k = k'
    · subst k
      have ht : (S k').tail.length ≤ (S k').length := by cases S k' <;> simp
      simp only [Function.update_self] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load a q ih =>
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, maxPush]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [TM2.stepAux, maxPush]
  | halt => simp [TM2.stepAux, maxPush]

private lemma iter_stk_length_le [Fintype Λ] (m : Λ → TM2.Stmt Γ Λ σ)
    (k : K) (n : ℕ) (c₁ c₂ : TM2.Cfg Γ Λ σ)
    (h : (flip bind (TM2.step m))^[n] (some c₁) = some c₂) :
    (c₂.stk k).length ≤ (c₁.stk k).length +
      n * (Finset.univ.sup fun l : Λ => maxPush (m l)) := by
  set C := Finset.univ.sup fun l : Λ => maxPush (m l)
  induction n generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst c₂; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    cases c₁ with
    | mk cl cv cs =>
      cases cl with
      | none =>
        change (flip bind (TM2.step m))^[n] none = some c₂ at h
        rw [iter_bind_none] at h
        exact (Option.some_ne_none c₂ h.symm).elim
      | some l =>
        change (flip bind (TM2.step m))^[n] (some (TM2.stepAux (m l) cv cs)) = some c₂ at h
        have h1 := stepAux_stk_length_le (m l) cv cs k
        have hle : maxPush (m l) ≤ C :=
          Finset.le_sup (f := fun l : Λ => maxPush (m l)) (Finset.mem_univ l)
        have h2 := ih (TM2.stepAux (m l) cv cs) h
        calc (c₂.stk k).length
            ≤ ((TM2.stepAux (m l) cv cs).stk k).length + n * C := h2
          _ ≤ ((cs k).length + maxPush (m l)) + n * C := Nat.add_le_add_right h1 _
          _ ≤ ((cs k).length + C) + n * C := Nat.add_le_add_right (Nat.add_le_add_left hle _) _
          _ = (cs k).length + (n + 1) * C := by ring

private def liftStmtOpt {σ' : Type}
    (post : TM2.Stmt Γ (Option Λ) (σ × σ')) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ (Option Λ) (σ × σ')
  | .push k f q => .push k (fun v => f v.1) (liftStmtOpt post q)
  | .peek k f q => .peek k (fun v o => (f v.1 o, v.2)) (liftStmtOpt post q)
  | .pop k f q => .pop k (fun v o => (f v.1 o, v.2)) (liftStmtOpt post q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmtOpt post q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmtOpt post q₁) (liftStmtOpt post q₂)
  | .goto f => .goto (fun v => some (f v.1))
  | .halt => post

private lemma stepAux_liftStmtOpt {σ' : Type} (post : TM2.Stmt Γ (Option Λ) (σ × σ'))
    (q : TM2.Stmt Γ Λ σ) (v : σ) (b : σ') (S : ∀ k, List (Γ k)) :
    TM2.stepAux (liftStmtOpt post q) (v, b) S =
      match TM2.stepAux q v S with
      | ⟨some l', v', S'⟩ => ⟨some (some l'), (v', b), S'⟩
      | ⟨none, v', S'⟩ => TM2.stepAux post (v', b) S' := by
  induction q generalizing v S with
  | push k f q ih => exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih => exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih => exact ih (a v) S
  | branch f _ _ ih₁ ih₂ =>
    simp only [liftStmtOpt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto _ => rfl
  | halt => rfl

private lemma iter_liftOpt {σ' : Type} (m : Λ → TM2.Stmt Γ Λ σ)
    (post : TM2.Stmt Γ (Option Λ) (σ × σ'))
    (m' : Option Λ → TM2.Stmt Γ (Option Λ) (σ × σ'))
    (hm' : ∀ l, m' (some l) = liftStmtOpt post (m l))
    (b₀ : σ') (n : ℕ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (c : TM2.Cfg Γ Λ σ)
    (heq : (flip bind (TM2.step m))^[n] (some ⟨some l, v, S⟩) = some c)
    (hl : c.l = none) :
    ∃ n' ≤ n,
      (flip bind (TM2.step m'))^[n'] (some ⟨some (some l), (v, b₀), S⟩) =
        some (TM2.stepAux post (c.var, b₀) c.stk) := by
  induction n generalizing l v S with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heq
    subst c
    exact (Option.some_ne_none _ hl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heq
    change (flip bind (TM2.step m))^[n] (some (TM2.stepAux (m l) v S)) = some c at heq
    cases hst : TM2.stepAux (m l) v S with
    | mk l' v' S' =>
      rw [hst] at heq
      cases l' with
      | some l'' =>
        obtain ⟨n', hn', hrun⟩ := ih l'' v' S' heq
        refine ⟨n' + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        change (flip bind (TM2.step m'))^[n']
          (some (TM2.stepAux (m' (some l)) (v, b₀) S)) = _
        rw [hm', stepAux_liftStmtOpt, hst]
        exact hrun
      | none =>
        obtain ⟨hn, hc⟩ := halted_steps_zero m n v' S' c heq
        subst hn; subst c
        refine ⟨1, by omega, ?_⟩
        change some (TM2.stepAux (m' (some l)) (v, b₀) S) = _
        rw [hm', stepAux_liftStmtOpt, hst]

private def popN (k₁ : K) : ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | n + 1, q => .pop k₁ (fun v _ => v) (popN k₁ n q)

private lemma stepAux_popN (k₁ : K) (n : ℕ) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (popN k₁ n q) v S =
      TM2.stepAux q v (Function.update S k₁ ((S k₁).drop n)) := by
  induction n generalizing S with
  | zero =>
    simp [popN, Function.update_eq_self]
  | succ n ih =>
    simp only [popN, TM2.stepAux]
    rw [ih]
    simp [Function.update_idem]

private def drainStmt (k₁ : K) (e : Γ k₁ ≃ Bool) :
    TM2.Stmt Γ (Option Λ) (σ × Option Bool × Bool) :=
  .pop k₁ (fun v o => (v.1, v.2.1, o.isSome)) <|
  .branch (fun v => v.2.2)
    (.load (fun v => (v.1, v.2.1, false)) <| .goto fun _ => none)
    (.push k₁ (fun v => e.symm (v.2.1.getD false)) <|
     .load (fun v => (v.1, none, false)) <|
     .halt)

private lemma drain_run (k₁ : K) (e : Γ k₁ ≃ Bool)
    (m' : Option Λ → TM2.Stmt Γ (Option Λ) (σ × Option Bool × Bool))
    (hnone : m' none = drainStmt k₁ e)
    (v₀ : σ) (b : Bool) (rest : List (Γ k₁)) (S : ∀ k, List (Γ k))
    (hrest : S k₁ = rest) (hother : ∀ k, k ≠ k₁ → S k = []) :
    (flip bind (TM2.step m'))^[rest.length + 1]
      (some ⟨some none, (v₀, some b, false), S⟩) =
      some ⟨none, (v₀, none, false),
        Function.update (fun _ => []) k₁ [e.symm b]⟩ := by
  induction rest generalizing S with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (m' none) (v₀, some b, false) S) = _
    rw [hnone]
    simp only [drainStmt, TM2.stepAux, hrest, List.head?_nil, Option.isSome_none,
      Bool.cond_false, Option.getD_some, List.tail_nil, Function.update_idem,
      Function.update_self]
    have hstk : Function.update S k₁ [e.symm b] =
        Function.update (fun _ => []) k₁ [e.symm b] := by
      funext k
      by_cases hk : k = k₁
      · subst k; simp
      · simp [Function.update_of_ne hk, hother k hk]
    rw [hstk]
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [show xs.length + 1 + 1 = (xs.length + 1) + 1 by omega, Function.iterate_succ_apply]
    change (flip bind (TM2.step m'))^[xs.length + 1]
      (some (TM2.stepAux (m' none) (v₀, some b, false) S)) = _
    rw [hnone]
    simp only [drainStmt, TM2.stepAux, hrest, List.head?_cons, Option.isSome_some,
      Bool.cond_true, List.tail_cons]
    exact ih (Function.update S k₁ xs) (by simp) (fun k hk => by simp [hk, hother k hk])

private lemma extract_bit_at (skip : ℕ) (g : List Bool → List Bool) (h : List Bool → Bool)
    (pre tail : List Bool → List Bool)
    (hg : IsPolyTime g)
    (hpre : ∀ x, (pre x).length = skip)
    (hpat : ∀ x, BitstringEncoding.bitEncode (g x) = pre x ++ h x :: tail x) :
    IsPolyTime h := by
  obtain ⟨M⟩ := hg
  let := M.tm.kDecidableEq
  let := M.tm.kFin
  let := M.tm.ΛFin
  let := M.tm.σFin
  let := M.tm.Γk₀Fin
  let post : TM2.Stmt M.tm.Γ (Option M.tm.Λ) (M.tm.σ × Option Bool × Bool) :=
    popN M.tm.k₁ skip <|
    .pop M.tm.k₁ (fun v o => (v.1, o.map M.outputAlphabet, false)) <|
    .goto fun _ => none
  let m' : Option M.tm.Λ → TM2.Stmt M.tm.Γ (Option M.tm.Λ) (M.tm.σ × Option Bool × Bool)
    | some l => liftStmtOpt post (M.tm.m l)
    | none => drainStmt M.tm.k₁ M.outputAlphabet
  let N : FinTM2 :=
    { K := M.tm.K
      kDecidableEq := M.tm.kDecidableEq
      kFin := M.tm.kFin
      k₀ := M.tm.k₀
      k₁ := M.tm.k₁
      Γ := M.tm.Γ
      Λ := Option M.tm.Λ
      main := some M.tm.main
      ΛFin := inferInstance
      σ := M.tm.σ × Option Bool × Bool
      initialState := (M.tm.initialState, none, false)
      σFin := inferInstance
      Γk₀Fin := M.tm.Γk₀Fin
      m := m' }
  let C : ℕ := Finset.univ.sup fun l : M.tm.Λ => maxPush (M.tm.m l)
  refine ⟨{
    tm := N
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := Polynomial.C (C + 1) * M.time + Polynomial.X + Polynomial.C 1
    outputsFun := fun x => ?_ }⟩
  have hrun := M.outputsFun x
  have hphase1_ex := iter_liftOpt M.tm.m post m' (fun _ => rfl)
    (none, false) hrun.steps M.tm.main M.tm.initialState
    (initList M.tm (List.map M.inputAlphabet.invFun
      (BitstringEncoding.toEncoding.encode x))).stk
    (haltList M.tm (List.map M.outputAlphabet.invFun
      (BitstringEncoding.toEncoding.encode (g x))))
    hrun.evals_in_steps rfl
  let n₁ := Classical.choose hphase1_ex
  have hphase1_spec := Classical.choose_spec hphase1_ex
  have hn₁ : n₁ ≤ hrun.steps := hphase1_spec.1
  have hphase1 := hphase1_spec.2
  let S_halt := (haltList M.tm (List.map M.outputAlphabet.invFun
    (BitstringEncoding.toEncoding.encode (g x)))).stk
  have hShalt_k1 : S_halt M.tm.k₁ =
      List.map M.outputAlphabet.symm (pre x ++ h x :: tail x) := by
    change (haltList M.tm (List.map M.outputAlphabet.symm
      (BitstringEncoding.bitEncode (g x)))).stk M.tm.k₁ = _
    rw [hpat x]
    simp [haltList]
  have hdrop : (S_halt M.tm.k₁).drop skip =
      M.outputAlphabet.symm (h x) :: List.map M.outputAlphabet.symm (tail x) := by
    rw [hShalt_k1, List.map_append, List.map_cons,
      List.drop_left' (by rw [List.length_map, hpre x])]
  have hpost : TM2.stepAux post (M.tm.initialState, (none, false)) S_halt =
      ⟨some none, (M.tm.initialState, some (h x), false),
        Function.update S_halt M.tm.k₁ (List.map M.outputAlphabet.symm (tail x))⟩ := by
    simp only [post, stepAux_popN, TM2.stepAux, Function.update_self, hdrop,
      List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
      Function.update_idem]
  have hphase2 := drain_run M.tm.k₁ M.outputAlphabet m' rfl M.tm.initialState (h x)
    (List.map M.outputAlphabet.symm (tail x))
    (Function.update S_halt M.tm.k₁ (List.map M.outputAlphabet.symm (tail x)))
    (by simp) (fun k hk => by simp [hk, S_halt, haltList])
  have hlen_bound : (S_halt M.tm.k₁).length ≤
      (BitstringEncoding.toEncoding.encode x).length + hrun.steps * C := by
    have hb := iter_stk_length_le M.tm.m M.tm.k₁ hrun.steps
      (initList M.tm (List.map M.inputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode x)))
      (haltList M.tm (List.map M.outputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode (g x))))
      hrun.evals_in_steps
    have hinit : ((initList M.tm (List.map M.inputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode x))).stk M.tm.k₁).length ≤
        (BitstringEncoding.toEncoding.encode x).length := by
      have hgen : ∀ (k : M.tm.K) (l : List (M.tm.Γ M.tm.k₀)),
          ((initList M.tm l).stk k).length ≤ l.length := by
        intro k l; dsimp only [initList]; split_ifs with hk
        · subst k; simp
        · simp
      simpa [List.length_map] using hgen M.tm.k₁
        (List.map M.inputAlphabet.invFun (BitstringEncoding.toEncoding.encode x))
    exact hb.trans (Nat.add_le_add_right hinit _)
  have htail_le : (List.map M.outputAlphabet.symm (tail x)).length ≤
      (BitstringEncoding.toEncoding.encode x).length + hrun.steps * C := by
    have : (List.map M.outputAlphabet.symm (tail x)).length ≤ (S_halt M.tm.k₁).length := by
      rw [hShalt_k1, List.map_append, List.map_cons, List.length_append, List.length_cons]
      omega
    omega
  refine ⟨⟨(List.map M.outputAlphabet.symm (tail x)).length + 1 + n₁, ?_⟩, ?_⟩
  · have hp1 : (flip bind (TM2.step m'))^[n₁]
        (some (initList N (List.map M.inputAlphabet.invFun
          (BitstringEncoding.toEncoding.encode x)))) =
        some ⟨some none, (M.tm.initialState, some (h x), false),
          Function.update S_halt M.tm.k₁ (List.map M.outputAlphabet.symm (tail x))⟩ := by
      rw [← hpost]
      exact hphase1
    dsimp only [FinTM2.step, FinTM2.Cfg, initList, haltList, Option.map_some, N] at hp1 hphase2 ⊢
    rw [Function.iterate_add_apply, hp1, hphase2]
    congr 2
    funext k
    by_cases hk : k = M.tm.k₁
    · subst k; simp; rfl
    · simp [hk]
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hsteps_le : hrun.steps ≤ M.time.eval (BitstringEncoding.toEncoding.encode x).length :=
      hrun.steps_le_m
    calc (List.map M.outputAlphabet.symm (tail x)).length + 1 + n₁
        ≤ ((BitstringEncoding.toEncoding.encode x).length + hrun.steps * C) + 1 + hrun.steps := by
          omega
      _ = (C + 1) * hrun.steps + (BitstringEncoding.toEncoding.encode x).length + 1 := by ring
      _ ≤ (C + 1) * M.time.eval (BitstringEncoding.toEncoding.encode x).length +
            (BitstringEncoding.toEncoding.encode x).length + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsteps_le) _) _

private lemma bitEncode_cons2 (a b : Bool) (t : List Bool) :
    BitstringEncoding.bitEncode (a :: b :: t) =
      [true, a, false, true, b, false] ++ BitstringEncoding.bitEncode t := by
  simp [BitstringEncoding.bitEncode, BitstringEncoding.toEncoding,
    BitstringEncoding.delimit]

end OMA.Slot1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2.H2 := by
  intro f a b hpoly
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨M⟩ := hpoly
    let := M.tm.kDecidableEq
    let := M.tm.kFin
    let := M.tm.ΛFin
    let := M.tm.σFin
    let := M.tm.Γk₀Fin
    let post : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ :=
      OMA.Slot1H2.popN M.tm.k₁ 6 .halt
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
        σ := M.tm.σ
        initialState := M.tm.initialState
        σFin := M.tm.σFin
        Γk₀Fin := M.tm.Γk₀Fin
        m := fun l => OMA.Slot1H2.liftStmtSame post (M.tm.m l) }
    refine ⟨{
      tm := N
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => ?_ }⟩
    have hrun := M.outputsFun x
    have hfinal :
        TM2.stepAux post
          (haltList M.tm (List.map M.outputAlphabet.invFun
            (BitstringEncoding.toEncoding.encode (a x :: b x :: f x)))).var
          (haltList M.tm (List.map M.outputAlphabet.invFun
            (BitstringEncoding.toEncoding.encode (a x :: b x :: f x)))).stk =
        ⟨none, M.tm.initialState,
          (haltList N (List.map M.outputAlphabet.invFun
            (BitstringEncoding.toEncoding.encode (f x)))).stk⟩ := by
      simp only [post, OMA.Slot1H2.stepAux_popN, TM2.stepAux]
      congr 1
      funext k
      by_cases hk : k = M.tm.k₁
      · subst k
        have heq := OMA.Slot1H2.bitEncode_cons2 (a x) (b x) (f x)
        change _ = (haltList N (List.map M.outputAlphabet.symm
          (BitstringEncoding.bitEncode (f x)))).stk M.tm.k₁
        simp only [Function.update_self, haltList, ↓reduceDIte]
        change (List.map M.outputAlphabet.symm
          (BitstringEncoding.bitEncode (a x :: b x :: f x))).drop 6 = _
        rw [heq, List.map_append]
        simp [N]
      · simp [haltList, hk, N]
    have hres := OMA.Slot1H2.iter_liftSame M.tm.m post M.tm.initialState
      (haltList N (List.map M.outputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode (f x)))).stk
      hrun.steps M.tm.main M.tm.initialState
      (initList M.tm (List.map M.inputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode x))).stk
      (haltList M.tm (List.map M.outputAlphabet.invFun
        (BitstringEncoding.toEncoding.encode (a x :: b x :: f x))))
      hrun.evals_in_steps rfl hfinal
    refine ⟨⟨hrun.steps, ?_⟩, hrun.steps_le_m⟩
    dsimp only [FinTM2.step, FinTM2.Cfg, initList, haltList, Option.map_some, N] at hres ⊢
    exact hres
  · exact OMA.Slot1H2.extract_bit_at 1 (fun x => a x :: b x :: f x) a
      (fun _ => [true])
      (fun x => false :: true :: b x :: false :: BitstringEncoding.bitEncode (f x))
      hpoly (fun _ => rfl)
      (fun x => by simpa using OMA.Slot1H2.bitEncode_cons2 (a x) (b x) (f x))
  · exact OMA.Slot1H2.extract_bit_at 4 (fun x => a x :: b x :: f x) b
      (fun x => [true, a x, false, true])
      (fun x => false :: BitstringEncoding.bitEncode (f x))
      hpoly (fun _ => rfl)
      (fun x => by simpa using OMA.Slot1H2.bitEncode_cons2 (a x) (b x) (f x))
