import OMAReductions.R_wpc_graph_isomorphism_in_p_R3_H2_R1

/-!
# Proof of wpc-graph-isomorphism-in-p.R3.H2.R1.H2

Given a polynomial-time TM2 computing `f : Rect × Rect → Bool` on `pair`-encoded inputs,
we construct a polynomial-time TM2 computing `fun p => decide (p.1.1 = p.2.1) && f p`.

1. A standalone linear-time 4-stack TM2 (`preTM`, all stacks over `Bool`) scans `pair p`,
   recording every popped bit on a backup stack `1` while extracting `encodeNat p.1.1`
   onto stack `2` and `encodeNat p.2.1` onto stack `3`.
2. It compares stacks `2` and `3`:
   - If equal (`p.1.1 = p.2.1`), it restores `pair p` from stack `1` back onto stack `0`,
     pushes `true` on top, and halts with `true :: pair p`.
   - If unequal (`p.1.1 ≠ p.2.1`), it empties all four stacks, pushes `false`, and halts
     with `[false]`.
3. Using `OMA.R_wpc_graph_isomorphism_in_p_R3.translate_machine` and `shared_input`,
   we combine `preTM` and `F.tm` via a one-step dispatcher: on `true :: pair p`, it pops
   `true` and jumps to `F.tm.main`; on `[false]`, it pops `false`, pushes `false` onto
   the output stack, and halts immediately.
-/

namespace OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2

open OMA.S_wpc_graph_isomorphism_in_p
open OMA.R_wpc_graph_isomorphism_in_p_R3
open Turing StateTransition

private abbrev Rect' : Type := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool

private def pack' (M : Rect') : List Bool :=
  delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
    (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))

private def pair' (p : Rect' × Rect') : List Bool :=
  delimit (pack' p.1) ++ pack' p.2

/-! ## Framing lemmas for `delimit` -/

private def frame : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: frame l

private lemma delimit_eq_frame (l : List Bool) : delimit l = frame l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, frame, ih]

private lemma frame_append (l₁ l₂ : List Bool) : frame (l₁ ++ l₂) = frame l₁ ++ frame l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l₁ ih => simp [frame, ih]

private lemma frame_length (l : List Bool) : (frame l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frame, ih]; omega

private lemma pair_decomp (a u b v : List Bool) :
    delimit (delimit a ++ u) ++ (delimit b ++ v) =
      frame (frame a) ++ [true, false] ++ (frame u ++ [false] ++ (frame b ++ [false] ++ v)) := by
  simp [delimit_eq_frame, frame_append, frame, List.append_assoc]

/-! ## Standalone linear-time prefix checker `preTM` -/

private abbrev preσ : Type := Option Bool × Option Bool
private abbrev preCfg : Type := TM2.Cfg (fun _ : Fin 4 => Bool) (Fin 6) preσ

private def mkStk (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private lemma update_mkStk_0 (s0 s1 s2 s3 t : List Bool) :
    Function.update (mkStk s0 s1 s2 s3) 0 t = mkStk t s1 s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkStk_1 (s0 s1 s2 s3 t : List Bool) :
    Function.update (mkStk s0 s1 s2 s3) 1 t = mkStk s0 t s2 s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkStk_2 (s0 s1 s2 s3 t : List Bool) :
    Function.update (mkStk s0 s1 s2 s3) 2 t = mkStk s0 s1 t s3 := by
  funext k; fin_cases k <;> rfl

private lemma update_mkStk_3 (s0 s1 s2 s3 t : List Bool) :
    Function.update (mkStk s0 s1 s2 s3) 3 t = mkStk s0 s1 s2 t := by
  funext k; fin_cases k <;> rfl

private def stmtReadA : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
  TM2.Stmt.push 1 (fun s => s.1.getD false) <|
  TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
  TM2.Stmt.push 1 (fun s => s.1.getD false) <|
  TM2.Stmt.branch (fun s => s.1.getD false)
    (TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
     TM2.Stmt.push 1 (fun s => s.1.getD false) <|
     TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
     TM2.Stmt.push 1 (fun s => s.1.getD false) <|
     TM2.Stmt.push 2 (fun s => s.1.getD false) <|
     TM2.Stmt.goto (fun _ => 0))
    (TM2.Stmt.goto (fun _ => 1))

private def stmtSkipU : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
  TM2.Stmt.push 1 (fun s => s.1.getD false) <|
  TM2.Stmt.branch (fun s => s.1.getD false)
    (TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
     TM2.Stmt.push 1 (fun s => s.1.getD false) <|
     TM2.Stmt.goto (fun _ => 1))
    (TM2.Stmt.goto (fun _ => 2))

private def stmtReadB : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
  TM2.Stmt.push 1 (fun s => s.1.getD false) <|
  TM2.Stmt.branch (fun s => s.1.getD false)
    (TM2.Stmt.pop 0 (fun _ o => (o, none)) <|
     TM2.Stmt.push 1 (fun s => s.1.getD false) <|
     TM2.Stmt.push 3 (fun s => s.1.getD false) <|
     TM2.Stmt.goto (fun _ => 2))
    (TM2.Stmt.goto (fun _ => 3))

private def stmtCmp : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.pop 2 (fun _ o => (o, none)) <|
  TM2.Stmt.pop 3 (fun s o => (s.1, o)) <|
  TM2.Stmt.branch (fun s => decide (s.1 = s.2))
    (TM2.Stmt.branch (fun s => s.1.isNone)
      (TM2.Stmt.goto (fun _ => 4))
      (TM2.Stmt.goto (fun _ => 3)))
    (TM2.Stmt.goto (fun _ => 5))

private def stmtRestore : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.pop 1 (fun _ o => (o, none)) <|
  TM2.Stmt.branch (fun s => s.1.isSome)
    (TM2.Stmt.push 0 (fun s => s.1.getD false) <|
     TM2.Stmt.goto (fun _ => 4))
    (TM2.Stmt.load (fun _ => (none, none)) <|
     TM2.Stmt.push 0 (fun _ => true) <|
     TM2.Stmt.halt)

private def stmtClear : TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ :=
  TM2.Stmt.load (fun _ => (none, none)) <|
  TM2.Stmt.pop 0 (fun s o => (if o.isSome then some true else s.1, none)) <|
  TM2.Stmt.pop 1 (fun s o => (if o.isSome then some true else s.1, none)) <|
  TM2.Stmt.pop 2 (fun s o => (if o.isSome then some true else s.1, none)) <|
  TM2.Stmt.pop 3 (fun s o => (if o.isSome then some true else s.1, none)) <|
  TM2.Stmt.branch (fun s => s.1.isSome)
    (TM2.Stmt.goto (fun _ => 5))
    (TM2.Stmt.load (fun _ => (none, none)) <|
     TM2.Stmt.push 0 (fun _ => false) <|
     TM2.Stmt.halt)

private def preProg : Fin 6 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 6) preσ
  | 0 => stmtReadA
  | 1 => stmtSkipU
  | 2 => stmtReadB
  | 3 => stmtCmp
  | 4 => stmtRestore
  | 5 => stmtClear

private abbrev preTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 6
  main := 0
  σ := preσ
  initialState := (none, none)
  m := preProg

private def evals_one {X : Type*} {f : X → Option X} {a b : X} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def evals_mono {X : Type*} {f : X → Option X} {a : X} {b : Option X} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private lemma initList_pre (xs : List Bool) :
    (initList preTM xs : preCfg) = ⟨some 0, (none, none), mkStk xs [] [] []⟩ := by
  change TM2.Cfg.mk (some (0 : Fin 6)) ((none, none) : preσ) _ = _
  congr 1
  funext k
  fin_cases k <;> rfl

private lemma haltList_pre (xs : List Bool) :
    (haltList preTM xs : preCfg) = ⟨none, (none, none), mkStk xs [] [] []⟩ := by
  change TM2.Cfg.mk (none : Option (Fin 6)) ((none, none) : preσ) _ = _
  congr 1
  funext k
  fin_cases k <;> rfl

/-! ### Phase 1: `readA` -/

private lemma step_readA_cons (x : Bool) (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 0, v, mkStk (true :: true :: true :: x :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 0, (some x, none), mkStk tail (x :: true :: true :: true :: s1) (x :: s2) s3⟩ := by
  simp [preProg, stmtReadA, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1, update_mkStk_2]

private lemma step_readA_nil (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 0, v, mkStk (true :: false :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 1, (some false, none), mkStk tail (false :: true :: s1) s2 s3⟩ := by
  simp [preProg, stmtReadA, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma run_readA (a tail s1 s2 s3 : List Bool) (v : preσ) :
    ∃ v', Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 0, v, mkStk (frame (frame a) ++ [true, false] ++ tail) s1 s2 s3⟩ : preCfg)
      (some ⟨some 1, v',
        mkStk tail ((frame (frame a) ++ [true, false]).reverse ++ s1) (a.reverse ++ s2) s3⟩)
      (a.length + 1)) := by
  induction a generalizing s1 s2 v with
  | nil =>
    exact ⟨(some false, none), ⟨evals_one (step_readA_nil tail s1 s2 s3 v)⟩⟩
  | cons x a ih =>
    have h1 := evals_one (step_readA_cons x (frame (frame a) ++ [true, false] ++ tail) s1 s2 s3 v)
    obtain ⟨v', ⟨h2⟩⟩ := ih (x :: true :: true :: true :: s1) (x :: s2) (some x, none)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (TM2.step preProg) 1 (a.length + 1) _ _ _ h1 h2
    simpa [frame, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-! ### Phase 2: `skipU` -/

private lemma step_skipU_cons (y : Bool) (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 1, v, mkStk (true :: y :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 1, (some y, none), mkStk tail (y :: true :: s1) s2 s3⟩ := by
  simp [preProg, stmtSkipU, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma step_skipU_nil (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 1, v, mkStk (false :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 2, (some false, none), mkStk tail (false :: s1) s2 s3⟩ := by
  simp [preProg, stmtSkipU, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma run_skipU (u tail s1 s2 s3 : List Bool) (v : preσ) :
    ∃ v', Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 1, v, mkStk (frame u ++ [false] ++ tail) s1 s2 s3⟩ : preCfg)
      (some ⟨some 2, v', mkStk tail ((frame u ++ [false]).reverse ++ s1) s2 s3⟩)
      (u.length + 1)) := by
  induction u generalizing s1 v with
  | nil =>
    exact ⟨(some false, none), ⟨evals_one (step_skipU_nil tail s1 s2 s3 v)⟩⟩
  | cons y u ih =>
    have h1 := evals_one (step_skipU_cons y (frame u ++ [false] ++ tail) s1 s2 s3 v)
    obtain ⟨v', ⟨h2⟩⟩ := ih (y :: true :: s1) (some y, none)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (TM2.step preProg) 1 (u.length + 1) _ _ _ h1 h2
    simpa [frame, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-! ### Phase 3: `readB` -/

private lemma step_readB_cons (z : Bool) (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 2, v, mkStk (true :: z :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 2, (some z, none), mkStk tail (z :: true :: s1) s2 (z :: s3)⟩ := by
  simp [preProg, stmtReadB, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1, update_mkStk_3]

private lemma step_readB_nil (tail s1 s2 s3 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 2, v, mkStk (false :: tail) s1 s2 s3⟩ : preCfg) =
      some ⟨some 3, (some false, none), mkStk tail (false :: s1) s2 s3⟩ := by
  simp [preProg, stmtReadB, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma run_readB (b tail s1 s2 s3 : List Bool) (v : preσ) :
    ∃ v', Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 2, v, mkStk (frame b ++ [false] ++ tail) s1 s2 s3⟩ : preCfg)
      (some ⟨some 3, v', mkStk tail ((frame b ++ [false]).reverse ++ s1) s2 (b.reverse ++ s3)⟩)
      (b.length + 1)) := by
  induction b generalizing s1 s3 v with
  | nil =>
    exact ⟨(some false, none), ⟨evals_one (step_readB_nil tail s1 s2 s3 v)⟩⟩
  | cons z b ih =>
    have h1 := evals_one (step_readB_cons z (frame b ++ [false] ++ tail) s1 s2 s3 v)
    obtain ⟨v', ⟨h2⟩⟩ := ih (z :: true :: s1) (z :: s3) (some z, none)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (TM2.step preProg) 1 (b.length + 1) _ _ _ h1 h2
    simpa [frame, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-! ### Phase 4: `cmp` -/

private lemma step_cmp_nil_nil (s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 3, v, mkStk s0 s1 [] []⟩ : preCfg) =
      some ⟨some 4, (none, none), mkStk s0 s1 [] []⟩ := by
  simp [preProg, stmtCmp, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_2, update_mkStk_3]

private lemma step_cmp_cons_eq (x : Bool) (xs ys s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 3, v, mkStk s0 s1 (x :: xs) (x :: ys)⟩ : preCfg) =
      some ⟨some 3, (some x, some x), mkStk s0 s1 xs ys⟩ := by
  simp [preProg, stmtCmp, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_2, update_mkStk_3]

private lemma step_cmp_cons_ne {x y : Bool} (hxy : x ≠ y) (xs ys s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 3, v, mkStk s0 s1 (x :: xs) (y :: ys)⟩ : preCfg) =
      some ⟨some 5, (some x, some y), mkStk s0 s1 xs ys⟩ := by
  simp [preProg, stmtCmp, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_2, update_mkStk_3, hxy]

private lemma step_cmp_nil_cons (y : Bool) (ys s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 3, v, mkStk s0 s1 [] (y :: ys)⟩ : preCfg) =
      some ⟨some 5, (none, some y), mkStk s0 s1 [] ys⟩ := by
  simp [preProg, stmtCmp, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_2, update_mkStk_3]

private lemma step_cmp_cons_nil (x : Bool) (xs s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 3, v, mkStk s0 s1 (x :: xs) []⟩ : preCfg) =
      some ⟨some 5, (some x, none), mkStk s0 s1 xs []⟩ := by
  simp [preProg, stmtCmp, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_2, update_mkStk_3]

private lemma run_cmp_eq (xs s0 s1 : List Bool) (v : preσ) :
    ∃ v', Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 3, v, mkStk s0 s1 xs xs⟩ : preCfg)
      (some ⟨some 4, v', mkStk s0 s1 [] []⟩)
      (xs.length + 1)) := by
  induction xs generalizing v with
  | nil =>
    exact ⟨(none, none), ⟨evals_one (step_cmp_nil_nil s0 s1 v)⟩⟩
  | cons x xs ih =>
    have h1 := evals_one (step_cmp_cons_eq x xs xs s0 s1 v)
    obtain ⟨v', ⟨h2⟩⟩ := ih (some x, some x)
    refine ⟨v', ⟨?_⟩⟩
    have ht := EvalsToInTime.trans (TM2.step preProg) 1 (xs.length + 1) _ _ _ h1 h2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

private lemma run_cmp_ne (xs ys s0 s1 : List Bool) (v : preσ) (hne : xs ≠ ys) :
    ∃ v' xs' ys', xs'.length ≤ xs.length ∧ ys'.length ≤ ys.length ∧
      Nonempty (EvalsToInTime (TM2.step preProg)
        (⟨some 3, v, mkStk s0 s1 xs ys⟩ : preCfg)
        (some ⟨some 5, v', mkStk s0 s1 xs' ys'⟩)
        (xs.length + 1)) := by
  induction xs generalizing ys v with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons y ys =>
      refine ⟨(none, some y), [], ys, le_rfl, Nat.le_succ _,
        ⟨evals_one (step_cmp_nil_cons y ys s0 s1 v)⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨(some x, none), xs, [], Nat.le_succ _, le_rfl,
        ⟨evals_mono (evals_one (step_cmp_cons_nil x xs s0 s1 v)) (by simp)⟩⟩
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        have hne' : xs ≠ ys := fun h => hne (congrArg (x :: ·) h)
        have h1 := evals_one (step_cmp_cons_eq x xs ys s0 s1 v)
        obtain ⟨v', xs', ys', hxs', hys', ⟨h2⟩⟩ := ih ys (some x, some x) hne'
        refine ⟨v', xs', ys', hxs'.trans (Nat.le_succ _), hys'.trans (Nat.le_succ _), ⟨?_⟩⟩
        have ht := EvalsToInTime.trans (TM2.step preProg) 1 (xs.length + 1) _ _ _ h1 h2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
      · refine ⟨(some x, some y), xs, ys, Nat.le_succ _, Nat.le_succ _,
          ⟨evals_mono (evals_one (step_cmp_cons_ne hxy xs ys s0 s1 v)) (by simp)⟩⟩

/-! ### Phase 5a: `restore` -/

private lemma step_restore_cons (x : Bool) (s0 s1 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 4, v, mkStk s0 (x :: s1) [] []⟩ : preCfg) =
      some ⟨some 4, (some x, none), mkStk (x :: s0) s1 [] []⟩ := by
  simp [preProg, stmtRestore, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma step_restore_nil (s0 : List Bool) (v : preσ) :
    TM2.step preProg (⟨some 4, v, mkStk s0 [] [] []⟩ : preCfg) =
      some ⟨none, (none, none), mkStk (true :: s0) [] [] []⟩ := by
  simp [preProg, stmtRestore, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1]

private lemma run_restore (s1 s0 : List Bool) (v : preσ) :
    Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 4, v, mkStk s0 s1 [] []⟩ : preCfg)
      (some ⟨none, (none, none), mkStk (true :: (s1.reverse ++ s0)) [] [] []⟩)
      (s1.length + 1)) := by
  induction s1 generalizing s0 v with
  | nil =>
    exact ⟨evals_one (step_restore_nil s0 v)⟩
  | cons x s1 ih =>
    have h1 := evals_one (step_restore_cons x s0 s1 v)
    obtain ⟨h2⟩ := ih (x :: s0) (some x, none)
    have ht := EvalsToInTime.trans (TM2.step preProg) 1 (s1.length + 1) _ _ _ h1 h2
    exact ⟨by simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht⟩

/-! ### Phase 5b: `clear` -/

private lemma step_clear_empty (v : preσ) :
    TM2.step preProg (⟨some 5, v, mkStk [] [] [] []⟩ : preCfg) =
      some ⟨none, (none, none), mkStk [false] [] [] []⟩ := by
  simp [preProg, stmtClear, TM2.step, TM2.stepAux, mkStk,
    update_mkStk_0, update_mkStk_1, update_mkStk_2, update_mkStk_3]

private lemma step_clear_nonempty {s0 s1 s2 s3 : List Bool} (v : preσ)
    (hne : ¬ (s0 = [] ∧ s1 = [] ∧ s2 = [] ∧ s3 = [])) :
    TM2.step preProg (⟨some 5, v, mkStk s0 s1 s2 s3⟩ : preCfg) =
      some ⟨some 5, (some true, none), mkStk s0.tail s1.tail s2.tail s3.tail⟩ := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
  all_goals
    simp [preProg, stmtClear, TM2.step, TM2.stepAux, mkStk,
      update_mkStk_0, update_mkStk_1, update_mkStk_2, update_mkStk_3]

private lemma run_clear (m : ℕ) (s0 s1 s2 s3 : List Bool) (v : preσ)
    (hm : s0.length + s1.length + s2.length + s3.length ≤ m) :
    Nonempty (EvalsToInTime (TM2.step preProg)
      (⟨some 5, v, mkStk s0 s1 s2 s3⟩ : preCfg)
      (some ⟨none, (none, none), mkStk [false] [] [] []⟩)
      (m + 1)) := by
  induction m generalizing s0 s1 s2 s3 v with
  | zero =>
    have h0 : s0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; subst h1; subst h2; subst h3
    exact ⟨evals_one (step_clear_empty v)⟩
  | succ m ih =>
    by_cases he : s0 = [] ∧ s1 = [] ∧ s2 = [] ∧ s3 = []
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨evals_mono (evals_one (step_clear_empty v)) (by omega)⟩
    · have h1 := evals_one (step_clear_nonempty v he)
      have hdec : s0.tail.length + s1.tail.length + s2.tail.length + s3.tail.length ≤ m := by
        cases s0 <;> cases s1 <;> cases s2 <;> cases s3
        · exact absurd ⟨rfl, rfl, rfl, rfl⟩ he
        all_goals (simp at hm ⊢; omega)
      obtain ⟨h2⟩ := ih s0.tail s1.tail s2.tail s3.tail (some true, none) hdec
      have ht := EvalsToInTime.trans (TM2.step preProg) 1 (m + 1) _ _ _ h1 h2
      exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht⟩

/-! ### Full specification of `preTM` -/

private lemma preTM_run (a u b v : List Bool) :
    let L := delimit (delimit a ++ u) ++ (delimit b ++ v)
    (a = b → Nonempty (TM2OutputsInTime preTM L (some (true :: L)) (8 * L.length + 5))) ∧
    (a ≠ b → Nonempty (TM2OutputsInTime preTM L (some [false]) (8 * L.length + 5))) := by
  intro L
  have hL : L = frame (frame a) ++ [true, false] ++ (frame u ++ [false] ++ (frame b ++ [false] ++ v)) :=
    pair_decomp a u b v
  have hlen : L.length = 4 * a.length + 2 + 2 * u.length + 1 + 2 * b.length + 1 + v.length := by
    rw [hL]
    simp [frame_length]
    omega
  obtain ⟨v1, ⟨h1⟩⟩ := run_readA a (frame u ++ [false] ++ (frame b ++ [false] ++ v)) [] [] [] (none, none)
  let s1a := (frame (frame a) ++ [true, false]).reverse ++ []
  obtain ⟨v2, ⟨h2⟩⟩ := run_skipU u (frame b ++ [false] ++ v) s1a (a.reverse ++ []) [] v1
  let s1b := (frame u ++ [false]).reverse ++ s1a
  obtain ⟨v3, ⟨h3⟩⟩ := run_readB b v s1b (a.reverse ++ []) [] v2
  let s1c := (frame b ++ [false]).reverse ++ s1b
  have h12 := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h1 h2
  have h123 := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h12 h3
  have hs1c_rev : s1c.reverse ++ v = L := by
    rw [hL]
    simp [s1c, s1b, s1a, List.append_assoc]
  have hs1c_len : s1c.length = 4 * a.length + 2 + 2 * u.length + 1 + 2 * b.length + 1 := by
    simp [s1c, s1b, s1a, frame_length]
    omega
  have ha_rev : a.reverse ++ [] = a.reverse := List.append_nil _
  have hb_rev : b.reverse ++ [] = b.reverse := List.append_nil _
  rw [ha_rev, hb_rev] at h123
  constructor
  · intro hab
    subst hab
    obtain ⟨v4, ⟨h4⟩⟩ := run_cmp_eq a.reverse v s1c v3
    obtain ⟨h5⟩ := run_restore s1c v v4
    rw [hs1c_rev] at h5
    have h1234 := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h123 h4
    have hall := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h1234 h5
    change Nonempty (EvalsToInTime (TM2.step preProg) (initList preTM L)
      (some (haltList preTM (true :: L))) _)
    rw [initList_pre, haltList_pre]
    rw [← hL] at hall
    exact ⟨evals_mono hall (by rw [List.length_reverse]; omega)⟩
  · intro hab
    have hrevne : a.reverse ≠ b.reverse := fun h => hab (List.reverse_inj.mp h)
    obtain ⟨v4, xs', ys', hxs', hys', ⟨h4⟩⟩ := run_cmp_ne a.reverse b.reverse v s1c v3 hrevne
    have hbound : v.length + s1c.length + xs'.length + ys'.length ≤
        v.length + s1c.length + a.length + b.length := by
      rw [List.length_reverse] at hxs' hys'
      omega
    obtain ⟨h5⟩ := run_clear (v.length + s1c.length + a.length + b.length) v s1c xs' ys' v4 hbound
    have h1234 := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h123 h4
    have hall := EvalsToInTime.trans (TM2.step preProg) _ _ _ _ _ h1234 h5
    change Nonempty (EvalsToInTime (TM2.step preProg) (initList preTM L)
      (some (haltList preTM [false])) _)
    rw [initList_pre, haltList_pre]
    rw [← hL] at hall
    exact ⟨evals_mono hall (by rw [List.length_reverse]; omega)⟩

/-! ## Combining `preTM` and an arbitrary `FinTM2` via a one-step dispatcher -/

private lemma dispatch_machines (N : FinTM2)
    (inE : N.Γ N.k₀ ≃ Bool) (outE : N.Γ N.k₁ ≃ Bool) :
    ∃ (R : FinTM2) (u : R.Γ R.k₀ ≃ Bool) (v : R.Γ R.k₁ ≃ Bool),
      (∀ (xs zs : List Bool) (t w : ℕ),
        TM2OutputsInTime preTM xs (some (true :: xs)) t →
        TM2OutputsInTime N (xs.map inE.invFun) (some (zs.map outE.invFun)) w →
        Nonempty (TM2OutputsInTime R (xs.map u.invFun) (some (zs.map v.invFun)) (w + 1 + t))) ∧
      (∀ (xs : List Bool) (t : ℕ),
        TM2OutputsInTime preTM xs (some [false]) t →
        Nonempty (TM2OutputsInTime R (xs.map u.invFun) (some ([false].map v.invFun)) (1 + t))) := by
  let B : preTM.K ⊕ N.K → Type := Sum.elim preTM.Γ N.Γ
  obtain ⟨i, hi, e, he⟩ := shared_input preTM N inE
  let L := Option (preTM.Λ ⊕ N.Λ)
  let S := (preTM.σ × N.σ) × Bool
  let initS : S := ((preTM.initialState, N.initialState), false)
  let left (k : preTM.K) : preTM.Γ k ≃ B (.inl k) := Equiv.refl _
  obtain ⟨p, hp⟩ := translate_machine preTM (B := B) Sum.inl Sum.inl_injective left
    (fun l => (some (.inl l) : L)) (some (none : L))
    (fun x => ((x, N.initialState), false)) (fun s => s.1.1) (fun _ => rfl)
  obtain ⟨q, hq⟩ := translate_machine N (B := B) i hi e
    (fun l => (some (.inr l) : L)) none
    (fun y => ((preTM.initialState, y), false)) (fun s => s.1.2) (fun _ => rfl)
  let dispStmt : TM2.Stmt B L S :=
    TM2.Stmt.pop (.inl preTM.k₁) (fun s o => (s.1, o.getD false)) <|
    TM2.Stmt.branch (fun s => s.2)
      (TM2.Stmt.load (fun _ => initS) <|
       TM2.Stmt.goto (fun _ => some (.inr N.main)))
      (TM2.Stmt.load (fun _ => initS) <|
       TM2.Stmt.push (i N.k₁) (fun _ => e N.k₁ (outE.invFun false)) <|
       TM2.Stmt.halt)
  let prog : L → TM2.Stmt B L S
    | none => dispStmt
    | some (.inl l) => p l
    | some (.inr l) => q l
  let _ := preTM.kFin
  let _ := N.kFin
  let _ := preTM.ΛFin
  let _ := N.ΛFin
  let _ := preTM.σFin
  let _ := N.σFin
  let R : FinTM2 :=
    { K := preTM.K ⊕ N.K
      k₀ := .inl preTM.k₀
      k₁ := i N.k₁
      Γ := B
      Λ := L
      main := some (.inl preTM.main)
      σ := S
      initialState := initS
      Γk₀Fin := preTM.Γk₀Fin
      m := prog }
  let u : R.Γ R.k₀ ≃ Bool := (left preTM.k₀).symm
  let v : R.Γ R.k₁ ≃ Bool := (e N.k₁).symm.trans outE
  have stR (a : List (R.Γ R.k₀)) : initList R a =
      ⟨some R.main, R.initialState, Function.update (fun _ => []) R.k₀ a⟩ := by
    rw [← singleton_init]; rfl
  have fnR (a : List (R.Γ R.k₁)) : haltList R a =
      ⟨none, R.initialState, Function.update (fun _ => []) R.k₁ a⟩ := by
    rw [← singleton_halt]; rfl
  have hmap_left1 (ws : List Bool) : ws.map (left preTM.k₁) = ws := by
    change ws.map id = ws; exact List.map_id _
  have hmap_v (ws : List Bool) : ws.map v.invFun = (ws.map outE.invFun).map (e N.k₁) := by
    rw [List.map_map]; rfl
  refine ⟨R, u, v, ?_, ?_⟩
  · intro xs zs t w hPre hN
    obtain ⟨rPre⟩ := hp prog (fun _ => rfl) xs (true :: xs) t hPre
    obtain ⟨rN⟩ := hq prog (fun _ => rfl) (xs.map inE.invFun) (zs.map outE.invFun) w hN
    have hdisp : TM2.step prog ⟨some none, initS, Function.update (fun _ => []) (Sum.inl preTM.k₁) (true :: xs)⟩ =
        some ⟨some (some (.inr N.main)), initS, Function.update (fun _ => []) (Sum.inl preTM.k₁) xs⟩ := by
      dsimp [prog, dispStmt, TM2.step, TM2.stepAux]
      rw [Function.update_self, Function.update_idem]
      rfl
    have hbridge : Function.update (fun j => ([] : List (B j))) (Sum.inl preTM.k₁) xs =
        Function.update (fun j => ([] : List (B j))) (i N.k₀) ((xs.map inE.invFun).map (e N.k₀)) := by
      rw [he (xs.map inE.invFun)]
      have hxs : (xs.map inE.invFun).map inE = xs := by
        simp [List.map_map, Function.comp_def, Equiv.invFun_as_coe]
      exact congrArg (Function.update (fun j => ([] : List (B j))) (Sum.inl preTM.k₁)) hxs.symm
    have rDisp : EvalsToInTime (TM2.step prog)
        ⟨some none, initS, Function.update (fun _ => []) (Sum.inl preTM.k₁) (true :: xs)⟩
        (some ⟨some (some (.inr N.main)), initS,
          Function.update (fun _ => []) (i N.k₀) ((xs.map inE.invFun).map (e N.k₀))⟩) 1 := by
      rw [← hbridge]
      exact evals_one hdisp
    change Nonempty (EvalsToInTime R.step (initList R (xs.map u.invFun))
      (some (haltList R (zs.map v.invFun))) (w + 1 + t))
    rw [stR, fnR, hmap_v]
    erw [hmap_left1 (true :: xs)] at rPre
    have h12 := EvalsToInTime.trans (TM2.step prog) t 1 _ _ _ rPre rDisp
    have h123 := EvalsToInTime.trans (TM2.step prog) (1 + t) w _ _ _ h12 rN
    exact ⟨evals_mono h123 (by omega)⟩
  · intro xs t hPre
    obtain ⟨rPre⟩ := hp prog (fun _ => rfl) xs [false] t hPre
    have hdisp : TM2.step prog ⟨some none, initS, Function.update (fun _ => []) (Sum.inl preTM.k₁) [false]⟩ =
        some ⟨none, initS, Function.update (fun _ => []) (i N.k₁) [e N.k₁ (outE.invFun false)]⟩ := by
      dsimp [prog, dispStmt, TM2.step, TM2.stepAux]
      rw [Function.update_self, Function.update_idem]
      have hempty : Function.update (fun j => ([] : List (B j))) (Sum.inl preTM.k₁) [] =
          fun j => ([] : List (B j)) := Function.update_eq_self_iff.mpr rfl
      change some (cond false _ (⟨none, initS,
        Function.update (Function.update (fun j => ([] : List (B j))) (Sum.inl preTM.k₁) []) (i N.k₁)
          (e N.k₁ (outE.invFun false) ::
            Function.update (fun j => ([] : List (B j))) (Sum.inl preTM.k₁) [] (i N.k₁))⟩ : TM2.Cfg B L S)) = _
      rw [hempty]
      rfl
    have rDisp : EvalsToInTime (TM2.step prog)
        ⟨some none, initS, Function.update (fun _ => []) (Sum.inl preTM.k₁) [false]⟩
        (some ⟨none, initS, Function.update (fun _ => []) (i N.k₁) [e N.k₁ (outE.invFun false)]⟩) 1 :=
      evals_one hdisp
    change Nonempty (EvalsToInTime R.step (initList R (xs.map u.invFun))
      (some (haltList R ([false].map v.invFun))) (1 + t))
    rw [stR, fnR, hmap_v]
    erw [hmap_left1 [false]] at rPre
    exact ⟨EvalsToInTime.trans (TM2.step prog) t 1 _ _ _ rPre rDisp⟩

private lemma encodeNat_eq_iff (n k : ℕ) :
    Computability.encodeNat n = Computability.encodeNat k ↔ n = k := by
  constructor
  · intro h
    have := congrArg Computability.decodeNat h
    simpa [Computability.decode_encodeNat] using this
  · intro h; rw [h]

private lemma guard_polytime (f : Rect' × Rect' → Bool)
    (F : TM2ComputableInPolyTime pair' encodeBool f) :
    Nonempty (TM2ComputableInPolyTime pair' encodeBool
      (fun p => decide (p.1.1 = p.2.1) && f p)) := by
  obtain ⟨R, u, v, hTrue, hFalse⟩ := dispatch_machines F.tm F.inputAlphabet F.outputAlphabet
  let poly : Polynomial ℕ := F.time + Polynomial.C 8 * Polynomial.X + Polynomial.C 6
  refine ⟨{ tm := R
            inputAlphabet := u
            outputAlphabet := v
            time := poly
            outputsFun := fun p => Classical.choice ?_ }⟩
  let a := Computability.encodeNat p.1.1
  let uM := delimit (Computability.encodeNat p.1.2.1) ++
    (List.finRange p.1.1).flatMap (fun i => (List.finRange p.1.2.1).map (p.1.2.2 i))
  let b := Computability.encodeNat p.2.1
  let vN := delimit (Computability.encodeNat p.2.2.1) ++
    (List.finRange p.2.1).flatMap (fun i => (List.finRange p.2.2.1).map (p.2.2.2 i))
  have hp : pair' p = delimit (delimit a ++ uM) ++ (delimit b ++ vN) := by
    simp [pair', pack', a, uM, b, vN, List.append_assoc]
  have hpoly : poly.eval (pair' p).length = F.time.eval (pair' p).length + 8 * (pair' p).length + 6 := by
    simp [poly]
  obtain ⟨hPreEq, hPreNe⟩ := preTM_run a uM b vN
  rw [← hp] at hPreEq hPreNe
  by_cases hdim : p.1.1 = p.2.1
  · have hab : a = b := (encodeNat_eq_iff p.1.1 p.2.1).mpr hdim
    obtain ⟨hPre⟩ := hPreEq hab
    obtain ⟨hRun⟩ := hTrue (pair' p) (encodeBool (f p)) (8 * (pair' p).length + 5)
      (F.time.eval (pair' p).length) hPre (F.outputsFun p)
    rw [hdim]
    simp only [decide_true, Bool.true_and]
    exact ⟨evals_mono hRun (by rw [hpoly]; omega)⟩
  · have hab : a ≠ b := fun h => hdim ((encodeNat_eq_iff p.1.1 p.2.1).mp h)
    obtain ⟨hPre⟩ := hPreNe hab
    obtain ⟨hRun⟩ := hFalse (pair' p) (8 * (pair' p).length + 5) hPre
    simp only [hdim, decide_false, Bool.false_and, encodeBool]
    exact ⟨evals_mono hRun (by rw [hpoly]; omega)⟩

end OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2

theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R3_H2_R1.H2 := by
  intro f ⟨F⟩
  exact ⟨fun p => decide (p.1.1 = p.2.1) && f p,
    OMA.P_wpc_graph_isomorphism_in_p_R3_H2_R1_H2.guard_polytime f F,
    fun _ => rfl⟩
