import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1.H3`

Given any polynomial-time decision procedure `D : List Bool → Bool` (`IsPolyTime D`), we prove
`IsPolyTime (fun p : List Bool × List Bool => D p.1)`.

On input `bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w`, the wrapper machine extracts
`bitEncode x` onto `M.tm.k₀`, drains `bitEncode w`, runs the lifted machine `M.tm`, transfers the
single output bit from `M.tm.k₁` onto `out`, and halts in at most `N + 3 + M.time.eval N` steps.
-/

namespace OMA.PneNPR1H2R3H1R3H1R2H1R1H3

open Computability Turing ComplexityTheory BitstringEncoding

inductive PPK | inp | tmp | out deriving DecidableEq

instance : Fintype PPK := ⟨{.inp, .tmp, .out}, by rintro (_|_|_) <;> simp⟩

inductive PLab | undel | drain | revToK0 | finish deriving DecidableEq

instance : Fintype PLab := ⟨{.undel, .drain, .revToK0, .finish}, by rintro (_|_|_|_) <;> simp⟩

variable {D : List Bool → Bool} (M : TM2ComputableInPolyTime bitEncode bitEncode D)

local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin

private abbrev PK := PPK ⊕ M.tm.K
private abbrev PΓ : PK M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev PΛ := PLab ⊕ M.tm.Λ
private abbrev Pσ := Option Bool ⊕ M.tm.σ

@[simp] private def pOpt : Pσ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def pv : Pσ M → M.tm.σ
  | .inr s => s
  | _ => M.tm.initialState

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (PΓ M) (PΛ M) (Pσ M)
  | .push k f q => .push (.inr k) (fun s => f (pv M s)) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun s o => .inr (f (pv M s) o)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun s o => .inr (f (pv M s) o)) (liftStmt q)
  | .load f q => .load (fun s => .inr (f (pv M s))) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f (pv M s)) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto fun s => .inr (f (pv M s))
  | .halt => .goto fun _ => .inl .finish

@[simp] private def projProg : PΛ M → TM2.Stmt (PΓ M) (PΛ M) (Pσ M)
  | .inl .undel =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).getD false)
        (.pop (.inl .inp) (fun _ o => .inl o)
          (.push (.inl .tmp) (fun v => (pOpt M v).getD false)
            (.load (fun _ => .inl none) (.goto fun _ => .inl .undel))))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drain)))
  | .inl .drain =>
    .pop (.inl .inp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).isSome)
        (.load (fun _ => .inl none) (.goto fun _ => .inl .drain))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
  | .inl .revToK0 =>
    .pop (.inl .tmp) (fun _ o => .inl o)
      (.branch (fun v => (pOpt M v).isSome)
        (.push (.inr M.tm.k₀) (fun v => M.inputAlphabet.invFun ((pOpt M v).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToK0)))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inl .finish =>
    .pop (.inr M.tm.k₁) (fun _ o => .inl (o.map M.outputAlphabet.toFun))
      (.push (.inl .out) (fun v => (pOpt M v).getD false)
        (.load (fun _ => .inl none) .halt))
  | .inr l => liftStmt M (M.tm.m l)

private noncomputable abbrev projTM : FinTM2 :=
  ⟨(.inl .inp : PK M), .inl .out, PΓ M, PΛ M, .inl .undel, Pσ M, .inl none, projProg M⟩

private abbrev PCfg := TM2.Cfg (PΓ M) (PΛ M) (Pσ M)

private noncomputable def pStepIter (n : ℕ) (c : PCfg M) : Option (PCfg M) :=
  (fun o => Option.bind o (TM2.step (projProg M)))^[n] (some c)

private lemma pStepIter_succ (n : ℕ) (c₁ c₂ : PCfg M)
    (h : TM2.step (projProg M) c₁ = some c₂) :
    pStepIter M (n + 1) c₁ = pStepIter M n c₂ := by
  dsimp only [pStepIter]
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma pStepIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : PCfg M}
    (h₁ : pStepIter M n₁ c₁ = some c₂) (h₂ : pStepIter M n₂ c₂ = some c₃) :
    pStepIter M (n₂ + n₁) c₁ = some c₃ := by
  dsimp only [pStepIter] at h₁ h₂ ⊢
  rw [Function.iterate_add_apply, h₁]; exact h₂

@[simp] private def mkPStk (inp tmp out : List Bool) (sM : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    ∀ k : PK M, List (PΓ M k)
  | .inl .inp => inp
  | .inl .tmp => tmp
  | .inl .out => out
  | .inr k => sM k

private def empM : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

private def mkK0Stk (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then h ▸ xs else []

private lemma mkK0Stk_nil : mkK0Stk M [] = empM M := by
  funext k; dsimp only [mkK0Stk, empM]; split_ifs with h
  · subst h; rfl
  · rfl

@[simp] private lemma upd0 (l : List (M.tm.Γ M.tm.k₀)) (a) :
    Function.update (mkK0Stk M l) M.tm.k₀ (a :: mkK0Stk M l M.tm.k₀) = mkK0Stk M (a :: l) := by
  funext k; by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, mkK0Stk]
  · simp [Function.update, mkK0Stk, h]

@[simp] private lemma upd (a b c v : List Bool) (S : ∀ k, List (M.tm.Γ k)) (j : PPK) :
    Function.update (mkPStk M a b c S) (.inl j) v =
      mkPStk M (if j = .inp then v else a) (if j = .tmp then v else b)
        (if j = .out then v else c) S := by
  funext i; cases j <;> rcases i with (_|_|_) | i <;> simp [Function.update]

private lemma update_mkPStk_inr (a b c : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    Function.update (mkPStk M a b c S) (.inr k) v = mkPStk M a b c (Function.update S k v) := by
  funext j; rcases j with j | j
  · cases j <;> simp [Function.update]
  · simp only [Function.update, mkPStk, Sum.inr.injEq]; split_ifs with h
    · subst h; rfl
    · rfl

private lemma run_undel (rest xs acc : List Bool) :
    pStepIter M (xs.length + 1)
        ⟨some (.inl .undel), .inl none, mkPStk M (delimit xs ++ rest) acc [] (empM M)⟩ =
      some ⟨some (.inl .drain), .inl none, mkPStk M rest (xs.reverseAux acc) [] (empM M)⟩ := by
  induction xs generalizing acc with
  | nil => refine pStepIter_succ M 0 _ _ ?_; simp [delimit]
  | cons b t ih => refine (pStepIter_succ M _ _ _ ?_).trans (ih (b :: acc)); simp [delimit]

private lemma run_drain (acc ys : List Bool) :
    pStepIter M (ys.length + 1) ⟨some (.inl .drain), .inl none, mkPStk M ys acc [] (empM M)⟩ =
      some ⟨some (.inl .revToK0), .inl none, mkPStk M [] acc [] (empM M)⟩ := by
  induction ys with
  | nil => refine pStepIter_succ M 0 _ _ ?_; simp
  | cons b t ih => refine (pStepIter_succ M _ _ _ ?_).trans ih; simp

private lemma run_revToK0 (xs acc : List Bool) :
    pStepIter M (xs.length + 1)
        ⟨some (.inl .revToK0), .inl none,
          mkPStk M [] xs [] (mkK0Stk M (acc.map M.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr M.tm.main), .inr M.tm.initialState,
        mkPStk M [] [] [] (mkK0Stk M ((xs.reverseAux acc).map M.inputAlphabet.invFun))⟩ := by
  induction xs generalizing acc with
  | nil => refine pStepIter_succ M 0 _ _ ?_; simp
  | cons b t ih =>
    refine (pStepIter_succ M _ _ _ ?_).trans (ih (b :: acc)); simp [update_mkPStk_inr]

private def liftCfg (c : M.tm.Cfg) : PCfg M :=
  ⟨some (match c.l with | some l => .inr l | none => .inl .finish), .inr c.var,
    mkPStk M [] [] [] c.stk⟩

private lemma stepAux_lift (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ)
    (S : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (liftStmt M q) (.inr v) (mkPStk M [] [] [] S) = liftCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S <;>
    simp only [liftStmt, TM2.stepAux, mkPStk, update_mkPStk_inr, pv, *] <;>
    first | rfl | exact (Bool.apply_cond (liftCfg M)).symm

private lemma run_M_iter (t : ℕ) : ∀ c₁ c₂ : M.tm.Cfg,
      (fun o => Option.bind o M.tm.step)^[t] (some c₁) = some c₂ →
      pStepIter M t (liftCfg M c₁) = some (liftCfg M c₂) := by
  induction t with
  | zero => rintro _ _ ⟨⟩; rfl
  | succ t ih =>
    rintro ⟨_ | l, v, S⟩ c₂ h <;> simp only [Function.iterate_succ_apply] at h
    · have : ∀ m, (fun o => Option.bind o M.tm.step)^[m] none = none := Function.iterate_fixed rfl
      cases h.symm.trans (this t)
    · refine (pStepIter_succ M t _ _ ?_).trans (ih _ c₂ h)
      exact congrArg some (stepAux_lift M _ v S)

private lemma step_finish (b : Bool) :
    pStepIter M 1 (liftCfg M (haltList M.tm (List.map M.outputAlphabet.invFun [b]))) =
    some (haltList (projTM M) (List.map (Equiv.refl Bool).invFun [b])) := by
  refine pStepIter_succ M 0 _ _ ?_
  simp only [liftCfg, haltList, TM2.step, projProg, TM2.stepAux, mkPStk, dite_true,
    List.map_cons, List.map_nil, pOpt, update_mkPStk_inr, upd, ↓reduceIte, reduceCtorEq]
  congr 2; funext j; rcases j with j | j
  · cases j <;> simp
  · by_cases h : j = M.tm.k₁
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private noncomputable def projComputable :
    TM2ComputableInPolyTime bitEncode bitEncode (fun p : List Bool × List Bool => D p.1) where
  tm := projTM M
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 3 + M.time
  outputsFun p := by
    rcases p with ⟨x, w⟩
    let bx := bitEncode x
    let bw := bitEncode w
    have hInit : initList (projTM M) (List.map (Equiv.refl Bool).invFun (delimit bx ++ bw)) =
        ⟨some (.inl .undel), .inl none, mkPStk M (delimit bx ++ bw) [] [] (empM M)⟩ := by
      dsimp only [initList, projTM]; congr 1; funext j; rcases j with (_|_|_) | j <;> simp [empM]
    have s3 := run_revToK0 M bx.reverse []
    simp only [List.length_reverse, List.reverseAux_eq, List.reverse_reverse, List.append_nil,
      List.map_nil, mkK0Stk_nil] at s3
    let hm := M.outputsFun x
    have hMInit : liftCfg M (initList M.tm (List.map M.inputAlphabet.invFun bx)) =
        ⟨some (.inr M.tm.main), .inr M.tm.initialState,
          mkPStk M [] [] [] (mkK0Stk M (bx.map M.inputAlphabet.invFun))⟩ := by
      dsimp only [liftCfg, initList]; congr 2; funext j; dsimp only [mkK0Stk]; split_ifs with h
      · subst h; rfl
      · rfl
    have s4 := run_M_iter M hm.steps _ _ hm.evals_in_steps
    rw [hMInit] at s4
    have cAll := pStepIter_trans M
      (pStepIter_trans M (pStepIter_trans M (run_undel M bw bx []) (run_drain M bx.reverse bw)) s3)
      (pStepIter_trans M s4 (step_finish M (D x)))
    rw [← hInit] at cAll
    have hLen : (delimit bx ++ bw).length = 2 * bx.length + 1 + bw.length := by simp
    have hMono : M.time.eval bx.length ≤ M.time.eval (delimit bx ++ bw).length := by
      simp only [Polynomial.eval_eq_sum_range]; gcongr; omega
    have hm_le : hm.steps ≤ M.time.eval bx.length := hm.steps_le_m
    exact
      { steps := _
        evals_in_steps := cAll
        steps_le_m := by
          simp only [show bitEncode (x, w) = delimit bx ++ bw from rfl, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C]
          omega }

end OMA.PneNPR1H2R3H1R3H1R2H1R1H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1.H3 := by
  intro D ⟨M⟩
  exact ⟨OMA.PneNPR1H2R3H1R3H1R2H1R1H3.projComputable M⟩
