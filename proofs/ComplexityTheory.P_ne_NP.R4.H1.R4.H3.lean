import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4

-- Credit: @AlAntonov
-- Credit: @NotoriousPyro
-- Credit: @mcmorrod-web

-- Proof of ComplexityTheory.P_ne_NP.R4.H1.R4.H3

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R4.H3`

Constructs a polynomial-time multi-stack Turing machine (`FinTM2`) that, given
the three-field encoding `enc (n, x, r)` on its input stack and polynomial-time
machines for `f : List Bool → List Bool` and
`g : ℕ × List Bool × List Bool → List Bool`, computes
`x ++ g (n, f x, r)` on its output stack in polynomial time.

The host machine embeds both subroutines verbatim via disjoint stack and label
namespaces (`WireStack`, `WireLabel`), parses `(n, x, r)` while saving a copy
of `x.reverse`, runs `f` on `x`, builds `enc (n, f x, r)` in reverse order on
`g`'s input stack, runs `g`, and writes `x ++ g (n, f x, r)` to the output
stack. Output lengths of `f` and `g` are bounded polynomially from their
per-step push bounds (`maxPushes`).
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H3

open Computability StateTransition Turing

private def enc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private def evalsToInTime_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evalsToInTime_mono (h₁.trans _ _ _ _ _ _ h₂) (by omega)

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (maxPushes h.tm)

private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

private inductive WireStack (K₁ K₂ : Type) : Type
  | inp
  | out
  | bufN
  | bufX
  | bufXCopy
  | bufR
  | left : K₁ → WireStack K₁ K₂
  | right : K₂ → WireStack K₁ K₂
  deriving DecidableEq

private inductive WireLabel (Λ₁ Λ₂ : Type) : Type
  | parseN
  | parseX
  | parseR
  | loadF
  | loadR
  | revFX
  | loadFX
  | loadN
  | revG
  | writeG
  | writeX
  | left : Λ₁ → WireLabel Λ₁ Λ₂
  | right : Λ₂ → WireLabel Λ₁ Λ₂

private def WireΓ (M₁ M₂ : FinTM2) : WireStack M₁.K M₂.K → Type
  | .inp => Option Bool
  | .out => Bool
  | .bufN => Bool
  | .bufX => Bool
  | .bufXCopy => Bool
  | .bufR => Bool
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def mkWireStk {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool))
    (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : WireStack M₁.K M₂.K, List (WireΓ M₁ M₂ k)
  | .inp => sInp
  | .out => sOut
  | .bufN => sN
  | .bufX => sX
  | .bufXCopy => sXC
  | .bufR => sR
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

private lemma update_mkWireStk_inp {M₁ M₂ : FinTM2}
    (sInp sInp' : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .inp sInp' =
      mkWireStk sInp' sOut sN sX sXC sR S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_out {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sOut' sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .out sOut' =
      mkWireStk sInp sOut' sN sX sXC sR S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_bufN {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sN' sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .bufN sN' =
      mkWireStk sInp sOut sN' sX sXC sR S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_bufX {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sX sX' sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .bufX sX' =
      mkWireStk sInp sOut sN sX' sXC sR S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_bufXCopy {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sX sXC sXC' sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .bufXCopy sXC' =
      mkWireStk sInp sOut sN sX sXC' sR S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_bufR {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sX sXC sR sR' : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) .bufR sR' =
      mkWireStk sInp sOut sN sX sXC sR' S₁ S₂ := by
  funext k; cases k <;> (simp [mkWireStk, Function.update]; rfl)

private lemma update_mkWireStk_left {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) (.left k) l =
      mkWireStk sInp sOut sN sX sXC sR (Function.update S₁ k l) S₂ := by
  funext x
  cases x with
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkWireStk, Function.update]; rfl
      · simp [mkWireStk, Function.update, h]; rfl
  | _ => simp [mkWireStk, Function.update]; rfl

private lemma update_mkWireStk_right {M₁ M₂ : FinTM2}
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) (.right k) l =
      mkWireStk sInp sOut sN sX sXC sR S₁ (Function.update S₂ k l) := by
  funext x
  cases x with
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkWireStk, Function.update]; rfl
      · simp [mkWireStk, Function.update, h]; rfl
  | _ => simp [mkWireStk, Function.update]; rfl

private def embedLeft {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (WireΓ M₁ M₂) (WireLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .loadR)

private def embedRight {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (WireΓ M₁ M₂) (WireLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .revG)

private lemma stepAux_embedLeft {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (M₂ := M₂) q) (vo, v₁, v₂) (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) =
      ⟨some (r.l.elim .loadR .left), (vo, r.var, v₂),
        mkWireStk sInp sOut sN sX sXC sR r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkWireStk]
      erw [update_mkWireStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkWireStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkWireStk]
      erw [update_mkWireStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

private lemma stepAux_embedRight {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option Bool) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (M₁ := M₁) q) (vo, v₁, v₂) (mkWireStk sInp sOut sN sX sXC sR S₁ S₂) =
      ⟨some (r.l.elim .revG .right), (vo, v₁, r.var),
        mkWireStk sInp sOut sN sX sXC sR S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkWireStk]
      erw [update_mkWireStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkWireStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkWireStk]
      erw [update_mkWireStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

private lemma iterate_step_embedLeft {M₁ M₂ : FinTM2}
    (m_host : WireLabel M₁.Λ M₂.Λ →
      TM2.Stmt (WireΓ M₁ M₂) (WireLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (M₂ := M₂) (M₁.m l))
    (vo : Option Bool) (v₂ : M₂.σ)
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (vo, v₁, v₂),
            mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩) =
        some ⟨some .loadR, (vo, v₁', v₂),
          mkWireStk sInp sOut sN sX sXC sR S₁' S₂⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (vo, v₁, v₂),
          mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (vo, v₁, v₂),
          mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩ =
          some (TM2.stepAux (embedLeft (M₂ := M₂) (M₁.m l))
            (vo, v₁, v₂) (mkWireStk sInp sOut sN sX sXC sR S₁ S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

private lemma iterate_step_embedRight {M₁ M₂ : FinTM2}
    (m_host : WireLabel M₁.Λ M₂.Λ →
      TM2.Stmt (WireΓ M₁ M₂) (WireLabel M₁.Λ M₂.Λ) (Option Bool × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (M₁ := M₁) (M₂.m l))
    (vo : Option Bool) (v₁ : M₁.σ)
    (sInp : List (Option Bool)) (sOut sN sX sXC sR : List Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (vo, v₁, v₂),
            mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩) =
        some ⟨some .revG, (vo, v₁, v₂'),
          mkWireStk sInp sOut sN sX sXC sR S₁ S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (vo, v₁, v₂),
          mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (vo, v₁, v₂),
          mkWireStk sInp sOut sN sX sXC sR S₁ S₂⟩ =
          some (TM2.stepAux (embedRight (M₁ := M₁) (M₂.m l))
            (vo, v₁, v₂) (mkWireStk sInp sOut sN sX sXC sR S₁ S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

private instance fintypeWireStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (WireStack K₁ K₂) :=
  Fintype.ofEquiv (Fin 6 ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl 0 => .inp
        | .inl 1 => .out
        | .inl 2 => .bufN
        | .inl 3 => .bufX
        | .inl 4 => .bufXCopy
        | .inl 5 => .bufR
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .inp => .inl 0
        | .out => .inl 1
        | .bufN => .inl 2
        | .bufX => .inl 3
        | .bufXCopy => .inl 4
        | .bufR => .inl 5
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by
        rcases x with i | (k | k)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private instance fintypeWireLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (WireLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 11 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .parseN
        | .inl 1 => .parseX
        | .inl 2 => .parseR
        | .inl 3 => .loadF
        | .inl 4 => .loadR
        | .inl 5 => .revFX
        | .inl 6 => .loadFX
        | .inl 7 => .loadN
        | .inl 8 => .revG
        | .inl 9 => .writeG
        | .inl 10 => .writeX
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .parseN => .inl 0
        | .parseX => .inl 1
        | .parseR => .inl 2
        | .loadF => .inl 3
        | .loadR => .inl 4
        | .revFX => .inl 5
        | .loadFX => .inl 6
        | .loadN => .inl 7
        | .revG => .inl 8
        | .writeG => .inl 9
        | .writeX => .inl 10
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

private lemma replicate_append_cons {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

private lemma initList_nil_stk (M : FinTM2) :
    (initList M ([] : List (M.Γ M.k₀))).stk = fun _ => [] := by
  funext k; unfold initList; dsimp only; split_ifs with hk
  · cases hk; rfl
  · rfl

theorem wire_poly
    (f : List Bool → List Bool)
    (g : ℕ × List Bool × List Bool → List Bool)
    (hf : TM2ComputableInPolyTime id id f)
    (hg : TM2ComputableInPolyTime enc id g) :
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p => p.2.1 ++ g (p.1, f p.2.1, p.2.2))) := by
  let M₁ := hf.tm
  let M₂ := hg.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  let s₀ : Option Bool × M₁.σ × M₂.σ := (none, M₁.initialState, M₂.initialState)
  let tm : FinTM2 :=
    { K := WireStack M₁.K M₂.K
      k₀ := .inp
      k₁ := .out
      Γ := WireΓ M₁ M₂
      Λ := WireLabel M₁.Λ M₂.Λ
      main := .parseN
      σ := Option Bool × M₁.σ × M₂.σ
      initialState := s₀
      Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
      m := fun l => match l with
        | .left l₁ => embedLeft (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (M₁ := M₁) (M₂.m l₂)
        | .parseN =>
            .pop .inp (fun s o => match o with | some (some _) => (some true, s.2) | _ => (none, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .bufN (fun _ => true)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .parseN)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .parseX)))
        | .parseX =>
            .pop .inp (fun s o => match o with | some (some b) => (some b, s.2) | _ => (none, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .bufX (fun s => s.1.getD false)
                  (.push .bufXCopy (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .parseX))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .parseR)))
        | .parseR =>
            .pop .inp (fun s o => match o with | some (some b) => (some b, s.2) | _ => (none, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .bufR (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .parseR)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .loadF)))
        | .loadF =>
            .pop .bufX (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.left M₁.k₀) (fun s => hf.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadF)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .left M₁.main)))
        | .loadR =>
            .pop .bufR (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => hg.inputAlphabet.invFun (some (s.1.getD false)))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadR)))
                (.push (.right M₂.k₀) (fun _ => hg.inputAlphabet.invFun none)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .revFX))))
        | .revFX =>
            .pop (.left M₁.k₁) (fun s o => (o.map hf.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .bufX (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .revFX)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .loadFX)))
        | .loadFX =>
            .pop .bufX (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => hg.inputAlphabet.invFun (some (s.1.getD false)))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadFX)))
                (.push (.right M₂.k₀) (fun _ => hg.inputAlphabet.invFun none)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadN))))
        | .loadN =>
            .pop .bufN (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun _ => hg.inputAlphabet.invFun (some true))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadN)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .right M₂.main)))
        | .revG =>
            .pop (.right M₂.k₁) (fun s o => (o.map hg.outputAlphabet, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .bufX (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .revG)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .writeG)))
        | .writeG =>
            .pop .bufX (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .out (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .writeG)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .writeX)))
        | .writeX =>
            .pop .bufXCopy (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .out (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .writeX)))
                (.load (fun s => (none, s.2)) .halt)) }
  have hparseN : ∀ (n : ℕ) (rest : List (Option Bool)) (k : ℕ),
      EvalsToInTime tm.step
        ⟨some .parseN, s₀,
          mkWireStk (List.replicate n (some true) ++ none :: rest) [] (List.replicate k true)
            [] [] [] (fun _ => []) (fun _ => [])⟩
        (some ⟨some .parseX, s₀,
          mkWireStk rest [] (List.replicate (n + k) true)
            [] [] [] (fun _ => []) (fun _ => [])⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro rest k
        have hstep : tm.step
            ⟨some .parseN, s₀,
              mkWireStk (none :: rest) [] (List.replicate k true)
                [] [] [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .parseX, s₀,
              mkWireStk rest [] (List.replicate k true)
                [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseN) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_none, cond_false, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_inp]
        rw [Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro rest k
        have hstep : tm.step
            ⟨some .parseN, s₀,
              mkWireStk (some true :: (List.replicate n (some true) ++ none :: rest)) []
                (List.replicate k true) [] [] [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .parseN, s₀,
              mkWireStk (List.replicate n (some true) ++ none :: rest) []
                (List.replicate (k + 1) true) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseN) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_inp, update_mkWireStk_bufN]
          rfl
        have hrest := ih rest (k + 1)
        have hadd : n + (k + 1) = n + 1 + k := by omega
        rw [hadd] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseX : ∀ (xs : List Bool) (rest : List (Option Bool)) (sN accX accXC : List Bool),
      EvalsToInTime tm.step
        ⟨some .parseX, s₀,
          mkWireStk (xs.map some ++ none :: rest) [] sN accX accXC []
            (fun _ => []) (fun _ => [])⟩
        (some ⟨some .parseR, s₀,
          mkWireStk rest [] sN (xs.reverse ++ accX) (xs.reverse ++ accXC) []
            (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro rest sN accX accXC
        have hstep : tm.step
            ⟨some .parseX, s₀,
              mkWireStk (none :: rest) [] sN accX accXC [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .parseR, s₀,
              mkWireStk rest [] sN accX accXC [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_none, cond_false, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro rest sN accX accXC
        have hstep : tm.step
            ⟨some .parseX, s₀,
              mkWireStk (some b :: (xs.map some ++ none :: rest)) [] sN accX accXC []
                (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .parseX, s₀,
              mkWireStk (xs.map some ++ none :: rest) [] sN (b :: accX) (b :: accXC) []
                (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_inp, update_mkWireStk_bufX, update_mkWireStk_bufXCopy]
          rfl
        have hrest := ih rest sN (b :: accX) (b :: accXC)
        have hr1 : xs.reverse ++ b :: accX = (b :: xs).reverse ++ accX := by simp
        have hr2 : xs.reverse ++ b :: accXC = (b :: xs).reverse ++ accXC := by simp
        rw [hr1, hr2] at hrest
        exact evalsToInTime_step hstep hrest
  have hparseR : ∀ (rs : List Bool) (sN sX sXC accR : List Bool),
      EvalsToInTime tm.step
        ⟨some .parseR, s₀,
          mkWireStk (rs.map some) [] sN sX sXC accR (fun _ => []) (fun _ => [])⟩
        (some ⟨some .loadF, s₀,
          mkWireStk [] [] sN sX sXC (rs.reverse ++ accR) (fun _ => []) (fun _ => [])⟩)
        (rs.length + 1) := by
    intro rs
    induction rs with
    | nil =>
        intro sN sX sXC accR
        have hstep : tm.step
            ⟨some .parseR, s₀,
              mkWireStk [] [] sN sX sXC accR (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .loadF, s₀,
              mkWireStk [] [] sN sX sXC accR (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseR) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rs ih =>
        intro sN sX sXC accR
        have hstep : tm.step
            ⟨some .parseR, s₀,
              mkWireStk (some b :: rs.map some) [] sN sX sXC accR (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .parseR, s₀,
              mkWireStk (rs.map some) [] sN sX sXC (b :: accR) (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .parseR) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_inp, update_mkWireStk_bufR]
          rfl
        have hrest := ih sN sX sXC (b :: accR)
        have hr : rs.reverse ++ b :: accR = (b :: rs).reverse ++ accR := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadF : ∀ (xs : List Bool) (sN sXC sR acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .loadF, s₀,
          mkWireStk [] [] sN xs sXC sR
            (initList M₁ (acc.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some (.left M₁.main), s₀,
          mkWireStk [] [] sN [] sXC sR
            (initList M₁ ((xs.reverse ++ acc).map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro sN sXC sR acc
        have hstep : tm.step
            ⟨some .loadF, s₀,
              mkWireStk [] [] sN [] sXC sR
                (initList M₁ (acc.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some (.left M₁.main), s₀,
              mkWireStk [] [] sN [] sXC sR
                (initList M₁ (acc.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .loadF) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufX]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro sN sXC sR acc
        have hstep : tm.step
            ⟨some .loadF, s₀,
              mkWireStk [] [] sN (b :: xs) sXC sR
                (initList M₁ (acc.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .loadF, s₀,
              mkWireStk [] [] sN xs sXC sR
                (initList M₁ ((b :: acc).map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .loadF) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufX, update_mkWireStk_left]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₁.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih sN sXC sR (b :: acc)
        have hr : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadR : ∀ (rs : List Bool) (sN sXC : List Bool) (S₁ : ∀ k, List (M₁.Γ k))
      (acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .loadR, s₀,
          mkWireStk [] [] sN [] sXC rs S₁
            (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some .revFX, s₀,
          mkWireStk [] [] sN [] sXC [] S₁
            (initList M₂ ((none :: rs.reverse.map some ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (rs.length + 1) := by
    intro rs
    induction rs with
    | nil =>
        intro sN sXC S₁ acc
        have hstep : tm.step
            ⟨some .loadR, s₀,
              mkWireStk [] [] sN [] sXC [] S₁
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .revFX, s₀,
              mkWireStk [] [] sN [] sXC [] S₁
                (initList M₂ ((none :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadR) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufR, update_mkWireStk_right]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rs ih =>
        intro sN sXC S₁ acc
        have hstep : tm.step
            ⟨some .loadR, s₀,
              mkWireStk [] [] sN [] sXC (b :: rs) S₁
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadR, s₀,
              mkWireStk [] [] sN [] sXC rs S₁
                (initList M₂ ((some b :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadR) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufR, update_mkWireStk_right]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih sN sXC S₁ (some b :: acc)
        have hr : none :: rs.reverse.map some ++ some b :: acc =
            none :: (b :: rs).reverse.map some ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevFX : ∀ (ys : List Bool) (sN acc sXC : List Bool) (S₂ : ∀ k, List (M₂.Γ k)),
      EvalsToInTime tm.step
        ⟨some .revFX, s₀,
          mkWireStk [] [] sN acc sXC []
            (haltList M₁ (ys.map hf.outputAlphabet.invFun)).stk S₂⟩
        (some ⟨some .loadFX, s₀,
          mkWireStk [] [] sN (ys.reverse ++ acc) sXC []
            (fun _ => []) S₂⟩)
        (ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro sN acc sXC S₂
        have hstep : tm.step
            ⟨some .revFX, s₀,
              mkWireStk [] [] sN acc sXC []
                (haltList M₁ ([].map hf.outputAlphabet.invFun)).stk S₂⟩ =
            some ⟨some .loadFX, s₀,
              mkWireStk [] [] sN acc sXC [] (fun _ => []) S₂⟩ := by
          have hhd : (haltList M₁ ([].map hf.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .revFX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_left]
          congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b ys ih =>
        intro sN acc sXC S₂
        have hstep : tm.step
            ⟨some .revFX, s₀,
              mkWireStk [] [] sN acc sXC []
                (haltList M₁ ((b :: ys).map hf.outputAlphabet.invFun)).stk S₂⟩ =
            some ⟨some .revFX, s₀,
              mkWireStk [] [] sN (b :: acc) sXC []
                (haltList M₁ (ys.map hf.outputAlphabet.invFun)).stk S₂⟩ := by
          have hhd : (haltList M₁ ((b :: ys).map hf.outputAlphabet.invFun)).stk M₁.k₁ =
              hf.outputAlphabet.invFun b :: ys.map hf.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .revFX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_left, update_mkWireStk_bufX]
          dsimp only [mkWireStk]
          congr 1
          · exact congrArg (· :: acc) (hf.outputAlphabet.right_inv b)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih sN (b :: acc) sXC S₂
        have hr : ys.reverse ++ b :: acc = (b :: ys).reverse ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadFX : ∀ (xs : List Bool) (sN sXC : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .loadFX, s₀,
          mkWireStk [] [] sN xs sXC [] (fun _ => [])
            (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some .loadN, s₀,
          mkWireStk [] [] sN [] sXC [] (fun _ => [])
            (initList M₂ ((none :: xs.reverse.map some ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro sN sXC acc
        have hstep : tm.step
            ⟨some .loadFX, s₀,
              mkWireStk [] [] sN [] sXC [] (fun _ => [])
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadN, s₀,
              mkWireStk [] [] sN [] sXC [] (fun _ => [])
                (initList M₂ ((none :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadFX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufX, update_mkWireStk_right]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro sN sXC acc
        have hstep : tm.step
            ⟨some .loadFX, s₀,
              mkWireStk [] [] sN (b :: xs) sXC [] (fun _ => [])
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadFX, s₀,
              mkWireStk [] [] sN xs sXC [] (fun _ => [])
                (initList M₂ ((some b :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadFX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufX, update_mkWireStk_right]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih sN sXC (some b :: acc)
        have hr : none :: xs.reverse.map some ++ some b :: acc =
            none :: (b :: xs).reverse.map some ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hloadN : ∀ (n : ℕ) (sXC : List Bool) (acc : List (Option Bool)),
      EvalsToInTime tm.step
        ⟨some .loadN, s₀,
          mkWireStk [] [] (List.replicate n true) [] sXC [] (fun _ => [])
            (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), s₀,
          mkWireStk [] [] [] [] sXC [] (fun _ => [])
            (initList M₂ ((List.replicate n (some true) ++ acc).map hg.inputAlphabet.invFun)).stk⟩)
        (n + 1) := by
    intro n
    induction n with
    | zero =>
        intro sXC acc
        have hstep : tm.step
            ⟨some .loadN, s₀,
              mkWireStk [] [] [] [] sXC [] (fun _ => [])
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), s₀,
              mkWireStk [] [] [] [] sXC [] (fun _ => [])
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadN) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufN]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | succ n ih =>
        intro sXC acc
        have hstep : tm.step
            ⟨some .loadN, s₀,
              mkWireStk [] [] (true :: List.replicate n true) [] sXC [] (fun _ => [])
                (initList M₂ (acc.map hg.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadN, s₀,
              mkWireStk [] [] (List.replicate n true) [] sXC [] (fun _ => [])
                (initList M₂ ((some true :: acc).map hg.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadN) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufN, update_mkWireStk_right]
          dsimp only [mkWireStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih sXC (some true :: acc)
        rw [replicate_append_cons] at hrest
        exact evalsToInTime_step hstep hrest
  have hrevG : ∀ (zs : List Bool) (acc sXC : List Bool),
      EvalsToInTime tm.step
        ⟨some .revG, s₀,
          mkWireStk [] [] [] acc sXC [] (fun _ => [])
            (haltList M₂ (zs.map hg.outputAlphabet.invFun)).stk⟩
        (some ⟨some .writeG, s₀,
          mkWireStk [] [] [] (zs.reverse ++ acc) sXC [] (fun _ => []) (fun _ => [])⟩)
        (zs.length + 1) := by
    intro zs
    induction zs with
    | nil =>
        intro acc sXC
        have hstep : tm.step
            ⟨some .revG, s₀,
              mkWireStk [] [] [] acc sXC [] (fun _ => [])
                (haltList M₂ ([].map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .writeG, s₀,
              mkWireStk [] [] [] acc sXC [] (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₂ ([].map hg.outputAlphabet.invFun)).stk M₂.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .revG) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_right]
          congr 1
          funext k
          by_cases hk : k = M₂.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b zs ih =>
        intro acc sXC
        have hstep : tm.step
            ⟨some .revG, s₀,
              mkWireStk [] [] [] acc sXC [] (fun _ => [])
                (haltList M₂ ((b :: zs).map hg.outputAlphabet.invFun)).stk⟩ =
            some ⟨some .revG, s₀,
              mkWireStk [] [] [] (b :: acc) sXC [] (fun _ => [])
                (haltList M₂ (zs.map hg.outputAlphabet.invFun)).stk⟩ := by
          have hhd : (haltList M₂ ((b :: zs).map hg.outputAlphabet.invFun)).stk M₂.k₁ =
              hg.outputAlphabet.invFun b :: zs.map hg.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .revG) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some, cond_true,
            Option.getD_some, List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_right, update_mkWireStk_bufX]
          dsimp only [mkWireStk]
          congr 1
          · exact congrArg (· :: acc) (hg.outputAlphabet.right_inv b)
          · funext k
            by_cases hk : k = M₂.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (b :: acc) sXC
        have hr : zs.reverse ++ b :: acc = (b :: zs).reverse ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hwriteG : ∀ (zs : List Bool) (acc sXC : List Bool),
      EvalsToInTime tm.step
        ⟨some .writeG, s₀,
          mkWireStk [] acc [] zs sXC [] (fun _ => []) (fun _ => [])⟩
        (some ⟨some .writeX, s₀,
          mkWireStk [] (zs.reverse ++ acc) [] [] sXC [] (fun _ => []) (fun _ => [])⟩)
        (zs.length + 1) := by
    intro zs
    induction zs with
    | nil =>
        intro acc sXC
        have hstep : tm.step
            ⟨some .writeG, s₀,
              mkWireStk [] acc [] [] sXC [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .writeX, s₀,
              mkWireStk [] acc [] [] sXC [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .writeG) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufX]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b zs ih =>
        intro acc sXC
        have hstep : tm.step
            ⟨some .writeG, s₀,
              mkWireStk [] acc [] (b :: zs) sXC [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .writeG, s₀,
              mkWireStk [] (b :: acc) [] zs sXC [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .writeG) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufX, update_mkWireStk_out]
          rfl
        have hrest := ih (b :: acc) sXC
        have hr : zs.reverse ++ b :: acc = (b :: zs).reverse ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  have hwriteX : ∀ (xs : List Bool) (acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .writeX, s₀,
          mkWireStk [] acc [] [] xs [] (fun _ => []) (fun _ => [])⟩
        (some ⟨none, s₀,
          mkWireStk [] (xs.reverse ++ acc) [] [] [] [] (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .writeX, s₀,
              mkWireStk [] acc [] [] [] [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨none, s₀,
              mkWireStk [] acc [] [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .writeX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1; congr 1
          erw [update_mkWireStk_bufXCopy]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .writeX, s₀,
              mkWireStk [] acc [] [] (b :: xs) [] (fun _ => []) (fun _ => [])⟩ =
            some ⟨some .writeX, s₀,
              mkWireStk [] (b :: acc) [] [] xs [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .writeX) _ _) = _
          dsimp only [tm, s₀, TM2.stepAux, mkWireStk, WireΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1; congr 1
          erw [update_mkWireStk_bufXCopy, update_mkWireStk_out]
          rfl
        have hrest := ih (b :: acc)
        have hr : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hr] at hrest
        exact evalsToInTime_step hstep hrest
  let Q : Polynomial ℕ := Polynomial.X + outputPoly hf
  let T : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X
    + Polynomial.C 2 * outputPoly hf
    + Polynomial.C 2 * (outputPoly hg).comp Q
    + Polynomial.C 11
    + hf.time
    + hg.time.comp Q
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := T
    outputsFun := fun p => by
      rcases p with ⟨n, x, r⟩
      let y := f x
      let z := g (n, y, r)
      let N := (enc (n, x, r)).length
      let M := (enc (n, y, r)).length
      have hinit_eq : initList tm (List.map (Equiv.refl (Option Bool)).invFun (enc (n, x, r))) =
          ⟨some .parseN, s₀,
            mkWireStk (List.replicate n (some true) ++ none :: (x.map some ++ none :: r.map some))
              [] (List.replicate 0 true) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | inp =>
            dsimp only [tm, mkWireStk, WireΓ]
            rw [dif_pos rfl]
            change List.map id (enc (n, x, r)) = _
            rw [List.map_id]
            simp only [enc, List.append_assoc, List.cons_append, List.nil_append]
        | bufN =>
            dsimp only [tm, mkWireStk, WireΓ]
            rw [dif_neg (by intro h; cases h)]
            rfl
        | _ =>
            dsimp only [tm, mkWireStk, WireΓ]
            rw [dif_neg (by intro h; cases h)]
      have hhalt_eq : haltList tm (List.map (Equiv.refl Bool).invFun (x ++ z)) =
          ⟨none, s₀,
            mkWireStk [] (x ++ z) [] [] [] [] (fun _ => []) (fun _ => [])⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | out =>
            dsimp only [tm, mkWireStk, WireΓ]
            rw [dif_pos rfl]
            change List.map id (x ++ z) = x ++ z
            exact List.map_id _
        | _ =>
            dsimp only [tm, mkWireStk, WireΓ]
            rw [dif_neg (by intro h; cases h)]
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map (Equiv.refl (Option Bool)).invFun (enc (n, x, r))))
          (some ⟨some .parseX, s₀,
            mkWireStk (x.map some ++ none :: r.map some) [] (List.replicate n true)
              [] [] [] (fun _ => []) (fun _ => [])⟩)
          (n + 1) := by
        rw [hinit_eq]
        simpa using hparseN n (x.map some ++ none :: r.map some) 0
      have hp2 : EvalsToInTime tm.step
          ⟨some .parseX, s₀,
            mkWireStk (x.map some ++ none :: r.map some) [] (List.replicate n true)
              [] [] [] (fun _ => []) (fun _ => [])⟩
          (some ⟨some .parseR, s₀,
            mkWireStk (r.map some) [] (List.replicate n true)
              x.reverse x.reverse [] (fun _ => []) (fun _ => [])⟩)
          (x.length + 1) := by
        simpa using hparseX x (r.map some) (List.replicate n true) [] []
      have hp3 : EvalsToInTime tm.step
          ⟨some .parseR, s₀,
            mkWireStk (r.map some) [] (List.replicate n true)
              x.reverse x.reverse [] (fun _ => []) (fun _ => [])⟩
          (some ⟨some .loadF, s₀,
            mkWireStk [] [] (List.replicate n true)
              x.reverse x.reverse r.reverse (fun _ => []) (fun _ => [])⟩)
          (r.length + 1) := by
        simpa using hparseR r (List.replicate n true) x.reverse x.reverse []
      have hp4 : EvalsToInTime tm.step
          ⟨some .loadF, s₀,
            mkWireStk [] [] (List.replicate n true)
              x.reverse x.reverse r.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.left M₁.main), s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse r.reverse
              (initList M₁ (x.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩)
          (x.length + 1) := by
        have h := hloadF x.reverse (List.replicate n true) x.reverse r.reverse []
        rw [List.map_nil, initList_nil_stk, List.reverse_reverse, List.append_nil,
          List.length_reverse] at h
        exact h
      have hp5_raw := hf.outputsFun x
      have hp5 : EvalsToInTime tm.step
          ⟨some (.left M₁.main), s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse r.reverse
              (initList M₁ (x.map hf.inputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .loadR, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse r.reverse
              (haltList M₁ (y.map hf.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (hf.time.eval x.length) :=
        ⟨⟨hp5_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) none M₂.initialState
          [] [] (List.replicate n true) [] x.reverse r.reverse (fun _ => [])
          hp5_raw.steps M₁.main M₁.initialState M₁.initialState _ _ hp5_raw.evals_in_steps⟩,
          hp5_raw.steps_le_m⟩
      have hp6 : EvalsToInTime tm.step
          ⟨some .loadR, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse r.reverse
              (haltList M₁ (y.map hf.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .revFX, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse []
              (haltList M₁ (y.map hf.outputAlphabet.invFun)).stk
              (initList M₂ ((none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩)
          (r.length + 1) := by
        have h := hloadR r.reverse (List.replicate n true) x.reverse
          (haltList M₁ (y.map hf.outputAlphabet.invFun)).stk []
        rw [List.map_nil, initList_nil_stk, List.reverse_reverse, List.append_nil,
          List.length_reverse] at h
        exact h
      have hp7 : EvalsToInTime tm.step
          ⟨some .revFX, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse []
              (haltList M₁ (y.map hf.outputAlphabet.invFun)).stk
              (initList M₂ ((none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some .loadFX, s₀,
            mkWireStk [] [] (List.replicate n true) y.reverse x.reverse []
              (fun _ => [])
              (initList M₂ ((none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        simpa using hrevFX y (List.replicate n true) [] x.reverse
          (initList M₂ ((none :: r.map some).map hg.inputAlphabet.invFun)).stk
      have hp8 : EvalsToInTime tm.step
          ⟨some .loadFX, s₀,
            mkWireStk [] [] (List.replicate n true) y.reverse x.reverse []
              (fun _ => [])
              (initList M₂ ((none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some .loadN, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse []
              (fun _ => [])
              (initList M₂ ((none :: y.map some ++ none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have h := hloadFX y.reverse (List.replicate n true) x.reverse (none :: r.map some)
        rw [List.reverse_reverse, List.length_reverse] at h
        exact h
      have hp9 : EvalsToInTime tm.step
          ⟨some .loadN, s₀,
            mkWireStk [] [] (List.replicate n true) [] x.reverse []
              (fun _ => [])
              (initList M₂ ((none :: y.map some ++ none :: r.map some).map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some (.right M₂.main), s₀,
            mkWireStk [] [] [] [] x.reverse []
              (fun _ => [])
              (initList M₂ ((enc (n, y, r)).map hg.inputAlphabet.invFun)).stk⟩)
          (n + 1) := by
        have h := hloadN n x.reverse (none :: y.map some ++ none :: r.map some)
        have henc : List.replicate n (some true) ++ (none :: y.map some ++ none :: r.map some) =
            enc (n, y, r) := by
          simp [enc, List.append_assoc]
        rw [henc] at h
        exact h
      have hp10_raw := hg.outputsFun (n, y, r)
      have hp10 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), s₀,
            mkWireStk [] [] [] [] x.reverse []
              (fun _ => [])
              (initList M₂ ((enc (n, y, r)).map hg.inputAlphabet.invFun)).stk⟩
          (some ⟨some .revG, s₀,
            mkWireStk [] [] [] [] x.reverse []
              (fun _ => [])
              (haltList M₂ (z.map hg.outputAlphabet.invFun)).stk⟩)
          (hg.time.eval M) :=
        ⟨⟨hp10_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) none M₁.initialState
          [] [] [] [] x.reverse [] (fun _ => [])
          hp10_raw.steps M₂.main M₂.initialState M₂.initialState _ _ hp10_raw.evals_in_steps⟩,
          hp10_raw.steps_le_m⟩
      have hp11 : EvalsToInTime tm.step
          ⟨some .revG, s₀,
            mkWireStk [] [] [] [] x.reverse []
              (fun _ => [])
              (haltList M₂ (z.map hg.outputAlphabet.invFun)).stk⟩
          (some ⟨some .writeG, s₀,
            mkWireStk [] [] [] z.reverse x.reverse [] (fun _ => []) (fun _ => [])⟩)
          (z.length + 1) := by
        simpa using hrevG z [] x.reverse
      have hp12 : EvalsToInTime tm.step
          ⟨some .writeG, s₀,
            mkWireStk [] [] [] z.reverse x.reverse [] (fun _ => []) (fun _ => [])⟩
          (some ⟨some .writeX, s₀,
            mkWireStk [] z [] [] x.reverse [] (fun _ => []) (fun _ => [])⟩)
          (z.length + 1) := by
        have h := hwriteG z.reverse [] x.reverse
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp13 : EvalsToInTime tm.step
          ⟨some .writeX, s₀,
            mkWireStk [] z [] [] x.reverse [] (fun _ => []) (fun _ => [])⟩
          (some (haltList tm (List.map (Equiv.refl Bool).invFun (x ++ z))))
          (x.length + 1) := by
        rw [hhalt_eq]
        have h := hwriteX x.reverse z
        rw [List.reverse_reverse, List.length_reverse] at h
        exact h
      have hchain :=
        evalsToInTime_trans hp1
        (evalsToInTime_trans hp2
        (evalsToInTime_trans hp3
        (evalsToInTime_trans hp4
        (evalsToInTime_trans hp5
        (evalsToInTime_trans hp6
        (evalsToInTime_trans hp7
        (evalsToInTime_trans hp8
        (evalsToInTime_trans hp9
        (evalsToInTime_trans hp10
        (evalsToInTime_trans hp11
        (evalsToInTime_trans hp12 hp13)))))))))))
      have hN : N = n + x.length + r.length + 2 := by
        simp [N, enc]; omega
      have hM : M = n + y.length + r.length + 2 := by
        simp [M, enc]; omega
      have hylen : y.length ≤ (outputPoly hf).eval N :=
        le_trans (output_length_le_outputPoly hf x)
          (poly_eval_mono (outputPoly hf) (by change x.length ≤ N; omega))
      have hMle : M ≤ Q.eval N := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_X]
        omega
      have hzlen : z.length ≤ ((outputPoly hg).comp Q).eval N := by
        rw [Polynomial.eval_comp]
        exact le_trans (output_length_le_outputPoly hg (n, y, r))
          (poly_eval_mono (outputPoly hg) hMle)
      have hftime : hf.time.eval x.length ≤ hf.time.eval N :=
        poly_eval_mono hf.time (by omega)
      have hgtime : hg.time.eval M ≤ (hg.time.comp Q).eval N := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono hg.time hMle
      have hbound :
          (n + 1) + ((x.length + 1) + ((r.length + 1) + ((x.length + 1) +
          (hf.time.eval x.length + ((r.length + 1) + ((y.length + 1) +
          ((y.length + 1) + ((n + 1) + (hg.time.eval M + ((z.length + 1) +
          ((z.length + 1) + (x.length + 1)))))))))))) ≤ T.eval N := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.H3 := fun f g ⟨hf⟩ ⟨hg⟩ =>
  OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H3.wire_poly f g hf hg
