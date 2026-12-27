import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2

-- Credit: @aasper03

/-
Construct the polynomial-time matrix evaluator for the width-checked QBF
encoding. The matrix packs its decoded CNF and concatenated assignment for
evaluation, then checks witness lengths using polynomial-time length comparison.
-/

/- ==================== tm2_comp.lean ==================== -/


/-
Complete, self-contained proof of Mathlib's `proof_wanted`:
  `Turing.TM2ComputableInPolyTime.comp`

Composes two polynomial-time `FinTM2` machines `h1` (`f : α → β`) and `h2` (`g : β → γ`)
using:
  - stack `Sum.inl ()`: reversal buffer of type `h2.tm.Γ h2.tm.k₀` (guaranteed `Fintype`!),
  - stacks `Sum.inr (Sum.inl k)`: `h1.tm`'s stacks,
  - stacks `Sum.inr (Sum.inr k)`: `h2.tm`'s stacks,
and bounds `(eβ (f a)).length ≤ (eα a).length + C * h1.time.eval (eα a).length`
where `C` is the maximum number of `push`es in any single statement `h1.tm.m l`.
-/

open Computability Turing StateTransition

namespace TM2CompProof

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Maximum number of `push` operations executed along any path in a `TM2.Stmt`. -/
private def pushBound {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushBound q
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

/-- Executing a statement `s` increases the length of any stack `k₀` by at most `pushBound s`. -/
private lemma length_stepAux_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + pushBound s := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k (f v :: S k))
    have hupd : (Function.update S k (f v :: S k) k₀).length ≤ (S k₀).length + 1 := by
      by_cases hk : k₀ = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    omega
  | peek k f q ih =>
    simp only [TM2.stepAux, pushBound]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hupd : (Function.update S k (S k).tail k₀).length ≤ (S k₀).length := by
      by_cases hk : k₀ = k
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
    omega
  | load f q ih =>
    simp only [TM2.stepAux, pushBound]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · exact le_trans (ih₂ v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih₁ v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [TM2.stepAux, pushBound]
  | halt => simp [TM2.stepAux, pushBound]

/-- Maximum `pushBound` across all labels of a `FinTM2`. -/
private def maxPush (tm : FinTM2) : ℕ :=
  let := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

private lemma pushBound_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ maxPush tm := by
  let := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)

private lemma iter_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- After `t` steps of `tm`, any stack's length grows by at most `maxPush tm * t`. -/
private lemma length_iter_le (tm : FinTM2) (k₀ : tm.K) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ) (t : ℕ)
    (ht : (flip bind (TM2.step tm.m))^[t] (some cfg) = some cfg') :
    (cfg'.stk k₀).length ≤ (cfg.stk k₀).length + maxPush tm * t := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; simp
  | succ t ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at ht
    cases l with
    | none =>
      change (flip bind (TM2.step tm.m))^[t] none = some cfg' at ht
      rw [iter_bind_none] at ht
      simp at ht
    | some l =>
      have hstep : flip bind (TM2.step tm.m) (some ⟨some l, v, S⟩) =
          some (TM2.stepAux (tm.m l) v S) := rfl
      rw [hstep] at ht
      have hrec := ih _ ht
      have h1 := length_stepAux_le (tm.m l) v S k₀
      have hmp := pushBound_le_maxPush tm l
      have hmul : maxPush tm * (t + 1) = maxPush tm * t + maxPush tm := Nat.mul_succ _ _
      calc (cfg'.stk k₀).length
          ≤ ((TM2.stepAux (tm.m l) v S).stk k₀).length + maxPush tm * t := hrec
        _ ≤ ((S k₀).length + pushBound (tm.m l)) + maxPush tm * t := Nat.add_le_add_right h1 _
        _ ≤ ((S k₀).length + maxPush tm) + maxPush tm * t := Nat.add_le_add_right (Nat.add_le_add_left hmp _) _
        _ = (S k₀).length + maxPush tm * (t + 1) := by rw [hmul]; omega

/-- Stack index type for the composed machine. -/
private abbrev CompK (K₁ K₂ : Type) := Sum Unit (Sum K₁ K₂)

/-- Stack alphabet for the composed machine. -/
private def CompΓ {K₁ K₂ : Type} (B : Type) (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) :
    CompK K₁ K₂ → Type
  | .inl () => B
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

/-- Labels for the composed machine. -/
private abbrev CompΛ (Λ₁ Λ₂ : Type) := Sum (Fin 3) (Sum Λ₁ Λ₂)

/-- Internal state for the composed machine. -/
private abbrev Compσ (B σ₁ σ₂ : Type) := Option B × σ₁ × σ₂

/-- Stack builder helper for proofs. -/
private def mkCompStk {K₁ K₂ : Type} {B : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (buf : List B) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : CompK K₁ K₂, List (CompΓ B Γ₁ Γ₂ k)
  | .inl () => buf
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

private def mapLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (CompΛ Λ₁ Λ₂)
  | none => some (.inl 0)
  | some l => some (.inr (.inl l))

private def mapLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (CompΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inr l))

private def liftStmt1 {K₁ K₂ Λ₁ Λ₂ B σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (CompΓ B Γ₁ Γ₂) (CompΛ Λ₁ Λ₂) (Compσ B σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftStmt1 q₁) (liftStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inl 0)

private def liftStmt2 {K₁ K₂ Λ₁ Λ₂ B σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (CompΓ B Γ₁ Γ₂) (CompΛ Λ₁ Λ₂) (Compσ B σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftStmt2 q₁) (liftStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => Sum.inl 2)

private lemma liftStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ B σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Option B) (v₁ : σ₁) (v₂ : σ₂)
    (buf : List B) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (B := B) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkCompStk buf s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapLbl1 c.l, (b, c.var, v₂), mkCompStk buf c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    have hupd : Function.update (mkCompStk buf s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkCompStk buf s₁ s₂ (.inr (.inl k))) =
        mkCompStk buf (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
        | inr _ => simp [Function.update, mkCompStk]; rfl
    rw [hupd]
    exact ih v₁ (Function.update s₁ k (f v₁ :: s₁ k))
  | peek k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v₁ (s₁ k).head?) s₁
  | pop k f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    have hupd : Function.update (mkCompStk buf s₁ s₂) (.inr (.inl k))
        (mkCompStk buf s₁ s₂ (.inr (.inl k))).tail =
        mkCompStk buf (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
        | inr _ => simp [Function.update, mkCompStk]; rfl
    rw [hupd]
    exact ih (f v₁ (s₁ k).head?) (Function.update s₁ k (s₁ k).tail)
  | load f q ih =>
    simp only [liftStmt1, TM2.stepAux]
    exact ih (f v₁) s₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt1, TM2.stepAux]
    cases f v₁ <;> simp [ih₁, ih₂]
  | goto f => simp [liftStmt1, TM2.stepAux, mapLbl1]
  | halt => simp [liftStmt1, TM2.stepAux, mapLbl1]

private lemma liftStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ B σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option B) (v₁ : σ₁) (v₂ : σ₂)
    (buf : List B) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (B := B) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkCompStk buf s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapLbl2 c.l, (b, v₁, c.var), mkCompStk buf s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    have hupd : Function.update (mkCompStk buf s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkCompStk buf s₁ s₂ (.inr (.inr k))) =
        mkCompStk buf s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
    rw [hupd]
    exact ih v₂ (Function.update s₂ k (f v₂ :: s₂ k))
  | peek k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v₂ (s₂ k).head?) s₂
  | pop k f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    have hupd : Function.update (mkCompStk buf s₁ s₂) (.inr (.inr k))
        (mkCompStk buf s₁ s₂ (.inr (.inr k))).tail =
        mkCompStk buf s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
    rw [hupd]
    exact ih (f v₂ (s₂ k).head?) (Function.update s₂ k (s₂ k).tail)
  | load f q ih =>
    simp only [liftStmt2, TM2.stepAux]
    exact ih (f v₂) s₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt2, TM2.stepAux]
    cases f v₂ <;> simp [ih₁, ih₂]
  | goto f => simp [liftStmt2, TM2.stepAux, mapLbl2]
  | halt => simp [liftStmt2, TM2.stepAux, mapLbl2]

/-- The composed program `m`, defined outside `FinTM2` so every lemma shares `[DecidableEq]`. -/
private def compM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (k₁ : K₁) (k₂ : K₂) (main₂ : Λ₂) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
    (init₁ : σ₁) (tr : Γ₁ k₁ → Γ₂ k₂) (defB : Γ₂ k₂) :
    CompΛ Λ₁ Λ₂ → TM2.Stmt (CompΓ (Γ₂ k₂) Γ₁ Γ₂) (CompΛ Λ₁ Λ₂) (Compσ (Γ₂ k₂) σ₁ σ₂)
  | .inl 0 =>
    .pop (.inr (.inl k₁)) (fun v o => (o.map tr, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl ()) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 0)) <|
    .goto fun _ => Sum.inl 1
  | .inl 1 =>
    .pop (.inl ()) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inr k₂)) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 1)) <|
    .goto fun _ => Sum.inr (.inr main₂)
  | .inl 2 =>
    .load (fun v => (none, init₁, v.2.2)) .halt
  | .inr (.inl l) => liftStmt1 (m₁ l)
  | .inr (.inr l) => liftStmt2 (m₂ l)

/-- Helper for composing `step` counts cleanly. -/
private lemma step_one_eq {σ : Type*} (f : σ → Option σ) (a b : σ) (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  change (some a).bind f = some b
  exact h

private lemma step_iter_add {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

private noncomputable def evalsOfExists {σ : Type*} {f : σ → Option σ} {a b : σ} {m : ℕ}
    (h : ∃ t, (flip bind f)^[t] (some a) = some b ∧ t ≤ m) :
    EvalsToInTime f a (some b) m :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2⟩

section PhaseLemmas
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (k₁ : K₁) (k₂ : K₂) (main₂ : Λ₂)
variable (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
variable (init₁ : σ₁) (tr : Γ₁ k₁ → Γ₂ k₂) (defB : Γ₂ k₂)

private lemma compM_sim1 (b : Option (Γ₂ k₂)) (v₂ : σ₂) (buf : List (Γ₂ k₂)) (s₂ : ∀ k, List (Γ₂ k))
    (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)))^[t]
      (some ⟨mapLbl1 cfg.l, (b, cfg.var, v₂), mkCompStk buf cfg.stk s₂⟩) =
    some ⟨mapLbl1 cfg'.l, (b, cfg'.var, v₂), mkCompStk buf cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      change (flip bind (TM2.step m₁))^[t] none = some cfg' at ht
      rw [iter_bind_none] at ht; simp at ht
    | some l =>
      have h1 : flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) =
          some (TM2.stepAux (m₁ l) v₁ s₁) := rfl
      have h2 : flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkCompStk buf s₁ s₂⟩) =
          some ⟨mapLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkCompStk buf (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftStmt1 (m₁ l)) (b, v₁, v₂) (mkCompStk buf s₁ s₂)) = _
        rw [liftStmt1_stepAux]
      rw [h1] at ht
      rw [show mapLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma compM_sim2 (b : Option (Γ₂ k₂)) (v₁ : σ₁) (buf : List (Γ₂ k₂)) (s₁ : ∀ k, List (Γ₁ k))
    (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)))^[t]
      (some ⟨mapLbl2 cfg.l, (b, v₁, cfg.var), mkCompStk buf s₁ cfg.stk⟩) =
    some ⟨mapLbl2 cfg'.l, (b, v₁, cfg'.var), mkCompStk buf s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      change (flip bind (TM2.step m₂))^[t] none = some cfg' at ht
      rw [iter_bind_none] at ht; simp at ht
    | some l =>
      have h1 : flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) =
          some (TM2.stepAux (m₂ l) v₂ s₂) := rfl
      have h2 : flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkCompStk buf s₁ s₂⟩) =
          some ⟨mapLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkCompStk buf s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftStmt2 (m₂ l)) (b, v₁, v₂) (mkCompStk buf s₁ s₂)) = _
        rw [liftStmt2_stepAux]
      rw [h1] at ht
      rw [show mapLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

private lemma compM_copy1 (b : Option (Γ₂ k₂)) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₁ k₁)) (buf : List (Γ₂ k₂)) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∃ b', (flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)))^[l.length + 1]
      (some ⟨some (.inl 0), (b, v₁, v₂), mkCompStk buf (Function.update s₁ k₁ l) s₂⟩) =
      some ⟨some (.inl 1), (b', v₁, v₂),
        mkCompStk ((l.map tr).reverse ++ buf) (Function.update s₁ k₁ []) s₂⟩ := by
  induction l generalizing b buf with
  | nil =>
    refine ⟨none, ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB (.inl 0)) (b, v₁, v₂)
      (mkCompStk buf (Function.update s₁ k₁ []) s₂)) = _
    dsimp only [compM]
    rw [TM2.stepAux.eq_3]
    have hstk : Function.update (mkCompStk buf (Function.update s₁ k₁ []) s₂) (.inr (.inl k₁))
        (mkCompStk buf (Function.update s₁ k₁ []) s₂ (.inr (.inl k₁))).tail =
        mkCompStk buf (Function.update s₁ k₁ []) s₂ := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k₁
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
        | inr _ => simp [Function.update, mkCompStk]; rfl
    rw [hstk]
    change some (TM2.stepAux
      (.branch (fun v => v.1.isSome)
        (.push (.inl ()) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 0))
        (.goto fun _ => Sum.inl 1))
      ((Option.map tr (Function.update s₁ k₁ [] k₁).head?), v₁, v₂)
      (mkCompStk buf (Function.update s₁ k₁ []) s₂)) = _
    simp only [Function.update_self, List.head?_nil, Option.map_none, TM2.stepAux.eq_5,
      Option.isSome_none, cond_false, TM2.stepAux.eq_6, List.map_nil, List.reverse_nil,
      List.nil_append]
  | cons a as ih =>
    have hstep : TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)
        ⟨some (.inl 0), (b, v₁, v₂), mkCompStk buf (Function.update s₁ k₁ (a :: as)) s₂⟩ =
        some ⟨some (.inl 0), (some (tr a), v₁, v₂),
          mkCompStk (tr a :: buf) (Function.update s₁ k₁ as) s₂⟩ := by
      change some (TM2.stepAux (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB (.inl 0)) (b, v₁, v₂)
        (mkCompStk buf (Function.update s₁ k₁ (a :: as)) s₂)) = _
      dsimp only [compM]
      rw [TM2.stepAux.eq_3]
      have hstk : Function.update (mkCompStk buf (Function.update s₁ k₁ (a :: as)) s₂) (.inr (.inl k₁))
          (mkCompStk buf (Function.update s₁ k₁ (a :: as)) s₂ (.inr (.inl k₁))).tail =
          mkCompStk buf (Function.update s₁ k₁ as) s₂ := by
        funext j; cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr j => cases j with
          | inl k' =>
            by_cases hk : k' = k₁
            · subst hk; simp [Function.update, mkCompStk]; rfl
            · simp [Function.update, mkCompStk, hk]; rfl
          | inr _ => simp [Function.update, mkCompStk]; rfl
      rw [hstk]
      change some (TM2.stepAux
        (.branch (fun v => v.1.isSome)
          (.push (.inl ()) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 0))
          (.goto fun _ => Sum.inl 1))
        ((Option.map tr (Function.update s₁ k₁ (a :: as) k₁).head?), v₁, v₂)
        (mkCompStk buf (Function.update s₁ k₁ as) s₂)) = _
      simp only [Function.update_self, List.head?_cons, Option.map_some, TM2.stepAux.eq_5,
        Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) (some (tr a), v₁, v₂) stk)) ?_
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr _ => simp [Function.update, mkCompStk]; rfl
    obtain ⟨b', hb'⟩ := ih (some (tr a)) (tr a :: buf)
    refine ⟨b', ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    refine step_iter_add _ 1 (as.length + 1) _ _ _ (step_one_eq _ _ _ hstep) ?_
    simpa [List.map_cons, List.reverse_cons] using hb'

private lemma compM_copy2 (b : Option (Γ₂ k₂)) (v₁ : σ₁) (v₂ : σ₂)
    (buf : List (Γ₂ k₂)) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∃ b', (flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)))^[buf.length + 1]
      (some ⟨some (.inl 1), (b, v₁, v₂), mkCompStk buf s₁ s₂⟩) =
      some ⟨some (.inr (.inr main₂)), (b', v₁, v₂),
        mkCompStk [] s₁ (Function.update s₂ k₂ (buf.reverse ++ s₂ k₂))⟩ := by
  induction buf generalizing b s₂ with
  | nil =>
    refine ⟨none, ?_⟩
    apply step_one_eq
    change some (TM2.stepAux (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB (.inl 1)) (b, v₁, v₂)
      (mkCompStk [] s₁ s₂)) = _
    dsimp only [compM]
    rw [TM2.stepAux.eq_3]
    have hstk : Function.update (mkCompStk (Γ₁ := Γ₁) (Γ₂ := Γ₂) ([] : List (Γ₂ k₂)) s₁ s₂)
        (@Sum.inl Unit (Sum K₁ K₂) ())
        (mkCompStk (Γ₁ := Γ₁) (Γ₂ := Γ₂) ([] : List (Γ₂ k₂)) s₁ s₂ (@Sum.inl Unit (Sum K₁ K₂) ())).tail =
        mkCompStk ([] : List (Γ₂ k₂)) s₁ s₂ := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j <;> (simp [Function.update, mkCompStk]; rfl)
    rw [hstk]
    change some (TM2.stepAux
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr k₂)) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 1))
        (.goto fun _ => Sum.inr (Sum.inr main₂)))
      ((([] : List (Γ₂ k₂)).head?), v₁, v₂)
      (mkCompStk (Γ₁ := Γ₁) (Γ₂ := Γ₂) ([] : List (Γ₂ k₂)) s₁ s₂)) = _
    simp only [List.head?_nil, TM2.stepAux.eq_5, Option.isSome_none, cond_false, TM2.stepAux.eq_6,
      List.reverse_nil, List.nil_append, Function.update_eq_self]
  | cons a as ih =>
    have hstep : TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)
        ⟨some (.inl 1), (b, v₁, v₂), mkCompStk (a :: as) s₁ s₂⟩ =
        some ⟨some (.inl 1), (some a, v₁, v₂),
          mkCompStk as s₁ (Function.update s₂ k₂ (a :: s₂ k₂))⟩ := by
      change some (TM2.stepAux (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB (.inl 1)) (b, v₁, v₂)
        (mkCompStk (a :: as) s₁ s₂)) = _
      dsimp only [compM]
      rw [TM2.stepAux.eq_3]
      have hstk : Function.update (mkCompStk (Γ₁ := Γ₁) (Γ₂ := Γ₂) (a :: as) s₁ s₂)
          (@Sum.inl Unit (Sum K₁ K₂) ())
          (mkCompStk (Γ₁ := Γ₁) (Γ₂ := Γ₂) (a :: as) s₁ s₂ (@Sum.inl Unit (Sum K₁ K₂) ())).tail =
          mkCompStk as s₁ s₂ := by
        funext j; cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr j => cases j <;> (simp [Function.update, mkCompStk]; rfl)
      rw [hstk]
      change some (TM2.stepAux
        (.branch (fun v => v.1.isSome)
          (.push (.inr (.inr k₂)) (fun v => v.1.getD defB) (.goto fun _ => Sum.inl 1))
          (.goto fun _ => Sum.inr (.inr main₂)))
        (((a :: as : List (Γ₂ k₂)).head?), v₁, v₂)
        (mkCompStk as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) (some a, v₁, v₂) stk)) ?_
      funext j; cases j with
      | inl _ => simp [Function.update, mkCompStk]; rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCompStk]; rfl
        | inr k' =>
          by_cases hk : k' = k₂
          · subst hk; simp [Function.update, mkCompStk]; rfl
          · simp [Function.update, mkCompStk, hk]; rfl
    obtain ⟨b', hb'⟩ := ih (some a) (Function.update s₂ k₂ (a :: s₂ k₂))
    refine ⟨b', ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    refine step_iter_add _ 1 (as.length + 1) _ _ _ (step_one_eq _ _ _ hstep) ?_
    simpa [Function.update_idem, List.reverse_cons] using hb'

private lemma compM_cleanup (b : Option (Γ₂ k₂)) (v₁ : σ₁) (v₂ : σ₂)
    (buf : List (Γ₂ k₂)) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (compM k₁ k₂ main₂ m₁ m₂ init₁ tr defB)))^[1]
      (some ⟨some (.inl 2), (b, v₁, v₂), mkCompStk buf s₁ s₂⟩) =
      some ⟨none, (none, init₁, v₂), mkCompStk buf s₁ s₂⟩ := by
  apply step_one_eq
  rfl

end PhaseLemmas

private abbrev EmptyΓ (A : Type) {K₂ : Type} (Γ₂ : K₂ → Type) : Sum Unit K₂ → Type
  | .inl () => A
  | .inr k => Γ₂ k

private def mkE {A : Type} {K₂ : Type} {Γ₂ : K₂ → Type}
    (s0 : List A) (s2 : ∀ k, List (Γ₂ k)) : ∀ k : Sum Unit K₂, List (EmptyΓ A Γ₂ k)
  | .inl () => s0
  | .inr k => s2 k

private def mapE {Λ₂ : Type} : Option Λ₂ → Option (Sum Bool Λ₂)
  | none => some (.inl true)
  | some l => some (.inr l)

private def liftE {A K₂ Λ₂ σ₂ : Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (EmptyΓ A Γ₂) (Sum Bool Λ₂) (Bool × σ₂)
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftE q)
  | .peek k f q => .peek (.inr k) (fun v o => (v.1, f v.2 o)) (liftE q)
  | .pop k f q => .pop (.inr k) (fun v o => (v.1, f v.2 o)) (liftE q)
  | .load f q => .load (fun v => (v.1, f v.2)) (liftE q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2) (liftE q₁) (liftE q₂)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .goto (fun _ => Sum.inl true)

private lemma hliftE {A K₂ Λ₂ σ₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Bool) (v : σ₂)
    (s0 : List A) (s2 : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftE (A := A) s) (b, v) (mkE s0 s2) =
      let c := TM2.stepAux s v s2
      ⟨mapE c.l, (b, c.var), mkE s0 c.stk⟩ := by
  induction s generalizing v s2 with
  | push k f q ih =>
    simp only [liftE, TM2.stepAux]
    have hupd : Function.update (mkE s0 s2) (.inr k) (f v :: mkE s0 s2 (.inr k)) =
        mkE s0 (Function.update s2 k (f v :: s2 k)) := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkE]
      | inr k' =>
        by_cases hk : k' = k
        · subst hk; simp [Function.update, mkE]
        · simp [Function.update, mkE, hk]
    rw [hupd]; exact ih v _
  | peek k f q ih => simp only [liftE, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftE, TM2.stepAux]
    have hupd : Function.update (mkE s0 s2) (.inr k) (mkE s0 s2 (.inr k)).tail =
        mkE s0 (Function.update s2 k (s2 k).tail) := by
      funext j; cases j with
      | inl _ => simp [Function.update, mkE]
      | inr k' =>
        by_cases hk : k' = k
        · subst hk; simp [Function.update, mkE]
        · simp [Function.update, mkE, hk]
    rw [hupd]; exact ih _ _
  | load f q ih => simp only [liftE, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftE, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [liftE, TM2.stepAux, mapE]
  | halt => simp [liftE, TM2.stepAux, mapE]

/-- Proof of Mathlib's `proof_wanted`: `Turing.TM2ComputableInPolyTime.comp`. -/
theorem comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let := h1.tm.kFin
  let := h2.tm.kFin
  let := h1.tm.ΛFin
  let := h2.tm.ΛFin
  let := h1.tm.σFin
  let := h2.tm.σFin
  let := h1.tm.Γk₀Fin
  let := h2.tm.Γk₀Fin
  let tr : h1.tm.Γ h1.tm.k₁ → h2.tm.Γ h2.tm.k₀ := fun x =>
    h2.inputAlphabet.invFun (h1.outputAlphabet x)
  by_cases hB : Nonempty (h2.tm.Γ h2.tm.k₀)
  · let defB : h2.tm.Γ h2.tm.k₀ := Classical.choice hB
    let C : ℕ := maxPush h1.tm
    let Q : Polynomial ℕ := Polynomial.X + Polynomial.C C * h1.time
    let P : Polynomial ℕ := h1.time + 2 * (Q + 1) + h2.time.comp Q + 1
    let tm : FinTM2 :=
      { K := CompK h1.tm.K h2.tm.K
        kDecidableEq := instDecidableEqSum
        k₀ := .inr (.inl h1.tm.k₀)
        k₁ := .inr (.inr h2.tm.k₁)
        Γ := CompΓ (h2.tm.Γ h2.tm.k₀) h1.tm.Γ h2.tm.Γ
        Γk₀Fin := h1.tm.Γk₀Fin
        Λ := CompΛ h1.tm.Λ h2.tm.Λ
        main := .inr (.inl h1.tm.main)
        σ := Compσ (h2.tm.Γ h2.tm.k₀) h1.tm.σ h2.tm.σ
        initialState := (none, h1.tm.initialState, h2.tm.initialState)
        m := compM h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m h1.tm.initialState tr defB }
    refine ⟨{
      tm := tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := P
      outputsFun := fun a => by
        dsimp only [TM2OutputsInTime]
        refine evalsOfExists ?_
        have ⟨⟨s1, hs1⟩, hs1_le⟩ := h1.outputsFun a
        have ⟨⟨s2, hs2⟩, hs2_le⟩ := h2.outputsFun (f a)
        have hlen_out : (List.map h1.outputAlphabet.invFun (eβ (f a))).length ≤
            Q.eval (eα a).length := by
          have hl := length_iter_le h1.tm h1.tm.k₁
            (initList h1.tm (List.map h1.inputAlphabet.invFun (eα a)))
            (haltList h1.tm (List.map h1.outputAlphabet.invFun (eβ (f a)))) s1 hs1
          have hhalt_len : ((haltList h1.tm (List.map h1.outputAlphabet.invFun (eβ (f a)))).stk h1.tm.k₁).length =
              (List.map h1.outputAlphabet.invFun (eβ (f a))).length := by
            simp [haltList]
          have hinit_len : ((initList h1.tm (List.map h1.inputAlphabet.invFun (eα a))).stk h1.tm.k₁).length ≤
              (eα a).length := by
            by_cases hk : h1.tm.k₁ = h1.tm.k₀
            · rw [hk]; simp [initList]
            · simp [initList, hk]
          rw [hhalt_len] at hl
          simp only [Q, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
          have hmul : C * s1 ≤ C * h1.time.eval (eα a).length := Nat.mul_le_mul_left C hs1_le
          have hmul' : maxPush h1.tm * s1 = C * s1 := rfl
          rw [hmul'] at hl
          omega
        have hsim1 := compM_sim1 h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m
          h1.tm.initialState tr defB none h2.tm.initialState [] (fun _ => [])
          (initList h1.tm (List.map h1.inputAlphabet.invFun (eα a)))
          (haltList h1.tm (List.map h1.outputAlphabet.invFun (eβ (f a)))) s1 hs1
        have hhalt1_stk :
            (haltList h1.tm (List.map h1.outputAlphabet.invFun (eβ (f a)))).stk =
            Function.update (fun _ => []) h1.tm.k₁ (List.map h1.outputAlphabet.invFun (eβ (f a))) := by
          funext k; by_cases hk : k = h1.tm.k₁
          · subst hk; simp [haltList, Function.update]
          · simp [haltList, Function.update, hk]
        rw [hhalt1_stk] at hsim1
        obtain ⟨b1, hc1⟩ := compM_copy1 h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m
          h1.tm.initialState tr defB none h1.tm.initialState h2.tm.initialState
          (List.map h1.outputAlphabet.invFun (eβ (f a))) [] (fun _ => []) (fun _ => [])
        obtain ⟨b2, hc2⟩ := compM_copy2 h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m
          h1.tm.initialState tr defB b1 h1.tm.initialState h2.tm.initialState
          ((List.map h1.outputAlphabet.invFun (eβ (f a))).map tr).reverse
          (Function.update (fun _ => []) h1.tm.k₁ []) (fun _ => [])
        have htr_eq : ((List.map h1.outputAlphabet.invFun (eβ (f a))).map tr).reverse.reverse ++ [] =
            List.map h2.inputAlphabet.invFun (eβ (f a)) := by
          simp [tr, List.map_map, Function.comp_def]
        have hupd_empty : Function.update (fun k => ([] : List (h1.tm.Γ k))) h1.tm.k₁ [] = (fun _ => []) := by
          funext k; by_cases hk : k = h1.tm.k₁
          · subst hk; simp [Function.update]
          · simp [Function.update, hk]
        have hsim2 := compM_sim2 h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m
          h1.tm.initialState tr defB b2 h1.tm.initialState [] (fun _ => [])
          (initList h2.tm (List.map h2.inputAlphabet.invFun (eβ (f a))))
          (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))) s2 hs2
        have hcl := compM_cleanup h1.tm.k₁ h2.tm.k₀ h2.tm.main h1.tm.m h2.tm.m
          h1.tm.initialState tr defB b2 h1.tm.initialState h2.tm.initialState
          [] (fun _ => []) (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk
        have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
            ⟨mapLbl1 (initList h1.tm (List.map h1.inputAlphabet.invFun (eα a))).l,
              (none, h1.tm.initialState, h2.tm.initialState),
              mkCompStk [] (initList h1.tm (List.map h1.inputAlphabet.invFun (eα a))).stk (fun _ => [])⟩ := by
          simp only [initList, tm, mapLbl1]
          congr 1; funext j; cases j with
          | inl _ => rfl
          | inr j => cases j with
            | inl k' =>
              by_cases hk : k' = h1.tm.k₀
              · subst hk; simp [mkCompStk]; rfl
              · simp [mkCompStk, hk]; rfl
            | inr _ => rfl
        have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
            ⟨none, (none, h1.tm.initialState, h2.tm.initialState),
              mkCompStk [] (fun _ => []) (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
          simp only [haltList, tm]
          congr 1; funext j; cases j with
          | inl _ => rfl
          | inr j => cases j with
            | inl _ => rfl
            | inr k' =>
              by_cases hk : k' = h2.tm.k₁
              · subst hk; simp [mkCompStk]; rfl
              · simp [mkCompStk, hk]; rfl
        rw [hupd_empty, List.append_nil] at hc1
        have h12 := step_iter_add _ s1 _ _ _ _ (by simpa [mapLbl1, haltList] using hsim1) hc1
        have hinit2_stk : Function.update (fun _ => []) h2.tm.k₀ (List.map h2.inputAlphabet.invFun (eβ (f a))) =
            (initList h2.tm (List.map h2.inputAlphabet.invFun (eβ (f a)))).stk := by
          funext k; by_cases hk : k = h2.tm.k₀
          · subst hk; simp [initList, Function.update]
          · simp [initList, Function.update, hk]
        rw [hupd_empty, htr_eq, hinit2_stk] at hc2
        have h123 := step_iter_add _ _ _ _ _ _ h12 hc2
        have h1234 := step_iter_add _ _ s2 _ _ _ h123 hsim2
        have hall := step_iter_add _ _ 1 _ _ _ h1234 hcl
        refine ⟨s1 + ((List.map h1.outputAlphabet.invFun (eβ (f a))).length + 1) +
            (((List.map h1.outputAlphabet.invFun (eβ (f a))).map tr).reverse.length + 1) +
            s2 + 1, ?_, ?_⟩
        · change _ = some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))
          rw [hinit_eq, hhalt_eq]
          exact hall
        · have hlen_eβ : (eβ (f a)).length ≤ Q.eval (eα a).length := by
            simpa [List.length_map] using hlen_out
          have hmono := eval_mono_nat h2.time hlen_eβ
          have hs2_le' : s2 ≤ h2.time.eval (eβ (f a)).length := hs2_le
          have hs1_le' : s1 ≤ h1.time.eval (eα a).length := hs1_le
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_one, Polynomial.eval_comp, List.length_map, List.length_reverse]
          omega }⟩
  · -- Empty `h2.tm.Γ h2.tm.k₀` (hence empty `βΓ`, so `eβ (f a) = []` for all `a`).
    have hnil : ∀ a, eβ (f a) = [] := fun a => by
      cases h : eβ (f a) with
      | nil => rfl
      | cons b _ => exact absurd ⟨h2.inputAlphabet.invFun b⟩ hB
    let ΓE := EmptyΓ (h1.tm.Γ h1.tm.k₀) h2.tm.Γ
    let mE : Sum Bool h2.tm.Λ → TM2.Stmt ΓE (Sum Bool h2.tm.Λ) (Bool × h2.tm.σ)
      | .inl false =>
        .pop (.inl ()) (fun v o => (o.isSome, v.2)) <|
        .branch (fun v => v.1)
          (.goto fun _ => Sum.inl false)
          (.goto fun _ => Sum.inr h2.tm.main)
      | .inl true => .load (fun v => (false, v.2)) .halt
      | .inr l => liftE (h2.tm.m l)
    let tm : FinTM2 :=
      { K := Sum Unit h2.tm.K
        kDecidableEq := instDecidableEqSum
        k₀ := .inl ()
        k₁ := .inr h2.tm.k₁
        Γ := ΓE
        Γk₀Fin := h1.tm.Γk₀Fin
        Λ := Sum Bool h2.tm.Λ
        main := .inl false
        σ := Bool × h2.tm.σ
        initialState := (false, h2.tm.initialState)
        m := mE }
    have hclear : ∀ (s0 : List (h1.tm.Γ h1.tm.k₀)) (b : Bool) (v : h2.tm.σ) (s2 : ∀ k, List (h2.tm.Γ k)),
        (flip bind (TM2.step mE))^[s0.length + 1]
          (some ⟨some (.inl false), (b, v), mkE s0 s2⟩) =
          some ⟨some (.inr h2.tm.main), (false, v), mkE [] s2⟩ := by
      intro s0
      induction s0 with
      | nil =>
        intro b v s2
        apply step_one_eq
        change some (TM2.stepAux (mE (.inl false)) (b, v) (mkE [] s2)) = _
        dsimp only [mE]
        rw [TM2.stepAux.eq_3]
        have hstk : Function.update (mkE (Γ₂ := h2.tm.Γ) ([] : List (h1.tm.Γ h1.tm.k₀)) s2) (@Sum.inl Unit h2.tm.K ())
            (mkE (Γ₂ := h2.tm.Γ) ([] : List (h1.tm.Γ h1.tm.k₀)) s2 (@Sum.inl Unit h2.tm.K ())).tail =
            mkE ([] : List (h1.tm.Γ h1.tm.k₀)) s2 := by
          funext j; cases j with | inl _ => simp [Function.update, mkE] | inr _ => simp [Function.update, mkE]
        rw [hstk, TM2.stepAux.eq_5]
        rfl
      | cons x xs ih =>
        intro b v s2
        have hstep : TM2.step mE ⟨some (.inl false), (b, v), mkE (x :: xs) s2⟩ =
            some ⟨some (.inl false), (true, v), mkE xs s2⟩ := by
          change some (TM2.stepAux (mE (.inl false)) (b, v) (mkE (x :: xs) s2)) = _
          dsimp only [mE]
          rw [TM2.stepAux.eq_3]
          have hstk : Function.update (mkE (Γ₂ := h2.tm.Γ) (x :: xs) s2) (@Sum.inl Unit h2.tm.K ())
              (mkE (Γ₂ := h2.tm.Γ) (x :: xs) s2 (@Sum.inl Unit h2.tm.K ())).tail = mkE xs s2 := by
            funext j; cases j with | inl _ => simp [Function.update, mkE] | inr _ => simp [Function.update, mkE]
          rw [hstk, TM2.stepAux.eq_5]
          rfl
        rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) by simp; omega]
        exact step_iter_add _ 1 (xs.length + 1) _ _ _ (step_one_eq _ _ _ hstep) (ih true v s2)
    have hsimE : ∀ (cfg cfg' : TM2.Cfg h2.tm.Γ h2.tm.Λ h2.tm.σ) (t : ℕ),
        (flip bind (TM2.step h2.tm.m))^[t] (some cfg) = some cfg' →
        (flip bind (TM2.step mE))^[t] (some ⟨mapE cfg.l, (false, cfg.var), mkE [] cfg.stk⟩) =
          some ⟨mapE cfg'.l, (false, cfg'.var), mkE [] cfg'.stk⟩ := by
      intro cfg cfg' t ht
      induction t generalizing cfg with
      | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
      | succ t ih =>
        rcases cfg with ⟨l, v, s2⟩
        rw [Function.iterate_succ_apply] at ht ⊢
        cases l with
        | none =>
          change (flip bind (TM2.step h2.tm.m))^[t] none = some cfg' at ht
          rw [iter_bind_none] at ht; simp at ht
        | some l =>
          have h1 : flip bind (TM2.step h2.tm.m) (some ⟨some l, v, s2⟩) =
              some (TM2.stepAux (h2.tm.m l) v s2) := rfl
          have h2 : flip bind (TM2.step mE) (some ⟨some (.inr l), (false, v), mkE [] s2⟩) =
              some ⟨mapE (TM2.stepAux (h2.tm.m l) v s2).l, (false, (TM2.stepAux (h2.tm.m l) v s2).var),
                mkE [] (TM2.stepAux (h2.tm.m l) v s2).stk⟩ := by
            change some (TM2.stepAux (liftE (h2.tm.m l)) (false, v) (mkE [] s2)) = _
            exact congrArg some (hliftE _ _ _ _ _)
          rw [h1] at ht
          rw [show mapE (some l) = some (.inr l) from rfl, h2]
          exact ih _ ht
    refine ⟨{
      tm := tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := Polynomial.X + Polynomial.C (h2.time.eval 0) + 2
      outputsFun := fun a => by
        dsimp only [TM2OutputsInTime]
        refine evalsOfExists ?_
        have ⟨⟨s2, hs2⟩, hs2_le⟩ := h2.outputsFun (f a)
        have hlen0 : (eβ (f a)).length = 0 := by rw [hnil a]; rfl
        have hs2_le' : s2 ≤ h2.time.eval 0 := by
          have : s2 ≤ h2.time.eval (eβ (f a)).length := hs2_le
          rwa [hlen0] at this
        have hinit_eβ : List.map h2.inputAlphabet.invFun (eβ (f a)) = [] := by rw [hnil a]; rfl
        have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
            ⟨some (.inl false), (false, h2.tm.initialState),
              mkE (List.map h1.inputAlphabet.invFun (eα a)) (fun _ => [])⟩ := by
          simp only [initList, tm]
          congr 1; funext j; cases j with | inl _ => rfl | inr _ => rfl
        have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
            ⟨none, (false, h2.tm.initialState),
              mkE [] (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
          simp only [haltList, tm]
          congr 1; funext j; cases j with
          | inl _ => rfl
          | inr k' =>
            by_cases hk : k' = h2.tm.k₁
            · subst hk; simp [mkE]
            · simp [mkE, hk]
        have hinit2_stk : (initList h2.tm (List.map h2.inputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          rw [hinit_eβ]; funext k; by_cases hk : k = h2.tm.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hc := hclear (List.map h1.inputAlphabet.invFun (eα a)) false h2.tm.initialState (fun _ => [])
        have hs := hsimE (initList h2.tm (List.map h2.inputAlphabet.invFun (eβ (f a))))
          (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))) s2 hs2
        have hcl : (flip bind (TM2.step mE))^[1]
            (some ⟨some (.inl true), (false, h2.tm.initialState),
              mkE [] (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩) =
            some ⟨none, (false, h2.tm.initialState),
              mkE [] (haltList h2.tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ :=
          step_one_eq _ _ _ rfl
        rw [hinit2_stk] at hs
        have h12 := step_iter_add _ _ s2 _ _ _ hc (by simpa [mapE, initList, haltList] using hs)
        have hall := step_iter_add _ _ 1 _ _ _ h12 hcl
        refine ⟨(List.map h1.inputAlphabet.invFun (eα a)).length + 1 + s2 + 1, ?_, ?_⟩
        · change _ = some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))
          rw [hinit_eq, hhalt_eq]
          exact hall
        · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_ofNat, List.length_map]
          omega }⟩

end TM2CompProof


/- ==================== r13_h1_closures.lean ==================== -/


/-
Concrete `FinTM2` proofs for the basic `TM2Closures` fields of `r13_sigma_ne_pi_h1.lean`:
- `bitEncode_list_bool_length`
- `const_false : IsPolyTime (fun _ : List Bool => false)`
- `undelimit_isSome : IsPolyTime (fun u : List Bool => (undelimit u).isSome)`
-/

namespace R13_H1_Closures

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

/- ### `const_false` -/

inductive ConstFalseLbl | drain | emit
  deriving DecidableEq

instance : Fintype ConstFalseLbl :=
  ⟨⟨[ConstFalseLbl.drain, ConstFalseLbl.emit], by decide⟩, fun x => by cases x <;> decide⟩

def constFalseM : ConstFalseLbl → TM2.Stmt (fun _ : Bool => Bool) ConstFalseLbl Bool
  | .drain =>
    .pop false (fun _ o => o.isSome) <|
    .branch id (.goto fun _ => .drain) (.goto fun _ => .emit)
  | .emit =>
    .push true (fun _ => false) <|
    .load (fun _ => false) .halt

def constFalseTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := ConstFalseLbl
  main := .drain
  σ := Bool
  initialState := false
  m := constFalseM

private lemma constFalse_drain (s : Bool) (xs : List Bool) (out : List Bool) :
    (flip bind (TM2.step constFalseM))^[xs.length + 1]
      (some ⟨some .drain, s, fun b : Bool => if b = true then out else xs⟩) =
    some ⟨some .emit, false, fun b : Bool => if b = true then out else []⟩ := by
  induction xs generalizing s with
  | nil =>
    change some (TM2.stepAux (constFalseM .drain) s
      (fun b : Bool => if b = true then out else [])) = _
    have hstk : Function.update (fun b : Bool => if b = true then out else []) false [] =
        fun b : Bool => if b = true then out else [] := by
      funext b; cases b <;> rfl
    simp [constFalseM, TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp,
      Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step constFalseM))^[1]
        (some ⟨some .drain, s, fun b : Bool => if b = true then out else (a :: as)⟩) =
        some ⟨some .drain, true, fun b : Bool => if b = true then out else as⟩ := by
      change some (TM2.stepAux (constFalseM .drain) s
        (fun b : Bool => if b = true then out else (a :: as))) = _
      have hstk : Function.update (fun b : Bool => if b = true then out else a :: as) false as =
          fun b : Bool => if b = true then out else as := by
        funext b; cases b <;> rfl
      simp [constFalseM, TM2.stepAux]; exact hstk
    rw [hstep]
    exact ih true

theorem isPolyTime_const_false : IsPolyTime (fun _ : List Bool => false) := by
  refine ⟨{
    tm := constFalseTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 2
    outputsFun := fun u => by
      have hd := constFalse_drain false (bitEncode u) []
      have he : (flip bind (TM2.step constFalseM))^[1]
          (some ⟨some .emit, false, fun b : Bool => if b = true then [] else []⟩) =
          some ⟨none, false, fun b : Bool => if b = true then [false] else []⟩ := by
        change some (TM2.stepAux (constFalseM .emit) false
          (fun b : Bool => if b = true then [] else [])) = _
        have hstk : Function.update (fun b : Bool => []) true [false] =
            fun b : Bool => if b = true then [false] else [] := by
          funext b; cases b <;> rfl
        simp [constFalseM, TM2.stepAux]; exact hstk
      have hall : (flip bind (TM2.step constFalseM))^[((bitEncode u).length + 1) + 1]
          (some ⟨some .drain, false, fun b : Bool => if b = true then [] else bitEncode u⟩) =
          some ⟨none, false, fun b : Bool => if b = true then [false] else []⟩ := by
        rw [Nat.add_comm ((bitEncode u).length + 1) 1,
          Function.iterate_add_apply, hd, he]
      have hinit : initList constFalseTM (bitEncode u) =
          ⟨some .drain, false, fun b : Bool => if b = true then [] else bitEncode u⟩ := by
        unfold initList; dsimp [constFalseTM]; congr 1; funext b; cases b <;> rfl
      have hhalt : haltList constFalseTM [false] =
          ⟨none, false, fun b : Bool => if b = true then [false] else []⟩ := by
        unfold haltList; dsimp [constFalseTM]; congr 1
      refine ⟨⟨(bitEncode u).length + 1 + 1, ?_⟩, ?_⟩
      · have hgoal : (flip bind constFalseTM.step)^[(bitEncode u).length + 1 + 1]
            (some (initList constFalseTM (bitEncode u))) =
            some (haltList constFalseTM [false]) := by
          rw [hinit, hhalt]
          exact hall
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        have h' : (flip bind constFalseTM.step)^[(bitEncode u).length + 1 + 1]
            (some (initList constFalseTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList constFalseTM) (some (List.map (Equiv.refl Bool).invFun [false])) := by
          erw [hmap_id, hmap_id]
          exact hgoal
        exact h'
      · have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
          bitEncode_list_bool_length u
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, hlen, bitEncode_list_bool_length]
        omega }⟩

/- ### `undelimit_isSome` -/

/-- State machine for `undelimit_isSome` scanning `bitEncode u = [true, b_0, false, ...]`.
`expectHead`: waiting for either `false` (accept) or `true` (read payload bit).
`expectBit`: just read `true`, waiting for payload bit `b`.
`drainTrue`/`drainFalse`: decision reached, draining remaining input. -/
inductive UndelPhase | expectHead | expectBit | drainTrue | drainFalse
  deriving DecidableEq

instance : Fintype UndelPhase :=
  ⟨⟨[UndelPhase.expectHead, UndelPhase.expectBit, UndelPhase.drainTrue, UndelPhase.drainFalse], by decide⟩,
    fun x => by cases x <;> decide⟩

/-- Sub-phase inside reading one `bitEncode` symbol `[true, b, false]`. -/
inductive TokStep | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype TokStep :=
  ⟨⟨[TokStep.s0, TokStep.s1, TokStep.s2], by decide⟩, fun x => by cases x <;> decide⟩

abbrev undelState := UndelPhase × TokStep × Bool

def undelStepBit (st : undelState) (b : Bool) : undelState :=
  match st with
  | (.expectHead, .s0, _) => if b then (.expectHead, .s1, false) else (.drainFalse, .s0, false)
  | (.expectHead, .s1, _) => (.expectHead, .s2, b)
  | (.expectHead, .s2, val) =>
    if b then (.drainFalse, .s0, false)
    else if val then (.expectBit, .s0, false)
    else (.drainTrue, .s0, false)
  | (.expectBit, .s0, _) => if b then (.expectBit, .s1, false) else (.drainFalse, .s0, false)
  | (.expectBit, .s1, _) => (.expectBit, .s2, b)
  | (.expectBit, .s2, _) => if b then (.drainFalse, .s0, false) else (.expectHead, .s0, false)
  | (.drainTrue, _, _) => (.drainTrue, .s0, false)
  | (.drainFalse, _, _) => (.drainFalse, .s0, false)

def undelAccept (st : undelState) : Bool :=
  match st.1 with
  | .drainTrue => true
  | _ => false

def undelFold (st : undelState) : List Bool → undelState
  | [] => st
  | b :: bs => undelFold (undelStepBit st b) bs

private lemma undelFold_drainTrue (t : TokStep) (v : Bool) (xs : List Bool) :
    (undelFold (.drainTrue, t, v) xs).1 = .drainTrue := by
  induction xs generalizing t v with
  | nil => rfl
  | cons b bs ih => exact ih .s0 false

private lemma undelFold_expectHead (u : List Bool) :
    undelAccept (undelFold (.expectHead, .s0, false) (bitEncode u)) = (undelimit u).isSome := by
  induction u using List.twoStepInduction with
  | nil => rfl
  | singleton a =>
    cases a <;> rfl
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      change undelAccept (undelFold (.drainTrue, .s0, false) (bitEncode (b :: rest))) = true
      have := undelFold_drainTrue .s0 false (bitEncode (b :: rest))
      unfold undelAccept; rw [this]
    | true =>
      change undelAccept (undelFold (.expectHead, .s0, false) (bitEncode rest)) =
        ((undelimit rest).map fun p => (b :: p.1, p.2)).isSome
      rw [ih, Option.isSome_map]

inductive UndelLbl | loop | emit
  deriving DecidableEq

instance : Fintype UndelLbl :=
  ⟨⟨[UndelLbl.loop, UndelLbl.emit], by decide⟩, fun x => by cases x <;> decide⟩

def undelM : UndelLbl → TM2.Stmt (fun _ : Bool => Bool) UndelLbl (undelState × Bool)
  | .loop =>
    .pop false (fun ⟨st, _⟩ o =>
      match o with
      | none => (st, false)
      | some b => (undelStepBit st b, true)) <|
    .branch (fun p => p.2)
      (.goto fun _ => .loop)
      (.goto fun _ => .emit)
  | .emit =>
    .push true (fun p => undelAccept p.1) <|
    .load (fun _ => ((.expectHead, .s0, false), false)) .halt

def undelTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := UndelLbl
  main := .loop
  σ := undelState × Bool
  initialState := ((.expectHead, .s0, false), false)
  m := undelM

private lemma undel_loop (st : undelState) (hm : Bool) (xs : List Bool) (out : List Bool) :
    (flip bind (TM2.step undelM))^[xs.length + 1]
      (some ⟨some .loop, (st, hm), fun b : Bool => if b = true then out else xs⟩) =
    some ⟨some .emit, (undelFold st xs, false), fun b : Bool => if b = true then out else []⟩ := by
  induction xs generalizing st hm with
  | nil =>
    change some (TM2.stepAux (undelM .loop) (st, hm)
      (fun b : Bool => if b = true then out else [])) = _
    have hstk : Function.update (fun b : Bool => if b = true then out else []) false [] =
        fun b : Bool => if b = true then out else [] := by
      funext b; cases b <;> rfl
    simp [undelM, TM2.stepAux, undelFold]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp,
      Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step undelM))^[1]
        (some ⟨some .loop, (st, hm), fun b : Bool => if b = true then out else (a :: as)⟩) =
        some ⟨some .loop, (undelStepBit st a, true), fun b : Bool => if b = true then out else as⟩ := by
      change some (TM2.stepAux (undelM .loop) (st, hm)
        (fun b : Bool => if b = true then out else (a :: as))) = _
      have hstk : Function.update (fun b : Bool => if b = true then out else a :: as) false as =
          fun b : Bool => if b = true then out else as := by
        funext b; cases b <;> rfl
      simp [undelM, TM2.stepAux]; exact hstk
    rw [hstep]
    exact ih (undelStepBit st a) true

theorem isPolyTime_undelimit_isSome :
    IsPolyTime (fun u : List Bool => (undelimit u).isSome) := by
  refine ⟨{
    tm := undelTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 2
    outputsFun := fun u => by
      have hd := undel_loop (.expectHead, .s0, false) false (bitEncode u) []
      have he : (flip bind (TM2.step undelM))^[1]
          (some ⟨some .emit, (undelFold (.expectHead, .s0, false) (bitEncode u), false),
            fun b : Bool => if b = true then [] else []⟩) =
          some ⟨none, ((.expectHead, .s0, false), false),
            fun b : Bool => if b = true then [(undelimit u).isSome] else []⟩ := by
        change some (TM2.stepAux (undelM .emit)
          (undelFold (.expectHead, .s0, false) (bitEncode u), false)
          (fun b : Bool => if b = true then [] else [])) = _
        have hstk : Function.update (fun b : Bool => []) true
            [undelAccept (undelFold (.expectHead, .s0, false) (bitEncode u))] =
            fun b : Bool => if b = true then [(undelimit u).isSome] else [] := by
          rw [undelFold_expectHead]; funext b; cases b <;> rfl
        simp [undelM, TM2.stepAux]; exact hstk
      have hall : (flip bind (TM2.step undelM))^[(bitEncode u).length + 1 + 1]
          (some ⟨some .loop, ((.expectHead, .s0, false), false),
            fun b : Bool => if b = true then [] else bitEncode u⟩) =
          some ⟨none, ((.expectHead, .s0, false), false),
            fun b : Bool => if b = true then [(undelimit u).isSome] else []⟩ := by
        rw [Nat.add_comm ((bitEncode u).length + 1) 1,
          Function.iterate_add_apply, hd, he]
      have hinit : initList undelTM (bitEncode u) =
          ⟨some .loop, ((.expectHead, .s0, false), false),
            fun b : Bool => if b = true then [] else bitEncode u⟩ := by
        unfold initList; dsimp [undelTM]; congr 1; funext b; cases b <;> rfl
      have hhalt : haltList undelTM [(undelimit u).isSome] =
          ⟨none, ((.expectHead, .s0, false), false),
            fun b : Bool => if b = true then [(undelimit u).isSome] else []⟩ := by
        unfold haltList; dsimp [undelTM]; congr 1
      refine ⟨⟨(bitEncode u).length + 1 + 1, ?_⟩, ?_⟩
      · have hgoal : (flip bind undelTM.step)^[(bitEncode u).length + 1 + 1]
            (some (initList undelTM (bitEncode u))) =
            some (haltList undelTM [(undelimit u).isSome]) := by
          rw [hinit, hhalt]
          exact hall
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        have h' : (flip bind undelTM.step)^[(bitEncode u).length + 1 + 1]
            (some (initList undelTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList undelTM)
              (some (List.map (Equiv.refl Bool).invFun [(undelimit u).isSome])) := by
          erw [hmap_id, hmap_id]
          exact hgoal
        exact h'
      · have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
          bitEncode_list_bool_length u
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, hlen, bitEncode_list_bool_length]
        omega }⟩



/- ### `undelimit_fst` -/

inductive UFLbl | scan | clear | emit0 | emit1 | emit2
  deriving DecidableEq

instance : Fintype UFLbl :=
  ⟨⟨[UFLbl.scan, UFLbl.clear, UFLbl.emit0, UFLbl.emit1, UFLbl.emit2], by decide⟩,
    fun x => by cases x <;> decide⟩

abbrev ufState := UndelPhase × TokStep × Bool × Bool × Option Bool

def ufMkStk (inp out buf : List Bool) : Fin 3 → List Bool
  | 0 => inp
  | 1 => out
  | 2 => buf

/-- Transition for `undelimit_fst`: returns `(nextState, pushToBuf?)`. -/
def ufStepBit (st : undelState) (b : Bool) : undelState × Option Bool :=
  match st with
  | (.expectHead, .s0, _) =>
    (if b then (.expectHead, .s1, false) else (.drainFalse, .s0, false), none)
  | (.expectHead, .s1, _) => ((.expectHead, .s2, b), none)
  | (.expectHead, .s2, val) =>
    if b then ((.drainFalse, .s0, false), none)
    else if val then ((.expectBit, .s0, false), none)
    else ((.drainTrue, .s0, false), none)
  | (.expectBit, .s0, _) =>
    (if b then (.expectBit, .s1, false) else (.drainFalse, .s0, false), none)
  | (.expectBit, .s1, _) => ((.expectBit, .s2, b), none)
  | (.expectBit, .s2, val) =>
    if b then ((.drainFalse, .s0, false), none)
    else ((.expectHead, .s0, false), some val)
  | (.drainTrue, _, _) => ((.drainTrue, .s0, false), none)
  | (.drainFalse, _, _) => ((.drainFalse, .s0, false), none)

def ufFold (st : undelState) (buf : List Bool) : List Bool → undelState × List Bool
  | [] => (st, buf)
  | b :: bs =>
    let (st', p) := ufStepBit st b
    ufFold st' (match p with | none => buf | some x => x :: buf) bs

private lemma ufFold_drainTrue (t : TokStep) (v : Bool) (buf xs : List Bool) :
    ufFold (.drainTrue, t, v) buf xs =
      match xs with | [] => ((.drainTrue, t, v), buf) | _ :: _ => ((.drainTrue, .s0, false), buf) := by
  induction xs generalizing t v with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons b' bs' => exact ih .s0 false

private lemma ufFold_drainTrue_fst (t : TokStep) (v : Bool) (buf xs : List Bool) :
    (ufFold (.drainTrue, t, v) buf xs).1.1 = .drainTrue ∧
    (ufFold (.drainTrue, t, v) buf xs).2 = buf := by
  rw [ufFold_drainTrue]; cases xs <;> exact ⟨rfl, rfl⟩

private lemma ufFold_drainFalse_fst (t : TokStep) (v : Bool) (buf xs : List Bool) :
    (ufFold (.drainFalse, t, v) buf xs).1.1 ≠ .drainTrue := by
  induction xs generalizing t v with
  | nil => simp [ufFold]
  | cons b bs ih => exact ih .s0 false

private lemma ufFold_expectHead (u buf : List Bool) :
    match undelimit u with
    | none => (ufFold (.expectHead, .s0, false) buf (bitEncode u)).1.1 ≠ .drainTrue
    | some (x, _) =>
      (ufFold (.expectHead, .s0, false) buf (bitEncode u)).1.1 = .drainTrue ∧
      (ufFold (.expectHead, .s0, false) buf (bitEncode u)).2 = x.reverse ++ buf := by
  induction u using List.twoStepInduction generalizing buf with
  | nil => simp [undelimit, bitEncode_list_bool_nil, ufFold]
  | singleton a => cases a <;> simp [ufFold, ufStepBit, undelimit, bitEncode_list_bool_cons, bitEncode_list_bool_nil]
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      change (ufFold (.drainTrue, .s0, false) buf (bitEncode (b :: rest))).1.1 = .drainTrue ∧
        (ufFold (.drainTrue, .s0, false) buf (bitEncode (b :: rest))).2 = [].reverse ++ buf
      simpa using ufFold_drainTrue_fst .s0 false buf (bitEncode (b :: rest))
    | true =>
      have h := ih (b :: buf)
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        rw [hu] at h
        simpa [ufFold, ufStepBit, bitEncode_list_bool_cons] using h
      | some p =>
        rw [hu] at h
        simp only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append]
        simpa [ufFold, ufStepBit, bitEncode_list_bool_cons] using h

def ufM : UFLbl → TM2.Stmt (fun _ : Fin 3 => Bool) UFLbl ufState
  | .scan =>
    .pop 0 (fun st o =>
      match o with
      | none => (st.1, st.2.1, st.2.2.1, false, none)
      | some b =>
        let (st', p) := ufStepBit (st.1, st.2.1, st.2.2.1) b
        (st'.1, st'.2.1, st'.2.2, true, p)) <|
    .branch (fun st => st.2.2.2.1)
      (.branch (fun st => st.2.2.2.2.isSome)
        (.push 2 (fun st => st.2.2.2.2.getD false) (.goto fun _ => .scan))
        (.goto fun _ => .scan)) <|
    .branch (fun st => st.1 == .drainTrue)
      (.goto fun _ => .emit0)
      (.goto fun _ => .clear)
  | .clear =>
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, none)) <|
    .branch (fun st => st.2.2.2.1)
      (.goto fun _ => .clear)
      (.load (fun _ => (.expectHead, .s0, false, false, none)) .halt)
  | .emit0 =>
    .pop 2 (fun st o => (st.1, st.2.1, o.getD false, o.isSome, none)) <|
    .branch (fun st => st.2.2.2.1)
      (.push 1 (fun _ => false) (.goto fun _ => .emit1))
      (.load (fun _ => (.expectHead, .s0, false, false, none)) .halt)
  | .emit1 =>
    .push 1 (fun st => st.2.2.1) (.goto fun _ => .emit2)
  | .emit2 =>
    .push 1 (fun _ => true) (.goto fun _ => .emit0)

private lemma uf_emit (xs : List Bool) (out : List Bool) (ph : UndelPhase) (t : TokStep)
    (v hm : Bool) (p : Option Bool) :
    (flip bind (TM2.step ufM))^[3 * xs.length + 1]
      (some ⟨some .emit0, (ph, t, v, hm, p), ufMkStk [] out xs⟩) =
    some ⟨none, (.expectHead, .s0, false, false, none), ufMkStk [] (bitEncode xs.reverse ++ out) []⟩ := by
  induction xs generalizing out v hm p with
  | nil =>
    change some (TM2.stepAux (ufM .emit0) (ph, t, v, hm, p) (ufMkStk [] out [])) = _
    have hstk : Function.update (ufMkStk [] out []) 2 [] = ufMkStk [] out [] := by
      funext i; fin_cases i <;> rfl
    simp [ufM, TM2.stepAux, ufMkStk, hstk]
    rw [bitEncode_list_bool_nil, List.nil_append]
  | cons a as ih =>
    rw [show 3 * (a :: as).length + 1 = (3 * as.length + 1) + 3 by simp; omega,
      Function.iterate_add_apply]
    have h1 : (flip bind (TM2.step ufM))^[1]
        (some ⟨some .emit0, (ph, t, v, hm, p), ufMkStk [] out (a :: as)⟩) =
        some ⟨some .emit1, (ph, t, a, true, none), ufMkStk [] (false :: out) as⟩ := by
      change some (TM2.stepAux (ufM .emit0) (ph, t, v, hm, p) (ufMkStk [] out (a :: as))) = _
      have hstk : Function.update (Function.update (ufMkStk [] out (a :: as)) 2 as) 1 (false :: out) =
          ufMkStk [] (false :: out) as := by
        funext i; fin_cases i <;> rfl
      simp [ufM, TM2.stepAux, ufMkStk]; exact hstk
    have h2 : (flip bind (TM2.step ufM))^[1]
        (some ⟨some .emit1, (ph, t, a, true, none), ufMkStk [] (false :: out) as⟩) =
        some ⟨some .emit2, (ph, t, a, true, none), ufMkStk [] (a :: false :: out) as⟩ := by
      change some (TM2.stepAux (ufM .emit1) (ph, t, a, true, none) (ufMkStk [] (false :: out) as)) = _
      have hstk : Function.update (ufMkStk [] (false :: out) as) 1 (a :: false :: out) =
          ufMkStk [] (a :: false :: out) as := by
        funext i; fin_cases i <;> rfl
      simp [ufM, TM2.stepAux, ufMkStk]; exact hstk
    have h3 : (flip bind (TM2.step ufM))^[1]
        (some ⟨some .emit2, (ph, t, a, true, none), ufMkStk [] (a :: false :: out) as⟩) =
        some ⟨some .emit0, (ph, t, a, true, none), ufMkStk [] (true :: a :: false :: out) as⟩ := by
      change some (TM2.stepAux (ufM .emit2) (ph, t, a, true, none) (ufMkStk [] (a :: false :: out) as)) = _
      have hstk : Function.update (ufMkStk [] (a :: false :: out) as) 1 (true :: a :: false :: out) =
          ufMkStk [] (true :: a :: false :: out) as := by
        funext i; fin_cases i <;> rfl
      simp [ufM, TM2.stepAux, ufMkStk]; exact hstk
    have h3s : (flip bind (TM2.step ufM))^[3]
        (some ⟨some .emit0, (ph, t, v, hm, p), ufMkStk [] out (a :: as)⟩) =
        some ⟨some .emit0, (ph, t, a, true, none), ufMkStk [] (true :: a :: false :: out) as⟩ := by
      have h12 := congrArg ((flip bind (TM2.step ufM))^[1]) h1
      change (flip bind (TM2.step ufM))^[2] _ = _ at h12
      rw [h2] at h12
      have h123 := congrArg ((flip bind (TM2.step ufM))^[1]) h12
      change (flip bind (TM2.step ufM))^[3] _ = _ at h123
      rw [h3] at h123
      exact h123
    rw [h3s]
    have hbit : bitEncode (a :: as).reverse ++ out =
        bitEncode as.reverse ++ (true :: a :: false :: out) := by
      rw [List.reverse_cons]
      have hbe : ∀ l₁ l₂ : List Bool, bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
        intro l₁ l₂; induction l₁ with
        | nil => rfl
        | cons x xs ihx => simp [bitEncode_list_bool_cons, ihx]
      rw [hbe, List.append_assoc]; rfl
    rw [hbit]
    exact ih (true :: a :: false :: out) a true none

private lemma uf_clear (xs : List Bool) (out : List Bool) (ph : UndelPhase) (t : TokStep)
    (v hm : Bool) (p : Option Bool) :
    (flip bind (TM2.step ufM))^[xs.length + 1]
      (some ⟨some .clear, (ph, t, v, hm, p), ufMkStk [] out xs⟩) =
    some ⟨none, (.expectHead, .s0, false, false, none), ufMkStk [] out []⟩ := by
  induction xs generalizing hm p with
  | nil =>
    change some (TM2.stepAux (ufM .clear) (ph, t, v, hm, p) (ufMkStk [] out [])) = _
    have hstk : Function.update (ufMkStk [] out []) 2 [] = ufMkStk [] out [] := by
      funext i; fin_cases i <;> rfl
    simp [ufM, TM2.stepAux, ufMkStk, hstk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp,
      Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step ufM))^[1]
        (some ⟨some .clear, (ph, t, v, hm, p), ufMkStk [] out (a :: as)⟩) =
        some ⟨some .clear, (ph, t, v, true, none), ufMkStk [] out as⟩ := by
      change some (TM2.stepAux (ufM .clear) (ph, t, v, hm, p) (ufMkStk [] out (a :: as))) = _
      have hstk : Function.update (ufMkStk [] out (a :: as)) 2 as = ufMkStk [] out as := by
        funext i; fin_cases i <;> rfl
      simp [ufM, TM2.stepAux, ufMkStk]; exact hstk
    rw [hstep]
    exact ih true none

private lemma uf_scan (st : undelState) (hm : Bool) (p : Option Bool)
    (xs out buf : List Bool) :
    ∃ (t' : TokStep) (v' : Bool) (p' : Option Bool),
      let r := ufFold st buf xs
      (flip bind (TM2.step ufM))^[xs.length + 1]
        (some ⟨some .scan, (st.1, st.2.1, st.2.2, hm, p), ufMkStk xs out buf⟩) =
      some ⟨some (if r.1.1 = .drainTrue then .emit0 else .clear),
        (r.1.1, t', v', false, p'), ufMkStk [] out r.2⟩ := by
  induction xs generalizing st hm p buf with
  | nil =>
    refine ⟨st.2.1, st.2.2, none, ?_⟩
    change some (TM2.stepAux (ufM .scan) (st.1, st.2.1, st.2.2, hm, p) (ufMkStk [] out buf)) = _
    have hstk : Function.update (ufMkStk [] out buf) 0 [] = ufMkStk [] out buf := by
      funext i; fin_cases i <;> rfl
    rcases st with ⟨ph, t, v⟩
    cases ph <;> (simp [ufM, TM2.stepAux, ufMkStk, ufFold, hstk]; try rfl)
  | cons a as ih =>
    rcases st with ⟨ph, t, v⟩
    cases hst : ufStepBit (ph, t, v) a with
    | mk st' q =>
      have hstep : (flip bind (TM2.step ufM))^[1]
          (some ⟨some .scan, (ph, t, v, hm, p), ufMkStk (a :: as) out buf⟩) =
          some ⟨some .scan, (st'.1, st'.2.1, st'.2.2, true, q),
            ufMkStk as out (match q with | none => buf | some x => x :: buf)⟩ := by
        change some (TM2.stepAux (ufM .scan) (ph, t, v, hm, p) (ufMkStk (a :: as) out buf)) = _
        have hstk0 : Function.update (ufMkStk (a :: as) out buf) 0 as = ufMkStk as out buf := by
          funext i; fin_cases i <;> rfl
        cases q with
        | none =>
          simp [ufM, TM2.stepAux, ufMkStk, hst]; exact hstk0
        | some x =>
          have hstk2 : Function.update (ufMkStk as out buf) 2 (x :: buf) =
              ufMkStk as out (x :: buf) := by
            funext i; fin_cases i <;> rfl
          simp [ufM, TM2.stepAux, ufMkStk, hst]; rw [hstk0]; exact hstk2
      obtain ⟨t', v', p', hih⟩ :=
        ih st' true q (match q with | none => buf | some x => x :: buf)
      refine ⟨t', v', p', ?_⟩
      rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp,
        Function.iterate_add_apply, hstep]
      cases q <;> simpa [ufFold, hst] using hih

private lemma ufFold_buf_len_le (st : undelState) (buf xs : List Bool) :
    (ufFold st buf xs).2.length ≤ buf.length + xs.length := by
  induction xs generalizing st buf with
  | nil => simp [ufFold]
  | cons a as ih =>
    simp only [ufFold]
    rcases ufStepBit st a with ⟨st', q⟩
    have h := ih st' (match q with | none => buf | some x => x :: buf)
    cases q with
    | none => simp only [List.length_cons] at *; omega
    | some x => simp only [List.length_cons] at *; omega

def ufTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := UFLbl
  main := .scan
  σ := ufState
  initialState := (.expectHead, .s0, false, false, none)
  m := ufM

theorem isPolyTime_undelimit_fst :
    IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (x, _) => x) := by
  refine ⟨{
    tm := ufTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 12 * Polynomial.X + 2
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind ufTM.step)^[steps]
            (some (initList ufTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList ufTM)
              (some (List.map (Equiv.refl Bool).invFun
                (bitEncode (match undelimit u with | none => [] | some (x, _) => x)))) ∧
          steps ≤ (12 * Polynomial.X + 2).eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨t', v', p', hscan⟩ :=
          uf_scan (.expectHead, .s0, false) false none (bitEncode u) [] []
        have hf := ufFold_expectHead u []
        have hlen_buf : (ufFold (.expectHead, .s0, false) [] (bitEncode u)).2.length ≤
            (bitEncode u).length := by
          simpa using ufFold_buf_len_le (.expectHead, .s0, false) [] (bitEncode u)
        have hinit : initList ufTM (bitEncode u) =
            ⟨some .scan, (.expectHead, .s0, false, false, none), ufMkStk (bitEncode u) [] []⟩ := by
          unfold initList; dsimp [ufTM]; congr 1; funext i; fin_cases i <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        cases hu : undelimit u with
        | none =>
          rw [hu] at hf
          have hne : (ufFold (.expectHead, .s0, false) [] (bitEncode u)).1.1 ≠ .drainTrue := hf
          simp only [hne, ↓reduceIte] at hscan
          have hcl := uf_clear (ufFold (.expectHead, .s0, false) [] (bitEncode u)).2 []
            (ufFold (.expectHead, .s0, false) [] (bitEncode u)).1.1 t' v' false p'
          have hall : (flip bind (TM2.step ufM))^[
              ((bitEncode u).length + 1) +
              ((ufFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1)]
              (some ⟨some .scan, (.expectHead, .s0, false, false, none),
                ufMkStk (bitEncode u) [] []⟩) =
              some ⟨none, (.expectHead, .s0, false, false, none), ufMkStk [] [] []⟩ := by
            rw [Nat.add_comm ((bitEncode u).length + 1) _, Function.iterate_add_apply, hscan, hcl]
          have hhalt : haltList ufTM [] =
              ⟨none, (.expectHead, .s0, false, false, none), ufMkStk [] [] []⟩ := by
            unfold haltList; dsimp [ufTM]; congr 1; funext i; fin_cases i <;> rfl
          refine ⟨(bitEncode u).length + 1 +
            ((ufFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1), ?_, ?_⟩
          · have hgoal : (flip bind ufTM.step)^[(bitEncode u).length + 1 +
                ((ufFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1)]
                (some (initList ufTM (bitEncode u))) =
                some (haltList ufTM []) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind ufTM.step)^[(bitEncode u).length + 1 +
                ((ufFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1)]
                (some (initList ufTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList ufTM) (some (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool)))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
              bitEncode_list_bool_length u
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, hlen, bitEncode_list_bool_length] at *
            omega
        | some p =>
          rw [hu] at hf
          obtain ⟨hph, hbuf⟩ := hf
          simp only [List.append_nil] at hbuf
          simp only [hph, ↓reduceIte, hbuf] at hscan
          have hem := uf_emit p.1.reverse [] .drainTrue t' v' false p'
          simp only [List.reverse_reverse, List.append_nil] at hem
          have hall : (flip bind (TM2.step ufM))^[
              ((bitEncode u).length + 1) + (3 * p.1.reverse.length + 1)]
              (some ⟨some .scan, (.expectHead, .s0, false, false, none),
                ufMkStk (bitEncode u) [] []⟩) =
              some ⟨none, (.expectHead, .s0, false, false, none),
                ufMkStk [] (bitEncode p.1) []⟩ := by
            rw [Nat.add_comm ((bitEncode u).length + 1) _, Function.iterate_add_apply, hscan, hem]
          have hhalt : haltList ufTM (bitEncode p.1) =
              ⟨none, (.expectHead, .s0, false, false, none), ufMkStk [] (bitEncode p.1) []⟩ := by
            unfold haltList; dsimp [ufTM]; congr 1; funext i; fin_cases i <;> rfl
          refine ⟨(bitEncode u).length + 1 + (3 * p.1.reverse.length + 1), ?_, ?_⟩
          · have hgoal : (flip bind ufTM.step)^[(bitEncode u).length + 1 +
                (3 * p.1.reverse.length + 1)]
                (some (initList ufTM (bitEncode u))) =
                some (haltList ufTM (bitEncode p.1)) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind ufTM.step)^[(bitEncode u).length + 1 +
                (3 * p.1.reverse.length + 1)]
                (some (initList ufTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList ufTM) (some (List.map (Equiv.refl Bool).invFun (bitEncode p.1))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · rw [hbuf] at hlen_buf
            have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
              bitEncode_list_bool_length u
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, hlen, bitEncode_list_bool_length, List.length_reverse] at *
            omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_Closures

/- ==================== r13_h1_binop.lean ==================== -/


/-
Boolean combinators on `IsPolyTime` (`List Bool → Bool`):
- `isPolyTime_binop (op : Bool → Bool → Bool)` (2-machine composition with saved input copy)
- `isPolyTime_not`
- `isPolyTime_and`, `isPolyTime_or`
- `isPolyTime_ite_bool`
-/

namespace R13_H1_Binop

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

lemma isPolyTime_not {f : List Bool → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !f x) := by
  rcases hf with ⟨c⟩
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet.trans eNot
    time := c.time
    outputsFun := fun x => by
      have h := c.outputsFun x
      have hout :
          List.map (c.outputAlphabet.trans eNot).invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (!f x)) =
          List.map c.outputAlphabet.invFun
            ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (f x)) := by
        change [(c.outputAlphabet.trans eNot).invFun (!f x)] = [c.outputAlphabet.invFun (f x)]
        simp [eNot]
      rw [hout]
      exact h }⟩

/- ### Stack/label/state definitions for `isPolyTime_binop` -/

abbrev BinK (K₁ K₂ : Type) := Fin 3 ⊕ K₁ ⊕ K₂
abbrev BinΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : BinK K₁ K₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

/-- Labels:
- `inl 0`: copy `inp (inl 0)` → `rev (inl 2)` (reversing)
- `inl 1`: copy `rev (inl 2)` → `k₁₀` AND `save (inl 1)` (forward)
- `inl 2`: pop single bit from `k₁₁` (save in `var.1.1`), goto `inl 3`
- `inl 3`: move `save (inl 1)` → `rev (inl 2)` (reversing)
- `inl 4`: move `rev (inl 2)` → `k₂₀` (forward), goto `inr (inr main₂)`
- `inl 5`: pop single bit from `k₂₁`, push `op b₁ b₂` to `inl 0`, reset state, halt
- `inr (inl l)`: run `m₁ l`
- `inr (inr l)`: run `m₂ l` -/
abbrev BinΛ (Λ₁ Λ₂ : Type) := Fin 6 ⊕ Λ₁ ⊕ Λ₂

/-- State: `((b1, curBit), v₁, v₂)` -/
abbrev Binσ (σ₁ σ₂ : Type) := (Bool × Option Bool) × σ₁ × σ₂

def mkBinStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k, List (BinΓ Γ₁ Γ₂ k)
  | .inl 0 => io
  | .inl 1 => save
  | .inl 2 => rev
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

def mapBinLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (BinΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inl l))

def mapBinLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (BinΛ Λ₁ Λ₂)
  | none => some (.inl 5)
  | some l => some (.inr (.inr l))

def liftBinStmt1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (BinΓ Γ₁ Γ₂) (BinΛ Λ₁ Λ₂) (Binσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftBinStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftBinStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftBinStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftBinStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftBinStmt1 q₁) (liftBinStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl 2)

def liftBinStmt2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (BinΓ Γ₁ Γ₂) (BinΛ Λ₁ Λ₂) (Binσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftBinStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftBinStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftBinStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftBinStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftBinStmt2 q₁) (liftBinStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl 5)

lemma liftBinStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Bool × Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftBinStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkBinStk io save rev s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapBinLbl1 c.l, (b, c.var, v₂), mkBinStk io save rev c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftBinStmt1, TM2.stepAux]
    have hupd : Function.update (mkBinStk io save rev s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkBinStk io save rev s₁ s₂ (.inr (.inl k))) =
        mkBinStk io save rev (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkBinStk]
          · simp [Function.update, mkBinStk, hk]
        | inr _ => simp [Function.update, mkBinStk]
    rw [hupd]; exact ih v₁ (Function.update s₁ k (f v₁ :: s₁ k))
  | peek k f q ih =>
    simp only [liftBinStmt1, TM2.stepAux]
    exact ih (f v₁ (s₁ k).head?) s₁
  | pop k f q ih =>
    simp only [liftBinStmt1, TM2.stepAux]
    have hupd : Function.update (mkBinStk io save rev s₁ s₂) (.inr (.inl k))
        (mkBinStk io save rev s₁ s₂ (.inr (.inl k))).tail =
        mkBinStk io save rev (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkBinStk]
          · simp [Function.update, mkBinStk, hk]
        | inr _ => simp [Function.update, mkBinStk]
    rw [hupd]; exact ih (f v₁ (s₁ k).head?) (Function.update s₁ k (s₁ k).tail)
  | load f q ih =>
    simp only [liftBinStmt1, TM2.stepAux]; exact ih (f v₁) s₁
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftBinStmt1, TM2.stepAux]; cases f v₁ <;> simp [ih₁, ih₂]
  | goto f => simp [liftBinStmt1, TM2.stepAux, mapBinLbl1]
  | halt => simp [liftBinStmt1, TM2.stepAux, mapBinLbl1]

lemma liftBinStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Bool × Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftBinStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkBinStk io save rev s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapBinLbl2 c.l, (b, v₁, c.var), mkBinStk io save rev s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftBinStmt2, TM2.stepAux]
    have hupd : Function.update (mkBinStk io save rev s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkBinStk io save rev s₁ s₂ (.inr (.inr k))) =
        mkBinStk io save rev s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkBinStk]
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkBinStk]
          · simp [Function.update, mkBinStk, hk]
    rw [hupd]; exact ih v₂ (Function.update s₂ k (f v₂ :: s₂ k))
  | peek k f q ih =>
    simp only [liftBinStmt2, TM2.stepAux]
    exact ih (f v₂ (s₂ k).head?) s₂
  | pop k f q ih =>
    simp only [liftBinStmt2, TM2.stepAux]
    have hupd : Function.update (mkBinStk io save rev s₁ s₂) (.inr (.inr k))
        (mkBinStk io save rev s₁ s₂ (.inr (.inr k))).tail =
        mkBinStk io save rev s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkBinStk]
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkBinStk]
          · simp [Function.update, mkBinStk, hk]
    rw [hupd]; exact ih (f v₂ (s₂ k).head?) (Function.update s₂ k (s₂ k).tail)
  | load f q ih =>
    simp only [liftBinStmt2, TM2.stepAux]; exact ih (f v₂) s₂
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftBinStmt2, TM2.stepAux]; cases f v₂ <;> simp [ih₁, ih₂]
  | goto f => simp [liftBinStmt2, TM2.stepAux, mapBinLbl2]
  | halt => simp [liftBinStmt2, TM2.stepAux, mapBinLbl2]

def binM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (op : Bool → Bool → Bool)
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool) :
    BinΛ Λ₁ Λ₂ → TM2.Stmt (BinΓ Γ₁ Γ₂) (BinΛ Λ₁ Λ₂) (Binσ σ₁ σ₂)
  | .inl 0 =>
    .pop (.inl 0) (fun v o => ((v.1.1, o), v.2.1, v.2.2)) <|
    .branch (fun v => v.1.2.isSome)
      (.push (.inl 2) (fun v => v.1.2.getD false) (.goto fun _ => .inl 0))
      (.goto fun _ => .inl 1)
  | .inl 1 =>
    .pop (.inl 2) (fun v o => ((v.1.1, o), v.2.1, v.2.2)) <|
    .branch (fun v => v.1.2.isSome)
      (.push (.inr (.inl k₁₀)) (fun v => eIn₁.invFun (v.1.2.getD false)) <|
       .push (.inl 1) (fun v => v.1.2.getD false) <|
       .goto fun _ => .inl 1)
      (.goto fun _ => .inr (.inl main₁))
  | .inl 2 =>
    .pop (.inr (.inl k₁₁)) (fun v o =>
      ((o.map eOut₁.toFun |>.getD false, none), init₁, v.2.2)) <|
    .goto fun _ => .inl 3
  | .inl 3 =>
    .pop (.inl 1) (fun v o => ((v.1.1, o), v.2.1, v.2.2)) <|
    .branch (fun v => v.1.2.isSome)
      (.push (.inl 2) (fun v => v.1.2.getD false) (.goto fun _ => .inl 3))
      (.goto fun _ => .inl 4)
  | .inl 4 =>
    .pop (.inl 2) (fun v o => ((v.1.1, o), v.2.1, v.2.2)) <|
    .branch (fun v => v.1.2.isSome)
      (.push (.inr (.inr k₂₀)) (fun v => eIn₂.invFun (v.1.2.getD false)) (.goto fun _ => .inl 4))
      (.goto fun _ => .inr (.inr main₂))
  | .inl 5 =>
    .pop (.inr (.inr k₂₁)) (fun v o =>
      ((v.1.1, some (op v.1.1 (o.map eOut₂.toFun |>.getD false))), init₁, init₂)) <|
    .push (.inl 0) (fun v => v.1.2.getD false) <|
    .load (fun _ => ((false, none), init₁, init₂)) .halt
  | .inr (.inl l) => liftBinStmt1 (m₁ l)
  | .inr (.inr l) => liftBinStmt2 (m₂ l)

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

private lemma bin_sim1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (op : Bool → Bool → Bool)
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)
    (b : Bool × Option Bool) (v₂ : σ₂) (io save rev : List Bool) (s₂ : ∀ k, List (Γ₂ k))
    (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (binM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapBinLbl1 cfg.l, (b, cfg.var, v₂), mkBinStk io save rev cfg.stk s₂⟩) =
    some ⟨mapBinLbl1 cfg'.l, (b, cfg'.var, v₂), mkBinStk io save rev cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₁))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₁) (some ⟨none, v₁, s₁⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h1 : flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) = some (TM2.stepAux (m₁ l) v₁ s₁) := rfl
      have h2 : flip bind (TM2.step (binM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkBinStk io save rev s₁ s₂⟩) =
          some ⟨mapBinLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkBinStk io save rev (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftBinStmt1 (m₁ l)) (b, v₁, v₂) (mkBinStk io save rev s₁ s₂)) = _
        rw [liftBinStmt1_stepAux]
      rw [h1] at ht
      rw [show mapBinLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma bin_sim2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (op : Bool → Bool → Bool)
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)
    (b : Bool × Option Bool) (v₁ : σ₁) (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k))
    (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (binM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapBinLbl2 cfg.l, (b, v₁, cfg.var), mkBinStk io save rev s₁ cfg.stk⟩) =
    some ⟨mapBinLbl2 cfg'.l, (b, v₁, cfg'.var), mkBinStk io save rev s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₂))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₂) (some ⟨none, v₂, s₂⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h1 : flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) = some (TM2.stepAux (m₂ l) v₂ s₂) := rfl
      have h2 : flip bind (TM2.step (binM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkBinStk io save rev s₁ s₂⟩) =
          some ⟨mapBinLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkBinStk io save rev s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftBinStmt2 (m₂ l)) (b, v₁, v₂) (mkBinStk io save rev s₁ s₂)) = _
        rw [liftBinStmt2_stepAux]
      rw [h1] at ht
      rw [show mapBinLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

section BinPhases
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (op : Bool → Bool → Bool)
variable (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
variable (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
variable (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
variable (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)

private abbrev BM :=
  binM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂

private lemma bin_copy0 (b1 : Bool) (cb : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[io.length + 1]
      (some ⟨some (.inl 0), ((b1, cb), v₁, v₂), mkBinStk io save rev s₁ s₂⟩) =
    some ⟨some (.inl 1), ((b1, none), v₁, v₂), mkBinStk [] save (io.reverse ++ rev) s₁ s₂⟩ := by
  induction io generalizing cb rev with
  | nil =>
    change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
      ((b1, cb), v₁, v₂) (mkBinStk [] save rev s₁ s₂)) = _
    have hstk : Function.update (mkBinStk [] save rev s₁ s₂) (.inl 0) (mkBinStk [] save rev s₁ s₂ (.inl 0)).tail =
        mkBinStk [] save rev s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ ((b1, ([] : List Bool).head?), v₁, v₂) (mkBinStk [] save rev s₁ s₂)) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 0), ((b1, cb), v₁, v₂), mkBinStk (a :: as) save rev s₁ s₂⟩) =
        some ⟨some (.inl 0), ((b1, some a), v₁, v₂), mkBinStk as save (a :: rev) s₁ s₂⟩ := by
      change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
        ((b1, cb), v₁, v₂) (mkBinStk (a :: as) save rev s₁ s₂)) = _
      have hstk0 : Function.update (mkBinStk (a :: as) save rev s₁ s₂) (.inl 0)
          (mkBinStk (a :: as) save rev s₁ s₂ (.inl 0)).tail =
          mkBinStk as save rev s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hstk2 : Function.update (mkBinStk as save rev s₁ s₂) (.inl 2) (a :: rev) =
          mkBinStk as save (a :: rev) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk0]
      change some (TM2.stepAux _ ((b1, (a :: as : List Bool).head?), v₁, v₂) (mkBinStk as save rev s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) ((b1, some a), v₁, v₂) stk)) ?_
      exact hstk2
    rw [hstep]
    simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma bin_copy1 (b1 : Bool) (cb : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 1), ((b1, cb), v₁, v₂), mkBinStk [] save rev s₁ s₂⟩) =
    some ⟨some (.inr (.inl main₁)), ((b1, none), v₁, v₂),
      mkBinStk [] (rev.reverse ++ save) []
        (Function.update s₁ k₁₀ (rev.reverse.map eIn₁.invFun ++ s₁ k₁₀)) s₂⟩ := by
  induction rev generalizing cb save s₁ with
  | nil =>
    change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
      ((b1, cb), v₁, v₂) (mkBinStk [] save [] s₁ s₂)) = _
    have hstk : Function.update (mkBinStk [] save [] s₁ s₂) (.inl 2) (mkBinStk [] save [] s₁ s₂ (.inl 2)).tail =
        mkBinStk [] save [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ ((b1, ([] : List Bool).head?), v₁, v₂) (mkBinStk [] save [] s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 1), ((b1, cb), v₁, v₂), mkBinStk [] save (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 1), ((b1, some a), v₁, v₂),
          mkBinStk [] (a :: save) as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂⟩ := by
      change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
        ((b1, cb), v₁, v₂) (mkBinStk [] save (a :: as) s₁ s₂)) = _
      have hstk2 : Function.update (mkBinStk [] save (a :: as) s₁ s₂) (.inl 2)
          (mkBinStk [] save (a :: as) s₁ s₂ (.inl 2)).tail =
          mkBinStk [] save as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hstkk : Function.update (mkBinStk [] save as s₁ s₂) (.inr (.inl k₁₀))
          (eIn₁.invFun a :: s₁ k₁₀) =
          mkBinStk [] save as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' =>
            by_cases hk : k' = k₁₀
            · subst hk; simp [Function.update, mkBinStk]
            · simp [Function.update, mkBinStk, hk]
          | inr _ => simp [Function.update, mkBinStk]
      have hstk1 : Function.update (mkBinStk [] save as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂)
          (.inl 1) (a :: save) =
          mkBinStk [] (a :: save) as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk2]
      change some (TM2.stepAux _ ((b1, (a :: as : List Bool).head?), v₁, v₂) (mkBinStk [] save as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) ((b1, some a), v₁, v₂) stk)) ?_
      change Function.update (Function.update (mkBinStk [] save as s₁ s₂) (.inr (.inl k₁₀))
        (eIn₁.invFun a :: s₁ k₁₀)) (.inl 1) (a :: save) = _
      rw [hstkk, hstk1]
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (a :: save) (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀))

private lemma bin_copy3 (b1 : Bool) (cb : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 3), ((b1, cb), v₁, v₂), mkBinStk [] save rev s₁ s₂⟩) =
    some ⟨some (.inl 4), ((b1, none), v₁, v₂), mkBinStk [] [] (save.reverse ++ rev) s₁ s₂⟩ := by
  induction save generalizing cb rev with
  | nil =>
    change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
      ((b1, cb), v₁, v₂) (mkBinStk [] [] rev s₁ s₂)) = _
    have hstk : Function.update (mkBinStk [] [] rev s₁ s₂) (.inl 1) (mkBinStk [] [] rev s₁ s₂ (.inl 1)).tail =
        mkBinStk [] [] rev s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ ((b1, ([] : List Bool).head?), v₁, v₂) (mkBinStk [] [] rev s₁ s₂)) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 3), ((b1, cb), v₁, v₂), mkBinStk [] (a :: as) rev s₁ s₂⟩) =
        some ⟨some (.inl 3), ((b1, some a), v₁, v₂), mkBinStk [] as (a :: rev) s₁ s₂⟩ := by
      change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
        ((b1, cb), v₁, v₂) (mkBinStk [] (a :: as) rev s₁ s₂)) = _
      have hstk1 : Function.update (mkBinStk [] (a :: as) rev s₁ s₂) (.inl 1)
          (mkBinStk [] (a :: as) rev s₁ s₂ (.inl 1)).tail =
          mkBinStk [] as rev s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hstk2 : Function.update (mkBinStk [] as rev s₁ s₂) (.inl 2) (a :: rev) =
          mkBinStk [] as (a :: rev) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk1]
      change some (TM2.stepAux _ ((b1, (a :: as : List Bool).head?), v₁, v₂) (mkBinStk [] as rev s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 3)) ((b1, some a), v₁, v₂) stk)) ?_
      exact hstk2
    rw [hstep]
    simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma bin_copy4 (b1 : Bool) (cb : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 4), ((b1, cb), v₁, v₂), mkBinStk [] [] rev s₁ s₂⟩) =
    some ⟨some (.inr (.inr main₂)), ((b1, none), v₁, v₂),
      mkBinStk [] [] [] s₁ (Function.update s₂ k₂₀ (rev.reverse.map eIn₂.invFun ++ s₂ k₂₀))⟩ := by
  induction rev generalizing cb s₂ with
  | nil =>
    change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
      ((b1, cb), v₁, v₂) (mkBinStk [] [] [] s₁ s₂)) = _
    have hstk : Function.update (mkBinStk [] [] [] s₁ s₂) (.inl 2) (mkBinStk [] [] [] s₁ s₂ (.inl 2)).tail =
        mkBinStk [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ ((b1, ([] : List Bool).head?), v₁, v₂) (mkBinStk [] [] [] s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 4), ((b1, cb), v₁, v₂), mkBinStk [] [] (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 4), ((b1, some a), v₁, v₂),
          mkBinStk [] [] as s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))⟩ := by
      change some (TM2.stepAux (BM op k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
        ((b1, cb), v₁, v₂) (mkBinStk [] [] (a :: as) s₁ s₂)) = _
      have hstk2 : Function.update (mkBinStk [] [] (a :: as) s₁ s₂) (.inl 2)
          (mkBinStk [] [] (a :: as) s₁ s₂ (.inl 2)).tail =
          mkBinStk [] [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hstkk : Function.update (mkBinStk [] [] as s₁ s₂) (.inr (.inr k₂₀))
          (eIn₂.invFun a :: s₂ k₂₀) =
          mkBinStk [] [] as s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀)) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkBinStk]
          | inr k' =>
            by_cases hk : k' = k₂₀
            · subst hk; simp [Function.update, mkBinStk]
            · simp [Function.update, mkBinStk, hk]
      dsimp only [BM, binM]; rw [TM2.stepAux.eq_3, hstk2]
      change some (TM2.stepAux _ ((b1, (a :: as : List Bool).head?), v₁, v₂) (mkBinStk [] [] as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 4)) ((b1, some a), v₁, v₂) stk)) ?_
      exact hstkk
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))

end BinPhases

theorem isPolyTime_binop (op : Bool → Bool → Bool) {f g : List Bool → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => op (f u) (g u)) := by
  rcases hf with ⟨c1⟩
  rcases hg with ⟨c2⟩
  let := c1.tm.kFin; let := c2.tm.kFin
  let := c1.tm.ΛFin; let := c2.tm.ΛFin
  let := c1.tm.σFin; let := c2.tm.σFin
  let := c1.tm.Γk₀Fin; let := c2.tm.Γk₀Fin
  let eIn₁ : c1.tm.Γ c1.tm.k₀ ≃ Bool := c1.inputAlphabet
  let eOut₁ : c1.tm.Γ c1.tm.k₁ ≃ Bool := c1.outputAlphabet
  let eIn₂ : c2.tm.Γ c2.tm.k₀ ≃ Bool := c2.inputAlphabet
  let eOut₂ : c2.tm.Γ c2.tm.k₁ ≃ Bool := c2.outputAlphabet
  let m := BM op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
    c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
  let tm : FinTM2 := {
    K := BinK c1.tm.K c2.tm.K
    k₀ := .inl 0
    k₁ := .inl 0
    Γ := BinΓ c1.tm.Γ c2.tm.Γ
    Λ := BinΛ c1.tm.Λ c2.tm.Λ
    main := .inl 0
    σ := Binσ c1.tm.σ c2.tm.σ
    initialState := ((false, none), c1.tm.initialState, c2.tm.initialState)
    m := m }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := c1.time + c2.time + 4 * Polynomial.X + 6
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind tm.step)^[steps]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList tm)
              (some (List.map (Equiv.refl Bool).invFun [op (f u) (g u)])) ∧
          steps ≤ (c1.time + c2.time + 4 * Polynomial.X + 6).eval
            (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨⟨s1, hs1⟩, hs1_le⟩ := c1.outputsFun u
        obtain ⟨⟨s2, hs2⟩, hs2_le⟩ := c2.outputsFun u
        have hlen := (bitEncode u).length
        have h0 := bin_copy0 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          false none c1.tm.initialState c2.tm.initialState (bitEncode u) [] [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h0
        have h1 := bin_copy1 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          false none c1.tm.initialState c2.tm.initialState [] (bitEncode u).reverse (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
        have hsim1 := bin_sim1 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          (false, none) c2.tm.initialState [] (bitEncode u) [] (fun _ => [])
          (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
          (haltList c1.tm [eOut₁.invFun (f u)]) s1 hs1
        have hpop1 : (flip bind (TM2.step m))^[1]
            (some ⟨some (.inl 2), ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] (bitEncode u) [] (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (f u)]) (fun _ => [])⟩) =
            some ⟨some (.inl 3), ((f u, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] (bitEncode u) [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (m (.inl 2)) ((false, none), c1.tm.initialState, c2.tm.initialState)
            (mkBinStk [] (bitEncode u) [] (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (f u)]) (fun _ => []))) = _
          dsimp only [m, BM, binM]
          have hstk : Function.update (mkBinStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] (bitEncode u) []
              (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (f u)]) (fun _ => []))
              (.inr (.inl c1.tm.k₁))
              (mkBinStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] (bitEncode u) []
                (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (f u)]) (fun _ => [])
                (.inr (.inl c1.tm.k₁))).tail =
              mkBinStk [] (bitEncode u) [] (fun _ => []) (fun _ => []) := by
            funext j; cases j with
            | inl i => fin_cases i <;> rfl
            | inr j => cases j with
              | inl k' =>
                by_cases hk : k' = c1.tm.k₁
                · subst hk; simp [Function.update, mkBinStk]
                · simp [Function.update, mkBinStk, hk]
              | inr _ => simp [Function.update, mkBinStk]
          rw [TM2.stepAux.eq_3, hstk]
          simp [TM2.stepAux, mkBinStk, eOut₁.apply_symm_apply]
        have h3 := bin_copy3 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          (f u) none c1.tm.initialState c2.tm.initialState (bitEncode u) [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h3
        have h4 := bin_copy4 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          (f u) none c1.tm.initialState c2.tm.initialState (bitEncode u).reverse (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
        have hsim2 := bin_sim2 op c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          (f u, none) c1.tm.initialState [] [] [] (fun _ => [])
          (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
          (haltList c2.tm [eOut₂.invFun (g u)]) s2 hs2
        have hpop2 : (flip bind (TM2.step m))^[1]
            (some ⟨some (.inl 5), ((f u, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] [] [] (fun _ => []) (Function.update (fun _ => []) c2.tm.k₁ [eOut₂.invFun (g u)])⟩) =
            some ⟨none, ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [op (f u) (g u)] [] [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (m (.inl 5)) ((f u, none), c1.tm.initialState, c2.tm.initialState)
            (mkBinStk [] [] [] (fun _ => []) (Function.update (fun _ => []) c2.tm.k₁ [eOut₂.invFun (g u)]))) = _
          dsimp only [m, BM, binM]
          have hstk1 : Function.update (mkBinStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] [] [] (fun _ => [])
              (Function.update (fun _ => []) c2.tm.k₁ [eOut₂.invFun (g u)]))
              (.inr (.inr c2.tm.k₁))
              (mkBinStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] [] [] (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₁ [eOut₂.invFun (g u)])
                (.inr (.inr c2.tm.k₁))).tail =
              mkBinStk [] [] [] (fun _ => []) (fun _ => []) := by
            funext j; cases j with
            | inl i => fin_cases i <;> rfl
            | inr j => cases j with
              | inl _ => simp [Function.update, mkBinStk]
              | inr k' =>
                by_cases hk : k' = c2.tm.k₁
                · subst hk; simp [Function.update, mkBinStk]
                · simp [Function.update, mkBinStk, hk]
          have hstk2 : Function.update (mkBinStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] [] [] (fun _ => []) (fun _ => []))
              (.inl 0) [op (f u) (g u)] =
              mkBinStk [op (f u) (g u)] [] [] (fun _ => []) (fun _ => []) := by
            funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
          rw [TM2.stepAux.eq_3, hstk1]
          simp [TM2.stepAux, mkBinStk, eOut₂.apply_symm_apply, hstk2]
        have hupd_eq : ∀ {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k)),
            (fun k' : K => if h : k' = k then cast (by rw [h]) l else []) =
            Function.update (fun _ => []) k l := by
          intro K _ Γ k l; funext k'; by_cases h : k' = k
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have hsim1' : (flip bind (TM2.step m))^[s1]
            (some ⟨some (.inr (.inl c1.tm.main)), ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] (bitEncode u) [] (Function.update (fun _ => []) c1.tm.k₀ (List.map eIn₁.invFun (bitEncode u))) (fun _ => [])⟩) =
            some ⟨some (.inl 2), ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] (bitEncode u) [] (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (f u)]) (fun _ => [])⟩ := by
          simpa [mapBinLbl1, initList, haltList, hupd_eq] using hsim1
        have hsim2' : (flip bind (TM2.step m))^[s2]
            (some ⟨some (.inr (.inr c2.tm.main)), ((f u, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] [] [] (fun _ => []) (Function.update (fun _ => []) c2.tm.k₀ (List.map eIn₂.invFun (bitEncode u)))⟩) =
            some ⟨some (.inl 5), ((f u, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [] [] [] (fun _ => []) (Function.update (fun _ => []) c2.tm.k₁ [eOut₂.invFun (g u)])⟩ := by
          simpa [mapBinLbl2, initList, haltList, hupd_eq] using hsim2
        have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
          step_iter_add' _ _ _ _ _ _ h1 <|
          step_iter_add' _ _ _ _ _ _ hsim1' <|
          step_iter_add' _ _ _ _ _ _ hpop1 <|
          step_iter_add' _ _ _ _ _ _ h3 <|
          step_iter_add' _ _ _ _ _ _ h4 <|
          step_iter_add' _ _ _ _ _ _ hsim2' hpop2
        have hinit : initList tm (bitEncode u) =
            ⟨some (.inl 0), ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk (bitEncode u) [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold initList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hhalt : haltList tm [op (f u) (g u)] =
            ⟨none, ((false, none), c1.tm.initialState, c2.tm.initialState),
              mkBinStk [op (f u) (g u)] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 + (1 + ((bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s2 + 1))))))
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
              some (haltList tm [op (f u) (g u)]) := by
            rw [hinit, hhalt]; exact h_all
          have h' : (flip bind tm.step)^[N]
              (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList tm) (some (List.map (Equiv.refl Bool).invFun [op (f u) (g u)])) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
          have hs2_le' : s2 ≤ c2.time.eval (bitEncode u).length := hs2_le
          simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X, bitEncode] at *
          omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

lemma isPolyTime_and {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => f u && g u) := isPolyTime_binop Bool.and hf hg

lemma isPolyTime_or {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => f u || g u) := isPolyTime_binop Bool.or hf hg

theorem isPolyTime_ite_bool {g h1 h2 : List Bool → Bool}
    (hg : IsPolyTime g) (hh1 : IsPolyTime h1) (hh2 : IsPolyTime h2) :
    IsPolyTime (fun u => if g u then h1 u else h2 u) := by
  have h := isPolyTime_or (isPolyTime_and hg hh1) (isPolyTime_and (isPolyTime_not hg) hh2)
  convert h using 1
  ext u; cases g u <;> cases h1 u <;> cases h2 u <;> rfl

end R13_H1_Binop

/- ==================== r13_h1_lift.lean ==================== -/


/-
Remaining `TM2Closures` helpers for `r13_sigma_ne_pi_h1.lean`:
1. `lift_guard2_of_helpers`: 1-line reduction of `lift_guard2` to `comp`, `binop`, `undelimit_isSome`, `undelimit_fst`.
2. `isPolyTime_delimit`: single-pass streaming `FinTM2` computing `delimit : List Bool → List Bool`.
3. `isPolyTime_undelimit_snd`: `FinTM2` extracting the remainder `w` from `undelimit v = some (_, w)` (defaulting to `[]`).
-/

namespace R13_H1_Lift

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [bitEncode_list_bool_cons, ih]

lemma delimit_nil_eq : bitEncode (delimit []) = [true, false, false] := rfl

lemma delimit_cons_eq (b : Bool) (t : List Bool) :
    bitEncode (delimit (b :: t)) =
      true :: true :: false :: true :: b :: false :: bitEncode (delimit t) := rfl

/- ### 1. `lift_guard2` -/

theorem lift_guard2_of_helpers
    (hComp : ∀ {f : List Bool → List Bool} {g : List Bool → Bool},
      IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f))
    (hNot : ∀ {f : List Bool → Bool}, IsPolyTime f → IsPolyTime (fun u => !f u))
    (hOr : ∀ {f g : List Bool → Bool}, IsPolyTime f → IsPolyTime g → IsPolyTime (fun u => f u || g u))
    (hIsSome : IsPolyTime (fun u : List Bool => (undelimit u).isSome))
    (hFst : IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (x, _) => x))
    {g1 g2 : List Bool → Bool} (hg1 : IsPolyTime g1) (hg2 : IsPolyTime g2) :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => true
      | some (u, _) => g1 u || !g2 u) := by
  have h := hOr (hNot hIsSome) (hOr (hComp hFst hg1) (hNot (hComp hFst hg2)))
  convert h using 1
  ext v
  cases hv : undelimit v <;> simp [hv]

/- ### 2. `isPolyTime_delimit` -/

/- Reverses `bitEncode l` into a scratch stack, then pops groups of 3 (Wait: reversed
   order of `[true, b, false]` is `[false, b, true]`), pushing `[false, false, true]`
   at the start (which becomes the trailing `bitEncode [false]`!) and for each decoded
   bit `b`, pushing `[false, b, true, false, true, true]` (which in forward order is
   `[true, true, false, true, b, false] = bitEncode [true, b]`). -/

inductive DelLbl | rev | emitTerm0 | emitTerm1 | emitTerm2 | emit0 | emit1 | emit2 | emit3 | emit4 | emit5 | emit6
  deriving DecidableEq

instance : Fintype DelLbl :=
  ⟨⟨[DelLbl.rev, DelLbl.emitTerm0, DelLbl.emitTerm1, DelLbl.emitTerm2,
     DelLbl.emit0, DelLbl.emit1, DelLbl.emit2, DelLbl.emit3, DelLbl.emit4, DelLbl.emit5, DelLbl.emit6],
    by decide⟩, fun x => by cases x <;> decide⟩

abbrev delState := Bool × Option Bool

def delMkStk (inp out buf : List Bool) : Fin 3 → List Bool
  | 0 => inp
  | 1 => out
  | 2 => buf

def delM : DelLbl → TM2.Stmt (fun _ : Fin 3 => Bool) DelLbl delState
  | .rev =>
    .pop 0 (fun _ o => (false, o)) <|
    .branch (fun st => st.2.isSome)
      (.push 2 (fun st => st.2.getD false) (.goto fun _ => .rev))
      (.goto fun _ => .emitTerm0)
  | .emitTerm0 => .push 1 (fun _ => false) (.goto fun _ => .emitTerm1)
  | .emitTerm1 => .push 1 (fun _ => false) (.goto fun _ => .emitTerm2)
  | .emitTerm2 => .push 1 (fun _ => true) (.goto fun _ => .emit0)
  -- Each reversed token on stack 2 is `false :: b :: true :: rest`.
  -- `emit0` pops `false` (or halts on EOF), `emit1` pops `b`, `emit2` pops `true`,
  -- then `emit3..emit6` push `[false, b, true, false, true, true]` onto stack 1.
  | .emit0 =>
    .pop 2 (fun _ o => (false, o)) <|
    .branch (fun st => st.2.isSome)
      (.goto fun _ => .emit1)
      (.load (fun _ => (false, none)) .halt)
  | .emit1 =>
    .pop 2 (fun _ o => (o.getD false, o)) <|
    .goto fun _ => .emit2
  | .emit2 =>
    .pop 2 (fun st _ => (st.1, none)) <|
    .push 1 (fun _ => false) (.goto fun _ => .emit3)
  | .emit3 => .push 1 (fun st => st.1) (.goto fun _ => .emit4)
  | .emit4 => .push 1 (fun _ => true) (.goto fun _ => .emit5)
  | .emit5 => .push 1 (fun _ => false) (.goto fun _ => .emit6)
  | .emit6 =>
    .push 1 (fun _ => true) <|
    .push 1 (fun _ => true) <|
    .goto fun _ => .emit0

def delTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := DelLbl
  main := .rev
  σ := delState
  initialState := (false, none)
  m := delM

private lemma del_rev (b : Bool) (o : Option Bool) (inp out buf : List Bool) :
    (flip bind (TM2.step delM))^[inp.length + 1]
      (some ⟨some .rev, (b, o), delMkStk inp out buf⟩) =
    some ⟨some .emitTerm0, (false, none), delMkStk [] out (inp.reverse ++ buf)⟩ := by
  induction inp generalizing b o buf with
  | nil =>
    change some (TM2.stepAux (delM .rev) (b, o) (delMkStk [] out buf)) = _
    have hstk : Function.update (delMkStk [] out buf) 0 (delMkStk [] out buf 0).tail =
        delMkStk [] out buf := by funext i; fin_cases i <;> rfl
    dsimp only [delM]; rw [TM2.stepAux.eq_3, hstk]
    simp [TM2.stepAux, delMkStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step delM))^[1]
        (some ⟨some .rev, (b, o), delMkStk (a :: as) out buf⟩) =
        some ⟨some .rev, (false, some a), delMkStk as out (a :: buf)⟩ := by
      change some (TM2.stepAux (delM .rev) (b, o) (delMkStk (a :: as) out buf)) = _
      have h0 : Function.update (delMkStk (a :: as) out buf) 0 (delMkStk (a :: as) out buf 0).tail =
          delMkStk as out buf := by funext i; fin_cases i <;> rfl
      have h2 : Function.update (delMkStk as out buf) 2 (a :: buf) =
          delMkStk as out (a :: buf) := by funext i; fin_cases i <;> rfl
      dsimp only [delM]; rw [TM2.stepAux.eq_3, h0]
      simp [TM2.stepAux, delMkStk, h2]
    rw [hstep]
    simpa [List.reverse_cons] using ih false (some a) (a :: buf)

private lemma bitEncode_delimit_eq (xs : List Bool) (tail : List Bool) :
    xs.foldr (fun x acc => true :: true :: false :: true :: x :: false :: acc)
      (true :: false :: false :: tail) =
    bitEncode (delimit xs) ++ tail := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [delimit_cons_eq, ih]

private lemma del_emit (b : Bool) (o : Option Bool) (rev : List Bool) (out : List Bool) :
    (flip bind (TM2.step delM))^[7 * rev.length + 1]
      (some ⟨some .emit0, (b, o), delMkStk [] out (bitEncode rev.reverse).reverse⟩) =
    some ⟨none, (false, none), delMkStk []
      (rev.reverse.foldr (fun x acc => true :: true :: false :: true :: x :: false :: acc) out) []⟩ := by
  induction rev generalizing b o out with
  | nil =>
    change some (TM2.stepAux (delM .emit0) (b, o) (delMkStk [] out [])) = _
    have hstk : Function.update (delMkStk [] out []) 2 (delMkStk [] out [] 2).tail =
        delMkStk [] out [] := by funext i; fin_cases i <;> rfl
    dsimp only [delM]; rw [TM2.stepAux.eq_3, hstk]
    simp [TM2.stepAux, delMkStk]
  | cons a as ih =>
    have hbuf : (bitEncode (a :: as).reverse).reverse =
        false :: a :: true :: (bitEncode as.reverse).reverse := by
      rw [List.reverse_cons, bitEncode_append, List.reverse_append]
      rfl
    rw [hbuf, show 7 * (a :: as).length + 1 = (7 * as.length + 1) + 7 by simp; omega,
      Function.iterate_add_apply]
    have hstep7 : (flip bind (TM2.step delM))^[7]
        (some ⟨some .emit0, (b, o), delMkStk [] out (false :: a :: true :: (bitEncode as.reverse).reverse)⟩) =
        some ⟨some .emit0, (a, none),
          delMkStk [] (true :: true :: false :: true :: a :: false :: out) (bitEncode as.reverse).reverse⟩ := by
      have h0 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit0, (b, o), delMkStk [] out (false :: a :: true :: (bitEncode as.reverse).reverse)⟩) =
          some ⟨some .emit1, (false, some false), delMkStk [] out (a :: true :: (bitEncode as.reverse).reverse)⟩ := by
        change some (TM2.stepAux (delM .emit0) (b, o) _) = _
        have hstk : Function.update (delMkStk [] out (false :: a :: true :: (bitEncode as.reverse).reverse)) 2
            (delMkStk [] out (false :: a :: true :: (bitEncode as.reverse).reverse) 2).tail =
            delMkStk [] out (a :: true :: (bitEncode as.reverse).reverse) := by
          funext i; fin_cases i <;> rfl
        dsimp only [delM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, delMkStk]
      have h1 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit1, (false, some false), delMkStk [] out (a :: true :: (bitEncode as.reverse).reverse)⟩) =
          some ⟨some .emit2, (a, some a), delMkStk [] out (true :: (bitEncode as.reverse).reverse)⟩ := by
        change some (TM2.stepAux (delM .emit1) (false, some false) _) = _
        have hstk : Function.update (delMkStk [] out (a :: true :: (bitEncode as.reverse).reverse)) 2
            (delMkStk [] out (a :: true :: (bitEncode as.reverse).reverse) 2).tail =
            delMkStk [] out (true :: (bitEncode as.reverse).reverse) := by
          funext i; fin_cases i <;> rfl
        dsimp only [delM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, delMkStk]
      have h2 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit2, (a, some a), delMkStk [] out (true :: (bitEncode as.reverse).reverse)⟩) =
          some ⟨some .emit3, (a, none), delMkStk [] (false :: out) (bitEncode as.reverse).reverse⟩ := by
        change some (TM2.stepAux (delM .emit2) (a, some a) _) = _
        have h2' : Function.update (delMkStk [] out (true :: (bitEncode as.reverse).reverse)) 2
            (delMkStk [] out (true :: (bitEncode as.reverse).reverse) 2).tail =
            delMkStk [] out (bitEncode as.reverse).reverse := by funext i; fin_cases i <;> rfl
        have h1' : Function.update (delMkStk [] out (bitEncode as.reverse).reverse) 1 (false :: out) =
            delMkStk [] (false :: out) (bitEncode as.reverse).reverse := by funext i; fin_cases i <;> rfl
        dsimp only [delM]; rw [TM2.stepAux.eq_3, h2']; simp [TM2.stepAux, delMkStk, h1']
      have h3 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit3, (a, none), delMkStk [] (false :: out) (bitEncode as.reverse).reverse⟩) =
          some ⟨some .emit4, (a, none), delMkStk [] (a :: false :: out) (bitEncode as.reverse).reverse⟩ := by
        change some (TM2.stepAux (delM .emit3) (a, none) _) = _
        have h1' : Function.update (delMkStk [] (false :: out) (bitEncode as.reverse).reverse) 1 (a :: false :: out) =
            delMkStk [] (a :: false :: out) (bitEncode as.reverse).reverse := by funext i; fin_cases i <;> rfl
        dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
      have h4 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit4, (a, none), delMkStk [] (a :: false :: out) (bitEncode as.reverse).reverse⟩) =
          some ⟨some .emit5, (a, none), delMkStk [] (true :: a :: false :: out) (bitEncode as.reverse).reverse⟩ := by
        change some (TM2.stepAux (delM .emit4) (a, none) _) = _
        have h1' : Function.update (delMkStk [] (a :: false :: out) (bitEncode as.reverse).reverse) 1 (true :: a :: false :: out) =
            delMkStk [] (true :: a :: false :: out) (bitEncode as.reverse).reverse := by funext i; fin_cases i <;> rfl
        dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
      have h5 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit5, (a, none), delMkStk [] (true :: a :: false :: out) (bitEncode as.reverse).reverse⟩) =
          some ⟨some .emit6, (a, none), delMkStk [] (false :: true :: a :: false :: out) (bitEncode as.reverse).reverse⟩ := by
        change some (TM2.stepAux (delM .emit5) (a, none) _) = _
        have h1' : Function.update (delMkStk [] (true :: a :: false :: out) (bitEncode as.reverse).reverse) 1 (false :: true :: a :: false :: out) =
            delMkStk [] (false :: true :: a :: false :: out) (bitEncode as.reverse).reverse := by funext i; fin_cases i <;> rfl
        dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
      have h6 : (flip bind (TM2.step delM))^[1]
          (some ⟨some .emit6, (a, none), delMkStk [] (false :: true :: a :: false :: out) (bitEncode as.reverse).reverse⟩) =
          some ⟨some .emit0, (a, none), delMkStk [] (true :: true :: false :: true :: a :: false :: out) (bitEncode as.reverse).reverse⟩ := by
        change some (TM2.stepAux (delM .emit6) (a, none) _) = _
        have h1' : Function.update (Function.update (delMkStk [] (false :: true :: a :: false :: out) (bitEncode as.reverse).reverse)
            1 (true :: false :: true :: a :: false :: out))
            1 (true :: true :: false :: true :: a :: false :: out) =
            delMkStk [] (true :: true :: false :: true :: a :: false :: out) (bitEncode as.reverse).reverse := by
          funext i; fin_cases i <;> rfl
        dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h0
      change (flip bind (TM2.step delM))^[2] _ = _ at h; rw [h1] at h
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h
      change (flip bind (TM2.step delM))^[3] _ = _ at h; rw [h2] at h
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h
      change (flip bind (TM2.step delM))^[4] _ = _ at h; rw [h3] at h
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h
      change (flip bind (TM2.step delM))^[5] _ = _ at h; rw [h4] at h
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h
      change (flip bind (TM2.step delM))^[6] _ = _ at h; rw [h5] at h
      have h := congrArg ((flip bind (TM2.step delM))^[1]) h
      change (flip bind (TM2.step delM))^[7] _ = _ at h; rw [h6] at h
      exact h
    rw [hstep7]
    simpa [List.reverse_cons, List.foldr_append] using
      ih a none (true :: true :: false :: true :: a :: false :: out)

theorem isPolyTime_delimit : IsPolyTime (delimit : List Bool → List Bool) := by
  refine ⟨{
    tm := delTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 5
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind delTM.step)^[steps]
            (some (initList delTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList delTM)
              (some (List.map (Equiv.refl Bool).invFun (bitEncode (delimit u)))) ∧
          steps ≤ (4 * Polynomial.X + 5).eval (BitstringEncoding.toEncoding.encode u).length := by
        have hr := del_rev false none (bitEncode u) [] []
        simp only [List.append_nil] at hr
        have ht0 : (flip bind (TM2.step delM))^[1]
            (some ⟨some .emitTerm0, (false, none), delMkStk [] [] (bitEncode u).reverse⟩) =
            some ⟨some .emitTerm1, (false, none), delMkStk [] [false] (bitEncode u).reverse⟩ := by
          change some (TM2.stepAux (delM .emitTerm0) (false, none) _) = _
          have h1' : Function.update (delMkStk [] [] (bitEncode u).reverse) 1 [false] =
              delMkStk [] [false] (bitEncode u).reverse := by funext i; fin_cases i <;> rfl
          dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
        have ht1 : (flip bind (TM2.step delM))^[1]
            (some ⟨some .emitTerm1, (false, none), delMkStk [] [false] (bitEncode u).reverse⟩) =
            some ⟨some .emitTerm2, (false, none), delMkStk [] [false, false] (bitEncode u).reverse⟩ := by
          change some (TM2.stepAux (delM .emitTerm1) (false, none) _) = _
          have h1' : Function.update (delMkStk [] [false] (bitEncode u).reverse) 1 [false, false] =
              delMkStk [] [false, false] (bitEncode u).reverse := by funext i; fin_cases i <;> rfl
          dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
        have ht2 : (flip bind (TM2.step delM))^[1]
            (some ⟨some .emitTerm2, (false, none), delMkStk [] [false, false] (bitEncode u).reverse⟩) =
            some ⟨some .emit0, (false, none), delMkStk [] [true, false, false] (bitEncode u).reverse⟩ := by
          change some (TM2.stepAux (delM .emitTerm2) (false, none) _) = _
          have h1' : Function.update (delMkStk [] [false, false] (bitEncode u).reverse) 1 [true, false, false] =
              delMkStk [] [true, false, false] (bitEncode u).reverse := by funext i; fin_cases i <;> rfl
          dsimp only [delM]; simp [TM2.stepAux, delMkStk, h1']
        have he := del_emit false none u.reverse [true, false, false]
        simp only [List.reverse_reverse] at he
        rw [show u.foldr (fun x acc => true :: true :: false :: true :: x :: false :: acc)
            [true, false, false] = bitEncode (delimit u) from by
          simpa using bitEncode_delimit_eq u []] at he
        have h_all : (flip bind (TM2.step delM))^[(bitEncode u).length + 1 + 1 + 1 + 1 + (7 * u.reverse.length + 1)]
            (some ⟨some .rev, (false, none), delMkStk (bitEncode u) [] []⟩) =
            some ⟨none, (false, none), delMkStk [] (bitEncode (delimit u)) []⟩ := by
          have h := congrArg ((flip bind (TM2.step delM))^[1]) hr
          rw [← Function.iterate_add_apply, ht0] at h
          have h := congrArg ((flip bind (TM2.step delM))^[1]) h
          rw [← Function.iterate_add_apply, ht1] at h
          have h := congrArg ((flip bind (TM2.step delM))^[1]) h
          rw [← Function.iterate_add_apply, ht2] at h
          have h := congrArg ((flip bind (TM2.step delM))^[7 * u.reverse.length + 1]) h
          rw [← Function.iterate_add_apply, he] at h
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
        have hinit : initList delTM (bitEncode u) =
            ⟨some .rev, (false, none), delMkStk (bitEncode u) [] []⟩ := by
          unfold initList; dsimp [delTM]; congr 1; funext i; fin_cases i <;> rfl
        have hhalt : haltList delTM (bitEncode (delimit u)) =
            ⟨none, (false, none), delMkStk [] (bitEncode (delimit u)) []⟩ := by
          unfold haltList; dsimp [delTM]; congr 1; funext i; fin_cases i <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + 1 + 1 + 1 + (7 * u.reverse.length + 1)
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind delTM.step)^[N] (some (initList delTM (bitEncode u))) =
              some (haltList delTM (bitEncode (delimit u))) := by
            rw [hinit, hhalt]; exact h_all
          have h' : (flip bind delTM.step)^[N]
              (some (initList delTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList delTM)
                (some (List.map (Equiv.refl Bool).invFun (bitEncode (delimit u)))) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
            bitEncode_list_bool_length u
          simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_X, hlen, bitEncode_list_bool_length, List.length_reverse]
          omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

/- ### 3. `isPolyTime_undelimit_snd` -/

inductive USPhase | expectHead | expectBit | drainTrue | drainFalse
  deriving DecidableEq

instance : Fintype USPhase :=
  ⟨⟨[USPhase.expectHead, USPhase.expectBit, USPhase.drainTrue, USPhase.drainFalse], by decide⟩,
    fun x => by cases x <;> decide⟩

inductive USTok | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype USTok :=
  ⟨⟨[USTok.s0, USTok.s1, USTok.s2], by decide⟩, fun x => by cases x <;> decide⟩

inductive USLbl | scan | clear | revOut
  deriving DecidableEq

instance : Fintype USLbl :=
  ⟨⟨[USLbl.scan, USLbl.clear, USLbl.revOut], by decide⟩, fun x => by cases x <;> decide⟩

abbrev usCore := USPhase × USTok × Bool
abbrev usState := USPhase × USTok × Bool × Bool × Option Bool

/-- Transition for `undelimit_snd`: pushes raw remaining bits only when already in `.drainTrue`. -/
def usStepBit (st : usCore) (b : Bool) : usCore × Option Bool :=
  match st with
  | (.expectHead, .s0, _) =>
    (if b then (.expectHead, .s1, false) else (.drainFalse, .s0, false), none)
  | (.expectHead, .s1, _) => ((.expectHead, .s2, b), none)
  | (.expectHead, .s2, val) =>
    if b then ((.drainFalse, .s0, false), none)
    else if val then ((.expectBit, .s0, false), none)
    else ((.drainTrue, .s0, false), none)
  | (.expectBit, .s0, _) =>
    (if b then (.expectBit, .s1, false) else (.drainFalse, .s0, false), none)
  | (.expectBit, .s1, _) => ((.expectBit, .s2, b), none)
  | (.expectBit, .s2, _) =>
    if b then ((.drainFalse, .s0, false), none)
    else ((.expectHead, .s0, false), none)
  | (.drainTrue, _, _) => ((.drainTrue, .s0, false), some b)
  | (.drainFalse, _, _) => ((.drainFalse, .s0, false), none)

def usFold (st : usCore) (buf : List Bool) : List Bool → usCore × List Bool
  | [] => (st, buf)
  | b :: bs =>
    let (st', p) := usStepBit st b
    usFold st' (match p with | none => buf | some x => x :: buf) bs

private lemma usFold_drainTrue (t : USTok) (v : Bool) (buf xs : List Bool) :
    (usFold (.drainTrue, t, v) buf xs).1.1 = .drainTrue ∧
    (usFold (.drainTrue, t, v) buf xs).2 = xs.reverse ++ buf := by
  induction xs generalizing t v buf with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have h := ih .s0 false (b :: buf)
    simpa [usFold, usStepBit, List.reverse_cons] using h

private lemma usFold_expectHead (u buf : List Bool) :
    match undelimit u with
    | none => (usFold (.expectHead, .s0, false) buf (bitEncode u)).1.1 ≠ .drainTrue
    | some (_, w) =>
      (usFold (.expectHead, .s0, false) buf (bitEncode u)).1.1 = .drainTrue ∧
      (usFold (.expectHead, .s0, false) buf (bitEncode u)).2 = (bitEncode w).reverse ++ buf := by
  induction u using List.twoStepInduction generalizing buf with
  | nil => simp [undelimit, bitEncode_list_bool_nil, usFold]
  | singleton a => cases a <;> simp [undelimit, bitEncode_list_bool_cons, bitEncode_list_bool_nil, usFold, usStepBit]
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      simpa [undelimit, bitEncode_list_bool_cons, usFold, usStepBit] using
        usFold_drainTrue .s0 false buf (bitEncode (b :: rest))
    | true =>
      have h := ih buf
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        rw [hu] at h
        simpa [usFold, usStepBit, bitEncode_list_bool_cons] using h
      | some p =>
        rw [hu] at h
        simpa [usFold, usStepBit, bitEncode_list_bool_cons] using h

private lemma usFold_buf_len_le (st : usCore) (buf xs : List Bool) :
    (usFold st buf xs).2.length ≤ buf.length + xs.length := by
  induction xs generalizing st buf with
  | nil => simp [usFold]
  | cons a as ih =>
    simp only [usFold]
    rcases usStepBit st a with ⟨st', q⟩
    have h := ih st' (match q with | none => buf | some x => x :: buf)
    cases q with
    | none => simp only [List.length_cons] at *; omega
    | some x => simp only [List.length_cons] at *; omega

def usM : USLbl → TM2.Stmt (fun _ : Fin 3 => Bool) USLbl usState
  | .scan =>
    .pop 0 (fun st o =>
      match o with
      | none => (st.1, st.2.1, st.2.2.1, false, none)
      | some b =>
        let (st', p) := usStepBit (st.1, st.2.1, st.2.2.1) b
        (st'.1, st'.2.1, st'.2.2, true, p)) <|
    .branch (fun st => st.2.2.2.1)
      (.branch (fun st => st.2.2.2.2.isSome)
        (.push 2 (fun st => st.2.2.2.2.getD false) (.goto fun _ => .scan))
        (.goto fun _ => .scan)) <|
    .branch (fun st => st.1 == .drainTrue)
      (.goto fun _ => .revOut)
      (.goto fun _ => .clear)
  | .clear =>
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, none)) <|
    .branch (fun st => st.2.2.2.1)
      (.goto fun _ => .clear)
      (.load (fun _ => (.expectHead, .s0, false, false, none)) .halt)
  | .revOut =>
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, o)) <|
    .branch (fun st => st.2.2.2.1)
      (.push 1 (fun st => st.2.2.2.2.getD false) (.goto fun _ => .revOut))
      (.load (fun _ => (.expectHead, .s0, false, false, none)) .halt)

def usTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := USLbl
  main := .scan
  σ := usState
  initialState := (.expectHead, .s0, false, false, none)
  m := usM

private lemma us_clear (xs out : List Bool) (ph : USPhase) (t : USTok) (v hm : Bool) (p : Option Bool) :
    (flip bind (TM2.step usM))^[xs.length + 1]
      (some ⟨some .clear, (ph, t, v, hm, p), delMkStk [] out xs⟩) =
    some ⟨none, (.expectHead, .s0, false, false, none), delMkStk [] out []⟩ := by
  induction xs generalizing hm p with
  | nil =>
    change some (TM2.stepAux (usM .clear) (ph, t, v, hm, p) (delMkStk [] out [])) = _
    have hstk : Function.update (delMkStk [] out []) 2 (delMkStk [] out [] 2).tail =
        delMkStk [] out [] := by funext i; fin_cases i <;> rfl
    dsimp only [usM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, delMkStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step usM))^[1]
        (some ⟨some .clear, (ph, t, v, hm, p), delMkStk [] out (a :: as)⟩) =
        some ⟨some .clear, (ph, t, v, true, none), delMkStk [] out as⟩ := by
      change some (TM2.stepAux (usM .clear) (ph, t, v, hm, p) (delMkStk [] out (a :: as))) = _
      have hstk : Function.update (delMkStk [] out (a :: as)) 2 (delMkStk [] out (a :: as) 2).tail =
          delMkStk [] out as := by funext i; fin_cases i <;> rfl
      dsimp only [usM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, delMkStk]
    rw [hstep]
    exact ih true none

private lemma us_revOut (xs out : List Bool) (ph : USPhase) (t : USTok) (v hm : Bool) (p : Option Bool) :
    (flip bind (TM2.step usM))^[xs.length + 1]
      (some ⟨some .revOut, (ph, t, v, hm, p), delMkStk [] out xs⟩) =
    some ⟨none, (.expectHead, .s0, false, false, none), delMkStk [] (xs.reverse ++ out) []⟩ := by
  induction xs generalizing out hm p with
  | nil =>
    change some (TM2.stepAux (usM .revOut) (ph, t, v, hm, p) (delMkStk [] out [])) = _
    have hstk : Function.update (delMkStk [] out []) 2 (delMkStk [] out [] 2).tail =
        delMkStk [] out [] := by funext i; fin_cases i <;> rfl
    dsimp only [usM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, delMkStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step usM))^[1]
        (some ⟨some .revOut, (ph, t, v, hm, p), delMkStk [] out (a :: as)⟩) =
        some ⟨some .revOut, (ph, t, v, true, some a), delMkStk [] (a :: out) as⟩ := by
      change some (TM2.stepAux (usM .revOut) (ph, t, v, hm, p) (delMkStk [] out (a :: as))) = _
      have h2 : Function.update (delMkStk [] out (a :: as)) 2 (delMkStk [] out (a :: as) 2).tail =
          delMkStk [] out as := by funext i; fin_cases i <;> rfl
      have h1 : Function.update (delMkStk [] out as) 1 (a :: out) =
          delMkStk [] (a :: out) as := by funext i; fin_cases i <;> rfl
      dsimp only [usM]; rw [TM2.stepAux.eq_3, h2]; simp [TM2.stepAux, delMkStk, h1]
    rw [hstep]
    simpa [List.reverse_cons] using ih (a :: out) true (some a)

private lemma us_scan (st : usCore) (hm : Bool) (p : Option Bool) (xs out buf : List Bool) :
    ∃ (t' : USTok) (v' : Bool) (p' : Option Bool),
      let r := usFold st buf xs
      (flip bind (TM2.step usM))^[xs.length + 1]
        (some ⟨some .scan, (st.1, st.2.1, st.2.2, hm, p), delMkStk xs out buf⟩) =
      some ⟨some (if r.1.1 = .drainTrue then .revOut else .clear),
        (r.1.1, t', v', false, p'), delMkStk [] out r.2⟩ := by
  induction xs generalizing st hm p buf with
  | nil =>
    refine ⟨st.2.1, st.2.2, none, ?_⟩
    change some (TM2.stepAux (usM .scan) (st.1, st.2.1, st.2.2, hm, p) (delMkStk [] out buf)) = _
    have hstk : Function.update (delMkStk [] out buf) 0 (delMkStk [] out buf 0).tail =
        delMkStk [] out buf := by funext i; fin_cases i <;> rfl
    rcases st with ⟨ph, t, v⟩
    dsimp only [usM]; rw [TM2.stepAux.eq_3, hstk]
    cases ph <;> (simp [TM2.stepAux, delMkStk, usFold]; try rfl)
  | cons a as ih =>
    rcases st with ⟨ph, t, v⟩
    cases hst : usStepBit (ph, t, v) a with
    | mk st' q =>
      have hstep : (flip bind (TM2.step usM))^[1]
          (some ⟨some .scan, (ph, t, v, hm, p), delMkStk (a :: as) out buf⟩) =
          some ⟨some .scan, (st'.1, st'.2.1, st'.2.2, true, q),
            delMkStk as out (match q with | none => buf | some x => x :: buf)⟩ := by
        change some (TM2.stepAux (usM .scan) (ph, t, v, hm, p) (delMkStk (a :: as) out buf)) = _
        have h0 : Function.update (delMkStk (a :: as) out buf) 0 (delMkStk (a :: as) out buf 0).tail =
            delMkStk as out buf := by funext i; fin_cases i <;> rfl
        dsimp only [usM]; rw [TM2.stepAux.eq_3, h0]
        cases q with
        | none => simp [TM2.stepAux, delMkStk, hst]
        | some x =>
          have h2 : Function.update (delMkStk as out buf) 2 (x :: buf) =
              delMkStk as out (x :: buf) := by funext i; fin_cases i <;> rfl
          simp [TM2.stepAux, delMkStk, hst, h2]
      obtain ⟨t', v', p', hih⟩ :=
        ih st' true q (match q with | none => buf | some x => x :: buf)
      refine ⟨t', v', p', ?_⟩
      rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply, hstep]
      cases q <;> simpa [usFold, hst] using hih

theorem isPolyTime_undelimit_snd :
    IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (_, w) => w) := by
  refine ⟨{
    tm := usTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 2
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind usTM.step)^[steps]
            (some (initList usTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList usTM)
              (some (List.map (Equiv.refl Bool).invFun
                (bitEncode (match undelimit u with | none => [] | some (_, w) => w)))) ∧
          steps ≤ (2 * Polynomial.X + 2).eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨t', v', p', hscan⟩ :=
          us_scan (.expectHead, .s0, false) false none (bitEncode u) [] []
        have hf := usFold_expectHead u []
        have hlen_buf : (usFold (.expectHead, .s0, false) [] (bitEncode u)).2.length ≤
            (bitEncode u).length := by
          simpa using usFold_buf_len_le (.expectHead, .s0, false) [] (bitEncode u)
        have hinit : initList usTM (bitEncode u) =
            ⟨some .scan, (.expectHead, .s0, false, false, none), delMkStk (bitEncode u) [] []⟩ := by
          unfold initList; dsimp [usTM]; congr 1; funext i; fin_cases i <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        cases hu : undelimit u with
        | none =>
          rw [hu] at hf
          have hne : (usFold (.expectHead, .s0, false) [] (bitEncode u)).1.1 ≠ .drainTrue := hf
          simp only [hne, ↓reduceIte] at hscan
          have hcl := us_clear (usFold (.expectHead, .s0, false) [] (bitEncode u)).2 []
            (usFold (.expectHead, .s0, false) [] (bitEncode u)).1.1 t' v' false p'
          have hall : (flip bind (TM2.step usM))^[
              ((bitEncode u).length + 1) +
              ((usFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1)]
              (some ⟨some .scan, (.expectHead, .s0, false, false, none),
                delMkStk (bitEncode u) [] []⟩) =
              some ⟨none, (.expectHead, .s0, false, false, none), delMkStk [] [] []⟩ := by
            rw [Nat.add_comm ((bitEncode u).length + 1) _, Function.iterate_add_apply, hscan, hcl]
          have hhalt : haltList usTM (bitEncode ([] : List Bool)) =
              ⟨none, (.expectHead, .s0, false, false, none), delMkStk [] [] []⟩ := by
            unfold haltList; dsimp [usTM]; congr 1; funext i; fin_cases i <;> rfl
          let N := (bitEncode u).length + 1 +
            ((usFold (.expectHead, .s0, false) [] (bitEncode u)).2.length + 1)
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind usTM.step)^[N] (some (initList usTM (bitEncode u))) =
                some (haltList usTM (bitEncode ([] : List Bool))) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind usTM.step)^[N]
                (some (initList usTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList usTM)
                  (some (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool)))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
              bitEncode_list_bool_length u
            simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, hlen, bitEncode_list_bool_length] at *
            omega
        | some p =>
          rw [hu] at hf
          obtain ⟨hph, hbuf⟩ := hf
          simp only [List.append_nil] at hbuf
          simp only [hph, ↓reduceIte, hbuf] at hscan
          have hrv := us_revOut (bitEncode p.2).reverse [] .drainTrue t' v' false p'
          simp only [List.reverse_reverse, List.append_nil] at hrv
          have hall : (flip bind (TM2.step usM))^[
              ((bitEncode u).length + 1) + ((bitEncode p.2).reverse.length + 1)]
              (some ⟨some .scan, (.expectHead, .s0, false, false, none),
                delMkStk (bitEncode u) [] []⟩) =
              some ⟨none, (.expectHead, .s0, false, false, none),
                delMkStk [] (bitEncode p.2) []⟩ := by
            rw [Nat.add_comm ((bitEncode u).length + 1) _, Function.iterate_add_apply, hscan, hrv]
          have hhalt : haltList usTM (bitEncode p.2) =
              ⟨none, (.expectHead, .s0, false, false, none), delMkStk [] (bitEncode p.2) []⟩ := by
            unfold haltList; dsimp [usTM]; congr 1; funext i; fin_cases i <;> rfl
          let N := (bitEncode u).length + 1 + ((bitEncode p.2).reverse.length + 1)
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind usTM.step)^[N] (some (initList usTM (bitEncode u))) =
                some (haltList usTM (bitEncode p.2)) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind usTM.step)^[N]
                (some (initList usTM (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList usTM)
                  (some (List.map (Equiv.refl Bool).invFun (bitEncode p.2))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · rw [hbuf] at hlen_buf
            have hlen : (BitstringEncoding.toEncoding.encode u).length = 3 * u.length :=
              bitEncode_list_bool_length u
            simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, hlen, bitEncode_list_bool_length, List.length_reverse] at *
            omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_Lift

/- ==================== r13_h1_append.lean ==================== -/


/-
`isPolyTime_append_pair`: given `f, g : List Bool → List Bool` in `IsPolyTime`,
`fun u => f u ++ g u` is in `IsPolyTime`.

Stacks (`Fin 4 ⊕ K₁ ⊕ K₂`):
- `inl 0`: main I/O (`bitEncode u` at start; `bitEncode (f u ++ g u)` at halt)
- `inl 1`: saved copy of `bitEncode u`
- `inl 2`: reversal buffer
- `inl 3`: reversed `bitEncode (f u)` (pushed onto `inl 0` last, restoring forward order!)
- `inr (inl k)`: `c1.tm`'s stacks
- `inr (inr k)`: `c2.tm`'s stacks
-/

namespace R13_H1_Append

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def pushBound {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushBound q
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma length_stepAux_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + pushBound s := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self] at h
      have ht : (S k₀).tail.length ≤ (S k₀).length := by cases S k₀ <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · simp only [cond_false]; exact le_trans (ih₂ v S) (by omega)
    · simp only [cond_true]; exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [TM2.stepAux, pushBound]
  | halt => simp [TM2.stepAux, pushBound]

private noncomputable def maxPush (tm : FinTM2) : ℕ :=
  let := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

private lemma pushBound_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ maxPush tm := by
  let := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)

private lemma length_iter_le (tm : FinTM2) (k₀ : tm.K) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ) (t : ℕ)
    (ht : (flip bind (TM2.step tm.m))^[t] (some cfg) = some cfg') :
    (cfg'.stk k₀).length ≤ (cfg.stk k₀).length + maxPush tm * t := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; simp
  | succ t ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at ht
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step tm.m))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step tm.m) (some ⟨none, v, S⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h1 := ih (TM2.stepAux (tm.m l) v S) ht
      have h2 := le_trans (length_stepAux_le (tm.m l) v S k₀)
        (Nat.add_le_add_left (pushBound_le_maxPush tm l) _)
      rw [Nat.mul_succ]; dsimp only at *; omega

lemma bitEncode_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    change true :: x :: false :: bitEncode (xs ++ l₂) =
      true :: x :: false :: (bitEncode xs ++ bitEncode l₂)
    rw [ih]

/- Stack, label, and state types -/

abbrev AppK (K₁ K₂ : Type) := Fin 4 ⊕ K₁ ⊕ K₂
abbrev AppΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : AppK K₁ K₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

abbrev AppΛ (Λ₁ Λ₂ : Type) := Fin 8 ⊕ Λ₁ ⊕ Λ₂
abbrev Appσ (σ₁ σ₂ : Type) := Option Bool × σ₁ × σ₂

def mkAppStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k, List (AppΓ Γ₁ Γ₂ k)
  | .inl 0 => io
  | .inl 1 => save
  | .inl 2 => rev
  | .inl 3 => out1
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

def mapAppLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (AppΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inl l))

def mapAppLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (AppΛ Λ₁ Λ₂)
  | none => some (.inl 5)
  | some l => some (.inr (.inr l))

def liftAppStmt1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (AppΓ Γ₁ Γ₂) (AppΛ Λ₁ Λ₂) (Appσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftAppStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftAppStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftAppStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftAppStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftAppStmt1 q₁) (liftAppStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl 2)

def liftAppStmt2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (AppΓ Γ₁ Γ₂) (AppΛ Λ₁ Λ₂) (Appσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftAppStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftAppStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftAppStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftAppStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftAppStmt2 q₁) (liftAppStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl 5)

lemma liftAppStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftAppStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkAppStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapAppLbl1 c.l, (b, c.var, v₂), mkAppStk io save rev out1 c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftAppStmt1, TM2.stepAux]
    have hupd : Function.update (mkAppStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkAppStk io save rev out1 s₁ s₂ (.inr (.inl k))) =
        mkAppStk io save rev out1 (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkAppStk]
          · simp [Function.update, mkAppStk, hk]
        | inr _ => simp [Function.update, mkAppStk]
    rw [hupd]; exact ih v₁ (Function.update s₁ k (f v₁ :: s₁ k))
  | peek k f q ih => simp only [liftAppStmt1, TM2.stepAux]; exact ih _ s₁
  | pop k f q ih =>
    simp only [liftAppStmt1, TM2.stepAux]
    have hupd : Function.update (mkAppStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (mkAppStk io save rev out1 s₁ s₂ (.inr (.inl k))).tail =
        mkAppStk io save rev out1 (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkAppStk]
          · simp [Function.update, mkAppStk, hk]
        | inr _ => simp [Function.update, mkAppStk]
    rw [hupd]; exact ih _ (Function.update s₁ k (s₁ k).tail)
  | load f q ih => simp only [liftAppStmt1, TM2.stepAux]; exact ih _ s₁
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftAppStmt1, TM2.stepAux]; cases f v₁ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftAppStmt1, TM2.stepAux, mapAppLbl1]
  | halt => simp [liftAppStmt1, TM2.stepAux, mapAppLbl1]

lemma liftAppStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftAppStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkAppStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapAppLbl2 c.l, (b, v₁, c.var), mkAppStk io save rev out1 s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftAppStmt2, TM2.stepAux]
    have hupd : Function.update (mkAppStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkAppStk io save rev out1 s₁ s₂ (.inr (.inr k))) =
        mkAppStk io save rev out1 s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkAppStk]
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkAppStk]
          · simp [Function.update, mkAppStk, hk]
    rw [hupd]; exact ih v₂ (Function.update s₂ k (f v₂ :: s₂ k))
  | peek k f q ih => simp only [liftAppStmt2, TM2.stepAux]; exact ih _ s₂
  | pop k f q ih =>
    simp only [liftAppStmt2, TM2.stepAux]
    have hupd : Function.update (mkAppStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (mkAppStk io save rev out1 s₁ s₂ (.inr (.inr k))).tail =
        mkAppStk io save rev out1 s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkAppStk]
        | inr k' =>
          by_cases hk : k' = k
          · subst hk; simp [Function.update, mkAppStk]
          · simp [Function.update, mkAppStk, hk]
    rw [hupd]; exact ih _ (Function.update s₂ k (s₂ k).tail)
  | load f q ih => simp only [liftAppStmt2, TM2.stepAux]; exact ih _ s₂
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftAppStmt2, TM2.stepAux]; cases f v₂ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftAppStmt2, TM2.stepAux, mapAppLbl2]
  | halt => simp [liftAppStmt2, TM2.stepAux, mapAppLbl2]

/-- Program for `isPolyTime_append_pair`:
- `0`: `io` → `rev` (rev)
- `1`: `rev` → `k₁₀` & `save` (fwd), goto `c1.main`
- `2`: `k₁₁` → `out1` (rev)
- `3`: `save` → `rev` (rev)
- `4`: `rev` → `k₂₀` (fwd), goto `c2.main`
- `5`: `k₂₁` → `rev` (rev)
- `6`: `rev` → `io` (fwd)
- `7`: `out1` → `io` (fwd, prepending `bitEncode (f u)` before `bitEncode (g u)`!), halt -/
def appM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool) :
    AppΛ Λ₁ Λ₂ → TM2.Stmt (AppΓ Γ₁ Γ₂) (AppΛ Λ₁ Λ₂) (Appσ σ₁ σ₂)
  | .inl 0 =>
    .pop (.inl 0) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 0))
      (.goto fun _ => .inl 1)
  | .inl 1 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inl k₁₀)) (fun v => eIn₁.invFun (v.1.getD false)) <|
       .push (.inl 1) (fun v => v.1.getD false) <|
       .goto fun _ => .inl 1)
      (.goto fun _ => .inr (.inl main₁))
  | .inl 2 =>
    .pop (.inr (.inl k₁₁)) (fun v o => (o.map eOut₁.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 3) (fun v => v.1.getD false) (.goto fun _ => .inl 2))
      (.goto fun _ => .inl 3)
  | .inl 3 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 3))
      (.goto fun _ => .inl 4)
  | .inl 4 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inr k₂₀)) (fun v => eIn₂.invFun (v.1.getD false)) (.goto fun _ => .inl 4))
      (.goto fun _ => .inr (.inr main₂))
  | .inl 5 =>
    .pop (.inr (.inr k₂₁)) (fun v o => (o.map eOut₂.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 5))
      (.goto fun _ => .inl 6)
  | .inl 6 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 0) (fun v => v.1.getD false) (.goto fun _ => .inl 6))
      (.goto fun _ => .inl 7)
  | .inl 7 =>
    .pop (.inl 3) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 0) (fun v => v.1.getD false) (.goto fun _ => .inl 7))
      (.load (fun _ => (none, init₁, init₂)) .halt)
  | .inr (.inl l) => liftAppStmt1 (m₁ l)
  | .inr (.inr l) => liftAppStmt2 (m₂ l)

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

section AppPhases
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
variable (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
variable (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
variable (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)

private abbrev AM :=
  appM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂

private lemma app_sim1 (b : Option Bool) (v₂ : σ₂) (io save rev out1 : List Bool)
    (s₂ : ∀ k, List (Γ₂ k)) (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapAppLbl1 cfg.l, (b, cfg.var, v₂), mkAppStk io save rev out1 cfg.stk s₂⟩) =
    some ⟨mapAppLbl1 cfg'.l, (b, cfg'.var, v₂), mkAppStk io save rev out1 cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₁))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₁) (some ⟨none, v₁, s₁⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h2 : flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkAppStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapAppLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkAppStk io save rev out1 (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftAppStmt1 (m₁ l)) (b, v₁, v₂) (mkAppStk io save rev out1 s₁ s₂)) = _
        rw [liftAppStmt1_stepAux]
      rw [show flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) = some (TM2.stepAux (m₁ l) v₁ s₁) from rfl] at ht
      rw [show mapAppLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma app_sim2 (b : Option Bool) (v₁ : σ₁) (io save rev out1 : List Bool)
    (s₁ : ∀ k, List (Γ₁ k)) (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapAppLbl2 cfg.l, (b, v₁, cfg.var), mkAppStk io save rev out1 s₁ cfg.stk⟩) =
    some ⟨mapAppLbl2 cfg'.l, (b, v₁, cfg'.var), mkAppStk io save rev out1 s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₂))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₂) (some ⟨none, v₂, s₂⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h2 : flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkAppStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapAppLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkAppStk io save rev out1 s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftAppStmt2 (m₂ l)) (b, v₁, v₂) (mkAppStk io save rev out1 s₁ s₂)) = _
        rw [liftAppStmt2_stepAux]
      rw [show flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) = some (TM2.stepAux (m₂ l) v₂ s₂) from rfl] at ht
      rw [show mapAppLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

private lemma app_copy0 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[io.length + 1]
      (some ⟨some (.inl 0), (b, v₁, v₂), mkAppStk io save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 1), (none, v₁, v₂), mkAppStk [] save (io.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction io generalizing b rev with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
      (b, v₁, v₂) (mkAppStk [] save rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkAppStk [] save rev out1 s₁ s₂) (.inl 0)
        (mkAppStk [] save rev out1 s₁ s₂ (.inl 0)).tail = mkAppStk [] save rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkAppStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 0), (b, v₁, v₂), mkAppStk (a :: as) save rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 0), (some a, v₁, v₂), mkAppStk as save (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
        (b, v₁, v₂) (mkAppStk (a :: as) save rev out1 s₁ s₂)) = _
      have h0 : Function.update (mkAppStk (a :: as) save rev out1 s₁ s₂) (.inl 0)
          (mkAppStk (a :: as) save rev out1 s₁ s₂ (.inl 0)).tail = mkAppStk as save rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkAppStk as save rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkAppStk as save (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h0]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk as save rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma app_copy1 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 1), (b, v₁, v₂), mkAppStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inl main₁)), (none, v₁, v₂),
      mkAppStk [] (rev.reverse ++ save) [] out1
        (Function.update s₁ k₁₀ (rev.reverse.map eIn₁.invFun ++ s₁ k₁₀)) s₂⟩ := by
  induction rev generalizing b save s₁ with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
      (b, v₁, v₂) (mkAppStk [] save [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkAppStk [] save [] out1 s₁ s₂) (.inl 2)
        (mkAppStk [] save [] out1 s₁ s₂ (.inl 2)).tail = mkAppStk [] save [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkAppStk [] save [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 1), (b, v₁, v₂), mkAppStk [] save (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 1), (some a, v₁, v₂),
          mkAppStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
        (b, v₁, v₂) (mkAppStk [] save (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkAppStk [] save (a :: as) out1 s₁ s₂) (.inl 2)
          (mkAppStk [] save (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkAppStk [] save as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkAppStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀)) (eIn₁.invFun a :: s₁ k₁₀) =
          mkAppStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₀ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
          | inr _ => simp [Function.update, mkAppStk]
      have h1 : Function.update (mkAppStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂)
          (.inl 1) (a :: save) =
          mkAppStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk [] save as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) (some a, v₁, v₂) stk)) ?_
      change Function.update (Function.update (mkAppStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀))
        (eIn₁.invFun a :: s₁ k₁₀)) (.inl 1) (a :: save) = _
      rw [hk, h1]
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (a :: save) (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀))

private lemma app_copy2 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₁ k₁₁)) (save out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 2), (b, v₁, v₂), mkAppStk [] save [] out1 (Function.update s₁ k₁₁ l) s₂⟩) =
    some ⟨some (.inl 3), (none, v₁, v₂),
      mkAppStk [] save [] ((l.map eOut₁.toFun).reverse ++ out1) (Function.update s₁ k₁₁ []) s₂⟩ := by
  induction l generalizing b out1 with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
      (b, v₁, v₂) (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    have hstk : Function.update (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂) (.inr (.inl k₁₁))
        (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ (.inr (.inl k₁₁))).tail =
        mkAppStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
        | inr _ => simp [Function.update, mkAppStk]
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkAppStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
      (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 2), (b, v₁, v₂), mkAppStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂⟩) =
        some ⟨some (.inl 2), (some (eOut₁.toFun a), v₁, v₂),
          mkAppStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
        (b, v₁, v₂) (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂)) = _
      have hk : Function.update (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂) (.inr (.inl k₁₁))
          (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂ (.inr (.inl k₁₁))).tail =
          mkAppStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
          | inr _ => simp [Function.update, mkAppStk]
      have h3 : Function.update (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)
          (.inl 3) (eOut₁.toFun a :: out1) =
          mkAppStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkAppStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
        (mkAppStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 2)) (some (eOut₁.toFun a), v₁, v₂) stk)) h3
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₁.toFun a)) (eOut₁.toFun a :: out1)

private lemma app_copy3 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 3), (b, v₁, v₂), mkAppStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 4), (none, v₁, v₂), mkAppStk [] [] (save.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction save generalizing b rev with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
      (b, v₁, v₂) (mkAppStk [] [] rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkAppStk [] [] rev out1 s₁ s₂) (.inl 1)
        (mkAppStk [] [] rev out1 s₁ s₂ (.inl 1)).tail = mkAppStk [] [] rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkAppStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 3), (b, v₁, v₂), mkAppStk [] (a :: as) rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 3), (some a, v₁, v₂), mkAppStk [] as (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
        (b, v₁, v₂) (mkAppStk [] (a :: as) rev out1 s₁ s₂)) = _
      have h1 : Function.update (mkAppStk [] (a :: as) rev out1 s₁ s₂) (.inl 1)
          (mkAppStk [] (a :: as) rev out1 s₁ s₂ (.inl 1)).tail = mkAppStk [] as rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkAppStk [] as rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkAppStk [] as (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk [] as rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 3)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma app_copy4 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 4), (b, v₁, v₂), mkAppStk [] [] rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inr main₂)), (none, v₁, v₂),
      mkAppStk [] [] [] out1 s₁ (Function.update s₂ k₂₀ (rev.reverse.map eIn₂.invFun ++ s₂ k₂₀))⟩ := by
  induction rev generalizing b s₂ with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
      (b, v₁, v₂) (mkAppStk [] [] [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkAppStk [] [] [] out1 s₁ s₂) (.inl 2)
        (mkAppStk [] [] [] out1 s₁ s₂ (.inl 2)).tail = mkAppStk [] [] [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkAppStk [] [] [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 4), (b, v₁, v₂), mkAppStk [] [] (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 4), (some a, v₁, v₂),
          mkAppStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
        (b, v₁, v₂) (mkAppStk [] [] (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkAppStk [] [] (a :: as) out1 s₁ s₂) (.inl 2)
          (mkAppStk [] [] (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkAppStk [] [] as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkAppStk [] [] as out1 s₁ s₂) (.inr (.inr k₂₀)) (eIn₂.invFun a :: s₂ k₂₀) =
          mkAppStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀)) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkAppStk]
          | inr k' => by_cases h : k' = k₂₀ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk [] [] as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 4)) (some a, v₁, v₂) stk)) hk
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))

private lemma app_copy5 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₂ k₂₁)) (rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 5), (b, v₁, v₂), mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ l)⟩) =
    some ⟨some (.inl 6), (none, v₁, v₂),
      mkAppStk [] [] ((l.map eOut₂.toFun).reverse ++ rev) out1 s₁ (Function.update s₂ k₂₁ [])⟩ := by
  induction l generalizing b rev with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
      (b, v₁, v₂) (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []))) = _
    have hstk : Function.update (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ [])) (.inr (.inr k₂₁))
        (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []) (.inr (.inr k₂₁))).tail =
        mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkAppStk]
        | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkAppStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
      (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []))) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 5), (b, v₁, v₂), mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as))⟩) =
        some ⟨some (.inl 5), (some (eOut₂.toFun a), v₁, v₂),
          mkAppStk [] [] (eOut₂.toFun a :: rev) out1 s₁ (Function.update s₂ k₂₁ as)⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
        (b, v₁, v₂) (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as)))) = _
      have hk : Function.update (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as))) (.inr (.inr k₂₁))
          (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as)) (.inr (.inr k₂₁))).tail =
          mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkAppStk]
          | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkAppStk, *]
      have h2 : Function.update (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as))
          (.inl 2) (eOut₂.toFun a :: rev) =
          mkAppStk [] [] (eOut₂.toFun a :: rev) out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkAppStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
        (mkAppStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as))) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 5)) (some (eOut₂.toFun a), v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₂.toFun a)) (eOut₂.toFun a :: rev)

private lemma app_copy6 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 6), (b, v₁, v₂), mkAppStk io [] rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 7), (none, v₁, v₂), mkAppStk (rev.reverse ++ io) [] [] out1 s₁ s₂⟩ := by
  induction rev generalizing b io with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
      (b, v₁, v₂) (mkAppStk io [] [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkAppStk io [] [] out1 s₁ s₂) (.inl 2)
        (mkAppStk io [] [] out1 s₁ s₂ (.inl 2)).tail = mkAppStk io [] [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkAppStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 6), (b, v₁, v₂), mkAppStk io [] (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 6), (some a, v₁, v₂), mkAppStk (a :: io) [] as out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
        (b, v₁, v₂) (mkAppStk io [] (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkAppStk io [] (a :: as) out1 s₁ s₂) (.inl 2)
          (mkAppStk io [] (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkAppStk io [] as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h0 : Function.update (mkAppStk io [] as out1 s₁ s₂) (.inl 0) (a :: io) =
          mkAppStk (a :: io) [] as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk io [] as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 6)) (some a, v₁, v₂) stk)) h0
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: io)

private lemma app_copy7 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[out1.length + 1]
      (some ⟨some (.inl 7), (b, v₁, v₂), mkAppStk io [] [] out1 s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkAppStk (out1.reverse ++ io) [] [] [] s₁ s₂⟩ := by
  induction out1 generalizing b io with
  | nil =>
    change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
      (b, v₁, v₂) (mkAppStk io [] [] [] s₁ s₂)) = _
    have hstk : Function.update (mkAppStk io [] [] [] s₁ s₂) (.inl 3)
        (mkAppStk io [] [] [] s₁ s₂ (.inl 3)).tail = mkAppStk io [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkAppStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 7), (b, v₁, v₂), mkAppStk io [] [] (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 7), (some a, v₁, v₂), mkAppStk (a :: io) [] [] as s₁ s₂⟩ := by
      change some (TM2.stepAux (AM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
        (b, v₁, v₂) (mkAppStk io [] [] (a :: as) s₁ s₂)) = _
      have h3 : Function.update (mkAppStk io [] [] (a :: as) s₁ s₂) (.inl 3)
          (mkAppStk io [] [] (a :: as) s₁ s₂ (.inl 3)).tail = mkAppStk io [] [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h0 : Function.update (mkAppStk io [] [] as s₁ s₂) (.inl 0) (a :: io) =
          mkAppStk (a :: io) [] [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [AM, appM]; rw [TM2.stepAux.eq_3, h3]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkAppStk io [] [] as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 7)) (some a, v₁, v₂) stk)) h0
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: io)

end AppPhases

theorem isPolyTime_append_pair {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => f u ++ g u) := by
  rcases hf with ⟨c1⟩
  rcases hg with ⟨c2⟩
  let := c1.tm.kFin; let := c2.tm.kFin
  let := c1.tm.ΛFin; let := c2.tm.ΛFin
  let := c1.tm.σFin; let := c2.tm.σFin
  let := c1.tm.Γk₀Fin; let := c2.tm.Γk₀Fin
  let eIn₁ : c1.tm.Γ c1.tm.k₀ ≃ Bool := c1.inputAlphabet
  let eOut₁ : c1.tm.Γ c1.tm.k₁ ≃ Bool := c1.outputAlphabet
  let eIn₂ : c2.tm.Γ c2.tm.k₀ ≃ Bool := c2.inputAlphabet
  let eOut₂ : c2.tm.Γ c2.tm.k₁ ≃ Bool := c2.outputAlphabet
  let m := AM c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
    c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
  let tm : FinTM2 := {
    K := AppK c1.tm.K c2.tm.K
    k₀ := .inl 0
    k₁ := .inl 0
    Γ := AppΓ c1.tm.Γ c2.tm.Γ
    Λ := AppΛ c1.tm.Λ c2.tm.Λ
    main := .inl 0
    σ := Appσ c1.tm.σ c2.tm.σ
    initialState := (none, c1.tm.initialState, c2.tm.initialState)
    m := m }
  let t1Poly : Polynomial ℕ := c1.time
  let t2Poly : Polynomial ℕ := c2.time
  let C1 := maxPush c1.tm
  let C2 := maxPush c2.tm
  let totalPoly : Polynomial ℕ :=
    t1Poly + t2Poly + Polynomial.C (2 * C1 + 2 * C2) * (t1Poly + t2Poly) +
    8 * Polynomial.X + 8
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind tm.step)^[steps]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList tm)
              (some (List.map (Equiv.refl Bool).invFun (bitEncode (f u ++ g u)))) ∧
          steps ≤ totalPoly.eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨⟨s1, hs1⟩, hs1_le⟩ := c1.outputsFun u
        obtain ⟨⟨s2, hs2⟩, hs2_le⟩ := c2.outputsFun u
        have hlen_mpr : ∀ {α β : Type} (h : α = β) (l : List β),
            ((congrArg List h).mpr l).length = l.length := by
          rintro _ _ rfl _; rfl
        have hlen_f : (bitEncode (f u)).length ≤ (bitEncode u).length + C1 * s1 := by
          have hb := length_iter_le c1.tm c1.tm.k₁
            (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
            (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
          have hinit_le : ((initList c1.tm (List.map eIn₁.invFun (bitEncode u))).stk c1.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c1.tm.k₁ = c1.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c1.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))).stk c1.tm.k₁).length =
              (bitEncode (f u)).length := by
            unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb
          exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have hlen_g : (bitEncode (g u)).length ≤ (bitEncode u).length + C2 * s2 := by
          have hb := length_iter_le c2.tm c2.tm.k₁
            (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
            (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
          have hinit_le : ((initList c2.tm (List.map eIn₂.invFun (bitEncode u))).stk c2.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c2.tm.k₁ = c2.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c2.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))).stk c2.tm.k₁).length =
              (bitEncode (g u)).length := by
            unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb
          exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have h0 := app_copy0 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h0
        have h1 := app_copy1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState [] (bitEncode u).reverse [] (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
        have hsim1 := app_sim1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c2.tm.initialState [] (bitEncode u) [] [] (fun _ => [])
          (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
          (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
        have h2 := app_copy2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₁.invFun (bitEncode (f u)))
          (bitEncode u) [] (fun _ => []) (fun _ => [])
        have hmap_rt : ∀ {α : Type} (e : α ≃ Bool) (l : List Bool),
            l.map (fun x => e.toFun (e.invFun x)) = l := by
          intro α e l; induction l with | nil => rfl | cons x xs _ => simp [e.apply_symm_apply]
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h2
        have h3 := app_copy3 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h3
        have h4 := app_copy4 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u).reverse (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
        have hsim2 := app_sim2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState [] [] [] (bitEncode (f u)).reverse (fun _ => [])
          (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
          (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
        have h5 := app_copy5 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₂.invFun (bitEncode (g u)))
          [] (bitEncode (f u)).reverse (fun _ => []) (fun _ => [])
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h5
        have h6 := app_copy6 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState [] (bitEncode (g u)).reverse (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h6
        have h7 := app_copy7 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode (g u)) (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.length_reverse, ← bitEncode_append] at h7
        have hupd_eq : ∀ {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k)),
            (fun k' : K => if h : k' = k then cast (by rw [h]) l else []) =
            Function.update (fun _ => []) k l := by
          intro K _ Γ k l; funext k'; by_cases h : k' = k
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have hsim1' : (flip bind (TM2.step m))^[s1]
            (some ⟨some (.inr (.inl c1.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₀ (List.map eIn₁.invFun (bitEncode u))) (fun _ => [])⟩) =
            some ⟨some (.inl 2), (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₁ (List.map eOut₁.invFun (bitEncode (f u)))) (fun _ => [])⟩ := by
          simpa [mapAppLbl1, initList, haltList, hupd_eq] using hsim1
        have hsim2' : (flip bind (TM2.step m))^[s2]
            (some ⟨some (.inr (.inr c2.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₀ (List.map eIn₂.invFun (bitEncode u)))⟩) =
            some ⟨some (.inl 5), (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₁ (List.map eOut₂.invFun (bitEncode (g u))))⟩ := by
          simpa [mapAppLbl2, initList, haltList, hupd_eq] using hsim2
        have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
          step_iter_add' _ _ _ _ _ _ h1 <|
          step_iter_add' _ _ _ _ _ _ hsim1' <|
          step_iter_add' _ _ _ _ _ _ h2 <|
          step_iter_add' _ _ _ _ _ _ h3 <|
          step_iter_add' _ _ _ _ _ _ h4 <|
          step_iter_add' _ _ _ _ _ _ hsim2' <|
          step_iter_add' _ _ _ _ _ _ h5 <|
          step_iter_add' _ _ _ _ _ _ h6 h7
        have hinit : initList tm (bitEncode u) =
            ⟨some (.inl 0), (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold initList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hhalt : haltList tm (bitEncode (f u ++ g u)) =
            ⟨none, (none, c1.tm.initialState, c2.tm.initialState),
              mkAppStk (bitEncode (f u ++ g u)) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 +
          ((bitEncode (f u)).length + 1 + ((bitEncode u).length + 1 + ((bitEncode u).length + 1 +
          (s2 + ((bitEncode (g u)).length + 1 + ((bitEncode (g u)).length + 1 +
          ((bitEncode (f u)).length + 1)))))))))
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
              some (haltList tm (bitEncode (f u ++ g u))) := by
            rw [hinit, hhalt]; exact h_all
          have h' : (flip bind tm.step)^[N]
              (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList tm)
                (some (List.map (Equiv.refl Bool).invFun (bitEncode (f u ++ g u)))) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
          have hs2_le' : s2 ≤ c2.time.eval (bitEncode u).length := hs2_le
          simp only [N, totalPoly, t1Poly, t2Poly, C1, C2,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
            Polynomial.eval_X, bitEncode] at *
          nlinarith
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_Append

/- ==================== r13_h1_ite_list.lean ==================== -/


/-
`isPolyTime_ite_list_nil`: given `g : List Bool → Bool` and `f : List Bool → List Bool`
in `IsPolyTime`, `fun u => if g u then f u else []` is in `IsPolyTime`.
Used to complete `lift_delimit_append`.
-/

namespace R13_H1_IteList

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

private def pushBound {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushBound q
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma length_stepAux_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + pushBound s := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self] at h
      have ht : (S k₀).tail.length ≤ (S k₀).length := by cases S k₀ <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · simp only [cond_false]; exact le_trans (ih₂ v S) (by omega)
    · simp only [cond_true]; exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [TM2.stepAux, pushBound]
  | halt => simp [TM2.stepAux, pushBound]

private noncomputable def maxPush (tm : FinTM2) : ℕ :=
  let := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

private lemma pushBound_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ maxPush tm := by
  let := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)

private lemma length_iter_le (tm : FinTM2) (k₀ : tm.K) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ) (t : ℕ)
    (ht : (flip bind (TM2.step tm.m))^[t] (some cfg) = some cfg') :
    (cfg'.stk k₀).length ≤ (cfg.stk k₀).length + maxPush tm * t := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; simp
  | succ t ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at ht
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step tm.m))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step tm.m) (some ⟨none, v, S⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h1 := ih (TM2.stepAux (tm.m l) v S) ht
      have h2 := le_trans (length_stepAux_le (tm.m l) v S k₀)
        (Nat.add_le_add_left (pushBound_le_maxPush tm l) _)
      rw [Nat.mul_succ]; dsimp only at *; omega

abbrev ILK (K₁ K₂ : Type) := Fin 3 ⊕ K₁ ⊕ K₂
abbrev ILΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : ILK K₁ K₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

abbrev ILΛ (Λ₁ Λ₂ : Type) := Fin 8 ⊕ Λ₁ ⊕ Λ₂
abbrev ILσ (σ₁ σ₂ : Type) := Option Bool × σ₁ × σ₂

def mkILStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k, List (ILΓ Γ₁ Γ₂ k)
  | .inl 0 => io
  | .inl 1 => save
  | .inl 2 => rev
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

def mapILLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (ILΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inl l))

def mapILLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (ILΛ Λ₁ Λ₂)
  | none => some (.inl 5)
  | some l => some (.inr (.inr l))

def liftILStmt1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (ILΓ Γ₁ Γ₂) (ILΛ Λ₁ Λ₂) (ILσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftILStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftILStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftILStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftILStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftILStmt1 q₁) (liftILStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl 2)

def liftILStmt2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (ILΓ Γ₁ Γ₂) (ILΛ Λ₁ Λ₂) (ILσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftILStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftILStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftILStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftILStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftILStmt2 q₁) (liftILStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl 5)

lemma liftILStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftILStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkILStk io save rev s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapILLbl1 c.l, (b, c.var, v₂), mkILStk io save rev c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftILStmt1, TM2.stepAux]
    have hupd : Function.update (mkILStk io save rev s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkILStk io save rev s₁ s₂ (.inr (.inl k))) =
        mkILStk io save rev (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkILStk, *]
        | inr _ => simp [Function.update, mkILStk]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftILStmt1, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftILStmt1, TM2.stepAux]
    have hupd : Function.update (mkILStk io save rev s₁ s₂) (.inr (.inl k))
        (mkILStk io save rev s₁ s₂ (.inr (.inl k))).tail =
        mkILStk io save rev (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkILStk, *]
        | inr _ => simp [Function.update, mkILStk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftILStmt1, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftILStmt1, TM2.stepAux]; cases f v₁ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftILStmt1, TM2.stepAux, mapILLbl1]
  | halt => simp [liftILStmt1, TM2.stepAux, mapILLbl1]

lemma liftILStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftILStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkILStk io save rev s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapILLbl2 c.l, (b, v₁, c.var), mkILStk io save rev s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftILStmt2, TM2.stepAux]
    have hupd : Function.update (mkILStk io save rev s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkILStk io save rev s₁ s₂ (.inr (.inr k))) =
        mkILStk io save rev s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkILStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkILStk, *]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftILStmt2, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftILStmt2, TM2.stepAux]
    have hupd : Function.update (mkILStk io save rev s₁ s₂) (.inr (.inr k))
        (mkILStk io save rev s₁ s₂ (.inr (.inr k))).tail =
        mkILStk io save rev s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkILStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkILStk, *]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftILStmt2, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftILStmt2, TM2.stepAux]; cases f v₂ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftILStmt2, TM2.stepAux, mapILLbl2]
  | halt => simp [liftILStmt2, TM2.stepAux, mapILLbl2]

def ilM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool) :
    ILΛ Λ₁ Λ₂ → TM2.Stmt (ILΓ Γ₁ Γ₂) (ILΛ Λ₁ Λ₂) (ILσ σ₁ σ₂)
  | .inl 0 =>
    .pop (.inl 0) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 0))
      (.goto fun _ => .inl 1)
  | .inl 1 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inl k₁₀)) (fun v => eIn₁.invFun (v.1.getD false)) <|
       .push (.inl 1) (fun v => v.1.getD false) <|
       .goto fun _ => .inl 1)
      (.goto fun _ => .inr (.inl main₁))
  | .inl 2 =>
    .pop (.inr (.inl k₁₁)) (fun v o => (o.map eOut₁.toFun, init₁, v.2.2)) <|
    .branch (fun v => v.1.getD false)
      (.goto fun _ => .inl 3)
      (.goto fun _ => .inl 7)
  | .inl 3 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 3))
      (.goto fun _ => .inl 4)
  | .inl 4 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inr k₂₀)) (fun v => eIn₂.invFun (v.1.getD false)) (.goto fun _ => .inl 4))
      (.goto fun _ => .inr (.inr main₂))
  | .inl 5 =>
    .pop (.inr (.inr k₂₁)) (fun v o => (o.map eOut₂.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 5))
      (.goto fun _ => .inl 6)
  | .inl 6 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 0) (fun v => v.1.getD false) (.goto fun _ => .inl 6))
      (.load (fun _ => (none, init₁, init₂)) .halt)
  | .inl 7 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.goto fun _ => .inl 7)
      (.load (fun _ => (none, init₁, init₂)) .halt)
  | .inr (.inl l) => liftILStmt1 (m₁ l)
  | .inr (.inr l) => liftILStmt2 (m₂ l)

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

section ILPhases
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
variable (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
variable (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
variable (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)

private abbrev IM :=
  ilM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂

private lemma il_sim1 (b : Option Bool) (v₂ : σ₂) (io save rev : List Bool)
    (s₂ : ∀ k, List (Γ₂ k)) (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapILLbl1 cfg.l, (b, cfg.var, v₂), mkILStk io save rev cfg.stk s₂⟩) =
    some ⟨mapILLbl1 cfg'.l, (b, cfg'.var, v₂), mkILStk io save rev cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₁))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₁) (some ⟨none, v₁, s₁⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h2 : flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkILStk io save rev s₁ s₂⟩) =
          some ⟨mapILLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkILStk io save rev (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftILStmt1 (m₁ l)) (b, v₁, v₂) (mkILStk io save rev s₁ s₂)) = _
        rw [liftILStmt1_stepAux]
      rw [show flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) = some (TM2.stepAux (m₁ l) v₁ s₁) from rfl] at ht
      rw [show mapILLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma il_sim2 (b : Option Bool) (v₁ : σ₁) (io save rev : List Bool)
    (s₁ : ∀ k, List (Γ₁ k)) (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapILLbl2 cfg.l, (b, v₁, cfg.var), mkILStk io save rev s₁ cfg.stk⟩) =
    some ⟨mapILLbl2 cfg'.l, (b, v₁, cfg'.var), mkILStk io save rev s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₂))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₂) (some ⟨none, v₂, s₂⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h2 : flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkILStk io save rev s₁ s₂⟩) =
          some ⟨mapILLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkILStk io save rev s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftILStmt2 (m₂ l)) (b, v₁, v₂) (mkILStk io save rev s₁ s₂)) = _
        rw [liftILStmt2_stepAux]
      rw [show flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) = some (TM2.stepAux (m₂ l) v₂ s₂) from rfl] at ht
      rw [show mapILLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

private lemma il_copy0 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[io.length + 1]
      (some ⟨some (.inl 0), (b, v₁, v₂), mkILStk io save rev s₁ s₂⟩) =
    some ⟨some (.inl 1), (none, v₁, v₂), mkILStk [] save (io.reverse ++ rev) s₁ s₂⟩ := by
  induction io generalizing b rev with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
      (b, v₁, v₂) (mkILStk [] save rev s₁ s₂)) = _
    have hstk : Function.update (mkILStk [] save rev s₁ s₂) (.inl 0)
        (mkILStk [] save rev s₁ s₂ (.inl 0)).tail = mkILStk [] save rev s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkILStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 0), (b, v₁, v₂), mkILStk (a :: as) save rev s₁ s₂⟩) =
        some ⟨some (.inl 0), (some a, v₁, v₂), mkILStk as save (a :: rev) s₁ s₂⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
        (b, v₁, v₂) (mkILStk (a :: as) save rev s₁ s₂)) = _
      have h0 : Function.update (mkILStk (a :: as) save rev s₁ s₂) (.inl 0)
          (mkILStk (a :: as) save rev s₁ s₂ (.inl 0)).tail = mkILStk as save rev s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkILStk as save rev s₁ s₂) (.inl 2) (a :: rev) =
          mkILStk as save (a :: rev) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h0]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk as save rev s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma il_copy1 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 1), (b, v₁, v₂), mkILStk [] save rev s₁ s₂⟩) =
    some ⟨some (.inr (.inl main₁)), (none, v₁, v₂),
      mkILStk [] (rev.reverse ++ save) []
        (Function.update s₁ k₁₀ (rev.reverse.map eIn₁.invFun ++ s₁ k₁₀)) s₂⟩ := by
  induction rev generalizing b save s₁ with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
      (b, v₁, v₂) (mkILStk [] save [] s₁ s₂)) = _
    have hstk : Function.update (mkILStk [] save [] s₁ s₂) (.inl 2)
        (mkILStk [] save [] s₁ s₂ (.inl 2)).tail = mkILStk [] save [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkILStk [] save [] s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 1), (b, v₁, v₂), mkILStk [] save (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 1), (some a, v₁, v₂),
          mkILStk [] (a :: save) as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
        (b, v₁, v₂) (mkILStk [] save (a :: as) s₁ s₂)) = _
      have h2 : Function.update (mkILStk [] save (a :: as) s₁ s₂) (.inl 2)
          (mkILStk [] save (a :: as) s₁ s₂ (.inl 2)).tail = mkILStk [] save as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkILStk [] save as s₁ s₂) (.inr (.inl k₁₀)) (eIn₁.invFun a :: s₁ k₁₀) =
          mkILStk [] save as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₀ <;> (try subst h) <;> simp [Function.update, mkILStk, *]
          | inr _ => simp [Function.update, mkILStk]
      have h1 : Function.update (mkILStk [] save as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂)
          (.inl 1) (a :: save) =
          mkILStk [] (a :: save) as (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk [] save as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) (some a, v₁, v₂) stk)) ?_
      change Function.update (Function.update (mkILStk [] save as s₁ s₂) (.inr (.inl k₁₀))
        (eIn₁.invFun a :: s₁ k₁₀)) (.inl 1) (a :: save) = _
      rw [hk, h1]
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (a :: save) (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀))

private lemma il_copy3 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 3), (b, v₁, v₂), mkILStk [] save rev s₁ s₂⟩) =
    some ⟨some (.inl 4), (none, v₁, v₂), mkILStk [] [] (save.reverse ++ rev) s₁ s₂⟩ := by
  induction save generalizing b rev with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
      (b, v₁, v₂) (mkILStk [] [] rev s₁ s₂)) = _
    have hstk : Function.update (mkILStk [] [] rev s₁ s₂) (.inl 1)
        (mkILStk [] [] rev s₁ s₂ (.inl 1)).tail = mkILStk [] [] rev s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkILStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 3), (b, v₁, v₂), mkILStk [] (a :: as) rev s₁ s₂⟩) =
        some ⟨some (.inl 3), (some a, v₁, v₂), mkILStk [] as (a :: rev) s₁ s₂⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
        (b, v₁, v₂) (mkILStk [] (a :: as) rev s₁ s₂)) = _
      have h1 : Function.update (mkILStk [] (a :: as) rev s₁ s₂) (.inl 1)
          (mkILStk [] (a :: as) rev s₁ s₂ (.inl 1)).tail = mkILStk [] as rev s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkILStk [] as rev s₁ s₂) (.inl 2) (a :: rev) =
          mkILStk [] as (a :: rev) s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk [] as rev s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 3)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma il_copy4 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 4), (b, v₁, v₂), mkILStk [] [] rev s₁ s₂⟩) =
    some ⟨some (.inr (.inr main₂)), (none, v₁, v₂),
      mkILStk [] [] [] s₁ (Function.update s₂ k₂₀ (rev.reverse.map eIn₂.invFun ++ s₂ k₂₀))⟩ := by
  induction rev generalizing b s₂ with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
      (b, v₁, v₂) (mkILStk [] [] [] s₁ s₂)) = _
    have hstk : Function.update (mkILStk [] [] [] s₁ s₂) (.inl 2)
        (mkILStk [] [] [] s₁ s₂ (.inl 2)).tail = mkILStk [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkILStk [] [] [] s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 4), (b, v₁, v₂), mkILStk [] [] (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 4), (some a, v₁, v₂),
          mkILStk [] [] as s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
        (b, v₁, v₂) (mkILStk [] [] (a :: as) s₁ s₂)) = _
      have h2 : Function.update (mkILStk [] [] (a :: as) s₁ s₂) (.inl 2)
          (mkILStk [] [] (a :: as) s₁ s₂ (.inl 2)).tail = mkILStk [] [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkILStk [] [] as s₁ s₂) (.inr (.inr k₂₀)) (eIn₂.invFun a :: s₂ k₂₀) =
          mkILStk [] [] as s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀)) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkILStk]
          | inr k' => by_cases h : k' = k₂₀ <;> (try subst h) <;> simp [Function.update, mkILStk, *]
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk [] [] as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 4)) (some a, v₁, v₂) stk)) hk
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))

private lemma il_copy5 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₂ k₂₁)) (rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 5), (b, v₁, v₂), mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ l)⟩) =
    some ⟨some (.inl 6), (none, v₁, v₂),
      mkILStk [] [] ((l.map eOut₂.toFun).reverse ++ rev) s₁ (Function.update s₂ k₂₁ [])⟩ := by
  induction l generalizing b rev with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
      (b, v₁, v₂) (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ []))) = _
    have hstk : Function.update (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ [])) (.inr (.inr k₂₁))
        (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ []) (.inr (.inr k₂₁))).tail =
        mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ []) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkILStk]
        | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkILStk, *]
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkILStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
      (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ []))) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 5), (b, v₁, v₂), mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ (a :: as))⟩) =
        some ⟨some (.inl 5), (some (eOut₂.toFun a), v₁, v₂),
          mkILStk [] [] (eOut₂.toFun a :: rev) s₁ (Function.update s₂ k₂₁ as)⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
        (b, v₁, v₂) (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ (a :: as)))) = _
      have hk : Function.update (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ (a :: as))) (.inr (.inr k₂₁))
          (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ (a :: as)) (.inr (.inr k₂₁))).tail =
          mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkILStk]
          | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkILStk, *]
      have h2 : Function.update (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ as))
          (.inl 2) (eOut₂.toFun a :: rev) =
          mkILStk [] [] (eOut₂.toFun a :: rev) s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkILStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
        (mkILStk [] [] rev s₁ (Function.update s₂ k₂₁ as))) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 5)) (some (eOut₂.toFun a), v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₂.toFun a)) (eOut₂.toFun a :: rev)

private lemma il_copy6 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 6), (b, v₁, v₂), mkILStk io [] rev s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkILStk (rev.reverse ++ io) [] [] s₁ s₂⟩ := by
  induction rev generalizing b io with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
      (b, v₁, v₂) (mkILStk io [] [] s₁ s₂)) = _
    have hstk : Function.update (mkILStk io [] [] s₁ s₂) (.inl 2)
        (mkILStk io [] [] s₁ s₂ (.inl 2)).tail = mkILStk io [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkILStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 6), (b, v₁, v₂), mkILStk io [] (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 6), (some a, v₁, v₂), mkILStk (a :: io) [] as s₁ s₂⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
        (b, v₁, v₂) (mkILStk io [] (a :: as) s₁ s₂)) = _
      have h2 : Function.update (mkILStk io [] (a :: as) s₁ s₂) (.inl 2)
          (mkILStk io [] (a :: as) s₁ s₂ (.inl 2)).tail = mkILStk io [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h0 : Function.update (mkILStk io [] as s₁ s₂) (.inl 0) (a :: io) =
          mkILStk (a :: io) [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk io [] as s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 6)) (some a, v₁, v₂) stk)) h0
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: io)

private lemma il_clear7 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 7), (b, v₁, v₂), mkILStk [] save [] s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkILStk [] [] [] s₁ s₂⟩ := by
  induction save generalizing b with
  | nil =>
    change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
      (b, v₁, v₂) (mkILStk [] [] [] s₁ s₂)) = _
    have hstk : Function.update (mkILStk [] [] [] s₁ s₂) (.inl 1)
        (mkILStk [] [] [] s₁ s₂ (.inl 1)).tail = mkILStk [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkILStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 7), (b, v₁, v₂), mkILStk [] (a :: as) [] s₁ s₂⟩) =
        some ⟨some (.inl 7), (some a, v₁, v₂), mkILStk [] as [] s₁ s₂⟩ := by
      change some (TM2.stepAux (IM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
        (b, v₁, v₂) (mkILStk [] (a :: as) [] s₁ s₂)) = _
      have h1 : Function.update (mkILStk [] (a :: as) [] s₁ s₂) (.inl 1)
          (mkILStk [] (a :: as) [] s₁ s₂ (.inl 1)).tail = mkILStk [] as [] s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [IM, ilM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkILStk [] as [] s₁ s₂)) = _
      simp [TM2.stepAux]
    rw [hstep]; exact ih (some a)

end ILPhases

theorem isPolyTime_ite_list_nil {g : List Bool → Bool} {f : List Bool → List Bool}
    (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun u => if g u then f u else []) := by
  rcases hg with ⟨c1⟩
  rcases hf with ⟨c2⟩
  let := c1.tm.kFin; let := c2.tm.kFin
  let := c1.tm.ΛFin; let := c2.tm.ΛFin
  let := c1.tm.σFin; let := c2.tm.σFin
  let := c1.tm.Γk₀Fin; let := c2.tm.Γk₀Fin
  let eIn₁ : c1.tm.Γ c1.tm.k₀ ≃ Bool := c1.inputAlphabet
  let eOut₁ : c1.tm.Γ c1.tm.k₁ ≃ Bool := c1.outputAlphabet
  let eIn₂ : c2.tm.Γ c2.tm.k₀ ≃ Bool := c2.inputAlphabet
  let eOut₂ : c2.tm.Γ c2.tm.k₁ ≃ Bool := c2.outputAlphabet
  let m := IM c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
    c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
  let tm : FinTM2 := {
    K := ILK c1.tm.K c2.tm.K
    k₀ := .inl 0
    k₁ := .inl 0
    Γ := ILΓ c1.tm.Γ c2.tm.Γ
    Λ := ILΛ c1.tm.Λ c2.tm.Λ
    main := .inl 0
    σ := ILσ c1.tm.σ c2.tm.σ
    initialState := (none, c1.tm.initialState, c2.tm.initialState)
    m := m }
  let C2 := maxPush c2.tm
  let totalPoly : Polynomial ℕ :=
    c1.time + c2.time + Polynomial.C (2 * C2) * c2.time + 6 * Polynomial.X + 7
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind tm.step)^[steps]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList tm)
              (some (List.map (Equiv.refl Bool).invFun (bitEncode (if g u then f u else [])))) ∧
          steps ≤ totalPoly.eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨⟨s1, hs1⟩, hs1_le⟩ := c1.outputsFun u
        have h0 := il_copy0 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h0
        have h1 := il_copy1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState [] (bitEncode u).reverse (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
        have hsim1 := il_sim1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c2.tm.initialState [] (bitEncode u) [] (fun _ => [])
          (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
          (haltList c1.tm [eOut₁.invFun (g u)]) s1 hs1
        have hupd_eq : ∀ {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k)),
            (fun k' : K => if h : k' = k then cast (by rw [h]) l else []) =
            Function.update (fun _ => []) k l := by
          intro K _ Γ k l; funext k'; by_cases h : k' = k
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have hsim1' : (flip bind (TM2.step m))^[s1]
            (some ⟨some (.inr (.inl c1.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkILStk [] (bitEncode u) []
                (Function.update (fun _ => []) c1.tm.k₀ (List.map eIn₁.invFun (bitEncode u))) (fun _ => [])⟩) =
            some ⟨some (.inl 2), (none, c1.tm.initialState, c2.tm.initialState),
              mkILStk [] (bitEncode u) []
                (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (g u)]) (fun _ => [])⟩ := by
          simpa [mapILLbl1, initList, haltList, hupd_eq] using hsim1
        have hpop1 : (flip bind (TM2.step m))^[1]
            (some ⟨some (.inl 2), (none, c1.tm.initialState, c2.tm.initialState),
              mkILStk [] (bitEncode u) []
                (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (g u)]) (fun _ => [])⟩) =
            some ⟨some (if g u then .inl 3 else .inl 7), (some (g u), c1.tm.initialState, c2.tm.initialState),
              mkILStk [] (bitEncode u) [] (fun _ => []) (fun _ => [])⟩ := by
          change some (TM2.stepAux (m (.inl 2)) (none, c1.tm.initialState, c2.tm.initialState) _) = _
          dsimp only [m, IM, ilM]
          have hstk : Function.update (mkILStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] (bitEncode u) []
              (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (g u)]) (fun _ => []))
              (.inr (.inl c1.tm.k₁))
              (mkILStk (Γ₁ := c1.tm.Γ) (Γ₂ := c2.tm.Γ) [] (bitEncode u) []
                (Function.update (fun _ => []) c1.tm.k₁ [eOut₁.invFun (g u)]) (fun _ => [])
                (.inr (.inl c1.tm.k₁))).tail =
              mkILStk [] (bitEncode u) [] (fun _ => []) (fun _ => []) := by
            funext j; cases j with
            | inl i => fin_cases i <;> rfl
            | inr j => cases j with
              | inl k' => by_cases h : k' = c1.tm.k₁ <;> (try subst h) <;> simp [Function.update, mkILStk, *]
              | inr _ => simp [Function.update, mkILStk]
          rw [TM2.stepAux.eq_3, hstk]
          cases hg' : g u <;> simp [TM2.stepAux, mkILStk, eOut₁.apply_symm_apply]
        have hinit : initList tm (bitEncode u) =
            ⟨some (.inl 0), (none, c1.tm.initialState, c2.tm.initialState),
              mkILStk (bitEncode u) [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold initList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        have hmap_rt : ∀ {α : Type} (e : α ≃ Bool) (l : List Bool),
            l.map (fun x => e.toFun (e.invFun x)) = l := by
          intro α e l; induction l with | nil => rfl | cons _ _ _ => simp [e.apply_symm_apply]
        cases hgu : g u with
        | false =>
          simp only [hgu, Bool.false_eq_true, ↓reduceIte] at hpop1 hsim1' ⊢
          have hcl := il_clear7 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            (some false) c1.tm.initialState c2.tm.initialState (bitEncode u) (fun _ => []) (fun _ => [])
          have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
            step_iter_add' _ _ _ _ _ _ h1 <|
            step_iter_add' _ _ _ _ _ _ hsim1' <|
            step_iter_add' _ _ _ _ _ _ hpop1 hcl
          have hhalt : haltList tm (bitEncode ([] : List Bool)) =
              ⟨none, (none, c1.tm.initialState, c2.tm.initialState),
                mkILStk [] [] [] (fun _ => []) (fun _ => [])⟩ := by
            unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
            | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
          let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 + (1 + ((bitEncode u).length + 1))))
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
                some (haltList tm (bitEncode ([] : List Bool))) := by
              rw [hinit, hhalt]; exact h_all
            have h' : (flip bind tm.step)^[N]
                (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList tm)
                  (some (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool)))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
            simp only [N, totalPoly, C2,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
              Polynomial.eval_X, bitEncode] at *
            nlinarith
        | true =>
          simp only [hgu, ↓reduceIte] at hpop1 hsim1' ⊢
          obtain ⟨⟨s2, hs2⟩, hs2_le⟩ := c2.outputsFun u
          have hlen_mpr : ∀ {α β : Type} (h : α = β) (l : List β),
              ((congrArg List h).mpr l).length = l.length := by
            rintro _ _ rfl _; rfl
          have hlen_f : (bitEncode (f u)).length ≤ (bitEncode u).length + C2 * s2 := by
            have hb := length_iter_le c2.tm c2.tm.k₁
              (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
              (haltList c2.tm (List.map eOut₂.invFun (bitEncode (f u)))) s2 hs2
            have hinit_le : ((initList c2.tm (List.map eIn₂.invFun (bitEncode u))).stk c2.tm.k₁).length ≤
                (bitEncode u).length := by
              unfold initList; dsimp only
              by_cases hk : c2.tm.k₁ = c2.tm.k₀
              · rw [dif_pos hk, hlen_mpr (congrArg c2.tm.Γ hk)]; simp
              · rw [dif_neg hk]; simp
            have hhalt_eq : ((haltList c2.tm (List.map eOut₂.invFun (bitEncode (f u)))).stk c2.tm.k₁).length =
                (bitEncode (f u)).length := by
              unfold haltList; dsimp only; simp
            rw [hhalt_eq] at hb
            exact le_trans hb (Nat.add_le_add_right hinit_le _)
          have h3 := il_copy3 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            (some true) c1.tm.initialState c2.tm.initialState (bitEncode u) [] (fun _ => []) (fun _ => [])
          simp only [List.append_nil] at h3
          have h4 := il_copy4 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            none c1.tm.initialState c2.tm.initialState (bitEncode u).reverse (fun _ => []) (fun _ => [])
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
          have hsim2 := il_sim2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            none c1.tm.initialState [] [] [] (fun _ => [])
            (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
            (haltList c2.tm (List.map eOut₂.invFun (bitEncode (f u)))) s2 hs2
          have hsim2' : (flip bind (TM2.step m))^[s2]
              (some ⟨some (.inr (.inr c2.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
                mkILStk [] [] [] (fun _ => [])
                  (Function.update (fun _ => []) c2.tm.k₀ (List.map eIn₂.invFun (bitEncode u)))⟩) =
              some ⟨some (.inl 5), (none, c1.tm.initialState, c2.tm.initialState),
                mkILStk [] [] [] (fun _ => [])
                  (Function.update (fun _ => []) c2.tm.k₁ (List.map eOut₂.invFun (bitEncode (f u))))⟩ := by
            simpa [mapILLbl2, initList, haltList, hupd_eq] using hsim2
          have h5 := il_copy5 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            none c1.tm.initialState c2.tm.initialState (List.map eOut₂.invFun (bitEncode (f u)))
            [] (fun _ => []) (fun _ => [])
          simp only [List.append_nil, List.length_map, List.map_map,
            Function.comp_def, hmap_rt, Function.update_eq_self] at h5
          have h6 := il_copy6 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
            c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
            none c1.tm.initialState c2.tm.initialState [] (bitEncode (f u)).reverse (fun _ => []) (fun _ => [])
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h6
          have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
            step_iter_add' _ _ _ _ _ _ h1 <|
            step_iter_add' _ _ _ _ _ _ hsim1' <|
            step_iter_add' _ _ _ _ _ _ hpop1 <|
            step_iter_add' _ _ _ _ _ _ h3 <|
            step_iter_add' _ _ _ _ _ _ h4 <|
            step_iter_add' _ _ _ _ _ _ hsim2' <|
            step_iter_add' _ _ _ _ _ _ h5 h6
          have hhalt : haltList tm (bitEncode (f u)) =
              ⟨none, (none, c1.tm.initialState, c2.tm.initialState),
                mkILStk (bitEncode (f u)) [] [] (fun _ => []) (fun _ => [])⟩ := by
            unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
            | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
          let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 + (1 +
            ((bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s2 +
            ((bitEncode (f u)).length + 1 + ((bitEncode (f u)).length + 1))))))))
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
                some (haltList tm (bitEncode (f u))) := by
              rw [hinit, hhalt]; exact h_all
            have h' : (flip bind tm.step)^[N]
                (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
                Option.map (haltList tm)
                  (some (List.map (Equiv.refl Bool).invFun (bitEncode (f u)))) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
            have hs2_le' : s2 ≤ c2.time.eval (bitEncode u).length := hs2_le
            simp only [N, totalPoly, C2,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
              Polynomial.eval_X, bitEncode] at *
            nlinarith
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_IteList

/- ==================== r13_h2_cnf_tm.lean ==================== -/


/-
Lower `lookupUnary` (and the `delimit` unpacker) directly to a clean `FinTM2` on raw `List Bool`
stacks, proving `isPolyTime_lookup_pair`:
  `IsPolyTime (fun v : List Bool => match undelimit v with | none => false | some (vs, assign) => lookupUnary vs assign)`
as the core subroutine of the polynomial-time unary CNF evaluator `evalCNF_unary`.
-/

namespace R13_H2_CNF_TM

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

def lookupUnary (vars assign : List Bool) : Bool :=
  List.rec (motive := fun _ => List Bool → Bool)
    (fun bs => bs.headD false)
    (fun _ _ prev bs => match bs with
      | [] => false
      | _ :: rest => prev rest)
    vars assign

lemma lookupUnary_eq_getD (vs assign : List Bool) :
    lookupUnary vs assign = assign.getD vs.length false := by
  induction vs generalizing assign with
  | nil => cases assign <;> simp [lookupUnary]
  | cons _ vs ih =>
    cases assign with
    | nil => simp [lookupUnary]
    | cons _ bs => exact ih bs

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

/- ### Phase state machine: decode `bitEncode v` and split `undelimit v = some (vs, assign)` -/

inductive DecPhase | expectHead | expectBit | drainTrue | drainFalse
  deriving DecidableEq

instance : Fintype DecPhase :=
  ⟨⟨[DecPhase.expectHead, DecPhase.expectBit, DecPhase.drainTrue, DecPhase.drainFalse], by decide⟩,
    fun x => by cases x <;> decide⟩

inductive DecTok | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype DecTok :=
  ⟨⟨[DecTok.s0, DecTok.s1, DecTok.s2], by decide⟩, fun x => by cases x <;> decide⟩

/-- Which raw stack to push a decoded bit onto during the initial `undelimit` scan. -/
inductive PushDst | none | toVs | toAssign
  deriving DecidableEq

instance : Fintype PushDst :=
  ⟨⟨[PushDst.none, PushDst.toVs, PushDst.toAssign], by decide⟩, fun x => by cases x <;> decide⟩

abbrev decCore := DecPhase × DecTok × Bool

/-- Decodes `bitEncode v` one bit at a time, routing payload bits of `vs` to stack 1 (reversed)
and raw bits of `assign` to stack 2 (reversed). -/
def decStepBit (st : decCore) (b : Bool) : decCore × PushDst × Bool :=
  match st with
  | (.expectHead, .s0, _) =>
    (if b then (.expectHead, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.expectHead, .s1, _) => ((.expectHead, .s2, b), .none, false)
  | (.expectHead, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else if val then ((.expectBit, .s0, false), .none, false)
    else ((.drainTrue, .s0, false), .none, false)
  | (.expectBit, .s0, _) =>
    (if b then (.expectBit, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.expectBit, .s1, _) => ((.expectBit, .s2, b), .none, false)
  | (.expectBit, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else ((.expectHead, .s0, false), .toVs, val)
  | (.drainTrue, .s0, _) =>
    (if b then (.drainTrue, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.drainTrue, .s1, _) => ((.drainTrue, .s2, b), .none, false)
  | (.drainTrue, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else ((.drainTrue, .s0, false), .toAssign, val)
  | (.drainFalse, _, _) => ((.drainFalse, .s0, false), .none, false)

def decFold (st : decCore) (vs assign : List Bool) : List Bool → decCore × List Bool × List Bool
  | [] => (st, vs, assign)
  | b :: bs =>
    let (st', dst, x) := decStepBit st b
    match dst with
    | .none => decFold st' vs assign bs
    | .toVs => decFold st' (x :: vs) assign bs
    | .toAssign => decFold st' vs (x :: assign) bs

private lemma decFold_drainTrue (vs assign w : List Bool) :
    (decFold (.drainTrue, .s0, false) vs assign (bitEncode w)).1.1 = .drainTrue ∧
    (decFold (.drainTrue, .s0, false) vs assign (bitEncode w)).2.1 = vs ∧
    (decFold (.drainTrue, .s0, false) vs assign (bitEncode w)).2.2 = w.reverse ++ assign := by
  induction w generalizing assign with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih =>
    simpa [bitEncode_list_bool_cons, decFold, decStepBit, List.reverse_cons] using ih (b :: assign)

private lemma decFold_expectHead (u vs assign : List Bool) :
    match undelimit u with
    | none => (decFold (.expectHead, .s0, false) vs assign (bitEncode u)).1.1 ≠ .drainTrue
    | some (x, w) =>
      (decFold (.expectHead, .s0, false) vs assign (bitEncode u)).1.1 = .drainTrue ∧
      (decFold (.expectHead, .s0, false) vs assign (bitEncode u)).2.1 = x.reverse ++ vs ∧
      (decFold (.expectHead, .s0, false) vs assign (bitEncode u)).2.2 = w.reverse ++ assign := by
  induction u using List.twoStepInduction generalizing vs assign with
  | nil => simp [undelimit, bitEncode_list_bool_nil, decFold]
  | singleton a =>
    cases a <;> simp [undelimit, bitEncode_list_bool_cons, bitEncode_list_bool_nil, decFold, decStepBit]
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      simpa [undelimit, bitEncode_list_bool_cons, decFold, decStepBit] using
        decFold_drainTrue vs assign (b :: rest)
    | true =>
      have h := ih (b :: vs) assign
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        rw [hu] at h
        simpa [decFold, decStepBit, bitEncode_list_bool_cons] using h
      | some p =>
        rw [hu] at h
        simpa [decFold, decStepBit, bitEncode_list_bool_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append] using h

private lemma decFold_lens_le (st : decCore) (vs assign xs : List Bool) :
    (decFold st vs assign xs).2.1.length ≤ vs.length + xs.length ∧
    (decFold st vs assign xs).2.2.length ≤ assign.length + xs.length := by
  induction xs generalizing st vs assign with
  | nil => simp [decFold]
  | cons b bs ih =>
    simp only [decFold]
    rcases decStepBit st b with ⟨st', dst, x⟩
    cases dst with
    | none =>
      have ⟨h1, h2⟩ := ih st' vs assign
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩
    | toVs =>
      have ⟨h1, h2⟩ := ih st' (x :: vs) assign
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩
    | toAssign =>
      have ⟨h1, h2⟩ := ih st' vs (x :: assign)
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩

/- ### `FinTM2` for `isPolyTime_lookup_pair` (4 stacks: `0`=io, `1`=vsRev, `2`=assignRev, `3`=assignFwd) -/

inductive LkpLbl | scan | revVs | revAssign | cmp | clearFalse | clearTrue | emit
  deriving DecidableEq

instance : Fintype LkpLbl :=
  ⟨⟨[LkpLbl.scan, LkpLbl.revVs, LkpLbl.revAssign, LkpLbl.cmp,
     LkpLbl.clearFalse, LkpLbl.clearTrue, LkpLbl.emit], by decide⟩,
    fun x => by cases x <;> decide⟩

abbrev lkpState := DecPhase × DecTok × Bool × Bool × PushDst × Bool

def lkpMkStk (io s1 s2 s3 : List Bool) : Fin 4 → List Bool
  | 0 => io
  | 1 => s1
  | 2 => s2
  | 3 => s3

/-- Labels:
- `scan`: decodes `bitEncode v` on stack 0 into `vsRev` (stack 1) and `assignRev` (stack 2)
- `revVs`: reverses `vsRev` (1) → `io` (0) so `vs` is forward on stack 0
- `revAssign`: reverses `assignRev` (2) → `assignFwd` (3) so `assign` is forward on stack 3
- `cmp`: pops `vs` (0) and `assignFwd` (3) in lockstep; emits `assign.getD vs.length false`
- `clearFalse` / `clearTrue`: clears remaining stacks 0, 1, 2, 3 and pushes `[false]`/`[true]` to 0 -/
def lkpM : LkpLbl → TM2.Stmt (fun _ : Fin 4 => Bool) LkpLbl lkpState
  | .scan =>
    .pop 0 (fun st o =>
      match o with
      | none => (st.1, st.2.1, st.2.2.1, false, .none, false)
      | some b =>
        let (st', dst, x) := decStepBit (st.1, st.2.1, st.2.2.1) b
        (st'.1, st'.2.1, st'.2.2, true, dst, x)) <|
    .branch (fun st => st.2.2.2.1)
      (.branch (fun st => st.2.2.2.2.1 == .toVs)
        (.push 1 (fun st => st.2.2.2.2.2) (.goto fun _ => .scan)) <|
       .branch (fun st => st.2.2.2.2.1 == .toAssign)
        (.push 2 (fun st => st.2.2.2.2.2) (.goto fun _ => .scan)) <|
       .goto fun _ => .scan) <|
    .branch (fun st => st.1 == .drainTrue)
      (.goto fun _ => .revVs)
      (.goto fun _ => .clearFalse)
  | .revVs =>
    .pop 1 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, o.getD false)) <|
    .branch (fun st => st.2.2.2.1)
      (.push 0 (fun st => st.2.2.2.2.2) (.goto fun _ => .revVs))
      (.goto fun _ => .revAssign)
  | .revAssign =>
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, o.getD false)) <|
    .branch (fun st => st.2.2.2.1)
      (.push 3 (fun st => st.2.2.2.2.2) (.goto fun _ => .revAssign))
      (.goto fun _ => .cmp)
  | .cmp =>
    .pop 0 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1)
      (.pop 3 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
       .branch (fun st => st.2.2.2.1)
         (.goto fun _ => .cmp)
         (.goto fun _ => .clearFalse))
      (.pop 3 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, o.getD false)) <|
       .branch (fun st => st.2.2.2.2.2)
         (.goto fun _ => .clearTrue)
         (.goto fun _ => .clearFalse))
  | .clearFalse =>
    .pop 0 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearFalse) <|
    .pop 1 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearFalse) <|
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearFalse) <|
    .pop 3 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearFalse) <|
    .push 0 (fun _ => false) <|
    .load (fun _ => (.expectHead, .s0, false, false, .none, false)) .halt
  | .clearTrue =>
    .pop 0 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearTrue) <|
    .pop 1 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearTrue) <|
    .pop 2 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearTrue) <|
    .pop 3 (fun st o => (st.1, st.2.1, st.2.2.1, o.isSome, .none, false)) <|
    .branch (fun st => st.2.2.2.1) (.goto fun _ => .clearTrue) <|
    .push 0 (fun _ => true) <|
    .load (fun _ => (.expectHead, .s0, false, false, .none, false)) .halt
  | .emit => .halt

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

private lemma lkp_clearFalse (st : lkpState) (s0 s1 s2 s3 : List Bool) :
    (flip bind (TM2.step lkpM))^[s0.length + s1.length + s2.length + s3.length + 1]
      (some ⟨some .clearFalse, st, lkpMkStk s0 s1 s2 s3⟩) =
    some ⟨none, (.expectHead, .s0, false, false, .none, false), lkpMkStk [false] [] [] []⟩ := by
  have hind : ∀ (n : ℕ) (st : lkpState) (s0 s1 s2 s3 : List Bool),
      s0.length + s1.length + s2.length + s3.length = n →
      (flip bind (TM2.step lkpM))^[n + 1]
        (some ⟨some .clearFalse, st, lkpMkStk s0 s1 s2 s3⟩) =
      some ⟨none, (.expectHead, .s0, false, false, .none, false), lkpMkStk [false] [] [] []⟩ := by
    intro n
    induction n with
    | zero =>
      intro st s0 s1 s2 s3 hn
      have h0 : s0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; subst h1; subst h2; subst h3
      change some (TM2.stepAux (lkpM .clearFalse) st (lkpMkStk [] [] [] [])) = _
      have hu : ∀ (i : Fin 4), Function.update (lkpMkStk [] [] [] []) i [] = lkpMkStk [] [] [] [] := by
        intro i; funext j; fin_cases i <;> fin_cases j <;> rfl
      have hpush : Function.update (lkpMkStk [] [] [] []) 0 [false] = lkpMkStk [false] [] [] [] := by
        funext j; fin_cases j <;> rfl
      dsimp only [lkpM]
      simp [TM2.stepAux, lkpMkStk, hu, hpush]
    | succ n ih =>
      intro st s0 s1 s2 s3 hn
      rw [show (n + 1) + 1 = 1 + (n + 1) by omega]
      cases s0 with
      | cons a as =>
        have hstep : (flip bind (TM2.step lkpM))^[1]
            (some ⟨some .clearFalse, st, lkpMkStk (a :: as) s1 s2 s3⟩) =
            some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk as s1 s2 s3⟩ := by
          change some (TM2.stepAux (lkpM .clearFalse) st (lkpMkStk (a :: as) s1 s2 s3)) = _
          have h0 : Function.update (lkpMkStk (a :: as) s1 s2 s3) 0 as = lkpMkStk as s1 s2 s3 := by
            funext j; fin_cases j <;> rfl
          dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0]
        exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ as s1 s2 s3 (by simp only [List.length_cons] at hn ⊢; omega))
      | nil =>
        cases s1 with
        | cons a as =>
          have hstep : (flip bind (TM2.step lkpM))^[1]
              (some ⟨some .clearFalse, st, lkpMkStk [] (a :: as) s2 s3⟩) =
              some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] as s2 s3⟩ := by
            change some (TM2.stepAux (lkpM .clearFalse) st (lkpMkStk [] (a :: as) s2 s3)) = _
            have h0 : Function.update (lkpMkStk [] (a :: as) s2 s3) 0 [] = lkpMkStk [] (a :: as) s2 s3 := by
              funext j; fin_cases j <;> rfl
            have h1 : Function.update (lkpMkStk [] (a :: as) s2 s3) 1 as = lkpMkStk [] as s2 s3 := by
              funext j; fin_cases j <;> rfl
            dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1]
          exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] as s2 s3 (by simp only [List.length_cons] at hn ⊢; omega))
        | nil =>
          cases s2 with
          | cons a as =>
            have hstep : (flip bind (TM2.step lkpM))^[1]
                (some ⟨some .clearFalse, st, lkpMkStk [] [] (a :: as) s3⟩) =
                some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] [] as s3⟩ := by
              change some (TM2.stepAux (lkpM .clearFalse) st (lkpMkStk [] [] (a :: as) s3)) = _
              have h0 : Function.update (lkpMkStk [] [] (a :: as) s3) 0 [] = lkpMkStk [] [] (a :: as) s3 := by
                funext j; fin_cases j <;> rfl
              have h1 : Function.update (lkpMkStk [] [] (a :: as) s3) 1 [] = lkpMkStk [] [] (a :: as) s3 := by
                funext j; fin_cases j <;> rfl
              have h2 : Function.update (lkpMkStk [] [] (a :: as) s3) 2 as = lkpMkStk [] [] as s3 := by
                funext j; fin_cases j <;> rfl
              dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1, h2]
            exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] [] as s3 (by simp only [List.length_cons] at hn ⊢; omega))
          | nil =>
            cases s3 with
            | nil => simp at hn
            | cons a as =>
              have hstep : (flip bind (TM2.step lkpM))^[1]
                  (some ⟨some .clearFalse, st, lkpMkStk [] [] [] (a :: as)⟩) =
                  some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] [] [] as⟩ := by
                change some (TM2.stepAux (lkpM .clearFalse) st (lkpMkStk [] [] [] (a :: as))) = _
                have h0 : Function.update (lkpMkStk [] [] [] (a :: as)) 0 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h1 : Function.update (lkpMkStk [] [] [] (a :: as)) 1 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h2 : Function.update (lkpMkStk [] [] [] (a :: as)) 2 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h3 : Function.update (lkpMkStk [] [] [] (a :: as)) 3 as = lkpMkStk [] [] [] as := by
                  funext j; fin_cases j <;> rfl
                dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1, h2, h3]
              exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] [] [] as (by simp only [List.length_cons] at hn ⊢; omega))
  exact hind _ st s0 s1 s2 s3 rfl

private lemma lkp_clearTrue (st : lkpState) (s0 s1 s2 s3 : List Bool) :
    (flip bind (TM2.step lkpM))^[s0.length + s1.length + s2.length + s3.length + 1]
      (some ⟨some .clearTrue, st, lkpMkStk s0 s1 s2 s3⟩) =
    some ⟨none, (.expectHead, .s0, false, false, .none, false), lkpMkStk [true] [] [] []⟩ := by
  have hind : ∀ (n : ℕ) (st : lkpState) (s0 s1 s2 s3 : List Bool),
      s0.length + s1.length + s2.length + s3.length = n →
      (flip bind (TM2.step lkpM))^[n + 1]
        (some ⟨some .clearTrue, st, lkpMkStk s0 s1 s2 s3⟩) =
      some ⟨none, (.expectHead, .s0, false, false, .none, false), lkpMkStk [true] [] [] []⟩ := by
    intro n
    induction n with
    | zero =>
      intro st s0 s1 s2 s3 hn
      have h0 : s0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h0; subst h1; subst h2; subst h3
      change some (TM2.stepAux (lkpM .clearTrue) st (lkpMkStk [] [] [] [])) = _
      have hu : ∀ (i : Fin 4), Function.update (lkpMkStk [] [] [] []) i [] = lkpMkStk [] [] [] [] := by
        intro i; funext j; fin_cases i <;> fin_cases j <;> rfl
      have hpush : Function.update (lkpMkStk [] [] [] []) 0 [true] = lkpMkStk [true] [] [] [] := by
        funext j; fin_cases j <;> rfl
      dsimp only [lkpM]
      simp [TM2.stepAux, lkpMkStk, hu, hpush]
    | succ n ih =>
      intro st s0 s1 s2 s3 hn
      rw [show (n + 1) + 1 = 1 + (n + 1) by omega]
      cases s0 with
      | cons a as =>
        have hstep : (flip bind (TM2.step lkpM))^[1]
            (some ⟨some .clearTrue, st, lkpMkStk (a :: as) s1 s2 s3⟩) =
            some ⟨some .clearTrue, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk as s1 s2 s3⟩ := by
          change some (TM2.stepAux (lkpM .clearTrue) st (lkpMkStk (a :: as) s1 s2 s3)) = _
          have h0 : Function.update (lkpMkStk (a :: as) s1 s2 s3) 0 as = lkpMkStk as s1 s2 s3 := by
            funext j; fin_cases j <;> rfl
          dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0]
        exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ as s1 s2 s3 (by simp only [List.length_cons] at hn ⊢; omega))
      | nil =>
        cases s1 with
        | cons a as =>
          have hstep : (flip bind (TM2.step lkpM))^[1]
              (some ⟨some .clearTrue, st, lkpMkStk [] (a :: as) s2 s3⟩) =
              some ⟨some .clearTrue, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] as s2 s3⟩ := by
            change some (TM2.stepAux (lkpM .clearTrue) st (lkpMkStk [] (a :: as) s2 s3)) = _
            have h0 : Function.update (lkpMkStk [] (a :: as) s2 s3) 0 [] = lkpMkStk [] (a :: as) s2 s3 := by
              funext j; fin_cases j <;> rfl
            have h1 : Function.update (lkpMkStk [] (a :: as) s2 s3) 1 as = lkpMkStk [] as s2 s3 := by
              funext j; fin_cases j <;> rfl
            dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1]
          exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] as s2 s3 (by simp only [List.length_cons] at hn ⊢; omega))
        | nil =>
          cases s2 with
          | cons a as =>
            have hstep : (flip bind (TM2.step lkpM))^[1]
                (some ⟨some .clearTrue, st, lkpMkStk [] [] (a :: as) s3⟩) =
                some ⟨some .clearTrue, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] [] as s3⟩ := by
              change some (TM2.stepAux (lkpM .clearTrue) st (lkpMkStk [] [] (a :: as) s3)) = _
              have h0 : Function.update (lkpMkStk [] [] (a :: as) s3) 0 [] = lkpMkStk [] [] (a :: as) s3 := by
                funext j; fin_cases j <;> rfl
              have h1 : Function.update (lkpMkStk [] [] (a :: as) s3) 1 [] = lkpMkStk [] [] (a :: as) s3 := by
                funext j; fin_cases j <;> rfl
              have h2 : Function.update (lkpMkStk [] [] (a :: as) s3) 2 as = lkpMkStk [] [] as s3 := by
                funext j; fin_cases j <;> rfl
              dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1, h2]
            exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] [] as s3 (by simp only [List.length_cons] at hn ⊢; omega))
          | nil =>
            cases s3 with
            | nil => simp at hn
            | cons a as =>
              have hstep : (flip bind (TM2.step lkpM))^[1]
                  (some ⟨some .clearTrue, st, lkpMkStk [] [] [] (a :: as)⟩) =
                  some ⟨some .clearTrue, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk [] [] [] as⟩ := by
                change some (TM2.stepAux (lkpM .clearTrue) st (lkpMkStk [] [] [] (a :: as))) = _
                have h0 : Function.update (lkpMkStk [] [] [] (a :: as)) 0 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h1 : Function.update (lkpMkStk [] [] [] (a :: as)) 1 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h2 : Function.update (lkpMkStk [] [] [] (a :: as)) 2 [] = lkpMkStk [] [] [] (a :: as) := by
                  funext j; fin_cases j <;> rfl
                have h3 : Function.update (lkpMkStk [] [] [] (a :: as)) 3 as = lkpMkStk [] [] [] as := by
                  funext j; fin_cases j <;> rfl
                dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h1, h2, h3]
              exact step_iter_add' _ 1 (n + 1) _ _ _ hstep (ih _ [] [] [] as (by simp only [List.length_cons] at hn ⊢; omega))
  exact hind _ st s0 s1 s2 s3 rfl

private lemma lkp_revVs (st : lkpState) (s0 s1 s2 s3 : List Bool) :
    ∃ st', (flip bind (TM2.step lkpM))^[s1.length + 1]
      (some ⟨some .revVs, st, lkpMkStk s0 s1 s2 s3⟩) =
      some ⟨some .revAssign, st', lkpMkStk (s1.reverse ++ s0) [] s2 s3⟩ := by
  induction s1 generalizing st s0 with
  | nil =>
    refine ⟨(st.1, st.2.1, st.2.2.1, false, .none, false), ?_⟩
    change some (TM2.stepAux (lkpM .revVs) st (lkpMkStk s0 [] s2 s3)) = _
    have h1 : Function.update (lkpMkStk s0 [] s2 s3) 1 [] = lkpMkStk s0 [] s2 s3 := by
      funext j; fin_cases j <;> rfl
    dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h1]
  | cons a as ih =>
    have hstep : (flip bind (TM2.step lkpM))^[1]
        (some ⟨some .revVs, st, lkpMkStk s0 (a :: as) s2 s3⟩) =
        some ⟨some .revVs, (st.1, st.2.1, st.2.2.1, true, .none, a), lkpMkStk (a :: s0) as s2 s3⟩ := by
      change some (TM2.stepAux (lkpM .revVs) st (lkpMkStk s0 (a :: as) s2 s3)) = _
      have h1 : Function.update (lkpMkStk s0 (a :: as) s2 s3) 1 as = lkpMkStk s0 as s2 s3 := by
        funext j; fin_cases j <;> rfl
      have h0 : Function.update (lkpMkStk s0 as s2 s3) 0 (a :: s0) = lkpMkStk (a :: s0) as s2 s3 := by
        funext j; fin_cases j <;> rfl
      dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h1, h0]
    obtain ⟨st', hrec⟩ := ih (st.1, st.2.1, st.2.2.1, true, .none, a) (a :: s0)
    refine ⟨st', ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma lkp_revAssign (st : lkpState) (s0 s2 s3 : List Bool) :
    ∃ st', (flip bind (TM2.step lkpM))^[s2.length + 1]
      (some ⟨some .revAssign, st, lkpMkStk s0 [] s2 s3⟩) =
      some ⟨some .cmp, st', lkpMkStk s0 [] [] (s2.reverse ++ s3)⟩ := by
  induction s2 generalizing st s3 with
  | nil =>
    refine ⟨(st.1, st.2.1, st.2.2.1, false, .none, false), ?_⟩
    change some (TM2.stepAux (lkpM .revAssign) st (lkpMkStk s0 [] [] s3)) = _
    have h2 : Function.update (lkpMkStk s0 [] [] s3) 2 [] = lkpMkStk s0 [] [] s3 := by
      funext j; fin_cases j <;> rfl
    dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h2]
  | cons a as ih =>
    have hstep : (flip bind (TM2.step lkpM))^[1]
        (some ⟨some .revAssign, st, lkpMkStk s0 [] (a :: as) s3⟩) =
        some ⟨some .revAssign, (st.1, st.2.1, st.2.2.1, true, .none, a), lkpMkStk s0 [] as (a :: s3)⟩ := by
      change some (TM2.stepAux (lkpM .revAssign) st (lkpMkStk s0 [] (a :: as) s3)) = _
      have h2 : Function.update (lkpMkStk s0 [] (a :: as) s3) 2 as = lkpMkStk s0 [] as s3 := by
        funext j; fin_cases j <;> rfl
      have h3 : Function.update (lkpMkStk s0 [] as s3) 3 (a :: s3) = lkpMkStk s0 [] as (a :: s3) := by
        funext j; fin_cases j <;> rfl
      dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h2, h3]
    obtain ⟨st', hrec⟩ := ih (st.1, st.2.1, st.2.2.1, true, .none, a) (a :: s3)
    refine ⟨st', ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma lkp_cmp (st : lkpState) (vs assign : List Bool) :
    ∃ t, (flip bind (TM2.step lkpM))^[t]
      (some ⟨some .cmp, st, lkpMkStk vs [] [] assign⟩) =
      some ⟨none, (.expectHead, .s0, false, false, .none, false),
        lkpMkStk [lookupUnary vs assign] [] [] []⟩ ∧
      t ≤ vs.length + assign.length + 2 := by
  induction vs generalizing st assign with
  | nil =>
    cases assign with
    | nil =>
      have hstep : (flip bind (TM2.step lkpM))^[1]
          (some ⟨some .cmp, st, lkpMkStk [] [] [] []⟩) =
          some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, false, .none, false), lkpMkStk [] [] [] []⟩ := by
        change some (TM2.stepAux (lkpM .cmp) st (lkpMkStk [] [] [] [])) = _
        have h0 : Function.update (lkpMkStk [] [] [] []) 0 [] = lkpMkStk [] [] [] [] := by
          funext j; fin_cases j <;> rfl
        have h3 : Function.update (lkpMkStk [] [] [] []) 3 [] = lkpMkStk [] [] [] [] := by
          funext j; fin_cases j <;> rfl
        dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h3]
      have hcl := lkp_clearFalse (st.1, st.2.1, st.2.2.1, false, .none, false) [] [] [] []
      exact ⟨1 + 1, by simpa [lookupUnary] using step_iter_add' _ 1 1 _ _ _ hstep hcl, by omega⟩
    | cons b bs =>
      have hstep : (flip bind (TM2.step lkpM))^[1]
          (some ⟨some .cmp, st, lkpMkStk [] [] [] (b :: bs)⟩) =
          some ⟨some (if b then .clearTrue else .clearFalse),
            (st.1, st.2.1, st.2.2.1, true, .none, b), lkpMkStk [] [] [] bs⟩ := by
        change some (TM2.stepAux (lkpM .cmp) st (lkpMkStk [] [] [] (b :: bs))) = _
        have h0 : Function.update (lkpMkStk [] [] [] (b :: bs)) 0 [] = lkpMkStk [] [] [] (b :: bs) := by
          funext j; fin_cases j <;> rfl
        have h3 : Function.update (lkpMkStk [] [] [] (b :: bs)) 3 bs = lkpMkStk [] [] [] bs := by
          funext j; fin_cases j <;> rfl
        dsimp only [lkpM]; cases b <;> simp [TM2.stepAux, lkpMkStk, h0, h3]
      cases b with
      | false =>
        have hcl := lkp_clearFalse (st.1, st.2.1, st.2.2.1, true, .none, false) [] [] [] bs
        simp only [List.length_nil, Nat.zero_add] at hcl
        exact ⟨1 + (bs.length + 1),
          by simpa [lookupUnary] using step_iter_add' _ 1 (bs.length + 1) _ _ _ hstep hcl, by simp; omega⟩
      | true =>
        have hcl := lkp_clearTrue (st.1, st.2.1, st.2.2.1, true, .none, true) [] [] [] bs
        simp only [List.length_nil, Nat.zero_add] at hcl
        exact ⟨1 + (bs.length + 1),
          by simpa [lookupUnary] using step_iter_add' _ 1 (bs.length + 1) _ _ _ hstep hcl, by simp; omega⟩
  | cons v vs ih =>
    cases assign with
    | nil =>
      have hstep : (flip bind (TM2.step lkpM))^[1]
          (some ⟨some .cmp, st, lkpMkStk (v :: vs) [] [] []⟩) =
          some ⟨some .clearFalse, (st.1, st.2.1, st.2.2.1, false, .none, false), lkpMkStk vs [] [] []⟩ := by
        change some (TM2.stepAux (lkpM .cmp) st (lkpMkStk (v :: vs) [] [] [])) = _
        have h0 : Function.update (lkpMkStk (v :: vs) [] [] []) 0 vs = lkpMkStk vs [] [] [] := by
          funext j; fin_cases j <;> rfl
        have h3 : Function.update (lkpMkStk vs [] [] []) 3 [] = lkpMkStk vs [] [] [] := by
          funext j; fin_cases j <;> rfl
        dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h3]
      have hcl := lkp_clearFalse (st.1, st.2.1, st.2.2.1, false, .none, false) vs [] [] []
      simp only [List.length_nil, Nat.add_zero] at hcl
      exact ⟨1 + (vs.length + 1),
        by simpa [lookupUnary] using step_iter_add' _ 1 (vs.length + 1) _ _ _ hstep hcl, by simp; omega⟩
    | cons b bs =>
      have hstep : (flip bind (TM2.step lkpM))^[1]
          (some ⟨some .cmp, st, lkpMkStk (v :: vs) [] [] (b :: bs)⟩) =
          some ⟨some .cmp, (st.1, st.2.1, st.2.2.1, true, .none, false), lkpMkStk vs [] [] bs⟩ := by
        change some (TM2.stepAux (lkpM .cmp) st (lkpMkStk (v :: vs) [] [] (b :: bs))) = _
        have h0 : Function.update (lkpMkStk (v :: vs) [] [] (b :: bs)) 0 vs = lkpMkStk vs [] [] (b :: bs) := by
          funext j; fin_cases j <;> rfl
        have h3 : Function.update (lkpMkStk vs [] [] (b :: bs)) 3 bs = lkpMkStk vs [] [] bs := by
          funext j; fin_cases j <;> rfl
        dsimp only [lkpM]; simp [TM2.stepAux, lkpMkStk, h0, h3]
      obtain ⟨t, ht, htle⟩ := ih (st.1, st.2.1, st.2.2.1, true, .none, false) bs
      exact ⟨1 + t, by simpa [lookupUnary] using step_iter_add' _ 1 t _ _ _ hstep ht, by simp; omega⟩

private lemma lkp_scan (st : decCore) (hm : Bool) (dst : PushDst) (x : Bool)
    (xs vs assign : List Bool) :
    ∃ (t' : DecTok) (v' : Bool) (dst' : PushDst) (x' : Bool),
      let r := decFold st vs assign xs
      (flip bind (TM2.step lkpM))^[xs.length + 1]
        (some ⟨some .scan, (st.1, st.2.1, st.2.2, hm, dst, x), lkpMkStk xs vs assign []⟩) =
      some ⟨some (if r.1.1 = .drainTrue then .revVs else .clearFalse),
        (r.1.1, t', v', false, dst', x'), lkpMkStk [] r.2.1 r.2.2 []⟩ := by
  induction xs generalizing st hm dst x vs assign with
  | nil =>
    refine ⟨st.2.1, st.2.2, .none, false, ?_⟩
    rcases st with ⟨ph, t, v⟩
    change some (TM2.stepAux (lkpM .scan) (ph, t, v, hm, dst, x) (lkpMkStk [] vs assign [])) = _
    have h0 : Function.update (lkpMkStk [] vs assign []) 0 [] = lkpMkStk [] vs assign [] := by
      funext j; fin_cases j <;> rfl
    dsimp only [lkpM]
    cases ph <;> (simp [TM2.stepAux, lkpMkStk, decFold, h0]; try rfl)
  | cons a as ih =>
    rcases st with ⟨ph, t, v⟩
    cases hst : decStepBit (ph, t, v) a with
    | mk st' q =>
      rcases q with ⟨d, bx⟩
      have hstep : (flip bind (TM2.step lkpM))^[1]
          (some ⟨some .scan, (ph, t, v, hm, dst, x), lkpMkStk (a :: as) vs assign []⟩) =
          some ⟨some .scan, (st'.1, st'.2.1, st'.2.2, true, d, bx),
            lkpMkStk as
              (match d with | .toVs => bx :: vs | _ => vs)
              (match d with | .toAssign => bx :: assign | _ => assign) []⟩ := by
        change some (TM2.stepAux (lkpM .scan) (ph, t, v, hm, dst, x) (lkpMkStk (a :: as) vs assign [])) = _
        have h0 : Function.update (lkpMkStk (a :: as) vs assign []) 0 as = lkpMkStk as vs assign [] := by
          funext j; fin_cases j <;> rfl
        dsimp only [lkpM]
        cases d with
        | none => simp [TM2.stepAux, lkpMkStk, h0, hst]; rfl
        | toVs =>
          have h1 : Function.update (lkpMkStk as vs assign []) 1 (bx :: vs) =
              lkpMkStk as (bx :: vs) assign [] := by funext j; fin_cases j <;> rfl
          simp [TM2.stepAux, lkpMkStk, h0, hst, h1]
        | toAssign =>
          have h2 : Function.update (lkpMkStk as vs assign []) 2 (bx :: assign) =
              lkpMkStk as vs (bx :: assign) [] := by funext j; fin_cases j <;> rfl
          simp [TM2.stepAux, lkpMkStk, h0, hst, h2]; rfl
      obtain ⟨t', v', dst', x', hih⟩ := ih st' true d bx
        (match d with | .toVs => bx :: vs | _ => vs)
        (match d with | .toAssign => bx :: assign | _ => assign)
      refine ⟨t', v', dst', x', ?_⟩
      rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply, hstep]
      cases d <;> simpa [decFold, hst] using hih

def lkpTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := LkpLbl
  main := .scan
  σ := lkpState
  initialState := (.expectHead, .s0, false, false, .none, false)
  m := lkpM

theorem isPolyTime_lookup_pair :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => false
      | some (vs, assign) => lookupUnary vs assign) := by
  refine ⟨{
    tm := lkpTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 6
    outputsFun := fun v => by
      have h_exists : ∃ steps,
          (flip bind lkpTM.step)^[steps]
            (some (initList lkpTM (List.map (Equiv.refl Bool).invFun (bitEncode v)))) =
            Option.map (haltList lkpTM)
              (some (List.map (Equiv.refl Bool).invFun
                [match undelimit v with | none => false | some (vs, assign) => lookupUnary vs assign])) ∧
          steps ≤ (5 * Polynomial.X + 6).eval (BitstringEncoding.toEncoding.encode v).length := by
        obtain ⟨t', v', dst', x', hscan⟩ :=
          lkp_scan (.expectHead, .s0, false) false .none false (bitEncode v) [] []
        have hf := decFold_expectHead v [] []
        have ⟨hl1, hl2⟩ := decFold_lens_le (.expectHead, .s0, false) [] [] (bitEncode v)
        simp only [List.length_nil, Nat.zero_add] at hl1 hl2
        have hinit : initList lkpTM (bitEncode v) =
            ⟨some .scan, (.expectHead, .s0, false, false, .none, false),
              lkpMkStk (bitEncode v) [] [] []⟩ := by
          unfold initList; dsimp [lkpTM]; congr 1; funext j; fin_cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        cases hv : undelimit v with
        | none =>
          rw [hv] at hf
          have hne : (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).1.1 ≠ .drainTrue := hf
          simp only [hne, ↓reduceIte] at hscan
          have hcl := lkp_clearFalse
            ((decFold (.expectHead, .s0, false) [] [] (bitEncode v)).1.1, t', v', false, dst', x')
            [] (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.1
            (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.2 []
          simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hcl
          have hall := step_iter_add' _ _ _ _ _ _ hscan hcl
          have hhalt : haltList lkpTM [false] =
              ⟨none, (.expectHead, .s0, false, false, .none, false), lkpMkStk [false] [] [] []⟩ := by
            unfold haltList; dsimp [lkpTM]; congr 1; funext j; fin_cases j <;> rfl
          let N := (bitEncode v).length + 1 +
            ((decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.1.length +
              (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.2.length + 1)
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind lkpTM.step)^[N] (some (initList lkpTM (bitEncode v))) =
                some (haltList lkpTM [false]) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind lkpTM.step)^[N]
                (some (initList lkpTM (List.map (Equiv.refl Bool).invFun (bitEncode v)))) =
                Option.map (haltList lkpTM) (some (List.map (Equiv.refl Bool).invFun [false])) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, bitEncode] at *
            omega
        | some p =>
          rw [hv] at hf
          obtain ⟨hph, hvs, hass⟩ := hf
          simp only [List.append_nil] at hvs hass
          simp only [hph, ↓reduceIte, hvs, hass] at hscan
          obtain ⟨st1, hr1⟩ := lkp_revVs (.drainTrue, t', v', false, dst', x') [] p.1.reverse p.2.reverse []
          simp only [List.reverse_reverse, List.append_nil] at hr1
          obtain ⟨st2, hr2⟩ := lkp_revAssign st1 p.1 p.2.reverse []
          simp only [List.reverse_reverse, List.append_nil] at hr2
          obtain ⟨tc, hcmp, htc_le⟩ := lkp_cmp st2 p.1 p.2
          have hall := step_iter_add' _ _ _ _ _ _ hscan <|
            step_iter_add' _ _ _ _ _ _ hr1 <|
            step_iter_add' _ _ _ _ _ _ hr2 hcmp
          have hhalt : haltList lkpTM [lookupUnary p.1 p.2] =
              ⟨none, (.expectHead, .s0, false, false, .none, false),
                lkpMkStk [lookupUnary p.1 p.2] [] [] []⟩ := by
            unfold haltList; dsimp [lkpTM]; congr 1; funext j; fin_cases j <;> rfl
          let N := (bitEncode v).length + 1 + (p.1.reverse.length + 1 + (p.2.reverse.length + 1 + tc))
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind lkpTM.step)^[N] (some (initList lkpTM (bitEncode v))) =
                some (haltList lkpTM [lookupUnary p.1 p.2]) := by
              rw [hinit, hhalt]; exact hall
            have h' : (flip bind lkpTM.step)^[N]
                (some (initList lkpTM (List.map (Equiv.refl Bool).invFun (bitEncode v)))) =
                Option.map (haltList lkpTM)
                  (some (List.map (Equiv.refl Bool).invFun [lookupUnary p.1 p.2])) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · rw [hvs] at hl1; rw [hass] at hl2
            simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
              Polynomial.eval_X, List.length_reverse, bitEncode] at *
            omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H2_CNF_TM

/- ==================== r13_h2_lit_eval.lean ==================== -/


/-
Polynomial-time literal evaluator `isPolyTime_evalLit_pair`:
  - `isPolyTime_isSingleton`: checks `l.length == 1` directly on `bitEncode l` (length 3!)
  - `isPolyTime_head`: returns `l.headD false` directly from the first 3-bit token of `bitEncode l`
  - `evalLit_pair_of_toolkit`: 5-line composition proving `evalLit_pair` is in `IsPolyTime`
-/

namespace R13_H2_Lit_Eval

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

def lookupUnary : List Bool → List Bool → Bool
  | [], [] => false
  | [], b :: _ => b
  | _ :: _, [] => false
  | _ :: vs, _ :: bs => lookupUnary vs bs

def evalLitRaw (assign l : List Bool) : Bool :=
  match undelimit l with
  | some (varBits, [isPos]) =>
    let val := lookupUnary varBits assign
    if isPos then val else !val
  | _ => false

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

/- ### `isPolyTime_isSingleton` -/

inductive OneLbl | scan | emit
  deriving DecidableEq

instance : Fintype OneLbl :=
  ⟨⟨[OneLbl.scan, OneLbl.emit], by decide⟩, fun x => by cases x <;> decide⟩

abbrev oneState := Fin 5 × Bool

def oneM : OneLbl → TM2.Stmt (fun _ : Bool => Bool) OneLbl oneState
  | .scan =>
    .pop false (fun v o =>
      match o with
      | none => (v.1, false)
      | some _ => (if h : v.1.val < 4 then ⟨v.1.val + 1, by omega⟩ else ⟨4, by omega⟩, true)) <|
    .branch (fun v => v.2)
      (.goto fun _ => .scan)
      (.goto fun _ => .emit)
  | .emit =>
    .push true (fun v => v.1.val == 3) <|
    .load (fun _ => (⟨0, by omega⟩, false)) .halt

def oneTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := OneLbl
  main := .scan
  σ := oneState
  initialState := (⟨0, by omega⟩, false)
  m := oneM

private lemma one_scan (k : Fin 5) (hm : Bool) (xs out : List Bool) :
    (flip bind (TM2.step oneM))^[xs.length + 1]
      (some ⟨some .scan, (k, hm), fun b : Bool => if b = true then out else xs⟩) =
    some ⟨some .emit, (⟨min (k.val + xs.length) 4, by omega⟩, false),
      fun b : Bool => if b = true then out else []⟩ := by
  induction xs generalizing k hm with
  | nil =>
    change some (TM2.stepAux (oneM .scan) (k, hm) (fun b : Bool => if b = true then out else [])) = _
    have hstk : Function.update (fun b : Bool => if b = true then out else []) false [] =
        fun b : Bool => if b = true then out else [] := by funext b; cases b <;> rfl
    have hk : min (k.val + 0) 4 = k.val := by omega
    dsimp only [oneM]; simp [TM2.stepAux, hstk]
    exact Fin.ext hk.symm
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step oneM))^[1]
        (some ⟨some .scan, (k, hm), fun b : Bool => if b = true then out else (a :: as)⟩) =
        some ⟨some .scan, (⟨min (k.val + 1) 4, by omega⟩, true),
          fun b : Bool => if b = true then out else as⟩ := by
      change some (TM2.stepAux (oneM .scan) (k, hm) (fun b : Bool => if b = true then out else (a :: as))) = _
      have hstk : Function.update (fun b : Bool => if b = true then out else a :: as) false as =
          fun b : Bool => if b = true then out else as := by funext b; cases b <;> rfl
      dsimp only [oneM]
      by_cases hk : k.val < 4
      · simp [TM2.stepAux, hstk, hk]
      · simp [TM2.stepAux, hstk, hk]; exact Fin.ext (by dsimp; omega)
    rw [hstep]
    have h := ih ⟨min (k.val + 1) 4, by omega⟩ true
    have heq : min (min (k.val + 1) 4 + as.length) 4 = min (k.val + (a :: as).length) 4 := by
      simp only [List.length_cons]; omega
    simpa [heq] using h

theorem isPolyTime_isSingleton : IsPolyTime (fun l : List Bool => decide (l.length = 1)) := by
  refine ⟨{
    tm := oneTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun l => by
      have h_exists : ∃ steps,
          (flip bind oneTM.step)^[steps]
            (some (initList oneTM (List.map (Equiv.refl Bool).invFun (bitEncode l)))) =
            Option.map (haltList oneTM)
              (some (List.map (Equiv.refl Bool).invFun [decide (l.length = 1)])) ∧
          steps ≤ (Polynomial.X + 2).eval (BitstringEncoding.toEncoding.encode l).length := by
        have hs := one_scan ⟨0, by omega⟩ false (bitEncode l) []
        have hdec : (min (0 + (bitEncode l).length) 4 == 3) = decide (l.length = 1) := by
          rw [bitEncode_list_bool_length]
          cases h : l.length with
          | zero => decide
          | succ n =>
            cases n with
            | zero => decide
            | succ m =>
              have hge : 4 ≤ 3 * (m + 1 + 1) := by omega
              simp [Nat.min_eq_right hge]
        have he : (flip bind (TM2.step oneM))^[1]
            (some ⟨some .emit, (⟨min (0 + (bitEncode l).length) 4, by omega⟩, false),
              fun b : Bool => if b = true then [] else []⟩) =
            some ⟨none, (⟨0, by omega⟩, false),
              fun b : Bool => if b = true then [decide (l.length = 1)] else []⟩ := by
          change some (TM2.stepAux (oneM .emit) _ _) = _
          have hstk : Function.update (fun b : Bool => []) true [decide (l.length = 1)] =
              fun b : Bool => if b = true then [decide (l.length = 1)] else [] := by
            funext b; cases b <;> rfl
          dsimp only [oneM]
          simp only [TM2.stepAux, Nat.zero_add] at hdec ⊢
          rw [hdec]
          simp only [↓reduceIte]; exact congrArg _ (by simpa using hstk)
        have hall : (flip bind (TM2.step oneM))^[(bitEncode l).length + 1 + 1]
            (some ⟨some .scan, (⟨0, by omega⟩, false),
              fun b : Bool => if b = true then [] else bitEncode l⟩) =
            some ⟨none, (⟨0, by omega⟩, false),
              fun b : Bool => if b = true then [decide (l.length = 1)] else []⟩ := by
          rw [Nat.add_comm ((bitEncode l).length + 1) 1, Function.iterate_add_apply, hs, he]
        have hinit : initList oneTM (bitEncode l) =
            ⟨some .scan, (⟨0, by omega⟩, false),
              fun b : Bool => if b = true then [] else bitEncode l⟩ := by
          unfold initList; dsimp [oneTM]; congr 1; funext b; cases b <;> rfl
        have hhalt : haltList oneTM [decide (l.length = 1)] =
            ⟨none, (⟨0, by omega⟩, false),
              fun b : Bool => if b = true then [decide (l.length = 1)] else []⟩ := by
          unfold haltList; dsimp [oneTM]; congr 1
        have hmap_id : ∀ xs : List Bool, List.map (id : Bool → Bool) xs = xs := fun xs => by
          induction xs with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode l).length + 1 + 1
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind oneTM.step)^[N] (some (initList oneTM (bitEncode l))) =
              some (haltList oneTM [decide (l.length = 1)]) := by
            rw [hinit, hhalt]; exact hall
          have h' : (flip bind oneTM.step)^[N]
              (some (initList oneTM (List.map (Equiv.refl Bool).invFun (bitEncode l)))) =
              Option.map (haltList oneTM)
                (some (List.map (Equiv.refl Bool).invFun [decide (l.length = 1)])) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · simp only [N, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, bitEncode]
          omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

/- ### `isPolyTime_head` -/

inductive HeadLbl | s0 | s1 | drain
  deriving DecidableEq

instance : Fintype HeadLbl :=
  ⟨⟨[HeadLbl.s0, HeadLbl.s1, HeadLbl.drain], by decide⟩, fun x => by cases x <;> decide⟩

def headM : HeadLbl → TM2.Stmt (fun _ : Bool => Bool) HeadLbl (Bool × Bool)
  | .s0 =>
    .pop false (fun _ o => (false, o.isSome)) <|
    .branch (fun v => v.2)
      (.goto fun _ => .s1)
      (.load (fun _ => (false, false)) <| .push true (fun _ => false) .halt)
  | .s1 =>
    .pop false (fun _ o => (o.getD false, o.isSome)) <|
    .goto fun _ => .drain
  | .drain =>
    .pop false (fun v o => (v.1, o.isSome)) <|
    .branch (fun v => v.2)
      (.goto fun _ => .drain)
      (.push true (fun v => v.1) <| .load (fun _ => (false, false)) .halt)

def headTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := HeadLbl
  main := .s0
  σ := Bool × Bool
  initialState := (false, false)
  m := headM

private lemma head_drain (val hm : Bool) (xs : List Bool) :
    (flip bind (TM2.step headM))^[xs.length + 1]
      (some ⟨some .drain, (val, hm), fun b : Bool => if b = true then [] else xs⟩) =
    some ⟨none, (false, false), fun b : Bool => if b = true then [val] else []⟩ := by
  induction xs generalizing hm with
  | nil =>
    change some (TM2.stepAux (headM .drain) (val, hm) (fun b : Bool => if b = true then [] else [])) = _
    have h1 : Function.update (fun b : Bool => []) true [val] =
        fun b : Bool => if b = true then [val] else [] := by funext b; cases b <;> rfl
    dsimp only [headM]; simp [TM2.stepAux]; exact h1
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step headM))^[1]
        (some ⟨some .drain, (val, hm), fun b : Bool => if b = true then [] else (a :: as)⟩) =
        some ⟨some .drain, (val, true), fun b : Bool => if b = true then [] else as⟩ := by
      change some (TM2.stepAux (headM .drain) (val, hm) (fun b : Bool => if b = true then [] else (a :: as))) = _
      have h0 : Function.update (fun b : Bool => if b = true then [] else a :: as) false as =
          fun b : Bool => if b = true then [] else as := by funext b; cases b <;> rfl
      dsimp only [headM]; simp [TM2.stepAux]; exact h0
    rw [hstep]
    exact ih true

theorem isPolyTime_head : IsPolyTime (fun l : List Bool => l.headD false) := by
  refine ⟨{
    tm := headTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun l => by
      have h_exists : ∃ steps,
          (flip bind headTM.step)^[steps]
            (some (initList headTM (List.map (Equiv.refl Bool).invFun (bitEncode l)))) =
            Option.map (haltList headTM)
              (some (List.map (Equiv.refl Bool).invFun [l.headD false])) ∧
          steps ≤ (Polynomial.X + 2).eval (BitstringEncoding.toEncoding.encode l).length := by
        have hinit : initList headTM (bitEncode l) =
            ⟨some .s0, (false, false), fun b : Bool => if b = true then [] else bitEncode l⟩ := by
          unfold initList; dsimp [headTM]; congr 1; funext b; cases b <;> rfl
        have hhalt : haltList headTM [l.headD false] =
            ⟨none, (false, false), fun b : Bool => if b = true then [l.headD false] else []⟩ := by
          unfold haltList; dsimp [headTM]; congr 1
        have hmap_id : ∀ xs : List Bool, List.map (id : Bool → Bool) xs = xs := fun xs => by
          induction xs with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        cases l with
        | nil =>
          have h1 : (flip bind (TM2.step headM))^[1]
              (some ⟨some .s0, (false, false), fun b : Bool => if b = true then [] else []⟩) =
              some ⟨none, (false, false), fun b : Bool => if b = true then [false] else []⟩ := by
            change some (TM2.stepAux (headM .s0) (false, false) (fun b : Bool => if b = true then [] else [])) = _
            have h0 : Function.update (fun b : Bool => []) true [false] =
                fun b : Bool => if b = true then [false] else [] := by funext b; cases b <;> rfl
            dsimp only [headM]; simp [TM2.stepAux]; exact h0
          refine ⟨1, ?_, by simp⟩
          have hgoal : (flip bind headTM.step)^[1] (some (initList headTM (bitEncode ([] : List Bool)))) =
              some (haltList headTM [false]) := by
            rw [hinit, show haltList headTM [false] = ⟨none, (false, false), fun b : Bool => if b = true then [false] else []⟩ from hhalt]
            exact h1
          have h' : (flip bind headTM.step)^[1]
              (some (initList headTM (List.map (Equiv.refl Bool).invFun (bitEncode ([] : List Bool))))) =
              Option.map (haltList headTM) (some (List.map (Equiv.refl Bool).invFun [false])) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        | cons a as =>
          have h0 : (flip bind (TM2.step headM))^[1]
              (some ⟨some .s0, (false, false), fun b : Bool => if b = true then [] else bitEncode (a :: as)⟩) =
              some ⟨some .s1, (false, true), fun b : Bool => if b = true then [] else a :: false :: bitEncode as⟩ := by
            change some (TM2.stepAux (headM .s0) (false, false) _) = _
            have hstk : Function.update (fun b : Bool => if b = true then [] else true :: a :: false :: bitEncode as)
                false (a :: false :: bitEncode as) =
                fun b : Bool => if b = true then [] else a :: false :: bitEncode as := by
              funext b; cases b <;> rfl
            dsimp only [headM]; simp [TM2.stepAux, bitEncode_list_bool_cons]; exact hstk
          have h1 : (flip bind (TM2.step headM))^[1]
              (some ⟨some .s1, (false, true), fun b : Bool => if b = true then [] else a :: false :: bitEncode as⟩) =
              some ⟨some .drain, (a, true), fun b : Bool => if b = true then [] else false :: bitEncode as⟩ := by
            change some (TM2.stepAux (headM .s1) (false, true) _) = _
            have hstk : Function.update (fun b : Bool => if b = true then [] else a :: false :: bitEncode as)
                false (false :: bitEncode as) =
                fun b : Bool => if b = true then [] else false :: bitEncode as := by
              funext b; cases b <;> rfl
            dsimp only [headM]; simp [TM2.stepAux]; exact hstk
          have hd := head_drain a true (false :: bitEncode as)
          have h01 := congrArg ((flip bind (TM2.step headM))^[1]) h0
          rw [← Function.iterate_add_apply, h1] at h01
          have h01d := congrArg ((flip bind (TM2.step headM))^[(false :: bitEncode as).length + 1]) h01
          rw [← Function.iterate_add_apply, hd] at h01d
          let N := (false :: bitEncode as).length + 1 + (1 + 1)
          refine ⟨N, ?_, ?_⟩
          · have hgoal : (flip bind headTM.step)^[N] (some (initList headTM (bitEncode (a :: as)))) =
                some (haltList headTM [a]) := by
              rw [hinit, show haltList headTM [a] = ⟨none, (false, false), fun b : Bool => if b = true then [a] else []⟩ from hhalt]
              exact h01d
            have h' : (flip bind headTM.step)^[N]
                (some (initList headTM (List.map (Equiv.refl Bool).invFun (bitEncode (a :: as))))) =
                Option.map (haltList headTM) (some (List.map (Equiv.refl Bool).invFun [a])) := by
              erw [hmap_id, hmap_id]; exact hgoal
            exact h'
          · simp only [N, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
            change (false :: bitEncode as).length + 1 + (1 + 1) ≤ (bitEncode (a :: as)).length + 2
            simp only [bitEncode_list_bool_cons, List.length_cons]
            omega
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

/- ### `evalLit_pair` from toolkit -/

theorem isPolyTime_evalLit_pair_of_toolkit
    (hComp : ∀ {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
      {f : α → β} {g : β → γ}, IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f))
    (hNot : ∀ {f : List Bool → Bool}, IsPolyTime f → IsPolyTime (fun u => !f u))
    (hAnd : ∀ {f g : List Bool → Bool}, IsPolyTime f → IsPolyTime g → IsPolyTime (fun u => f u && g u))
    (hIte : ∀ {g h1 h2 : List Bool → Bool},
      IsPolyTime g → IsPolyTime h1 → IsPolyTime h2 → IsPolyTime (fun u => if g u then h1 u else h2 u))
    (hIsSome : IsPolyTime (fun u : List Bool => (undelimit u).isSome))
    (hFst : IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (x, _) => x))
    (hSnd : IsPolyTime (fun u : List Bool => match undelimit u with | none => [] | some (_, w) => w))
    (hDelimit : IsPolyTime (delimit : List Bool → List Bool))
    (hAppend : ∀ {f g : List Bool → List Bool}, IsPolyTime f → IsPolyTime g → IsPolyTime (fun u => f u ++ g u))
    (hLookup : IsPolyTime (fun v : List Bool =>
      match undelimit v with | none => false | some (vs, assign) => lookupUnary vs assign)) :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => false
      | some (l, assign) => evalLitRaw assign l) := by
  let fVar : List Bool → List Bool := fun v =>
    (match undelimit (match undelimit v with | none => [] | some (x, _) => x) with
      | none => [] | some (x, _) => x)
  let fTail : List Bool → List Bool := fun v =>
    (match undelimit (match undelimit v with | none => [] | some (x, _) => x) with
      | none => [] | some (_, w) => w)
  have hfVar : IsPolyTime fVar := hComp hFst hFst
  have hfTail : IsPolyTime fTail := hComp hFst hSnd
  let fVal : List Bool → Bool := fun v =>
    (match undelimit (delimit (fVar v) ++ (match undelimit v with | none => [] | some (_, w) => w)) with
      | none => false | some (vs, assign) => lookupUnary vs assign)
  have hfVal : IsPolyTime fVal :=
    hComp (hAppend (hComp hfVar hDelimit) hSnd) hLookup
  have hfPos : IsPolyTime (fun v => (fTail v).headD false) := hComp hfTail isPolyTime_head
  have hfSing : IsPolyTime (fun v => decide ((fTail v).length = 1)) := hComp hfTail isPolyTime_isSingleton
  have hfOkL : IsPolyTime (fun v => (undelimit (match undelimit v with | none => [] | some (x, _) => x)).isSome) :=
    hComp hFst hIsSome
  have h := hAnd hIsSome (hAnd hfOkL (hAnd hfSing (hIte hfPos hfVal (hNot hfVal))))
  convert h using 1
  ext v
  cases hv : undelimit v with
  | none => simp
  | some p =>
    rcases p with ⟨lp, assignp⟩
    cases hl : undelimit lp with
    | none => simp [evalLitRaw, hl]
    | some q =>
      rcases q with ⟨vb, r⟩
      cases r with
      | nil => simp [evalLitRaw, fTail, hv, hl]
      | cons b bs =>
        cases bs with
        | nil => simp [evalLitRaw, fTail, fVar, fVal, hv, hl]
        | cons _ _ => simp [evalLitRaw, fTail, hv, hl]

end R13_H2_Lit_Eval

/- ==================== r13_h2_fold_tm.lean ==================== -/


/-
General `FinTM2` block-folding wrapper `isPolyTime_foldBlocksAcc`:

Given any `pred : List Bool → Bool` with `IsPolyTime pred`, and any `(init : Bool)` and
`(combine : Bool → Bool → Bool)`, we prove:
```lean
theorem isPolyTime_foldBlocksAcc (init : Bool) (combine : Bool → Bool → Bool)
    {pred : List Bool → Bool} (hpred : IsPolyTime pred) :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => false
      | some (bs, assign) => foldBlocksAcc combine false pred assign init bs.length bs)
```
-/

namespace R13_H2_FoldTM

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

def foldBlocksAcc (combine : Bool → Bool → Bool) (onMalformed : Bool)
    (pred : List Bool → Bool) (assign : List Bool) (acc : Bool) (fuel : ℕ)
    (bs : List Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool → List Bool → Bool)
    (fun acc bs => match bs with | [] => acc | _ :: _ => onMalformed)
    (fun _ prev acc bs => match bs with
      | [] => acc
      | _ :: _ =>
        match undelimit bs with
        | none => onMalformed
        | some (blk, rest) => prev (combine acc (pred (delimit blk ++ assign))) rest)
    fuel acc bs

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

lemma bitEncode_list_bool_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_bool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    simp only [List.cons_append, bitEncode_list_bool_cons, ih]

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

/- ### Helper: decoding `bitEncode v` into `(bsRev, assignRev)` -/

inductive DecPhase | expectHead | expectBit | drainTrue | drainFalse
  deriving DecidableEq

instance : Fintype DecPhase :=
  ⟨⟨[DecPhase.expectHead, DecPhase.expectBit, DecPhase.drainTrue, DecPhase.drainFalse], by decide⟩,
    fun x => by cases x <;> decide⟩

inductive DecTok | s0 | s1 | s2
  deriving DecidableEq

instance : Fintype DecTok :=
  ⟨⟨[DecTok.s0, DecTok.s1, DecTok.s2], by decide⟩, fun x => by cases x <;> decide⟩

inductive PushDst | none | toBs | toAssign
  deriving DecidableEq

instance : Fintype PushDst :=
  ⟨⟨[PushDst.none, PushDst.toBs, PushDst.toAssign], by decide⟩, fun x => by cases x <;> decide⟩

abbrev decCore := DecPhase × DecTok × Bool

def decStepBit (st : decCore) (b : Bool) : decCore × PushDst × Bool :=
  match st with
  | (.expectHead, .s0, _) =>
    (if b then (.expectHead, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.expectHead, .s1, _) => ((.expectHead, .s2, b), .none, false)
  | (.expectHead, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else if val then ((.expectBit, .s0, false), .none, false)
    else ((.drainTrue, .s0, false), .none, false)
  | (.expectBit, .s0, _) =>
    (if b then (.expectBit, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.expectBit, .s1, _) => ((.expectBit, .s2, b), .none, false)
  | (.expectBit, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else ((.expectHead, .s0, false), .toBs, val)
  | (.drainTrue, .s0, _) =>
    (if b then (.drainTrue, .s1, false) else (.drainFalse, .s0, false), .none, false)
  | (.drainTrue, .s1, _) => ((.drainTrue, .s2, b), .none, false)
  | (.drainTrue, .s2, val) =>
    if b then ((.drainFalse, .s0, false), .none, false)
    else ((.drainTrue, .s0, false), .toAssign, val)
  | (.drainFalse, _, _) => ((.drainFalse, .s0, false), .none, false)

def decFold (st : decCore) (bs assign : List Bool) : List Bool → decCore × List Bool × List Bool
  | [] => (st, bs, assign)
  | b :: rest =>
    let (st', dst, x) := decStepBit st b
    match dst with
    | .none => decFold st' bs assign rest
    | .toBs => decFold st' (x :: bs) assign rest
    | .toAssign => decFold st' bs (x :: assign) rest

private lemma decFold_drainTrue (bs assign w : List Bool) :
    (decFold (.drainTrue, .s0, false) bs assign (bitEncode w)).1.1 = .drainTrue ∧
    (decFold (.drainTrue, .s0, false) bs assign (bitEncode w)).2.1 = bs ∧
    (decFold (.drainTrue, .s0, false) bs assign (bitEncode w)).2.2 = w.reverse ++ assign := by
  induction w generalizing assign with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b t ih =>
    simpa [bitEncode_list_bool_cons, decFold, decStepBit, List.reverse_cons] using ih (b :: assign)

private lemma decFold_expectHead (u bs assign : List Bool) :
    match undelimit u with
    | none => (decFold (.expectHead, .s0, false) bs assign (bitEncode u)).1.1 ≠ .drainTrue
    | some (x, w) =>
      (decFold (.expectHead, .s0, false) bs assign (bitEncode u)).1.1 = .drainTrue ∧
      (decFold (.expectHead, .s0, false) bs assign (bitEncode u)).2.1 = x.reverse ++ bs ∧
      (decFold (.expectHead, .s0, false) bs assign (bitEncode u)).2.2 = w.reverse ++ assign := by
  induction u using List.twoStepInduction generalizing bs assign with
  | nil => simp [undelimit, bitEncode_list_bool_nil, decFold]
  | singleton a =>
    cases a <;> simp [undelimit, bitEncode_list_bool_cons, bitEncode_list_bool_nil, decFold, decStepBit]
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      simpa [undelimit, bitEncode_list_bool_cons, decFold, decStepBit] using
        decFold_drainTrue bs assign (b :: rest)
    | true =>
      have h := ih (b :: bs) assign
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        rw [hu] at h
        simpa [decFold, decStepBit, bitEncode_list_bool_cons] using h
      | some p =>
        rw [hu] at h
        simpa [decFold, decStepBit, bitEncode_list_bool_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append] using h

private lemma decFold_lens_le (st : decCore) (bs assign xs : List Bool) :
    (decFold st bs assign xs).2.1.length ≤ bs.length + xs.length ∧
    (decFold st bs assign xs).2.2.length ≤ assign.length + xs.length := by
  induction xs generalizing st bs assign with
  | nil => simp [decFold]
  | cons b t ih =>
    simp only [decFold]
    rcases decStepBit st b with ⟨st', dst, x⟩
    cases dst with
    | none =>
      have ⟨h1, h2⟩ := ih st' bs assign
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩
    | toBs =>
      have ⟨h1, h2⟩ := ih st' (x :: bs) assign
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩
    | toAssign =>
      have ⟨h1, h2⟩ := ih st' bs (x :: assign)
      simp only [List.length_cons] at *; exact ⟨by omega, by omega⟩

/- ### Outer labels, state, and stack helpers -/

inductive OutLbl
  | scan
  | revA1 | revA2 | revA3
  | revB1 | revB2 | revB3
  | loopHead | splitHead | splitBit
  | backupAssign | restorePushAssign | pushSep | pushBlk
  | afterSub | clearEmit
  deriving DecidableEq

instance : Fintype OutLbl :=
  ⟨⟨[OutLbl.scan, OutLbl.revA1, OutLbl.revA2, OutLbl.revA3,
     OutLbl.revB1, OutLbl.revB2, OutLbl.revB3,
     OutLbl.loopHead, OutLbl.splitHead, OutLbl.splitBit,
     OutLbl.backupAssign, OutLbl.restorePushAssign, OutLbl.pushSep, OutLbl.pushBlk,
     OutLbl.afterSub, OutLbl.clearEmit], by decide⟩,
    fun x => by cases x <;> decide⟩

abbrev OutState := DecPhase × DecTok × Bool × Bool × PushDst × Bool × Bool

def mkFin5 (s0 s1 s2 s3 s4 : List Bool) : Fin 5 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4

def mkStk {K : Type} {ΓM : K → Type}
    (s0 s1 s2 s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    ∀ k : Fin 5 ⊕ K, List (Sum.elim (fun _ : Fin 5 => Bool) ΓM k)
  | .inl i => mkFin5 s0 s1 s2 s3 s4 i
  | .inr k => sm k

private lemma upd_inl0 {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s0' s1 s2 s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inl 0) s0' = mkStk s0' s1 s2 s3 s4 sm := by
  funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma upd_inl1 {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s1 s1' s2 s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inl 1) s1' = mkStk s0 s1' s2 s3 s4 sm := by
  funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma upd_inl2 {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s1 s2 s2' s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inl 2) s2' = mkStk s0 s1 s2' s3 s4 sm := by
  funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma upd_inl3 {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s1 s2 s3 s3' s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inl 3) s3' = mkStk s0 s1 s2 s3' s4 sm := by
  funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma upd_inl4 {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s1 s2 s3 s4 s4' : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inl 4) s4' = mkStk s0 s1 s2 s3 s4' sm := by
  funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl

private lemma upd_inr {K : Type} [DecidableEq K] {ΓM : K → Type}
    (s0 s1 s2 s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) (k : K)
    (l : List (Sum.elim (fun _ : Fin 5 => Bool) ΓM (.inr k))) :
    Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inr k) l =
    mkStk s0 s1 s2 s3 s4 (Function.update sm k l) := by
  funext j
  cases j with
  | inl i => rfl
  | inr j =>
    by_cases h : j = k
    · subst h
      change Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inr j) l (.inr j) =
        Function.update sm j l j
      simp [Function.update]; rfl
    · change Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inr k) l (.inr j) =
        Function.update sm k l j
      simp [Function.update, h, mkStk]

private def pushBits {K : Type} {ΓM : K → Type} {k₀ : K} {Λ σ : Type}
    (bits : List (ΓM k₀)) (next : TM2.Stmt (Sum.elim (fun _ : Fin 5 => Bool) ΓM) Λ σ) :
    TM2.Stmt (Sum.elim (fun _ : Fin 5 => Bool) ΓM) Λ σ :=
  bits.foldr (fun b acc => .push (.inr k₀) (fun _ => b) acc) next

private lemma stepAux_pushBits {K : Type} [DecidableEq K] {ΓM : K → Type} {k₀ : K} {Λ σ : Type}
    (bits : List (ΓM k₀)) (next : TM2.Stmt (Sum.elim (fun _ : Fin 5 => Bool) ΓM) Λ σ)
    (st : σ) (stk : ∀ k : Fin 5 ⊕ K, List (Sum.elim (fun _ : Fin 5 => Bool) ΓM k)) :
    TM2.stepAux (pushBits bits next) st stk =
    TM2.stepAux next st (Function.update stk (.inr k₀)
      (List.append (bits.reverse : List (Sum.elim (fun _ : Fin 5 => Bool) ΓM (.inr k₀))) (stk (.inr k₀)))) := by
  induction bits generalizing stk with
  | nil =>
    change TM2.stepAux next st stk = TM2.stepAux next st (Function.update stk (.inr k₀) (stk (.inr k₀)))
    rw [Function.update_eq_self]
  | cons b bs ih =>
    change TM2.stepAux (pushBits bs next) st (Function.update stk (.inr k₀) (b :: stk (.inr k₀))) = _
    rw [ih]
    congr 1
    funext k
    by_cases hk : k = .inr k₀
    · subst hk
      change Function.update (Function.update stk (.inr k₀) (b :: stk (.inr k₀))) (.inr k₀)
          (List.append bs.reverse (Function.update stk (.inr k₀) (b :: stk (.inr k₀)) (.inr k₀))) (.inr k₀) =
        Function.update stk (.inr k₀) (List.append (b :: bs).reverse (stk (.inr k₀))) (.inr k₀)
      simp only [Function.update_self, List.reverse_cons]
      exact (List.append_assoc bs.reverse [b] (stk (.inr k₀))).symm
    · simp only [Function.update_of_ne hk]

/- ### Lift a `TM2.Stmt` of subroutine `M` to `OutLbl ⊕ M.Λ` and `OutState × M.σ` -/

private def liftStmt {K : Type} {ΓM : K → Type} {Λ σ : Type}
    (afterLbl : OutLbl) :
    TM2.Stmt ΓM Λ σ →
    TM2.Stmt (Sum.elim (fun _ : Fin 5 => Bool) ΓM) (OutLbl ⊕ Λ) (OutState × σ)
  | .push k f q => .push (.inr k) (fun st => f st.2) (liftStmt afterLbl q)
  | .peek k f q => .peek (.inr k) (fun st o => (st.1, f st.2 o)) (liftStmt afterLbl q)
  | .pop k f q => .pop (.inr k) (fun st o => (st.1, f st.2 o)) (liftStmt afterLbl q)
  | .load a q => .load (fun st => (st.1, a st.2)) (liftStmt afterLbl q)
  | .branch p q₁ q₂ =>
    .branch (fun st => p st.2) (liftStmt afterLbl q₁) (liftStmt afterLbl q₂)
  | .goto f => .goto (fun st => .inr (f st.2))
  | .halt => .goto (fun _ => .inl afterLbl)

private lemma stepAux_liftStmt {K : Type} [DecidableEq K] {ΓM : K → Type} {Λ σ : Type}
    (afterLbl : OutLbl) (q : TM2.Stmt ΓM Λ σ)
    (ost : OutState) (mst : σ)
    (s0 s1 s2 s3 s4 : List Bool) (sm : ∀ k : K, List (ΓM k)) :
    TM2.stepAux (liftStmt afterLbl q) (ost, mst) (mkStk s0 s1 s2 s3 s4 sm) =
      let c := TM2.stepAux q mst sm
      ⟨match c.l with | none => some (.inl afterLbl) | some l => some (.inr l),
       (ost, c.var), mkStk s0 s1 s2 s3 s4 c.stk⟩ := by
  induction q generalizing mst sm with
  | push k f q ih =>
    have hu := upd_inr s0 s1 s2 s3 s4 sm k (f mst :: sm k)
    change TM2.stepAux (liftStmt afterLbl q) (ost, mst)
      (Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inr k) (f mst :: sm k)) = _
    rw [hu]
    exact ih mst (Function.update sm k (f mst :: sm k))
  | peek k f q ih =>
    exact ih (f mst (sm k).head?) sm
  | pop k f q ih =>
    have hu := upd_inr s0 s1 s2 s3 s4 sm k (sm k).tail
    change TM2.stepAux (liftStmt afterLbl q) (ost, f mst (sm k).head?)
      (Function.update (mkStk s0 s1 s2 s3 s4 sm) (.inr k) (sm k).tail) = _
    rw [hu]
    exact ih (f mst (sm k).head?) (Function.update sm k (sm k).tail)
  | load a q ih =>
    exact ih (a mst) sm
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases p mst <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

/- ### Full wrapper machine -/

section Wrapper

variable (init : Bool) (combine : Bool → Bool → Bool)
variable (M : FinTM2)
variable (eIn : M.Γ M.k₀ ≃ Bool)
variable (eOut : M.Γ M.k₁ ≃ Bool)

abbrev wrapState := OutState × M.σ
abbrev wrapLbl := OutLbl ⊕ M.Λ
abbrev wrapK := Fin 5 ⊕ M.K
abbrev wrapΓ : wrapK M → Type := Sum.elim (fun _ : Fin 5 => Bool) M.Γ

private def wrapInitOut : OutState := (.expectHead, .s0, false, false, .none, false, init)

private def copyLoopStmt (src dst : Fin 5) (self next : OutLbl) :
    TM2.Stmt (wrapΓ M) (wrapLbl M) (wrapState M) :=
  .pop (.inl src) (fun st o =>
    ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
  .branch (fun st => st.1.2.2.2.1)
    (.push (.inl dst) (fun st => st.1.2.2.2.2.2.1) (.goto fun _ => .inl self))
    (.goto fun _ => .inl next)

private def wrapM : wrapLbl M → TM2.Stmt (wrapΓ M) (wrapLbl M) (wrapState M)
  | .inr l => liftStmt .afterSub (M.m l)
  | .inl .scan =>
    .pop (.inl 0) (fun st o =>
      let os := st.1
      match o with
      | none => ((os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), st.2)
      | some b =>
        let (st', dst, x) := decStepBit (os.1, os.2.1, os.2.2.1) b
        ((st'.1, st'.2.1, st'.2.2, true, dst, x, os.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.branch (fun st => st.1.2.2.2.2.1 == .toBs)
        (.push (.inl 1) (fun st => st.1.2.2.2.2.2.1) (.goto fun _ => .inl .scan)) <|
       .branch (fun st => st.1.2.2.2.2.1 == .toAssign)
        (.push (.inl 2) (fun st => st.1.2.2.2.2.2.1) (.goto fun _ => .inl .scan)) <|
       .goto fun _ => .inl .scan) <|
    .branch (fun st => st.1.1 == .drainTrue)
      (.goto fun _ => .inl .revA1)
      (.load (fun st => ((st.1.1, st.1.2.1, st.1.2.2.1, false, .none, false, false), st.2)) <|
       .goto fun _ => .inl .clearEmit)
  | .inl .revA1 => copyLoopStmt M 2 3 .revA1 .revA2
  | .inl .revA2 => copyLoopStmt M 3 4 .revA2 .revA3
  | .inl .revA3 => copyLoopStmt M 4 2 .revA3 .revB1
  | .inl .revB1 => copyLoopStmt M 1 3 .revB1 .revB2
  | .inl .revB2 => copyLoopStmt M 3 4 .revB2 .revB3
  | .inl .revB3 => copyLoopStmt M 4 1 .revB3 .loopHead
  | .inl .loopHead =>
    .pop (.inl 1) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.push (.inl 1) (fun st => st.1.2.2.2.2.2.1) (.goto fun _ => .inl .splitHead))
      (.goto fun _ => .inl .clearEmit)
  | .inl .splitHead =>
    .pop (.inl 1) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.branch (fun st => st.1.2.2.2.2.2.1)
        (.goto fun _ => .inl .splitBit)
        (.goto fun _ => .inl .backupAssign))
      (.load (fun st => ((st.1.1, st.1.2.1, st.1.2.2.1, false, .none, false, false), st.2)) <|
       .goto fun _ => .inl .clearEmit)
  | .inl .splitBit =>
    .pop (.inl 1) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.push (.inl 4) (fun st => st.1.2.2.2.2.2.1) (.goto fun _ => .inl .splitHead))
      (.load (fun st => ((st.1.1, st.1.2.1, st.1.2.2.1, false, .none, false, false), st.2)) <|
       .goto fun _ => .inl .clearEmit)
  | .inl .backupAssign => copyLoopStmt M 2 3 .backupAssign .restorePushAssign
  | .inl .restorePushAssign =>
    .pop (.inl 3) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.push (.inl 2) (fun st => st.1.2.2.2.2.2.1) <|
       .branch (fun st => st.1.2.2.2.2.2.1)
         (pushBits [eIn.invFun false, eIn.invFun true, eIn.invFun true] (.goto fun _ => .inl .restorePushAssign))
         (pushBits [eIn.invFun false, eIn.invFun false, eIn.invFun true] (.goto fun _ => .inl .restorePushAssign)))
      (.goto fun _ => .inl .pushSep)
  | .inl .pushSep =>
    pushBits [eIn.invFun false, eIn.invFun false, eIn.invFun true] (.goto fun _ => .inl .pushBlk)
  | .inl .pushBlk =>
    .pop (.inl 4) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, o.getD false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1)
      (.branch (fun st => st.1.2.2.2.2.2.1)
        (pushBits [eIn.invFun false, eIn.invFun true, eIn.invFun true,
                   eIn.invFun false, eIn.invFun true, eIn.invFun true] (.goto fun _ => .inl .pushBlk))
        (pushBits [eIn.invFun false, eIn.invFun false, eIn.invFun true,
                   eIn.invFun false, eIn.invFun true, eIn.invFun true] (.goto fun _ => .inl .pushBlk)))
      (.goto fun _ => .inr M.main)
  | .inl .afterSub =>
    .pop (.inr M.k₁) (fun st o =>
      let res := match o with | none => false | some g => eOut.toFun g
      ((st.1.1, st.1.2.1, st.1.2.2.1, false, .none, false, combine st.1.2.2.2.2.2.2 res), st.2)) <|
    .goto fun _ => .inl .loopHead
  | .inl .clearEmit =>
    .pop (.inl 1) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1) (.goto fun _ => .inl .clearEmit) <|
    .pop (.inl 2) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1) (.goto fun _ => .inl .clearEmit) <|
    .pop (.inl 3) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1) (.goto fun _ => .inl .clearEmit) <|
    .pop (.inl 4) (fun st o =>
      ((st.1.1, st.1.2.1, st.1.2.2.1, o.isSome, .none, false, st.1.2.2.2.2.2.2), st.2)) <|
    .branch (fun st => st.1.2.2.2.1) (.goto fun _ => .inl .clearEmit) <|
    .push (.inl 0) (fun st => st.1.2.2.2.2.2.2) <|
    .load (fun _ => (wrapInitOut init, M.initialState)) .halt

def wrapTM : FinTM2 where
  K := wrapK M
  k₀ := .inl 0
  k₁ := .inl 0
  kDecidableEq := by letI := M.kDecidableEq; infer_instance
  kFin := by letI := M.kFin; infer_instance
  Γ := wrapΓ M
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := wrapLbl M
  main := .inl .scan
  ΛFin := by letI := M.ΛFin; infer_instance
  σ := wrapState M
  initialState := (wrapInitOut init, M.initialState)
  σFin := by letI := M.σFin; infer_instance
  m := wrapM init combine M eIn eOut

/- ### Simulation lemma for arbitrary subroutine `M` -/

private lemma wrap_sim_sub (ost : OutState) (s0 s1 s2 s3 s4 : List Bool)
    (t : ℕ) (c₁ c₂ : M.Cfg)
    (h : (flip bind M.step)^[t] (some c₁) = some c₂)
    (hl : c₁.l.isSome) (hh : c₂.l = none) :
    ∃ c₁l : M.Λ, c₁.l = some c₁l ∧
      (flip bind (TM2.step (wrapM init combine M eIn eOut)))^[t]
        (some ⟨some (Sum.inr c₁l), (ost, c₁.var), mkStk s0 s1 s2 s3 s4 c₁.stk⟩) =
      some ⟨some (Sum.inl OutLbl.afterSub), (ost, c₂.var), mkStk s0 s1 s2 s3 s4 c₂.stk⟩ := by
  let := M.kDecidableEq
  induction t generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp [hh] at hl
  | succ t ih =>
    rcases c₁ with ⟨c₁l_opt, c₁v, c₁s⟩
    cases c₁l_opt with
    | none => simp at hl
    | some l =>
      refine ⟨l, rfl, ?_⟩
      rw [Function.iterate_add_apply] at h
      have h1 : M.step ⟨some l, c₁v, c₁s⟩ = some (TM2.stepAux (M.m l) c₁v c₁s) := rfl
      change (flip bind M.step)^[t] (M.step ⟨some l, c₁v, c₁s⟩) = some c₂ at h
      rw [h1] at h
      have hstep : (flip bind (TM2.step (wrapM init combine M eIn eOut)))^[1]
          (some ⟨some (Sum.inr l), (ost, c₁v), mkStk s0 s1 s2 s3 s4 c₁s⟩) =
          some ⟨match (TM2.stepAux (M.m l) c₁v c₁s).l with
                | none => some (Sum.inl OutLbl.afterSub)
                | some l' => some (Sum.inr l'),
            (ost, (TM2.stepAux (M.m l) c₁v c₁s).var),
            mkStk s0 s1 s2 s3 s4 (TM2.stepAux (M.m l) c₁v c₁s).stk⟩ := by
        change some (TM2.stepAux (liftStmt OutLbl.afterSub (M.m l)) (ost, c₁v)
          (mkStk s0 s1 s2 s3 s4 c₁s)) = _
        rw [stepAux_liftStmt]
        dsimp only
        cases (TM2.stepAux (M.m l) c₁v c₁s).l <;> rfl
      cases hnext : (TM2.stepAux (M.m l) c₁v c₁s).l with
      | none =>
        have hbot : ∀ m, (flip bind M.step)^[m] none = none := fun m => by
          induction m with | zero => rfl | succ m ihm => exact ihm
        cases t with
        | zero =>
          change some (TM2.stepAux (M.m l) c₁v c₁s) = some c₂ at h
          cases h
          rw [hstep, hnext]
        | succ k =>
          have hnone : M.step (TM2.stepAux (M.m l) c₁v c₁s) = none := by
            rcases hcfg : TM2.stepAux (M.m l) c₁v c₁s with ⟨ll, vv, ss⟩
            rw [hcfg] at hnext
            dsimp only at hnext; subst hnext; rfl
          change (flip bind M.step)^[k] (M.step (TM2.stepAux (M.m l) c₁v c₁s)) = some c₂ at h
          rw [hnone, hbot] at h
          simp at h
      | some l' =>
        obtain ⟨l'', hl'', hrec⟩ := ih (TM2.stepAux (M.m l) c₁v c₁s) h (by simp [hnext])
        rw [hnext] at hl''; cases hl''
        rw [Function.iterate_add_apply, hstep]
        simpa [hnext] using hrec

end Wrapper

/- ### Outer loop lemmas and `isPolyTime_foldBlocksAcc` -/

section Proofs

variable (init : Bool) (combine : Bool → Bool → Bool)
variable (M : FinTM2)
variable (eIn : M.Γ M.k₀ ≃ Bool)
variable (eOut : M.Γ M.k₁ ≃ Bool)

private abbrev WStep := TM2.step (wrapM init combine M eIn eOut)

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma mkStk_empty_m (s0 s1 s2 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k))
    (hs0 : s0 = []) :
    mkStk s0 s1 s2 s3 s4 sm = mkStk [] s1 s2 s3 s4 sm := by
  subst hs0; rfl

private lemma wrap_clearEmit (os : OutState) (ms : M.σ) (s1 s2 s3 s4 : List Bool)
    (sm : ∀ k : M.K, List (M.Γ k)) :
    (flip bind (WStep init combine M eIn eOut))^[s1.length + s2.length + s3.length + s4.length + 1]
      (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] s1 s2 s3 s4 sm⟩) =
    some ⟨none, (wrapInitOut init, M.initialState), mkStk [os.2.2.2.2.2.2] [] [] [] [] sm⟩ := by
  let := M.kDecidableEq
  have hind : ∀ (n : ℕ) (os : OutState) (s1 s2 s3 s4 : List Bool),
      s1.length + s2.length + s3.length + s4.length = n →
      (flip bind (WStep init combine M eIn eOut))^[n + 1]
        (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] s1 s2 s3 s4 sm⟩) =
      some ⟨none, (wrapInitOut init, M.initialState), mkStk [os.2.2.2.2.2.2] [] [] [] [] sm⟩ := by
    intro n
    induction n with
    | zero =>
      intro os s1 s2 s3 s4 hn
      have h1 : s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h3 : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h4 : s4 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h1; subst h2; subst h3; subst h4
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.clearEmit))
        (os, ms) (mkStk [] [] [] [] [] sm)) = _
      dsimp only [wrapM]
      simp [TM2.stepAux, mkStk, mkFin5, upd_inl0, upd_inl1, upd_inl2, upd_inl3, upd_inl4]
    | succ n ih =>
      intro os s1 s2 s3 s4 hn
      rw [show (n + 1) + 1 = 1 + (n + 1) by omega]
      cases s1 with
      | cons a as =>
        have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
            (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] (a :: as) s2 s3 s4 sm⟩) =
            some ⟨some (Sum.inl OutLbl.clearEmit),
              ((os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2), ms),
              mkStk [] as s2 s3 s4 sm⟩ := by
          change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.clearEmit))
            (os, ms) (mkStk [] (a :: as) s2 s3 s4 sm)) = _
          dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
        exact step_iter_add' _ 1 (n + 1) _ _ _ hstep
          (ih _ as s2 s3 s4 (by simp only [List.length_cons] at hn ⊢; omega))
      | nil =>
        cases s2 with
        | cons a as =>
          have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
              (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] [] (a :: as) s3 s4 sm⟩) =
              some ⟨some (Sum.inl OutLbl.clearEmit),
                ((os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2), ms),
                mkStk [] [] as s3 s4 sm⟩ := by
            change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.clearEmit))
              (os, ms) (mkStk [] [] (a :: as) s3 s4 sm)) = _
            dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1, upd_inl2]
          exact step_iter_add' _ 1 (n + 1) _ _ _ hstep
            (ih _ [] as s3 s4 (by simp only [List.length_cons] at hn ⊢; omega))
        | nil =>
          cases s3 with
          | cons a as =>
            have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
                (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] [] [] (a :: as) s4 sm⟩) =
                some ⟨some (Sum.inl OutLbl.clearEmit),
                  ((os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2), ms),
                  mkStk [] [] [] as s4 sm⟩ := by
              change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.clearEmit))
                (os, ms) (mkStk [] [] [] (a :: as) s4 sm)) = _
              dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1, upd_inl2, upd_inl3]
            exact step_iter_add' _ 1 (n + 1) _ _ _ hstep
              (ih _ [] [] as s4 (by simp only [List.length_cons] at hn ⊢; omega))
          | nil =>
            cases s4 with
            | nil => simp at hn
            | cons a as =>
              have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
                  (some ⟨some (Sum.inl OutLbl.clearEmit), (os, ms), mkStk [] [] [] [] (a :: as) sm⟩) =
                  some ⟨some (Sum.inl OutLbl.clearEmit),
                    ((os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2), ms),
                    mkStk [] [] [] [] as sm⟩ := by
                change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.clearEmit))
                  (os, ms) (mkStk [] [] [] [] (a :: as) sm)) = _
                dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1, upd_inl2, upd_inl3, upd_inl4]
              exact step_iter_add' _ 1 (n + 1) _ _ _ hstep
                (ih _ [] [] [] as (by simp only [List.length_cons] at hn ⊢; omega))
  exact hind _ os s1 s2 s3 s4 rfl

private lemma undelimit_length_eq {bs blk rest : List Bool}
    (h : undelimit bs = some (blk, rest)) :
    bs.length = 2 * blk.length + 1 + rest.length := by
  induction bs using List.twoStepInduction generalizing blk rest with
  | nil => simp [undelimit] at h
  | singleton a =>
    cases a with
    | false =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
    | true => simp [undelimit] at h
  | cons_cons a b t ih _ =>
    cases a with
    | false =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp; omega
    | true =>
      simp only [undelimit] at h
      cases hu : undelimit t with
      | none => rw [hu] at h; simp at h
      | some p =>
        rw [hu] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have := ih hu; simp; omega

private lemma wrap_revA1 (os : OutState) (ms : M.σ) (s1 s2 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s2.length + 1]
        (some ⟨some (Sum.inl OutLbl.revA1), (os, ms), mkStk [] s1 s2 s3 s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.revA2), (os', ms), mkStk [] s1 [] (s2.reverse ++ s3) s4 sm⟩ := by
  let := M.kDecidableEq
  induction s2 generalizing os s3 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA1)) (os, ms) (mkStk [] s1 [] s3 s4 sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl2]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revA1), (os, ms), mkStk [] s1 (a :: as) s3 s4 sm⟩) =
        some ⟨some (Sum.inl OutLbl.revA1),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 as (a :: s3) s4 sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA1)) (os, ms) (mkStk [] s1 (a :: as) s3 s4 sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl2, upd_inl3]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s3)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_revA2 (os : OutState) (ms : M.σ) (s1 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s3.length + 1]
        (some ⟨some (Sum.inl OutLbl.revA2), (os, ms), mkStk [] s1 [] s3 s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.revA3), (os', ms), mkStk [] s1 [] [] (s3.reverse ++ s4) sm⟩ := by
  let := M.kDecidableEq
  induction s3 generalizing os s4 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA2)) (os, ms) (mkStk [] s1 [] [] s4 sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl3]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revA2), (os, ms), mkStk [] s1 [] (a :: as) s4 sm⟩) =
        some ⟨some (Sum.inl OutLbl.revA2),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 [] as (a :: s4) sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA2)) (os, ms) (mkStk [] s1 [] (a :: as) s4 sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl3, upd_inl4]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s4)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_revA3 (os : OutState) (ms : M.σ) (s1 s2 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s4.length + 1]
        (some ⟨some (Sum.inl OutLbl.revA3), (os, ms), mkStk [] s1 s2 [] s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.revB1), (os', ms), mkStk [] s1 (s4.reverse ++ s2) [] [] sm⟩ := by
  let := M.kDecidableEq
  induction s4 generalizing os s2 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA3)) (os, ms) (mkStk [] s1 s2 [] [] sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl4]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revA3), (os, ms), mkStk [] s1 s2 [] (a :: as) sm⟩) =
        some ⟨some (Sum.inl OutLbl.revA3),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 (a :: s2) [] as sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revA3)) (os, ms) (mkStk [] s1 s2 [] (a :: as) sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl4, upd_inl2]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s2)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_revB1 (os : OutState) (ms : M.σ) (s1 s2 s3 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s1.length + 1]
        (some ⟨some (Sum.inl OutLbl.revB1), (os, ms), mkStk [] s1 s2 s3 [] sm⟩) =
      some ⟨some (Sum.inl OutLbl.revB2), (os', ms), mkStk [] [] s2 (s1.reverse ++ s3) [] sm⟩ := by
  let := M.kDecidableEq
  induction s1 generalizing os s3 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB1)) (os, ms) (mkStk [] [] s2 s3 [] sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revB1), (os, ms), mkStk [] (a :: as) s2 s3 [] sm⟩) =
        some ⟨some (Sum.inl OutLbl.revB1),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] as s2 (a :: s3) [] sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB1)) (os, ms) (mkStk [] (a :: as) s2 s3 [] sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1, upd_inl3]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s3)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_revB2 (os : OutState) (ms : M.σ) (s2 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s3.length + 1]
        (some ⟨some (Sum.inl OutLbl.revB2), (os, ms), mkStk [] [] s2 s3 s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.revB3), (os', ms), mkStk [] [] s2 [] (s3.reverse ++ s4) sm⟩ := by
  let := M.kDecidableEq
  induction s3 generalizing os s4 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB2)) (os, ms) (mkStk [] [] s2 [] s4 sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl3]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revB2), (os, ms), mkStk [] [] s2 (a :: as) s4 sm⟩) =
        some ⟨some (Sum.inl OutLbl.revB2),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] [] s2 as (a :: s4) sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB2)) (os, ms) (mkStk [] [] s2 (a :: as) s4 sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl3, upd_inl4]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s4)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_revB3 (os : OutState) (ms : M.σ) (s1 s2 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s4.length + 1]
        (some ⟨some (Sum.inl OutLbl.revB3), (os, ms), mkStk [] s1 s2 [] s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.loopHead), (os', ms), mkStk [] (s4.reverse ++ s1) s2 [] [] sm⟩ := by
  let := M.kDecidableEq
  induction s4 generalizing os s1 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB3)) (os, ms) (mkStk [] s1 s2 [] [] sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl4]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.revB3), (os, ms), mkStk [] s1 s2 [] (a :: as) sm⟩) =
        some ⟨some (Sum.inl OutLbl.revB3),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] (a :: s1) s2 [] as sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.revB3)) (os, ms) (mkStk [] s1 s2 [] (a :: as) sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl4, upd_inl1]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s1)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_backupAssign (os : OutState) (ms : M.σ) (s1 s2 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s2.length + 1]
        (some ⟨some (Sum.inl OutLbl.backupAssign), (os, ms), mkStk [] s1 s2 s3 s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.restorePushAssign), (os', ms), mkStk [] s1 [] (s2.reverse ++ s3) s4 sm⟩ := by
  let := M.kDecidableEq
  induction s2 generalizing os s3 with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.backupAssign)) (os, ms) (mkStk [] s1 [] s3 s4 sm)) = _
    dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl2]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.backupAssign), (os, ms), mkStk [] s1 (a :: as) s3 s4 sm⟩) =
        some ⟨some (Sum.inl OutLbl.backupAssign),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 as (a :: s3) s4 sm⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.backupAssign)) (os, ms) (mkStk [] s1 (a :: as) s3 s4 sm)) = _
      dsimp only [wrapM, copyLoopStmt]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl2, upd_inl3]
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s3)
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    simpa [List.reverse_cons] using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec

private lemma wrap_restorePushAssign (os : OutState) (ms : M.σ)
    (s1 s2 s3 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s3.length + 1]
        (some ⟨some (Sum.inl OutLbl.restorePushAssign), (os, ms), mkStk [] s1 s2 s3 s4 sm⟩) =
      some ⟨some (Sum.inl OutLbl.pushSep), (os', ms),
        mkStk [] s1 (s3.reverse ++ s2) [] s4
          (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode s3.reverse) ++ sm M.k₀))⟩ := by
  let := M.kDecidableEq
  induction s3 generalizing os s2 sm with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.restorePushAssign))
      (os, ms) (mkStk [] s1 s2 [] s4 sm)) = _
    dsimp only [wrapM]
    simp [TM2.stepAux, mkStk, mkFin5, upd_inl3, bitEncode_list_bool_nil, Function.update_eq_self]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.restorePushAssign), (os, ms), mkStk [] s1 s2 (a :: as) s4 sm⟩) =
        some ⟨some (Sum.inl OutLbl.restorePushAssign),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 (a :: s2) as s4
            (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode [a]) ++ sm M.k₀))⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.restorePushAssign))
        (os, ms) (mkStk [] s1 s2 (a :: as) s4 sm)) = _
      dsimp only [wrapM]
      cases a <;>
        (simp [TM2.stepAux, mkStk, mkFin5, upd_inl3, upd_inl2, stepAux_pushBits,
           bitEncode_list_bool_cons, bitEncode_list_bool_nil];
         exact upd_inr _ _ _ _ _ _ _ _)
    obtain ⟨os', hacc, hrec⟩ := ih _ (a :: s2)
      (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode [a]) ++ sm M.k₀))
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    have h := step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec
    rw [h]
    congr 1; congr 1
    funext k; cases k with
    | inl i => fin_cases i <;> simp [mkStk, mkFin5, List.reverse_cons]
    | inr j =>
      by_cases hk : j = M.k₀
      · subst hk
        simp [mkStk, Function.update_self, List.reverse_cons, bitEncode_list_bool_append, List.append_assoc]
      · simp [mkStk, Function.update_of_ne hk]

private lemma wrap_pushSep (os : OutState) (ms : M.σ)
    (s1 s2 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    (flip bind (WStep init combine M eIn eOut))^[1]
      (some ⟨some (Sum.inl OutLbl.pushSep), (os, ms), mkStk [] s1 s2 [] s4 sm⟩) =
    some ⟨some (Sum.inl OutLbl.pushBlk), (os, ms),
      mkStk [] s1 s2 [] s4
        (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode [false]) ++ sm M.k₀))⟩ := by
  let := M.kDecidableEq
  change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.pushSep))
    (os, ms) (mkStk [] s1 s2 [] s4 sm)) = _
  dsimp only [wrapM]
  simp only [TM2.stepAux, mkStk, stepAux_pushBits, upd_inr,
    bitEncode_list_bool_cons, bitEncode_list_bool_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.map_cons, List.map_nil]
  rfl

private lemma wrap_pushBlk (os : OutState) (ms : M.σ)
    (s1 s2 s4 : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ os', os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
      (flip bind (WStep init combine M eIn eOut))^[s4.length + 1]
        (some ⟨some (Sum.inl OutLbl.pushBlk), (os, ms), mkStk [] s1 s2 [] s4 sm⟩) =
      some ⟨some (Sum.inr M.main), (os', ms),
        mkStk [] s1 s2 [] []
          (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode (s4.reverse.flatMap fun b => [true, b])) ++ sm M.k₀))⟩ := by
  let := M.kDecidableEq
  induction s4 generalizing os sm with
  | nil =>
    refine ⟨(os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.pushBlk))
      (os, ms) (mkStk [] s1 s2 [] [] sm)) = _
    dsimp only [wrapM]
    simp [TM2.stepAux, mkStk, mkFin5, upd_inl4, bitEncode_list_bool_nil, Function.update_eq_self]
  | cons a as ih =>
    have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
        (some ⟨some (Sum.inl OutLbl.pushBlk), (os, ms), mkStk [] s1 s2 [] (a :: as) sm⟩) =
        some ⟨some (Sum.inl OutLbl.pushBlk),
          ((os.1, os.2.1, os.2.2.1, true, .none, a, os.2.2.2.2.2.2), ms),
          mkStk [] s1 s2 [] as
            (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode [true, a]) ++ sm M.k₀))⟩ := by
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.pushBlk))
        (os, ms) (mkStk [] s1 s2 [] (a :: as) sm)) = _
      dsimp only [wrapM]
      cases a <;>
        (simp [TM2.stepAux, mkStk, mkFin5, upd_inl4, stepAux_pushBits,
           bitEncode_list_bool_cons, bitEncode_list_bool_nil];
         exact upd_inr _ _ _ _ _ _ _ _)
    obtain ⟨os', hacc, hrec⟩ := ih _
      (Function.update sm M.k₀ (List.map eIn.invFun (bitEncode [true, a]) ++ sm M.k₀))
    refine ⟨os', hacc, ?_⟩
    rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
    have h := step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hrec
    rw [h]
    congr 2
    funext k; cases k with
    | inl i => fin_cases i <;> rfl
    | inr j =>
      by_cases hk : j = M.k₀
      · subst hk
        simp [mkStk, Function.update_self, List.reverse_cons, List.flatMap_append,
          bitEncode_list_bool_append, List.append_assoc]
      · simp [mkStk, Function.update_of_ne hk]

private lemma delimit_eq_flatMap (blk : List Bool) :
    delimit blk = (blk.flatMap fun b => [true, b]) ++ [false] := by
  induction blk with
  | nil => rfl
  | cons a as ih =>
    simp [delimit, ih]

private lemma wrap_split (os : OutState) (ms : M.σ)
    (bs s2 blkRev : List Bool) (sm : ∀ k : M.K, List (M.Γ k)) :
    match undelimit bs with
    | none =>
      ∃ (t : ℕ) (os' : OutState) (s1' s4' : List Bool),
        t ≤ bs.length + 1 ∧ os'.2.2.2.2.2.2 = false ∧
        s1'.length + s4'.length ≤ bs.length + blkRev.length ∧
        (flip bind (WStep init combine M eIn eOut))^[t]
          (some ⟨some (Sum.inl OutLbl.splitHead), (os, ms), mkStk [] bs s2 [] blkRev sm⟩) =
        some ⟨some (Sum.inl OutLbl.clearEmit), (os', ms), mkStk [] s1' s2 [] s4' sm⟩
    | some (blk, rest) =>
      ∃ (t : ℕ) (os' : OutState),
        t ≤ bs.length + 1 ∧ os'.2.2.2.2.2.2 = os.2.2.2.2.2.2 ∧
        (flip bind (WStep init combine M eIn eOut))^[t]
          (some ⟨some (Sum.inl OutLbl.splitHead), (os, ms), mkStk [] bs s2 [] blkRev sm⟩) =
        some ⟨some (Sum.inl OutLbl.backupAssign), (os', ms),
          mkStk [] rest s2 [] (blk.reverse ++ blkRev) sm⟩ := by
  let := M.kDecidableEq
  induction bs using List.twoStepInduction generalizing os blkRev with
  | nil =>
    refine ⟨1, (os.1, os.2.1, os.2.2.1, false, .none, false, false), [], blkRev,
      by simp, rfl, by simp, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitHead))
      (os, ms) (mkStk [] [] s2 [] blkRev sm)) = _
    dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
  | singleton a =>
    cases a with
    | false =>
      refine ⟨1, (os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2),
        by simp, rfl, ?_⟩
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitHead))
        (os, ms) (mkStk [] [false] s2 [] blkRev sm)) = _
      dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
    | true =>
      have h1 : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.splitHead), (os, ms), mkStk [] [true] s2 [] blkRev sm⟩) =
          some ⟨some (Sum.inl OutLbl.splitBit),
            ((os.1, os.2.1, os.2.2.1, true, .none, true, os.2.2.2.2.2.2), ms),
            mkStk [] [] s2 [] blkRev sm⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitHead))
          (os, ms) (mkStk [] [true] s2 [] blkRev sm)) = _
        dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
      have h2 : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.splitBit),
            ((os.1, os.2.1, os.2.2.1, true, .none, true, os.2.2.2.2.2.2), ms),
            mkStk [] [] s2 [] blkRev sm⟩) =
          some ⟨some (Sum.inl OutLbl.clearEmit),
            ((os.1, os.2.1, os.2.2.1, false, .none, false, false), ms),
            mkStk [] [] s2 [] blkRev sm⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitBit))
          _ (mkStk [] [] s2 [] blkRev sm)) = _
        dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
      exact ⟨2, _, [], blkRev, by simp, rfl, by simp, step_iter_add' _ 1 1 _ _ _ h1 h2⟩
  | cons_cons a b rest ih _ =>
    cases a with
    | false =>
      refine ⟨1, (os.1, os.2.1, os.2.2.1, true, .none, false, os.2.2.2.2.2.2),
        by simp, rfl, ?_⟩
      change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitHead))
        (os, ms) (mkStk [] (false :: b :: rest) s2 [] blkRev sm)) = _
      dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
    | true =>
      have h1 : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.splitHead), (os, ms), mkStk [] (true :: b :: rest) s2 [] blkRev sm⟩) =
          some ⟨some (Sum.inl OutLbl.splitBit),
            ((os.1, os.2.1, os.2.2.1, true, .none, true, os.2.2.2.2.2.2), ms),
            mkStk [] (b :: rest) s2 [] blkRev sm⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitHead))
          (os, ms) (mkStk [] (true :: b :: rest) s2 [] blkRev sm)) = _
        dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
      have h2 : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.splitBit),
            ((os.1, os.2.1, os.2.2.1, true, .none, true, os.2.2.2.2.2.2), ms),
            mkStk [] (b :: rest) s2 [] blkRev sm⟩) =
          some ⟨some (Sum.inl OutLbl.splitHead),
            ((os.1, os.2.1, os.2.2.1, true, .none, b, os.2.2.2.2.2.2), ms),
            mkStk [] rest s2 [] (b :: blkRev) sm⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.splitBit))
          _ (mkStk [] (b :: rest) s2 [] blkRev sm)) = _
        dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1, upd_inl4]
      have h12 := step_iter_add' _ 1 1 _ _ _ h1 h2
      have hrec := ih ((os.1, os.2.1, os.2.2.1, true, .none, b, os.2.2.2.2.2.2)) (b :: blkRev)
      simp only [undelimit]
      cases hu : undelimit rest with
      | none =>
        rw [hu] at hrec
        obtain ⟨t, os', s1', s4', ht, hacc, hlens, hrun⟩ := hrec
        exact ⟨2 + t, os', s1', s4', by simp; omega, hacc, by simp at hlens ⊢; omega,
          step_iter_add' _ 2 t _ _ _ h12 hrun⟩
      | some p =>
        rw [hu] at hrec
        obtain ⟨t, os', ht, hacc, hrun⟩ := hrec
        refine ⟨2 + t, os', by simp; omega, hacc, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using step_iter_add' _ 2 t _ _ _ h12 hrun

private lemma wrap_scan (st : decCore) (hm : Bool) (dst : PushDst) (x acc : Bool)
    (xs bs assign : List Bool) (ms : M.σ) (sm : ∀ k : M.K, List (M.Γ k)) :
    ∃ (t' : DecTok) (v' : Bool) (dst' : PushDst) (x' : Bool) (acc' : Bool),
      let r := decFold st bs assign xs
      (acc' = if r.1.1 = .drainTrue then acc else false) ∧
      (flip bind (WStep init combine M eIn eOut))^[xs.length + 1]
        (some ⟨some (Sum.inl OutLbl.scan),
          ((st.1, st.2.1, st.2.2, hm, dst, x, acc), ms),
          mkStk xs bs assign [] [] sm⟩) =
      some ⟨some (Sum.inl (if r.1.1 = .drainTrue then OutLbl.revA1 else OutLbl.clearEmit)),
        ((r.1.1, t', v', false, dst', x', acc'), ms),
        mkStk [] r.2.1 r.2.2 [] [] sm⟩ := by
  let := M.kDecidableEq
  induction xs generalizing st hm dst x bs assign with
  | nil =>
    rcases st with ⟨ph, t, v⟩
    refine ⟨t, v, .none, false, if ph = .drainTrue then acc else false, rfl, ?_⟩
    change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.scan))
      ((ph, t, v, hm, dst, x, acc), ms) (mkStk [] bs assign [] [] sm)) = _
    dsimp only [wrapM]
    cases ph <;> (simp [TM2.stepAux, mkStk, mkFin5, upd_inl0, decFold]; try rfl)
  | cons a as ih =>
    rcases st with ⟨ph, t, v⟩
    cases hst : decStepBit (ph, t, v) a with
    | mk st' q =>
      rcases q with ⟨d, bx⟩
      have hstep : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.scan),
            ((ph, t, v, hm, dst, x, acc), ms),
            mkStk (a :: as) bs assign [] [] sm⟩) =
          some ⟨some (Sum.inl OutLbl.scan),
            ((st'.1, st'.2.1, st'.2.2, true, d, bx, acc), ms),
            mkStk as
              (match d with | .toBs => bx :: bs | _ => bs)
              (match d with | .toAssign => bx :: assign | _ => assign) [] [] sm⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.scan))
          ((ph, t, v, hm, dst, x, acc), ms) (mkStk (a :: as) bs assign [] [] sm)) = _
        dsimp only [wrapM]
        cases d <;>
          (simp [TM2.stepAux, mkStk, mkFin5, upd_inl0, upd_inl1, upd_inl2, hst];
           try rfl)
      obtain ⟨t', v', dst', x', acc', hacc, hih⟩ := ih st' true d bx
        (match d with | .toBs => bx :: bs | _ => bs)
        (match d with | .toAssign => bx :: assign | _ => assign)
      refine ⟨t', v', dst', x', acc', ?_, ?_⟩
      · cases d <;> simpa only [decFold, hst] using hacc
      · rw [show (a :: as).length + 1 = 1 + (as.length + 1) by simp; omega]
        cases d <;>
          (have h := step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hih;
           simpa only [decFold, hst] using h)

end Proofs

/-- General polynomial-time block-folding combinator:
given any `IsPolyTime pred`, folding `pred (delimit blk ++ assign)` over `delimit`-separated
blocks in `bs` is also in `IsPolyTime`. -/
theorem isPolyTime_foldBlocksAcc (init : Bool) (combine : Bool → Bool → Bool)
    {pred : List Bool → Bool} (hpred : IsPolyTime pred) :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with
      | none => false
      | some (bs, assign) => foldBlocksAcc combine false pred assign init bs.length bs) := by
  obtain ⟨cp⟩ := hpred
  let M : FinTM2 := cp.tm
  let := M.kDecidableEq
  let eIn : M.Γ M.k₀ ≃ Bool := cp.inputAlphabet
  let eOut : M.Γ M.k₁ ≃ Bool := cp.outputAlphabet
  let q : Polynomial ℕ := cp.time
  let emptyStk : ∀ k : M.K, List (M.Γ k) := fun _ => []
  have hsub_run : ∀ w : List Bool, ∃ tw : ℕ,
      (flip bind M.step)^[tw]
        (some (initList M (List.map eIn.invFun (bitEncode w)))) =
        some (haltList M (List.map eOut.invFun [pred w])) ∧
      tw ≤ q.eval (bitEncode w).length := by
    intro w
    obtain ⟨⟨tw, htw⟩, hle⟩ := cp.outputsFun w
    refine ⟨tw, ?_, hle⟩
    exact htw
  -- Main loop induction on `fuel`
  have hloop : ∀ (fuel : ℕ) (os : OutState) (bs assign : List Bool) (N : ℕ),
      bs.length ≤ fuel → bs.length ≤ N → assign.length ≤ N →
      ∃ t : ℕ,
        (flip bind (WStep init combine M eIn eOut))^[t]
          (some ⟨some (Sum.inl OutLbl.loopHead), (os, M.initialState),
            mkStk [] bs assign [] [] emptyStk⟩) =
        some ⟨none, (wrapInitOut init, M.initialState),
          mkStk [foldBlocksAcc combine false pred assign os.2.2.2.2.2.2 fuel bs] [] [] [] [] emptyStk⟩ ∧
        t ≤ (bs.length + 1) * (5 * N + 8 + q.eval (9 * N + 3)) + 2 * N + 2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro os bs assign N hbf _ hassign
      have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hbs
      have h1 : (flip bind (WStep init combine M eIn eOut))^[1]
          (some ⟨some (Sum.inl OutLbl.loopHead), (os, M.initialState),
            mkStk [] [] assign [] [] emptyStk⟩) =
          some ⟨some (Sum.inl OutLbl.clearEmit),
            ((os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), M.initialState),
            mkStk [] [] assign [] [] emptyStk⟩ := by
        change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.loopHead))
          (os, M.initialState) (mkStk [] [] assign [] [] emptyStk)) = _
        dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
      have hcl := wrap_clearEmit init combine M eIn eOut
        (os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2) M.initialState
        [] assign [] [] emptyStk
      simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hcl
      refine ⟨1 + (assign.length + 1), ?_, by simp; omega⟩
      simpa [foldBlocksAcc] using step_iter_add' _ 1 (assign.length + 1) _ _ _ h1 hcl
    | succ fuel ih =>
      intro os bs assign N hbf hbsN hassignN
      cases bs with
      | nil =>
        have h1 : (flip bind (WStep init combine M eIn eOut))^[1]
            (some ⟨some (Sum.inl OutLbl.loopHead), (os, M.initialState),
              mkStk [] [] assign [] [] emptyStk⟩) =
            some ⟨some (Sum.inl OutLbl.clearEmit),
              ((os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2), M.initialState),
              mkStk [] [] assign [] [] emptyStk⟩ := by
          change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.loopHead))
            (os, M.initialState) (mkStk [] [] assign [] [] emptyStk)) = _
          dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
        have hcl := wrap_clearEmit init combine M eIn eOut
          (os.1, os.2.1, os.2.2.1, false, .none, false, os.2.2.2.2.2.2) M.initialState
          [] assign [] [] emptyStk
        simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hcl
        refine ⟨1 + (assign.length + 1), ?_, by simp; omega⟩
        simpa [foldBlocksAcc] using step_iter_add' _ 1 (assign.length + 1) _ _ _ h1 hcl
      | cons hd tl =>
        have hhead : (flip bind (WStep init combine M eIn eOut))^[1]
            (some ⟨some (Sum.inl OutLbl.loopHead), (os, M.initialState),
              mkStk [] (hd :: tl) assign [] [] emptyStk⟩) =
            some ⟨some (Sum.inl OutLbl.splitHead),
              ((os.1, os.2.1, os.2.2.1, true, .none, hd, os.2.2.2.2.2.2), M.initialState),
              mkStk [] (hd :: tl) assign [] [] emptyStk⟩ := by
          change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.loopHead))
            (os, M.initialState) (mkStk [] (hd :: tl) assign [] [] emptyStk)) = _
          dsimp only [wrapM]; simp [TM2.stepAux, mkStk, mkFin5, upd_inl1]
        have hsp := wrap_split init combine M eIn eOut
          (os.1, os.2.1, os.2.2.1, true, .none, hd, os.2.2.2.2.2.2) M.initialState
          (hd :: tl) assign [] emptyStk
        simp only [foldBlocksAcc]
        cases hu : undelimit (hd :: tl) with
        | none =>
          rw [hu] at hsp
          obtain ⟨tsp, osp, s1', s4', htsp, hacc_sp, hlens, hrun_sp⟩ := hsp
          have hcl := wrap_clearEmit init combine M eIn eOut osp M.initialState s1' assign [] s4' emptyStk
          refine ⟨1 + (tsp + (s1'.length + assign.length + 0 + s4'.length + 1)), ?_, ?_⟩
          · have h := step_iter_add' _ 1 tsp _ _ _ hhead hrun_sp
            have h' := step_iter_add' _ (1 + tsp) (s1'.length + assign.length + 0 + s4'.length + 1) _ _ _ h
              (by simpa [hacc_sp] using hcl)
            simpa [hacc_sp, Nat.add_assoc] using h'
          · simp only [List.length_nil, Nat.add_zero] at hlens ⊢
            nlinarith
        | some p =>
          rw [hu] at hsp
          rcases p with ⟨blk, rest⟩
          obtain ⟨tsp, osp, htsp, hacc_sp, hrun_sp⟩ := hsp
          simp only [List.append_nil] at hrun_sp
          have hlen_decomp : (hd :: tl).length = 2 * blk.length + 1 + rest.length := by
            have := undelimit_length_eq hu
            omega
          obtain ⟨osb, hacc_b, hrun_b⟩ := wrap_backupAssign init combine M eIn eOut osp M.initialState
            rest assign [] blk.reverse emptyStk
          simp only [List.append_nil] at hrun_b
          obtain ⟨osr, hacc_r, hrun_r⟩ := wrap_restorePushAssign init combine M eIn eOut osb M.initialState
            rest [] assign.reverse blk.reverse emptyStk
          simp only [List.reverse_reverse, List.append_nil] at hrun_r
          have hrun_sep := wrap_pushSep init combine M eIn eOut osr M.initialState
            rest assign blk.reverse
            (Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀))
          obtain ⟨osblk, hacc_blk, hrun_blk⟩ := wrap_pushBlk init combine M eIn eOut osr M.initialState
            rest assign blk.reverse
            (Function.update (Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀))
              M.k₀ (List.map eIn.invFun (bitEncode [false]) ++
                Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀) M.k₀))
          simp only [List.reverse_reverse] at hrun_blk
          let w := delimit blk ++ assign
          have hstk_eq :
              Function.update
                (Function.update (Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀))
                  M.k₀ (List.map eIn.invFun (bitEncode [false]) ++
                    Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀) M.k₀))
                M.k₀ (List.map eIn.invFun (bitEncode (blk.flatMap fun b => [true, b])) ++
                  Function.update (Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀))
                    M.k₀ (List.map eIn.invFun (bitEncode [false]) ++
                      Function.update emptyStk M.k₀ (List.map eIn.invFun (bitEncode assign) ++ emptyStk M.k₀) M.k₀) M.k₀) =
              (initList M (List.map eIn.invFun (bitEncode w))).stk := by
            funext k
            by_cases hk : k = M.k₀
            · subst hk
              simp only [Function.update_self, initList, w, delimit_eq_flatMap,
                bitEncode_list_bool_append, emptyStk, List.map_append, List.append_assoc,
                List.append_nil]
              rfl
            · rw [Function.update_of_ne hk, Function.update_of_ne hk, Function.update_of_ne hk]
              simp [initList, emptyStk, hk]
          rw [hstk_eq] at hrun_blk
          obtain ⟨tw, htw_run, htw_le⟩ := hsub_run w
          have htw_le' : tw ≤ q.eval (9 * N + 3) := by
            refine le_trans htw_le (poly_eval_mono q ?_)
            have hbw : (bitEncode w).length = 3 * w.length := bitEncode_list_bool_length w
            have hw : w.length = 2 * blk.length + 1 + assign.length := by
              simp [w, length_delimit]
            omega
          obtain ⟨c₁l, hc₁l, hsim⟩ := wrap_sim_sub init combine M eIn eOut osblk [] rest assign [] []
            tw (initList M (List.map eIn.invFun (bitEncode w)))
            (haltList M (List.map eOut.invFun [pred w])) htw_run rfl rfl
          have hmain : c₁l = M.main := by
            change some M.main = some c₁l at hc₁l; exact (Option.some.inj hc₁l).symm
          subst hmain
          have hafter : (flip bind (WStep init combine M eIn eOut))^[1]
              (some ⟨some (Sum.inl OutLbl.afterSub),
                (osblk, (haltList M (List.map eOut.invFun [pred w])).var),
                mkStk [] rest assign [] [] (haltList M (List.map eOut.invFun [pred w])).stk⟩) =
              some ⟨some (Sum.inl OutLbl.loopHead),
                ((osblk.1, osblk.2.1, osblk.2.2.1, false, .none, false,
                  combine os.2.2.2.2.2.2 (pred w)), M.initialState),
                mkStk [] rest assign [] [] emptyStk⟩ := by
            change some (TM2.stepAux (wrapM init combine M eIn eOut (Sum.inl OutLbl.afterSub))
              _ _) = _
            dsimp only [wrapM, haltList]
            simp only [TM2.stepAux, mkStk, hacc_blk, hacc_r, hacc_b, hacc_sp]
            congr 1; congr 1
            · congr 1; simp [List.map_cons, List.map_nil, eOut.apply_symm_apply]
            · funext k; cases k with
              | inl i => simp [Function.update, mkStk]
              | inr j =>
                by_cases hj : j = M.k₁
                · subst hj; simp [Function.update, emptyStk, mkStk]
                · simp [Function.update, hj, emptyStk, mkStk]
          obtain ⟨trest, hrest_run, hrest_le⟩ := ih
            (osblk.1, osblk.2.1, osblk.2.2.1, false, .none, false, combine os.2.2.2.2.2.2 (pred w))
            rest assign N (by omega) (by omega) hassignN
          let tIter := 1 + tsp + (assign.length + 1) + (assign.length + 1) + 1 + (blk.length + 1) + tw + 1
          have hiter : (flip bind (WStep init combine M eIn eOut))^[tIter]
              (some ⟨some (Sum.inl OutLbl.loopHead), (os, M.initialState),
                mkStk [] (hd :: tl) assign [] [] emptyStk⟩) =
              some ⟨some (Sum.inl OutLbl.loopHead),
                ((osblk.1, osblk.2.1, osblk.2.2.1, false, .none, false,
                  combine os.2.2.2.2.2.2 (pred w)), M.initialState),
                mkStk [] rest assign [] [] emptyStk⟩ := by
            have s1 := step_iter_add' _ 1 tsp _ _ _ hhead hrun_sp
            have s2 := step_iter_add' _ _ (assign.length + 1) _ _ _ s1 hrun_b
            have s3 := step_iter_add' _ _ (assign.length + 1) _ _ _ s2
              (by simpa [List.length_reverse] using hrun_r)
            have s4 := step_iter_add' _ _ 1 _ _ _ s3 hrun_sep
            have s5 := step_iter_add' _ _ (blk.length + 1) _ _ _ s4
              (by simpa [List.length_reverse] using hrun_blk)
            have s6 := step_iter_add' _ _ tw _ _ _ s5 hsim
            have s7 := step_iter_add' _ _ 1 _ _ _ s6 hafter
            simpa [tIter, Nat.add_assoc] using s7
          refine ⟨tIter + trest, ?_, ?_⟩
          · exact step_iter_add' _ tIter trest _ _ _ hiter hrest_run
          · have hiter_le : tIter ≤ 5 * N + 8 + q.eval (9 * N + 3) := by
              simp only [tIter]; omega
            have hstep_le : (rest.length + 1) + 1 ≤ (hd :: tl).length + 1 := by
              simp only [List.length_cons] at hlen_decomp ⊢; omega
            nlinarith
  -- Assemble the full polynomial-time machine
  let totalPoly : Polynomial ℕ :=
    (Polynomial.X + 1) * (5 * Polynomial.X + 8 + q.comp (9 * Polynomial.X + 3)) + 15 * Polynomial.X + 12
  refine ⟨{
    tm := wrapTM init combine M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun v => by
      have h_exists : ∃ steps,
          (flip bind (wrapTM init combine M eIn eOut).step)^[steps]
            (some (initList (wrapTM init combine M eIn eOut)
              (List.map (Equiv.refl Bool).invFun (bitEncode v)))) =
            Option.map (haltList (wrapTM init combine M eIn eOut))
              (some (List.map (Equiv.refl Bool).invFun
                [match undelimit v with
                 | none => false
                 | some (bs, assign) => foldBlocksAcc combine false pred assign init bs.length bs])) ∧
          steps ≤ totalPoly.eval (BitstringEncoding.toEncoding.encode v).length := by
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        have hinit : initList (wrapTM init combine M eIn eOut) (bitEncode v) =
            ⟨some (Sum.inl OutLbl.scan), (wrapInitOut init, M.initialState),
              mkStk (bitEncode v) [] [] [] [] emptyStk⟩ := by
          unfold initList; dsimp [wrapTM]; congr 1
          funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl
        have hhalt : ∀ b : Bool, haltList (wrapTM init combine M eIn eOut) [b] =
            ⟨none, (wrapInitOut init, M.initialState), mkStk [b] [] [] [] [] emptyStk⟩ := fun b => by
          unfold haltList; dsimp [wrapTM]; congr 1
          funext k; cases k with | inl i => fin_cases i <;> rfl | inr _ => rfl
        obtain ⟨t', v', dst', x', acc', hacc_sc, hscan⟩ :=
          wrap_scan init combine M eIn eOut (.expectHead, .s0, false) false .none false init
            (bitEncode v) [] [] M.initialState emptyStk
        have hf := decFold_expectHead v [] []
        have ⟨hl1, hl2⟩ := decFold_lens_le (.expectHead, .s0, false) [] [] (bitEncode v)
        simp only [List.length_nil, Nat.zero_add] at hl1 hl2
        let N := (bitEncode v).length
        have htotal_eval : totalPoly.eval N =
            (N + 1) * (5 * N + 8 + q.eval (9 * N + 3)) + 15 * N + 12 := by
          simp [totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
            Polynomial.eval_ofNat, Polynomial.eval_X]
        cases hv : undelimit v with
        | none =>
          rw [hv] at hf
          simp only [hf, ↓reduceIte] at hscan hacc_sc
          have hcl := wrap_clearEmit init combine M eIn eOut
            ((decFold (.expectHead, .s0, false) [] [] (bitEncode v)).1.1, t', v', false, dst', x', acc')
            M.initialState
            (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.1
            (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.2 [] [] emptyStk
          have hall := step_iter_add' _ _ _ _ _ _ hscan hcl
          refine ⟨(bitEncode v).length + 1 +
            ((decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.1.length +
             (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.2.length + 0 + 0 + 1), ?_, ?_⟩
          · have hgoal : (flip bind (wrapTM init combine M eIn eOut).step)^[
                (bitEncode v).length + 1 +
                ((decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.1.length +
                 (decFold (.expectHead, .s0, false) [] [] (bitEncode v)).2.2.length + 0 + 0 + 1)]
                (some (initList (wrapTM init combine M eIn eOut) (bitEncode v))) =
                some (haltList (wrapTM init combine M eIn eOut) [false]) := by
              rw [hinit, hhalt]
              simp only [Nat.add_zero, wrapInitOut]
              rw [hacc_sc] at hall
              exact hall
            erw [hmap_id, hmap_id]; exact hgoal
          · change _ ≤ totalPoly.eval N
            rw [htotal_eval]; simp only [List.length_nil, Nat.add_zero] at *; nlinarith
        | some p =>
          rw [hv] at hf
          rcases p with ⟨bs, assign⟩
          obtain ⟨hph, hbs, hassign⟩ := hf
          simp only [List.append_nil] at hbs hassign
          simp only [hph, ↓reduceIte, hbs, hassign] at hscan hacc_sc
          obtain ⟨osA1, hA1, rA1⟩ := wrap_revA1 init combine M eIn eOut
            (.drainTrue, t', v', false, dst', x', acc') M.initialState
            bs.reverse assign.reverse [] [] emptyStk
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rA1
          obtain ⟨osA2, hA2, rA2⟩ := wrap_revA2 init combine M eIn eOut osA1 M.initialState
            bs.reverse assign [] emptyStk
          simp only [List.append_nil] at rA2
          obtain ⟨osA3, hA3, rA3⟩ := wrap_revA3 init combine M eIn eOut osA2 M.initialState
            bs.reverse [] assign.reverse emptyStk
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rA3
          obtain ⟨osB1, hB1, rB1⟩ := wrap_revB1 init combine M eIn eOut osA3 M.initialState
            bs.reverse assign [] emptyStk
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rB1
          obtain ⟨osB2, hB2, rB2⟩ := wrap_revB2 init combine M eIn eOut osB1 M.initialState
            assign bs [] emptyStk
          simp only [List.append_nil] at rB2
          obtain ⟨osB3, hB3, rB3⟩ := wrap_revB3 init combine M eIn eOut osB2 M.initialState
            [] assign bs.reverse emptyStk
          simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rB3
          have hacc_init : osB3.2.2.2.2.2.2 = init := by
            rw [hB3, hB2, hB1, hA3, hA2, hA1, hacc_sc]
          have hbs_le : bs.length ≤ N := by
            have := undelimit_length_eq hv
            have : (bitEncode v).length = 3 * v.length := bitEncode_list_bool_length v
            omega
          have hassign_le : assign.length ≤ N := by
            have := undelimit_length_eq hv
            have : (bitEncode v).length = 3 * v.length := bitEncode_list_bool_length v
            omega
          obtain ⟨tL, hL_run, hL_le⟩ := hloop bs.length osB3 bs assign N le_rfl hbs_le hassign_le
          have hall := step_iter_add' _ _ _ _ _ _ hscan <|
            step_iter_add' _ _ _ _ _ _ rA1 <|
            step_iter_add' _ _ _ _ _ _ rA2 <|
            step_iter_add' _ _ _ _ _ _ rA3 <|
            step_iter_add' _ _ _ _ _ _ rB1 <|
            step_iter_add' _ _ _ _ _ _ rB2 <|
            step_iter_add' _ _ _ _ _ _ rB3 hL_run
          let tAll := (bitEncode v).length + 1 +
            ((assign.length + 1) + ((assign.length + 1) + ((assign.length + 1) +
             ((bs.length + 1) + ((bs.length + 1) + ((bs.length + 1) + tL))))))
          refine ⟨tAll, ?_, ?_⟩
          · have hgoal : (flip bind (wrapTM init combine M eIn eOut).step)^[tAll]
                (some (initList (wrapTM init combine M eIn eOut) (bitEncode v))) =
                some (haltList (wrapTM init combine M eIn eOut)
                  [foldBlocksAcc combine false pred assign init bs.length bs]) := by
              rw [hinit, hhalt]
              rw [hacc_init] at hall
              exact hall
            erw [hmap_id, hmap_id]; exact hgoal
          · change tAll ≤ totalPoly.eval N
            rw [htotal_eval]
            simp only [tAll] at *
            nlinarith
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩


end R13_H2_FoldTM

/- ==================== Final Unconditional Proof of H1 ==================== -/

namespace R13_H2_QBF_H1_Full

open ComplexityTheory BitstringEncoding

abbrev Literal := ℕ × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause

def evalCNF (assign : List Bool) (φ : CNF) : Bool :=
  φ.all fun clause =>
    clause.any fun lit =>
      let val := assign.getD lit.1 false
      if lit.2 then val else !val

def evalLitRaw (assign l : List Bool) : Bool :=
  match undelimit l with
  | some (varBits, [isPos]) =>
    let val := R13_H2_CNF_TM.lookupUnary varBits assign
    if isPos then val else !val
  | _ => false

def evalLitPair (v : List Bool) : Bool :=
  match undelimit v with
  | none => false
  | some (l, assign) => evalLitRaw assign l

def evalClauseAcc (assign c : List Bool) : Bool :=
  R13_H2_FoldTM.foldBlocksAcc Bool.or false evalLitPair assign false c.length c

def evalClausePair (v : List Bool) : Bool :=
  match undelimit v with
  | none => false
  | some (c, assign) => evalClauseAcc assign c

def evalCNF_unary (assign enc : List Bool) : Bool :=
  R13_H2_FoldTM.foldBlocksAcc Bool.and false evalClausePair assign true enc.length enc

def encLit (lit : Literal) : List Bool :=
  delimit (List.replicate lit.1 false) ++ [lit.2]

def encClause (c : Clause) : List Bool :=
  (c.map (delimit ∘ encLit)).flatten

def encCNF (φ : CNF) : List Bool :=
  (φ.map (delimit ∘ encClause)).flatten

private lemma foldBlocksAcc_or_encClause (assign : List Bool) (c : Clause)
    (acc : Bool) (fuel : ℕ) (hfuel : c.length ≤ fuel) :
    R13_H2_FoldTM.foldBlocksAcc Bool.or false evalLitPair assign acc fuel (encClause c) =
      (acc || c.any (fun lit => let val := assign.getD lit.1 false; if lit.2 then val else !val)) := by
  induction c generalizing acc fuel with
  | nil => cases fuel <;> simp [encClause, R13_H2_FoldTM.foldBlocksAcc]
  | cons lit rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hlit : evalLitPair (delimit (encLit lit) ++ assign) =
          (let val := assign.getD lit.1 false; if lit.2 then val else !val) := by
        simp [evalLitPair, evalLitRaw, encLit, undelimit_delimit, R13_H2_CNF_TM.lookupUnary_eq_getD]
      have hne : delimit (encLit lit) ++ encClause rest ≠ [] := by
        cases encLit lit <;> simp [delimit]
      have hstep : R13_H2_FoldTM.foldBlocksAcc Bool.or false evalLitPair assign acc (fuel + 1)
          (delimit (encLit lit) ++ encClause rest) =
          R13_H2_FoldTM.foldBlocksAcc Bool.or false evalLitPair assign
            (acc || evalLitPair (delimit (encLit lit) ++ assign)) fuel (encClause rest) := by
        cases h : delimit (encLit lit) ++ encClause rest with
        | nil => exact absurd h hne
        | cons hd tl =>
          simp only [R13_H2_FoldTM.foldBlocksAcc, ← h, undelimit_delimit]
      change R13_H2_FoldTM.foldBlocksAcc Bool.or false evalLitPair assign acc (fuel + 1)
        (delimit (encLit lit) ++ encClause rest) = _
      rw [hstep, hlit, ih _ fuel (by simpa using hfuel), List.any_cons, Bool.or_assoc]

private lemma foldBlocksAcc_and_encCNF (assign : List Bool) (φ : CNF)
    (acc : Bool) (fuel : ℕ) (hfuel : φ.length ≤ fuel) :
    R13_H2_FoldTM.foldBlocksAcc Bool.and false evalClausePair assign acc fuel (encCNF φ) =
      (acc && evalCNF assign φ) := by
  induction φ generalizing acc fuel with
  | nil => cases fuel <;> simp [encCNF, evalCNF, R13_H2_FoldTM.foldBlocksAcc]
  | cons c rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hcl : evalClausePair (delimit (encClause c) ++ assign) =
          c.any (fun lit => let val := assign.getD lit.1 false; if lit.2 then val else !val) := by
        have hlen : c.length ≤ (encClause c).length := by
          induction c with
          | nil => simp
          | cons lit ls ihl =>
            simp only [encClause, List.map_cons, Function.comp_apply, List.flatten_cons,
              List.length_append, length_delimit, List.length_cons] at *
            omega
        simpa [evalClausePair, evalClauseAcc, undelimit_delimit] using
          foldBlocksAcc_or_encClause assign c false (encClause c).length hlen
      have hne : delimit (encClause c) ++ encCNF rest ≠ [] := by
        cases encClause c <;> simp [delimit]
      have hstep : R13_H2_FoldTM.foldBlocksAcc Bool.and false evalClausePair assign acc (fuel + 1)
          (delimit (encClause c) ++ encCNF rest) =
          R13_H2_FoldTM.foldBlocksAcc Bool.and false evalClausePair assign
            (acc && evalClausePair (delimit (encClause c) ++ assign)) fuel (encCNF rest) := by
        cases h : delimit (encClause c) ++ encCNF rest with
        | nil => exact absurd h hne
        | cons hd tl =>
          simp only [R13_H2_FoldTM.foldBlocksAcc, ← h, undelimit_delimit]
      change R13_H2_FoldTM.foldBlocksAcc Bool.and false evalClausePair assign acc (fuel + 1)
        (delimit (encClause c) ++ encCNF rest) = _
      rw [hstep, hcl, ih _ fuel (by simpa using hfuel)]
      simp only [evalCNF, List.all_cons, Bool.and_assoc]

theorem evalCNF_unary_encCNF (assign : List Bool) (φ : CNF) :
    evalCNF_unary assign (encCNF φ) = evalCNF assign φ := by
  have hlen : φ.length ≤ (encCNF φ).length := by
    induction φ with
    | nil => simp
    | cons c cs ih =>
      simp only [encCNF, List.map_cons, Function.comp_apply, List.flatten_cons,
        List.length_append, length_delimit, List.length_cons] at *
      omega
  simpa [evalCNF_unary] using foldBlocksAcc_and_encCNF assign φ true (encCNF φ).length hlen

def unwrapWitnesses (k : ℕ) (v : List Bool) : Option (List Bool × List Bool) :=
  Nat.rec (motive := fun _ => List Bool → Option (List Bool × List Bool))
    (fun x => some (x, []))
    (fun _ prev v => match undelimit v with
      | none => none
      | some (x, w) => (prev x).map fun p => (p.1, p.2 ++ w))
    k v

private theorem unwrapWitnesses_succ (k : ℕ) (v : List Bool) :
    unwrapWitnesses (k + 1) v =
      match undelimit v with
      | none => none
      | some (x, w) => (unwrapWitnesses k x).map fun p => (p.1, p.2 ++ w) :=
  rfl

def qbfBase_unary (k : ℕ) (v : List Bool) : Bool :=
  match unwrapWitnesses k v with
  | none => false
  | some (enc, assign) => evalCNF_unary assign enc

private lemma isPolyTime_comp' {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨cf⟩ := hf
  obtain ⟨cg⟩ := hg
  exact TM2CompProof.comp cf cg

theorem isPolyTime_unwrap_isSome (k : ℕ) :
    IsPolyTime (fun v : List Bool => (unwrapWitnesses k v).isSome) := by
  induction k with
  | zero =>
    have h := R13_H1_Binop.isPolyTime_not R13_H1_Closures.isPolyTime_const_false
    convert h using 1; ext v; simp [unwrapWitnesses]
  | succ k ih =>
    have h := R13_H1_Binop.isPolyTime_and R13_H1_Closures.isPolyTime_undelimit_isSome
      (isPolyTime_comp' R13_H1_Closures.isPolyTime_undelimit_fst ih)
    convert h using 1; ext v
    cases hv : undelimit v with
    | none => simp [unwrapWitnesses_succ, hv]
    | some p => simp [unwrapWitnesses_succ, hv]

theorem isPolyTime_unwrap_fst (k : ℕ) :
    IsPolyTime (fun v : List Bool =>
      match unwrapWitnesses k v with | none => [] | some (enc, _) => enc) := by
  induction k with
  | zero => exact isPolyTime_id
  | succ k ih =>
    have h := R13_H1_IteList.isPolyTime_ite_list_nil R13_H1_Closures.isPolyTime_undelimit_isSome
      (isPolyTime_comp' R13_H1_Closures.isPolyTime_undelimit_fst ih)
    convert h using 1; ext v
    cases hv : undelimit v with
    | none => simp [unwrapWitnesses_succ, hv]
    | some p =>
      simp only [unwrapWitnesses_succ, hv, Option.isSome_some, ↓reduceIte, Function.comp_apply]
      cases unwrapWitnesses k p.1 <;> simp

theorem isPolyTime_unwrap_snd (k : ℕ) :
    IsPolyTime (fun v : List Bool =>
      match unwrapWitnesses k v with | none => [] | some (_, assign) => assign) := by
  induction k with
  | zero =>
    have h := R13_H1_IteList.isPolyTime_ite_list_nil R13_H1_Closures.isPolyTime_const_false isPolyTime_id
    convert h using 1; ext v; simp [unwrapWitnesses]
  | succ k ih =>
    have h := R13_H1_IteList.isPolyTime_ite_list_nil (isPolyTime_unwrap_isSome (k + 1))
      (R13_H1_Append.isPolyTime_append_pair
        (isPolyTime_comp' R13_H1_Closures.isPolyTime_undelimit_fst ih)
        R13_H1_Lift.isPolyTime_undelimit_snd)
    convert h using 1; ext v
    cases hv : undelimit v with
    | none => simp [unwrapWitnesses_succ, hv]
    | some p =>
      simp only [unwrapWitnesses_succ, hv, Option.isSome_map, Function.comp_apply]
      cases hp : unwrapWitnesses k p.1 <;> simp

private lemma lookupUnary_eq (vs assign : List Bool) :
    R13_H2_CNF_TM.lookupUnary vs assign = R13_H2_Lit_Eval.lookupUnary vs assign := by
  induction vs generalizing assign with
  | nil => cases assign <;> rfl
  | cons _ vs ih => cases assign with | nil => rfl | cons _ bs => exact ih bs

theorem isPolyTime_evalLit_pair : IsPolyTime evalLitPair := by
  have hlkp : IsPolyTime (fun v : List Bool =>
      match undelimit v with | none => false | some (vs, assign) => R13_H2_Lit_Eval.lookupUnary vs assign) := by
    convert R13_H2_CNF_TM.isPolyTime_lookup_pair using 1
    ext v; cases undelimit v with | none => rfl | some p => simp [lookupUnary_eq]
  have h := R13_H2_Lit_Eval.isPolyTime_evalLit_pair_of_toolkit
    (fun hf hg => isPolyTime_comp' hf hg)
    (fun hf => R13_H1_Binop.isPolyTime_not hf)
    (fun hf hg => R13_H1_Binop.isPolyTime_and hf hg)
    (fun hg h1 h2 => R13_H1_Binop.isPolyTime_ite_bool hg h1 h2)
    R13_H1_Closures.isPolyTime_undelimit_isSome
    R13_H1_Closures.isPolyTime_undelimit_fst
    R13_H1_Lift.isPolyTime_undelimit_snd
    R13_H1_Lift.isPolyTime_delimit
    (fun hf hg => R13_H1_Append.isPolyTime_append_pair hf hg)
    hlkp
  convert h using 1
  ext v; cases hv : undelimit v with
  | none => simp [evalLitPair, hv]
  | some p =>
    rcases p with ⟨lp, ap⟩
    simp only [evalLitPair, hv, evalLitRaw, R13_H2_Lit_Eval.evalLitRaw]
    cases undelimit lp with
    | none => simp
    | some q =>
      rcases q with ⟨vq, rq⟩
      cases rq with
      | nil => simp
      | cons b bs => cases bs with | nil => simp [lookupUnary_eq] | cons _ _ => simp

theorem isPolyTime_evalClause_pair : IsPolyTime evalClausePair :=
  R13_H2_FoldTM.isPolyTime_foldBlocksAcc false Bool.or isPolyTime_evalLit_pair

theorem isPolyTime_evalCNF_pair :
    IsPolyTime (fun v : List Bool =>
      match undelimit v with | none => false | some (enc, assign) => evalCNF_unary assign enc) :=
  R13_H2_FoldTM.isPolyTime_foldBlocksAcc true Bool.and isPolyTime_evalClause_pair

/-- Unconditional proof of `OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1` (`∀ k ≥ 2, qbfBase_unary k ∈ P`). -/
theorem qbfBase_unary_mem_P (k : ℕ) (_hk : 2 ≤ k) : qbfBase_unary k ∈ P := by
  let pack : List Bool → List Bool := fun v =>
    delimit (match unwrapWitnesses k v with | none => [] | some (enc, _) => enc) ++
    (match unwrapWitnesses k v with | none => [] | some (_, assign) => assign)
  have hpack : IsPolyTime pack :=
    R13_H1_Append.isPolyTime_append_pair
      (isPolyTime_comp' (isPolyTime_unwrap_fst k) R13_H1_Lift.isPolyTime_delimit)
      (isPolyTime_unwrap_snd k)
  have h := R13_H1_Binop.isPolyTime_and (isPolyTime_unwrap_isSome k)
    (isPolyTime_comp' hpack isPolyTime_evalCNF_pair)
  show IsPolyTime (qbfBase_unary k)
  convert h using 1; ext v
  cases hv : unwrapWitnesses k v with
  | none => simp [qbfBase_unary, hv]
  | some p => simp [qbfBase_unary, pack, hv, undelimit_delimit]

end R13_H2_QBF_H1_Full

namespace R13_H1_Cmp

open Computability Turing StateTransition ComplexityTheory BitstringEncoding

private lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp; omega

private def pushBound {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushBound q
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma length_stepAux_le {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + pushBound s := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self] at h
      have ht : (S k₀).tail.length ≤ (S k₀).length := by cases S k₀ <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => simp only [TM2.stepAux, pushBound]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · simp only [cond_false]; exact le_trans (ih₂ v S) (by omega)
    · simp only [cond_true]; exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [TM2.stepAux, pushBound]
  | halt => simp [TM2.stepAux, pushBound]

private noncomputable def maxPush (tm : FinTM2) : ℕ :=
  let := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

private lemma pushBound_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ maxPush tm := by
  let := tm.ΛFin
  exact Finset.le_sup (f := fun l => pushBound (tm.m l)) (Finset.mem_univ l)

private lemma length_iter_le (tm : FinTM2) (k₀ : tm.K) (cfg cfg' : TM2.Cfg tm.Γ tm.Λ tm.σ) (t : ℕ)
    (ht : (flip bind (TM2.step tm.m))^[t] (some cfg) = some cfg') :
    (cfg'.stk k₀).length ≤ (cfg.stk k₀).length + maxPush tm * t := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
    subst ht; simp
  | succ t ih =>
    rcases cfg with ⟨l, v, S⟩
    rw [Function.iterate_succ_apply] at ht
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step tm.m))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step tm.m) (some ⟨none, v, S⟩) = none from rfl, this] at ht
      cases ht
    | some l =>
      have h1 := ih (TM2.stepAux (tm.m l) v S) ht
      have h2 := le_trans (length_stepAux_le (tm.m l) v S k₀)
        (Nat.add_le_add_left (pushBound_le_maxPush tm l) _)
      rw [Nat.mul_succ]; dsimp only at *; omega

abbrev CmpK (K₁ K₂ : Type) := Fin 4 ⊕ K₁ ⊕ K₂
abbrev CmpΓ (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : CmpK K₁ K₂ → Type
  | .inl _ => Bool
  | .inr (.inl k) => Γ₁ k
  | .inr (.inr k) => Γ₂ k

/-- Labels:
- `0`: `io` → `rev`
- `1`: `rev` → `k₁₀` & `save`, goto `c1.main`
- `2`: `k₁₁` → `out1`
- `3`: `save` → `rev`
- `4`: `rev` → `k₂₀`, goto `c2.main`
- `5`: `k₂₁` → `rev`
- `6`: lockstep pop `out1` (stack 3) and `rev` (stack 2):
       if `out1` empty → goto `7` (clear `rev`, emit `true`);
       else if `rev` empty → goto `8` (clear `out1`, emit `false`);
       else loop `6`.
- `7`: clear `rev`, push `true` to `io`, halt
- `8`: clear `out1`, push `false` to `io`, halt -/
abbrev CmpΛ (Λ₁ Λ₂ : Type) := Fin 9 ⊕ Λ₁ ⊕ Λ₂
abbrev Cmpσ (σ₁ σ₂ : Type) := Option Bool × σ₁ × σ₂

def mkCmpStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∀ k, List (CmpΓ Γ₁ Γ₂ k)
  | .inl 0 => io
  | .inl 1 => save
  | .inl 2 => rev
  | .inl 3 => out1
  | .inr (.inl k) => s₁ k
  | .inr (.inr k) => s₂ k

def mapCmpLbl1 {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (CmpΛ Λ₁ Λ₂)
  | none => some (.inl 2)
  | some l => some (.inr (.inl l))

def mapCmpLbl2 {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (CmpΛ Λ₁ Λ₂)
  | none => some (.inl 5)
  | some l => some (.inr (.inr l))

def liftCmpStmt1 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (CmpΓ Γ₁ Γ₂) (CmpΛ Λ₁ Λ₂) (Cmpσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftCmpStmt1 q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftCmpStmt1 q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftCmpStmt1 q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftCmpStmt1 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftCmpStmt1 q₁) (liftCmpStmt1 q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inl 2)

def liftCmpStmt2 {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (CmpΓ Γ₁ Γ₂) (CmpΛ Λ₁ Λ₂) (Cmpσ σ₁ σ₂)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftCmpStmt2 q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftCmpStmt2 q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftCmpStmt2 q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftCmpStmt2 q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftCmpStmt2 q₁) (liftCmpStmt2 q₂)
  | .goto f => .goto (fun v => .inr (.inr (f v.2.2)))
  | .halt => .goto (fun _ => .inl 5)

lemma liftCmpStmt1_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftCmpStmt1 (K₂ := K₂) (Λ₂ := Λ₂) (σ₂ := σ₂) (Γ₂ := Γ₂) s)
      (b, v₁, v₂) (mkCmpStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₁ s₁
      ⟨mapCmpLbl1 c.l, (b, c.var, v₂), mkCmpStk io save rev out1 c.stk s₂⟩ := by
  induction s generalizing v₁ s₁ with
  | push k f q ih =>
    simp only [liftCmpStmt1, TM2.stepAux]
    have hupd : Function.update (mkCmpStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (f v₁ :: mkCmpStk io save rev out1 s₁ s₂ (.inr (.inl k))) =
        mkCmpStk io save rev out1 (Function.update s₁ k (f v₁ :: s₁ k)) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
        | inr _ => simp [Function.update, mkCmpStk]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftCmpStmt1, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftCmpStmt1, TM2.stepAux]
    have hupd : Function.update (mkCmpStk io save rev out1 s₁ s₂) (.inr (.inl k))
        (mkCmpStk io save rev out1 s₁ s₂ (.inr (.inl k))).tail =
        mkCmpStk io save rev out1 (Function.update s₁ k (s₁ k).tail) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
        | inr _ => simp [Function.update, mkCmpStk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftCmpStmt1, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftCmpStmt1, TM2.stepAux]; cases f v₁ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftCmpStmt1, TM2.stepAux, mapCmpLbl1]
  | halt => simp [liftCmpStmt1, TM2.stepAux, mapCmpLbl1]

lemma liftCmpStmt2_stepAux {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂] {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (s : TM2.Stmt Γ₂ Λ₂ σ₂) (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    TM2.stepAux (liftCmpStmt2 (K₁ := K₁) (Λ₁ := Λ₁) (σ₁ := σ₁) (Γ₁ := Γ₁) s)
      (b, v₁, v₂) (mkCmpStk io save rev out1 s₁ s₂) =
      let c := TM2.stepAux s v₂ s₂
      ⟨mapCmpLbl2 c.l, (b, v₁, c.var), mkCmpStk io save rev out1 s₁ c.stk⟩ := by
  induction s generalizing v₂ s₂ with
  | push k f q ih =>
    simp only [liftCmpStmt2, TM2.stepAux]
    have hupd : Function.update (mkCmpStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (f v₂ :: mkCmpStk io save rev out1 s₁ s₂ (.inr (.inr k))) =
        mkCmpStk io save rev out1 s₁ (Function.update s₂ k (f v₂ :: s₂ k)) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCmpStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
    rw [hupd]; exact ih _ _
  | peek _ _ _ ih => simp only [liftCmpStmt2, TM2.stepAux]; exact ih _ _
  | pop k f q ih =>
    simp only [liftCmpStmt2, TM2.stepAux]
    have hupd : Function.update (mkCmpStk io save rev out1 s₁ s₂) (.inr (.inr k))
        (mkCmpStk io save rev out1 s₁ s₂ (.inr (.inr k))).tail =
        mkCmpStk io save rev out1 s₁ (Function.update s₂ k (s₂ k).tail) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCmpStk]
        | inr k' => by_cases h : k' = k <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [liftCmpStmt2, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [liftCmpStmt2, TM2.stepAux]; cases f v₂ <;> simp [ih₁, ih₂]
  | goto _ => simp [liftCmpStmt2, TM2.stepAux, mapCmpLbl2]
  | halt => simp [liftCmpStmt2, TM2.stepAux, mapCmpLbl2]

def cmpM {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
    (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
    (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
    (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool) :
    CmpΛ Λ₁ Λ₂ → TM2.Stmt (CmpΓ Γ₁ Γ₂) (CmpΛ Λ₁ Λ₂) (Cmpσ σ₁ σ₂)
  | .inl 0 =>
    .pop (.inl 0) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 0))
      (.goto fun _ => .inl 1)
  | .inl 1 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inl k₁₀)) (fun v => eIn₁.invFun (v.1.getD false)) <|
       .push (.inl 1) (fun v => v.1.getD false) <|
       .goto fun _ => .inl 1)
      (.goto fun _ => .inr (.inl main₁))
  | .inl 2 =>
    .pop (.inr (.inl k₁₁)) (fun v o => (o.map eOut₁.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 3) (fun v => v.1.getD false) (.goto fun _ => .inl 2))
      (.goto fun _ => .inl 3)
  | .inl 3 =>
    .pop (.inl 1) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 3))
      (.goto fun _ => .inl 4)
  | .inl 4 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inr (.inr k₂₀)) (fun v => eIn₂.invFun (v.1.getD false)) (.goto fun _ => .inl 4))
      (.goto fun _ => .inr (.inr main₂))
  | .inl 5 =>
    .pop (.inr (.inr k₂₁)) (fun v o => (o.map eOut₂.toFun, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.push (.inl 2) (fun v => v.1.getD false) (.goto fun _ => .inl 5))
      (.goto fun _ => .inl 6)
  | .inl 6 =>
    .pop (.inl 3) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
       .branch (fun v => v.1.isSome)
         (.goto fun _ => .inl 6)
         (.goto fun _ => .inl 8))
      (.goto fun _ => .inl 7)
  | .inl 7 =>
    .pop (.inl 2) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.goto fun _ => .inl 7)
      (.push (.inl 0) (fun _ => true) <| .load (fun _ => (none, init₁, init₂)) .halt)
  | .inl 8 =>
    .pop (.inl 3) (fun v o => (o, v.2.1, v.2.2)) <|
    .branch (fun v => v.1.isSome)
      (.goto fun _ => .inl 8)
      (.push (.inl 0) (fun _ => false) <| .load (fun _ => (none, init₁, init₂)) .halt)
  | .inr (.inl l) => liftCmpStmt1 (m₁ l)
  | .inr (.inr l) => liftCmpStmt2 (m₂ l)

private lemma step_iter_add' {α : Type*} (f : α → Option α) (m n : ℕ) (a b c : α)
    (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]

section CmpPhases
variable {K₁ K₂ Λ₁ Λ₂ σ₁ σ₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
variable {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
variable (k₁₀ k₁₁ : K₁) (main₁ : Λ₁) (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (init₁ : σ₁)
variable (eIn₁ : Γ₁ k₁₀ ≃ Bool) (eOut₁ : Γ₁ k₁₁ ≃ Bool)
variable (k₂₀ k₂₁ : K₂) (main₂ : Λ₂) (m₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂) (init₂ : σ₂)
variable (eIn₂ : Γ₂ k₂₀ ≃ Bool) (eOut₂ : Γ₂ k₂₁ ≃ Bool)

private abbrev CM :=
  cmpM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂

private lemma cmp_sim1 (b : Option Bool) (v₂ : σ₂) (io save rev out1 : List Bool)
    (s₂ : ∀ k, List (Γ₂ k)) (cfg cfg' : TM2.Cfg Γ₁ Λ₁ σ₁) (t : ℕ)
    (ht : (flip bind (TM2.step m₁))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapCmpLbl1 cfg.l, (b, cfg.var, v₂), mkCmpStk io save rev out1 cfg.stk s₂⟩) =
    some ⟨mapCmpLbl1 cfg'.l, (b, cfg'.var, v₂), mkCmpStk io save rev out1 cfg'.stk s₂⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₁, s₁⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₁))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₁) (some ⟨none, v₁, s₁⟩) = none from rfl, this] at ht; cases ht
    | some l =>
      have h2 : flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inl l)), (b, v₁, v₂), mkCmpStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapCmpLbl1 (TM2.stepAux (m₁ l) v₁ s₁).l,
            (b, (TM2.stepAux (m₁ l) v₁ s₁).var, v₂),
            mkCmpStk io save rev out1 (TM2.stepAux (m₁ l) v₁ s₁).stk s₂⟩ := by
        change some (TM2.stepAux (liftCmpStmt1 (m₁ l)) (b, v₁, v₂) (mkCmpStk io save rev out1 s₁ s₂)) = _
        rw [liftCmpStmt1_stepAux]
      rw [show flip bind (TM2.step m₁) (some ⟨some l, v₁, s₁⟩) = some (TM2.stepAux (m₁ l) v₁ s₁) from rfl] at ht
      rw [show mapCmpLbl1 (some l) = some (.inr (.inl l)) from rfl, h2]
      exact ih _ ht

private lemma cmp_sim2 (b : Option Bool) (v₁ : σ₁) (io save rev out1 : List Bool)
    (s₁ : ∀ k, List (Γ₁ k)) (cfg cfg' : TM2.Cfg Γ₂ Λ₂ σ₂) (t : ℕ)
    (ht : (flip bind (TM2.step m₂))^[t] (some cfg) = some cfg') :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨mapCmpLbl2 cfg.l, (b, v₁, cfg.var), mkCmpStk io save rev out1 s₁ cfg.stk⟩) =
    some ⟨mapCmpLbl2 cfg'.l, (b, v₁, cfg'.var), mkCmpStk io save rev out1 s₁ cfg'.stk⟩ := by
  induction t generalizing cfg with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht; subst ht; rfl
  | succ t ih =>
    rcases cfg with ⟨l, v₂, s₂⟩
    rw [Function.iterate_succ_apply] at ht ⊢
    cases l with
    | none =>
      have : ∀ n, (flip bind (TM2.step m₂))^[n] none = none := fun n => by
        induction n with | zero => rfl | succ _ ih' => exact ih'
      rw [show flip bind (TM2.step m₂) (some ⟨none, v₂, s₂⟩) = none from rfl, this] at ht; cases ht
    | some l =>
      have h2 : flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂))
          (some ⟨some (.inr (.inr l)), (b, v₁, v₂), mkCmpStk io save rev out1 s₁ s₂⟩) =
          some ⟨mapCmpLbl2 (TM2.stepAux (m₂ l) v₂ s₂).l,
            (b, v₁, (TM2.stepAux (m₂ l) v₂ s₂).var),
            mkCmpStk io save rev out1 s₁ (TM2.stepAux (m₂ l) v₂ s₂).stk⟩ := by
        change some (TM2.stepAux (liftCmpStmt2 (m₂ l)) (b, v₁, v₂) (mkCmpStk io save rev out1 s₁ s₂)) = _
        rw [liftCmpStmt2_stepAux]
      rw [show flip bind (TM2.step m₂) (some ⟨some l, v₂, s₂⟩) = some (TM2.stepAux (m₂ l) v₂ s₂) from rfl] at ht
      rw [show mapCmpLbl2 (some l) = some (.inr (.inr l)) from rfl, h2]
      exact ih _ ht

private lemma cmp_copy0 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (io save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[io.length + 1]
      (some ⟨some (.inl 0), (b, v₁, v₂), mkCmpStk io save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 1), (none, v₁, v₂), mkCmpStk [] save (io.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction io generalizing b rev with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
      (b, v₁, v₂) (mkCmpStk [] save rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkCmpStk [] save rev out1 s₁ s₂) (.inl 0)
        (mkCmpStk [] save rev out1 s₁ s₂ (.inl 0)).tail = mkCmpStk [] save rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkCmpStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 0), (b, v₁, v₂), mkCmpStk (a :: as) save rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 0), (some a, v₁, v₂), mkCmpStk as save (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 0))
        (b, v₁, v₂) (mkCmpStk (a :: as) save rev out1 s₁ s₂)) = _
      have h0 : Function.update (mkCmpStk (a :: as) save rev out1 s₁ s₂) (.inl 0)
          (mkCmpStk (a :: as) save rev out1 s₁ s₂ (.inl 0)).tail = mkCmpStk as save rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkCmpStk as save rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkCmpStk as save (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h0]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk as save rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 0)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma cmp_copy1 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 1), (b, v₁, v₂), mkCmpStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inl main₁)), (none, v₁, v₂),
      mkCmpStk [] (rev.reverse ++ save) [] out1
        (Function.update s₁ k₁₀ (rev.reverse.map eIn₁.invFun ++ s₁ k₁₀)) s₂⟩ := by
  induction rev generalizing b save s₁ with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
      (b, v₁, v₂) (mkCmpStk [] save [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkCmpStk [] save [] out1 s₁ s₂) (.inl 2)
        (mkCmpStk [] save [] out1 s₁ s₂ (.inl 2)).tail = mkCmpStk [] save [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkCmpStk [] save [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 1), (b, v₁, v₂), mkCmpStk [] save (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 1), (some a, v₁, v₂),
          mkCmpStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 1))
        (b, v₁, v₂) (mkCmpStk [] save (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkCmpStk [] save (a :: as) out1 s₁ s₂) (.inl 2)
          (mkCmpStk [] save (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkCmpStk [] save as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkCmpStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀)) (eIn₁.invFun a :: s₁ k₁₀) =
          mkCmpStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₀ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
          | inr _ => simp [Function.update, mkCmpStk]
      have h1 : Function.update (mkCmpStk [] save as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂)
          (.inl 1) (a :: save) =
          mkCmpStk [] (a :: save) as out1 (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀)) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] save as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      refine congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 1)) (some a, v₁, v₂) stk)) ?_
      change Function.update (Function.update (mkCmpStk [] save as out1 s₁ s₂) (.inr (.inl k₁₀))
        (eIn₁.invFun a :: s₁ k₁₀)) (.inl 1) (a :: save) = _
      rw [hk, h1]
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (a :: save) (Function.update s₁ k₁₀ (eIn₁.invFun a :: s₁ k₁₀))

private lemma cmp_copy2 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₁ k₁₁)) (save out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 2), (b, v₁, v₂), mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ l) s₂⟩) =
    some ⟨some (.inl 3), (none, v₁, v₂),
      mkCmpStk [] save [] ((l.map eOut₁.toFun).reverse ++ out1) (Function.update s₁ k₁₁ []) s₂⟩ := by
  induction l generalizing b out1 with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
      (b, v₁, v₂) (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    have hstk : Function.update (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂) (.inr (.inl k₁₁))
        (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ (.inr (.inl k₁₁))).tail =
        mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂ := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
        | inr _ => simp [Function.update, mkCmpStk]
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkCmpStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
      (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ []) s₂)) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 2), (b, v₁, v₂), mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂⟩) =
        some ⟨some (.inl 2), (some (eOut₁.toFun a), v₁, v₂),
          mkCmpStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 2))
        (b, v₁, v₂) (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂)) = _
      have hk : Function.update (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂) (.inr (.inl k₁₁))
          (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ (a :: as)) s₂ (.inr (.inl k₁₁))).tail =
          mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl k' => by_cases h : k' = k₁₁ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
          | inr _ => simp [Function.update, mkCmpStk]
      have h3 : Function.update (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)
          (.inl 3) (eOut₁.toFun a :: out1) =
          mkCmpStk [] save [] (eOut₁.toFun a :: out1) (Function.update s₁ k₁₁ as) s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkCmpStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₁ k₁₁)).head?.map eOut₁.toFun, v₁, v₂)
        (mkCmpStk [] save [] out1 (Function.update s₁ k₁₁ as) s₂)) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 2)) (some (eOut₁.toFun a), v₁, v₂) stk)) h3
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₁.toFun a)) (eOut₁.toFun a :: out1)

private lemma cmp_copy3 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (save rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[save.length + 1]
      (some ⟨some (.inl 3), (b, v₁, v₂), mkCmpStk [] save rev out1 s₁ s₂⟩) =
    some ⟨some (.inl 4), (none, v₁, v₂), mkCmpStk [] [] (save.reverse ++ rev) out1 s₁ s₂⟩ := by
  induction save generalizing b rev with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
      (b, v₁, v₂) (mkCmpStk [] [] rev out1 s₁ s₂)) = _
    have hstk : Function.update (mkCmpStk [] [] rev out1 s₁ s₂) (.inl 1)
        (mkCmpStk [] [] rev out1 s₁ s₂ (.inl 1)).tail = mkCmpStk [] [] rev out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]; simp [TM2.stepAux, mkCmpStk]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 3), (b, v₁, v₂), mkCmpStk [] (a :: as) rev out1 s₁ s₂⟩) =
        some ⟨some (.inl 3), (some a, v₁, v₂), mkCmpStk [] as (a :: rev) out1 s₁ s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 3))
        (b, v₁, v₂) (mkCmpStk [] (a :: as) rev out1 s₁ s₂)) = _
      have h1 : Function.update (mkCmpStk [] (a :: as) rev out1 s₁ s₂) (.inl 1)
          (mkCmpStk [] (a :: as) rev out1 s₁ s₂ (.inl 1)).tail = mkCmpStk [] as rev out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have h2 : Function.update (mkCmpStk [] as rev out1 s₁ s₂) (.inl 2) (a :: rev) =
          mkCmpStk [] as (a :: rev) out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h1]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] as rev out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 3)) (some a, v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.reverse_cons] using ih (some a) (a :: rev)

private lemma cmp_copy4 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 4), (b, v₁, v₂), mkCmpStk [] [] rev out1 s₁ s₂⟩) =
    some ⟨some (.inr (.inr main₂)), (none, v₁, v₂),
      mkCmpStk [] [] [] out1 s₁ (Function.update s₂ k₂₀ (rev.reverse.map eIn₂.invFun ++ s₂ k₂₀))⟩ := by
  induction rev generalizing b s₂ with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
      (b, v₁, v₂) (mkCmpStk [] [] [] out1 s₁ s₂)) = _
    have hstk : Function.update (mkCmpStk [] [] [] out1 s₁ s₂) (.inl 2)
        (mkCmpStk [] [] [] out1 s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] [] out1 s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]
    change some (TM2.stepAux _ (([] : List Bool).head?, v₁, v₂) (mkCmpStk [] [] [] out1 s₁ s₂)) = _
    simp [TM2.stepAux, Function.update_eq_self]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 4), (b, v₁, v₂), mkCmpStk [] [] (a :: as) out1 s₁ s₂⟩) =
        some ⟨some (.inl 4), (some a, v₁, v₂),
          mkCmpStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 4))
        (b, v₁, v₂) (mkCmpStk [] [] (a :: as) out1 s₁ s₂)) = _
      have h2 : Function.update (mkCmpStk [] [] (a :: as) out1 s₁ s₂) (.inl 2)
          (mkCmpStk [] [] (a :: as) out1 s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] as out1 s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      have hk : Function.update (mkCmpStk [] [] as out1 s₁ s₂) (.inr (.inr k₂₀)) (eIn₂.invFun a :: s₂ k₂₀) =
          mkCmpStk [] [] as out1 s₁ (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀)) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkCmpStk]
          | inr k' => by_cases h : k' = k₂₀ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] [] as out1 s₁ s₂)) = _
      simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 4)) (some a, v₁, v₂) stk)) hk
    rw [hstep]
    simpa [Function.update_idem, List.reverse_cons, List.map_append] using
      ih (some a) (Function.update s₂ k₂₀ (eIn₂.invFun a :: s₂ k₂₀))

private lemma cmp_copy5 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (l : List (Γ₂ k₂₁)) (rev out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[l.length + 1]
      (some ⟨some (.inl 5), (b, v₁, v₂), mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ l)⟩) =
    some ⟨some (.inl 6), (none, v₁, v₂),
      mkCmpStk [] [] ((l.map eOut₂.toFun).reverse ++ rev) out1 s₁ (Function.update s₂ k₂₁ [])⟩ := by
  induction l generalizing b rev with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
      (b, v₁, v₂) (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []))) = _
    have hstk : Function.update (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ [])) (.inr (.inr k₂₁))
        (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []) (.inr (.inr k₂₁))).tail =
        mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []) := by
      funext j; cases j with
      | inl i => fin_cases i <;> rfl
      | inr j => cases j with
        | inl _ => simp [Function.update, mkCmpStk]
        | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hstk]
    simp only [mkCmpStk, Function.update_self]
    change some (TM2.stepAux _ (([] : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
      (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ []))) = _
    simp [TM2.stepAux]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 5), (b, v₁, v₂), mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as))⟩) =
        some ⟨some (.inl 5), (some (eOut₂.toFun a), v₁, v₂),
          mkCmpStk [] [] (eOut₂.toFun a :: rev) out1 s₁ (Function.update s₂ k₂₁ as)⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 5))
        (b, v₁, v₂) (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as)))) = _
      have hk : Function.update (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as))) (.inr (.inr k₂₁))
          (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ (a :: as)) (.inr (.inr k₂₁))).tail =
          mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with
        | inl i => fin_cases i <;> rfl
        | inr j => cases j with
          | inl _ => simp [Function.update, mkCmpStk]
          | inr k' => by_cases h : k' = k₂₁ <;> (try subst h) <;> simp [Function.update, mkCmpStk, *]
      have h2 : Function.update (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as))
          (.inl 2) (eOut₂.toFun a :: rev) =
          mkCmpStk [] [] (eOut₂.toFun a :: rev) out1 s₁ (Function.update s₂ k₂₁ as) := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, hk]
      simp only [mkCmpStk, Function.update_self]
      change some (TM2.stepAux _ ((a :: as : List (Γ₂ k₂₁)).head?.map eOut₂.toFun, v₁, v₂)
        (mkCmpStk [] [] rev out1 s₁ (Function.update s₂ k₂₁ as))) = _
      simp only [List.head?_cons, Option.map_some, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_6]
      exact congrArg (fun stk => some (TM2.Cfg.mk (some (Sum.inl 5)) (some (eOut₂.toFun a), v₁, v₂) stk)) h2
    rw [hstep]; simpa [List.map_cons, List.reverse_cons] using ih (some (eOut₂.toFun a)) (eOut₂.toFun a :: rev)

private lemma cmp_clear7 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[rev.length + 1]
      (some ⟨some (.inl 7), (b, v₁, v₂), mkCmpStk [] [] rev [] s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkCmpStk [true] [] [] [] s₁ s₂⟩ := by
  induction rev generalizing b with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
      (b, v₁, v₂) (mkCmpStk [] [] [] [] s₁ s₂)) = _
    have h2 : Function.update (mkCmpStk [] [] [] [] s₁ s₂) (.inl 2)
        (mkCmpStk [] [] [] [] s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    have h0 : Function.update (mkCmpStk [] [] [] [] s₁ s₂) (.inl 0) [true] =
        mkCmpStk [true] [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h2]; simp [TM2.stepAux, mkCmpStk, h0]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 7), (b, v₁, v₂), mkCmpStk [] [] (a :: as) [] s₁ s₂⟩) =
        some ⟨some (.inl 7), (some a, v₁, v₂), mkCmpStk [] [] as [] s₁ s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 7))
        (b, v₁, v₂) (mkCmpStk [] [] (a :: as) [] s₁ s₂)) = _
      have h2 : Function.update (mkCmpStk [] [] (a :: as) [] s₁ s₂) (.inl 2)
          (mkCmpStk [] [] (a :: as) [] s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] as [] s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h2]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] [] as [] s₁ s₂)) = _
      simp [TM2.stepAux]
    rw [hstep]; exact ih (some a)

private lemma cmp_clear8 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (out1 : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[out1.length + 1]
      (some ⟨some (.inl 8), (b, v₁, v₂), mkCmpStk [] [] [] out1 s₁ s₂⟩) =
    some ⟨none, (none, init₁, init₂), mkCmpStk [false] [] [] [] s₁ s₂⟩ := by
  induction out1 generalizing b with
  | nil =>
    change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 8))
      (b, v₁, v₂) (mkCmpStk [] [] [] [] s₁ s₂)) = _
    have h3 : Function.update (mkCmpStk [] [] [] [] s₁ s₂) (.inl 3)
        (mkCmpStk [] [] [] [] s₁ s₂ (.inl 3)).tail = mkCmpStk [] [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    have h0 : Function.update (mkCmpStk [] [] [] [] s₁ s₂) (.inl 0) [false] =
        mkCmpStk [false] [] [] [] s₁ s₂ := by
      funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
    dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h3]; simp [TM2.stepAux, mkCmpStk, h0]
  | cons a as ih =>
    rw [show (a :: as).length + 1 = (as.length + 1) + 1 by simp, Function.iterate_add_apply]
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 8), (b, v₁, v₂), mkCmpStk [] [] [] (a :: as) s₁ s₂⟩) =
        some ⟨some (.inl 8), (some a, v₁, v₂), mkCmpStk [] [] [] as s₁ s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 8))
        (b, v₁, v₂) (mkCmpStk [] [] [] (a :: as) s₁ s₂)) = _
      have h3 : Function.update (mkCmpStk [] [] [] (a :: as) s₁ s₂) (.inl 3)
          (mkCmpStk [] [] [] (a :: as) s₁ s₂ (.inl 3)).tail = mkCmpStk [] [] [] as s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h3]
      change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] [] [] as s₁ s₂)) = _
      simp [TM2.stepAux]
    rw [hstep]; exact ih (some a)

private lemma cmp_loop6 (b : Option Bool) (v₁ : σ₁) (v₂ : σ₂)
    (out1 rev : List Bool) (s₁ : ∀ k, List (Γ₁ k)) (s₂ : ∀ k, List (Γ₂ k)) :
    ∃ t, (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[t]
      (some ⟨some (.inl 6), (b, v₁, v₂), mkCmpStk [] [] rev out1 s₁ s₂⟩) =
      some ⟨none, (none, init₁, init₂), mkCmpStk [decide (out1.length ≤ rev.length)] [] [] [] s₁ s₂⟩ ∧
      t ≤ out1.length + rev.length + 2 := by
  induction out1 generalizing b rev with
  | nil =>
    have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
        (some ⟨some (.inl 6), (b, v₁, v₂), mkCmpStk [] [] rev [] s₁ s₂⟩) =
        some ⟨some (.inl 7), (none, v₁, v₂), mkCmpStk [] [] rev [] s₁ s₂⟩ := by
      change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
        (b, v₁, v₂) (mkCmpStk [] [] rev [] s₁ s₂)) = _
      have h3 : Function.update (mkCmpStk [] [] rev [] s₁ s₂) (.inl 3)
          (mkCmpStk [] [] rev [] s₁ s₂ (.inl 3)).tail = mkCmpStk [] [] rev [] s₁ s₂ := by
        funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
      dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h3]; simp [TM2.stepAux, mkCmpStk]
    have hcl := cmp_clear7 k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂
      none v₁ v₂ rev s₁ s₂
    exact ⟨1 + (rev.length + 1), by simpa using step_iter_add' _ 1 (rev.length + 1) _ _ _ hstep hcl, by omega⟩
  | cons a as ih =>
    cases rev with
    | nil =>
      have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
          (some ⟨some (.inl 6), (b, v₁, v₂), mkCmpStk [] [] [] (a :: as) s₁ s₂⟩) =
          some ⟨some (.inl 8), (none, v₁, v₂), mkCmpStk [] [] [] as s₁ s₂⟩ := by
        change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
          (b, v₁, v₂) (mkCmpStk [] [] [] (a :: as) s₁ s₂)) = _
        have h3 : Function.update (mkCmpStk [] [] [] (a :: as) s₁ s₂) (.inl 3)
            (mkCmpStk [] [] [] (a :: as) s₁ s₂ (.inl 3)).tail = mkCmpStk [] [] [] as s₁ s₂ := by
          funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have h2 : Function.update (mkCmpStk [] [] [] as s₁ s₂) (.inl 2)
            (mkCmpStk [] [] [] as s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] [] as s₁ s₂ := by
          funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h3]
        change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] [] [] as s₁ s₂)) = _
        simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_3, h2]
        simp [TM2.stepAux, mkCmpStk]
      have hcl := cmp_clear8 k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂
        none v₁ v₂ as s₁ s₂
      exact ⟨1 + (as.length + 1), by simpa using step_iter_add' _ 1 (as.length + 1) _ _ _ hstep hcl, by simp; omega⟩
    | cons r rs =>
      have hstep : (flip bind (TM2.step (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂)))^[1]
          (some ⟨some (.inl 6), (b, v₁, v₂), mkCmpStk [] [] (r :: rs) (a :: as) s₁ s₂⟩) =
          some ⟨some (.inl 6), (some r, v₁, v₂), mkCmpStk [] [] rs as s₁ s₂⟩ := by
        change some (TM2.stepAux (CM k₁₀ k₁₁ main₁ m₁ init₁ eIn₁ eOut₁ k₂₀ k₂₁ main₂ m₂ init₂ eIn₂ eOut₂ (.inl 6))
          (b, v₁, v₂) (mkCmpStk [] [] (r :: rs) (a :: as) s₁ s₂)) = _
        have h3 : Function.update (mkCmpStk [] [] (r :: rs) (a :: as) s₁ s₂) (.inl 3)
            (mkCmpStk [] [] (r :: rs) (a :: as) s₁ s₂ (.inl 3)).tail = mkCmpStk [] [] (r :: rs) as s₁ s₂ := by
          funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have h2 : Function.update (mkCmpStk [] [] (r :: rs) as s₁ s₂) (.inl 2)
            (mkCmpStk [] [] (r :: rs) as s₁ s₂ (.inl 2)).tail = mkCmpStk [] [] rs as s₁ s₂ := by
          funext j; cases j with | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        dsimp only [CM, cmpM]; rw [TM2.stepAux.eq_3, h3]
        change some (TM2.stepAux _ ((a :: as : List Bool).head?, v₁, v₂) (mkCmpStk [] [] (r :: rs) as s₁ s₂)) = _
        simp only [List.head?_cons, TM2.stepAux.eq_5, Option.isSome_some, cond_true, TM2.stepAux.eq_3, h2]
        simp [TM2.stepAux, mkCmpStk]
      obtain ⟨t, ht, htle⟩ := ih (some r) rs
      exact ⟨1 + t, by simpa using step_iter_add' _ 1 t _ _ _ hstep ht, by simp; omega⟩

end CmpPhases

theorem isPolyTime_len_le_pair {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun u => decide ((f u).length ≤ (g u).length)) := by
  rcases hf with ⟨c1⟩
  rcases hg with ⟨c2⟩
  let := c1.tm.kFin; let := c2.tm.kFin
  let := c1.tm.ΛFin; let := c2.tm.ΛFin
  let := c1.tm.σFin; let := c2.tm.σFin
  let := c1.tm.Γk₀Fin; let := c2.tm.Γk₀Fin
  let eIn₁ : c1.tm.Γ c1.tm.k₀ ≃ Bool := c1.inputAlphabet
  let eOut₁ : c1.tm.Γ c1.tm.k₁ ≃ Bool := c1.outputAlphabet
  let eIn₂ : c2.tm.Γ c2.tm.k₀ ≃ Bool := c2.inputAlphabet
  let eOut₂ : c2.tm.Γ c2.tm.k₁ ≃ Bool := c2.outputAlphabet
  let m := CM c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
    c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
  let tm : FinTM2 := {
    K := CmpK c1.tm.K c2.tm.K
    k₀ := .inl 0
    k₁ := .inl 0
    Γ := CmpΓ c1.tm.Γ c2.tm.Γ
    Λ := CmpΛ c1.tm.Λ c2.tm.Λ
    main := .inl 0
    σ := Cmpσ c1.tm.σ c2.tm.σ
    initialState := (none, c1.tm.initialState, c2.tm.initialState)
    m := m }
  let C1 := maxPush c1.tm
  let C2 := maxPush c2.tm
  let totalPoly : Polynomial ℕ :=
    c1.time + c2.time + Polynomial.C (2 * C1 + 2 * C2) * (c1.time + c2.time) +
    8 * Polynomial.X + 8
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalPoly
    outputsFun := fun u => by
      have h_exists : ∃ steps,
          (flip bind tm.step)^[steps]
            (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
            Option.map (haltList tm)
              (some (List.map (Equiv.refl Bool).invFun [decide ((f u).length ≤ (g u).length)])) ∧
          steps ≤ totalPoly.eval (BitstringEncoding.toEncoding.encode u).length := by
        obtain ⟨⟨s1, hs1⟩, hs1_le⟩ := c1.outputsFun u
        obtain ⟨⟨s2, hs2⟩, hs2_le⟩ := c2.outputsFun u
        have hlen_mpr : ∀ {α β : Type} (h : α = β) (l : List β),
            ((congrArg List h).mpr l).length = l.length := by
          rintro _ _ rfl _; rfl
        have hlen_f : (bitEncode (f u)).length ≤ (bitEncode u).length + C1 * s1 := by
          have hb := length_iter_le c1.tm c1.tm.k₁
            (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
            (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
          have hinit_le : ((initList c1.tm (List.map eIn₁.invFun (bitEncode u))).stk c1.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c1.tm.k₁ = c1.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c1.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))).stk c1.tm.k₁).length =
              (bitEncode (f u)).length := by unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb; exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have hlen_g : (bitEncode (g u)).length ≤ (bitEncode u).length + C2 * s2 := by
          have hb := length_iter_le c2.tm c2.tm.k₁
            (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
            (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
          have hinit_le : ((initList c2.tm (List.map eIn₂.invFun (bitEncode u))).stk c2.tm.k₁).length ≤
              (bitEncode u).length := by
            unfold initList; dsimp only
            by_cases hk : c2.tm.k₁ = c2.tm.k₀
            · rw [dif_pos hk, hlen_mpr (congrArg c2.tm.Γ hk)]; simp
            · rw [dif_neg hk]; simp
          have hhalt_eq : ((haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))).stk c2.tm.k₁).length =
              (bitEncode (g u)).length := by unfold haltList; dsimp only; simp
          rw [hhalt_eq] at hb; exact le_trans hb (Nat.add_le_add_right hinit_le _)
        have hmap_rt : ∀ {α : Type} (e : α ≃ Bool) (l : List Bool),
            l.map (fun x => e.toFun (e.invFun x)) = l := by
          intro α e l; induction l with | nil => rfl | cons _ _ _ => simp [e.apply_symm_apply]
        have hupd_eq : ∀ {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (l : List (Γ k)),
            (fun k' : K => if h : k' = k then cast (by rw [h]) l else []) =
            Function.update (fun _ => []) k l := by
          intro K _ Γ k l; funext k'; by_cases h : k' = k
          · subst h; simp [Function.update]
          · simp [Function.update, h]
        have h0 := cmp_copy0 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h0
        have h1 := cmp_copy1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState [] (bitEncode u).reverse [] (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h1
        have hsim1 := cmp_sim1 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c2.tm.initialState [] (bitEncode u) [] [] (fun _ => [])
          (initList c1.tm (List.map eIn₁.invFun (bitEncode u)))
          (haltList c1.tm (List.map eOut₁.invFun (bitEncode (f u)))) s1 hs1
        have h2 := cmp_copy2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₁.invFun (bitEncode (f u)))
          (bitEncode u) [] (fun _ => []) (fun _ => [])
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h2
        have h3 := cmp_copy3 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u) [] (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.append_nil] at h3
        have h4 := cmp_copy4 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode u).reverse (bitEncode (f u)).reverse
          (fun _ => []) (fun _ => [])
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
        have hsim2 := cmp_sim2 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState [] [] [] (bitEncode (f u)).reverse (fun _ => [])
          (initList c2.tm (List.map eIn₂.invFun (bitEncode u)))
          (haltList c2.tm (List.map eOut₂.invFun (bitEncode (g u)))) s2 hs2
        have h5 := cmp_copy5 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (List.map eOut₂.invFun (bitEncode (g u)))
          [] (bitEncode (f u)).reverse (fun _ => []) (fun _ => [])
        simp only [List.append_nil, List.length_map, List.map_map,
          Function.comp_def, hmap_rt, Function.update_eq_self] at h5
        obtain ⟨tc, hcmp, htc_le⟩ := cmp_loop6 c1.tm.k₀ c1.tm.k₁ c1.tm.main c1.tm.m c1.tm.initialState eIn₁ eOut₁
          c2.tm.k₀ c2.tm.k₁ c2.tm.main c2.tm.m c2.tm.initialState eIn₂ eOut₂
          none c1.tm.initialState c2.tm.initialState (bitEncode (f u)).reverse (bitEncode (g u)).reverse
          (fun _ => []) (fun _ => [])
        have hdec_eq : decide ((bitEncode (f u)).reverse.length ≤ (bitEncode (g u)).reverse.length) =
            decide ((f u).length ≤ (g u).length) := by
          simp only [List.length_reverse, bitEncode_list_bool_length]
          congr 1; exact propext ⟨by omega, by omega⟩
        rw [hdec_eq] at hcmp
        have hsim1' : (flip bind (TM2.step m))^[s1]
            (some ⟨some (.inr (.inl c1.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₀ (List.map eIn₁.invFun (bitEncode u))) (fun _ => [])⟩) =
            some ⟨some (.inl 2), (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk [] (bitEncode u) [] []
                (Function.update (fun _ => []) c1.tm.k₁ (List.map eOut₁.invFun (bitEncode (f u)))) (fun _ => [])⟩ := by
          simpa [mapCmpLbl1, initList, haltList, hupd_eq] using hsim1
        have hsim2' : (flip bind (TM2.step m))^[s2]
            (some ⟨some (.inr (.inr c2.tm.main)), (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₀ (List.map eIn₂.invFun (bitEncode u)))⟩) =
            some ⟨some (.inl 5), (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk [] [] [] (bitEncode (f u)).reverse (fun _ => [])
                (Function.update (fun _ => []) c2.tm.k₁ (List.map eOut₂.invFun (bitEncode (g u))))⟩ := by
          simpa [mapCmpLbl2, initList, haltList, hupd_eq] using hsim2
        have h_all := step_iter_add' _ _ _ _ _ _ h0 <|
          step_iter_add' _ _ _ _ _ _ h1 <|
          step_iter_add' _ _ _ _ _ _ hsim1' <|
          step_iter_add' _ _ _ _ _ _ h2 <|
          step_iter_add' _ _ _ _ _ _ h3 <|
          step_iter_add' _ _ _ _ _ _ h4 <|
          step_iter_add' _ _ _ _ _ _ hsim2' <|
          step_iter_add' _ _ _ _ _ _ h5 hcmp
        have hinit : initList tm (bitEncode u) =
            ⟨some (.inl 0), (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk (bitEncode u) [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold initList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hhalt : haltList tm [decide ((f u).length ≤ (g u).length)] =
            ⟨none, (none, c1.tm.initialState, c2.tm.initialState),
              mkCmpStk [decide ((f u).length ≤ (g u).length)] [] [] [] (fun _ => []) (fun _ => [])⟩ := by
          unfold haltList; dsimp [tm]; congr 1; funext j; cases j with
          | inl i => fin_cases i <;> rfl | inr j => cases j <;> rfl
        have hmap_id : ∀ l : List Bool, List.map (id : Bool → Bool) l = l := fun l => by
          induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
        let N := (bitEncode u).length + 1 + ((bitEncode u).length + 1 + (s1 +
          ((bitEncode (f u)).length + 1 + ((bitEncode u).length + 1 + ((bitEncode u).length + 1 +
          (s2 + ((bitEncode (g u)).length + 1 + tc)))))))
        refine ⟨N, ?_, ?_⟩
        · have hgoal : (flip bind tm.step)^[N] (some (initList tm (bitEncode u))) =
              some (haltList tm [decide ((f u).length ≤ (g u).length)]) := by
            rw [hinit, hhalt]; exact h_all
          have h' : (flip bind tm.step)^[N]
              (some (initList tm (List.map (Equiv.refl Bool).invFun (bitEncode u)))) =
              Option.map (haltList tm)
                (some (List.map (Equiv.refl Bool).invFun [decide ((f u).length ≤ (g u).length)])) := by
            erw [hmap_id, hmap_id]; exact hgoal
          exact h'
        · have hs1_le' : s1 ≤ c1.time.eval (bitEncode u).length := hs1_le
          have hs2_le' : s2 ≤ c2.time.eval (bitEncode u).length := hs2_le
          simp only [List.length_reverse] at htc_le
          simp only [N, totalPoly, C1, C2,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
            Polynomial.eval_X, bitEncode] at *
          nlinarith
      exact ⟨⟨Classical.choose h_exists, (Classical.choose_spec h_exists).1⟩,
        (Classical.choose_spec h_exists).2⟩ }⟩

end R13_H1_Cmp

namespace UniformQBFProof

open BitstringEncoding ComplexityTheory

/-- One complement is introduced per quantifier in the recurrence used by the hierarchy. -/
private def signedMatrix (depth : ℕ) (b : Bool) : Bool :=
  Nat.rec b (fun _ previous => !previous) depth

private def decode (n : ℕ) (z : List Bool) : Option (List Bool × List (List Bool)) :=
  Nat.rec (motive := fun _ => List Bool → Option (List Bool × List (List Bool)))
    (fun input => some (input, []))
    (fun _ prev input => (undelimit input).bind fun (prior, w) =>
      (prev prior).map fun (x, ws) => (x, w :: ws))
    n z

private theorem decode_succ (n : ℕ) (z : List Bool) :
    decode (n + 1) z = (undelimit z).bind (fun (prior, w) =>
      (decode n prior).map fun (x, ws) => (x, w :: ws)) :=
  rfl

/-- Each malformed witness loses at the quantifier that produced it. The
earliest malformed block determines the terminal value. -/
private def guardMatrix (width : ℕ) (matrix : List (List Bool) → Bool)
    (ws : List (List Bool)) : Bool :=
  List.rec (motive := fun _ => (List (List Bool) → Bool) → Bool)
    (fun evaluate => evaluate [])
    (fun w tail prev evaluate =>
      if w.length = width then prev (fun future => evaluate (w :: future))
      else signedMatrix tail.length true)
    ws matrix

private theorem guardMatrix_cons (width : ℕ) (matrix : List (List Bool) → Bool)
    (w : List Bool) (ws : List (List Bool)) :
    guardMatrix width matrix (w :: ws) =
      if w.length = width then guardMatrix width (fun future => matrix (w :: future)) ws
      else signedMatrix ws.length true :=
  rfl

private def firstPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (prior, _) => prior

private def secondPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (_, w) => w

/-- A self-delimiting unary header supplies the common width, followed by the CNF. -/
private def uniformCNF (depth : ℕ) (z : List Bool) : Bool :=
  match decode depth z with
  | none => false
  | some (x, ws) => guardMatrix (firstPart x).length
      (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x)) ws.reverse

private def reverseGuard (width : ℕ) : ℕ → Bool → List (List Bool) → Bool
  | _, b, [] => b
  | later, b, w :: ws =>
    reverseGuard width (later + 1)
      (if w.length = width then b else signedMatrix later true) ws

private theorem reverseGuard_append (width later : ℕ) (b : Bool) (a c : List (List Bool)) :
    reverseGuard width later b (a ++ c) =
      reverseGuard width (later + a.length) (reverseGuard width later b a) c := by
  induction a generalizing later b with
  | nil => simp [reverseGuard]
  | cons w ws ih =>
    simp only [List.cons_append, reverseGuard, List.length_cons, ih]
    rw [show later + 1 + ws.length = later + (ws.length + 1) by omega]

private theorem reverseGuard_eq_guardMatrix (width : ℕ) (m : List (List Bool) → Bool)
    (ws : List (List Bool)) :
    reverseGuard width 0 (m ws) ws.reverse = guardMatrix width m ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, reverseGuard_append]
    simp only [List.length_reverse, Nat.zero_add, reverseGuard, guardMatrix_cons]
    split
    · exact ih (fun tail => m (w :: tail))
    · rfl

private def widthGuard (core : List Bool → List Bool) :
    ℕ → ℕ → DecisionProblem → (List Bool → List Bool) → DecisionProblem
  | 0, _, base, _ => base
  | n + 1, later, base, path =>
    widthGuard core n (later + 1)
      (fun z => if (secondPart (path z)).length = (core z).length then base z
        else signedMatrix later true)
      (firstPart ∘ path)

private theorem widthGuard_eq_reverseGuard (core : List Bool → List Bool)
    (n later : ℕ) (base : DecisionProblem) (path : List Bool → List Bool)
    (z x : List Bool) (ws : List (List Bool)) (h : decode n (path z) = some (x, ws)) :
    widthGuard core n later base path z = reverseGuard (core z).length later (base z) ws := by
  induction n generalizing later base path x ws with
  | zero =>
    change some (path z, []) = some (x, ws) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | succ n ih =>
    cases hu : undelimit (path z) with
    | none => simp [decode_succ, hu] at h
    | some pair =>
      obtain ⟨prior, w⟩ := pair
      cases hr : decode n prior with
      | none => simp [decode_succ, hu, hr] at h
      | some pair =>
        obtain ⟨y, tail⟩ := pair
        simp [decode_succ, hu, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [widthGuard, ih _ _ _ _ tail (by simpa [firstPart, hu] using hr)]
        simp [reverseGuard, secondPart, hu]

private theorem unwrap_eq_decode (n : ℕ) (z : List Bool) :
    R13_H2_QBF_H1_Full.unwrapWitnesses n z =
      (decode n z).map (fun (x, ws) => (x, ws.reverse.flatten)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (match undelimit z with
      | none => none
      | some (prior, w) => (R13_H2_QBF_H1_Full.unwrapWitnesses n prior).map
          (fun (p : List Bool × List Bool) => (p.1, p.2 ++ w))) = _
    cases hu : undelimit z with
    | none => simp [decode_succ, hu]
    | some pair =>
      obtain ⟨prior, w⟩ := pair
      cases hr : decode n prior <;> simp [decode_succ, hu, hr, ih]

private theorem composePoly {B : Type} [BitstringEncoding B]
    {f : List Bool → List Bool} {g : List Bool → B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨machineF⟩ := hf
  obtain ⟨machineG⟩ := hg
  exact TM2CompProof.comp machineF machineG

private theorem widthEqualityPoly {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun z => decide ((f z).length = (g z).length)) := by
  have h := R13_H1_Binop.isPolyTime_and
    (R13_H1_Cmp.isPolyTime_len_le_pair hf hg) (R13_H1_Cmp.isPolyTime_len_le_pair hg hf)
  convert h using 1
  funext z
  simp [Nat.le_antisymm_iff]

private theorem constBoolPoly (b : Bool) : IsPolyTime (fun _ : List Bool => b) := by
  cases b with
  | false => exact R13_H1_Closures.isPolyTime_const_false
  | true => exact R13_H1_Binop.isPolyTime_not R13_H1_Closures.isPolyTime_const_false

private theorem widthGuardPoly (core : List Bool → List Bool) (hCore : IsPolyTime core)
    (n later : ℕ) (base : DecisionProblem) (path : List Bool → List Bool)
    (hBase : IsPolyTime base) (hPath : IsPolyTime path) :
    IsPolyTime (widthGuard core n later base path) := by
  induction n generalizing later base path with
  | zero => exact hBase
  | succ n ih =>
    apply ih
    · have h := R13_H1_Binop.isPolyTime_ite_bool
        (widthEqualityPoly (composePoly hPath R13_H1_Lift.isPolyTime_undelimit_snd) hCore)
        hBase (constBoolPoly (signedMatrix later true))
      convert h using 1
      funext z
      change (if (secondPart (path z)).length = (core z).length then base z
        else signedMatrix later true) =
        (if decide ((secondPart (path z)).length = (core z).length) = true then base z
          else signedMatrix later true)
      simp only [decide_eq_true_eq]
    · exact composePoly hPath R13_H1_Closures.isPolyTime_undelimit_fst

/-- A single polynomial-time matrix works for all input sizes at each depth. -/
theorem uniformCNFPoly (k : ℕ) : IsPolyTime (uniformCNF k) := by
  let core : List Bool → List Bool := fun z =>
    match R13_H2_QBF_H1_Full.unwrapWitnesses k z with | none => [] | some (x, _) => x
  let assignment : List Bool → List Bool := fun z =>
    match R13_H2_QBF_H1_Full.unwrapWitnesses k z with | none => [] | some (_, ws) => ws
  let base : DecisionProblem := fun z =>
    !R13_H2_QBF_H1_Full.evalCNF_unary (assignment z) (secondPart (core z))
  have hCore := R13_H2_QBF_H1_Full.isPolyTime_unwrap_fst k
  have hFormula := composePoly hCore R13_H1_Lift.isPolyTime_undelimit_snd
  have hPack := R13_H1_Append.isPolyTime_append_pair
    (composePoly hFormula R13_H1_Lift.isPolyTime_delimit)
    (R13_H2_QBF_H1_Full.isPolyTime_unwrap_snd k)
  have hBase : IsPolyTime base := by
    have h := R13_H1_Binop.isPolyTime_not
      (composePoly hPack R13_H2_QBF_H1_Full.isPolyTime_evalCNF_pair)
    convert h using 1
    funext z
    simp [base, core, assignment, secondPart, Function.comp_def]
  have h := R13_H1_Binop.isPolyTime_and (R13_H2_QBF_H1_Full.isPolyTime_unwrap_isSome k)
    (widthGuardPoly (firstPart ∘ core)
      (composePoly hCore R13_H1_Closures.isPolyTime_undelimit_fst)
      k 0 base id hBase isPolyTime_id)
  convert h using 1
  funext z
  rw [unwrap_eq_decode]
  cases hd : decode k z with
  | none => simp [uniformCNF, hd]
  | some pair =>
    obtain ⟨x, ws⟩ := pair
    have hunwrap := unwrap_eq_decode k z
    rw [hd] at hunwrap
    simp only [uniformCNF, hd, Option.map_some, Option.isSome_some, Bool.true_and]
    rw [widthGuard_eq_reverseGuard (firstPart ∘ core) k 0 base id z x ws hd]
    simp only [Function.comp_apply, core, base, assignment, hunwrap, Option.map_some]
    have hr := reverseGuard_eq_guardMatrix (firstPart x).length
      (fun blocks => !R13_H2_QBF_H1_Full.evalCNF_unary blocks.flatten (secondPart x)) ws.reverse
    simpa only [List.reverse_reverse] using hr.symm

end UniformQBFProof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2.H1 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2.H1
  with_unfolding_all exact UniformQBFProof.uniformCNFPoly
