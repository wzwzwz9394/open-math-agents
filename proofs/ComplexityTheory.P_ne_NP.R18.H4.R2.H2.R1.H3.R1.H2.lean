import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H2`

Proves general polynomial-time precomposition closure: if `f : List Bool → List Bool` and
`L : DecisionProblem` are both `IsPolyTime`, then `fun x => L (f x)` is `IsPolyTime`.

We construct a composite `FinTM2` that simulates `Mf`, translates its output stack `Mf.tm.k₁`
into `ML.tm.k₀` via an auxiliary reversal stack (translating alphabets via `Mf.outputAlphabet`
and `ML.inputAlphabet`), and then simulates `ML`. Using a stack-growth bound (`maxPush`), the
encoded output of `Mf` has length at most `N + maxPush Mf.tm * Mf.time.eval N`, yielding a
polynomial total step bound.
-/

namespace OMA.PneNPR18H4R2H2R1H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding

private def bitEncode (xs : List Bool) : List Bool :=
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q => stmtPushCount q
  | .pop _ _ q => stmtPushCount q
  | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => max (stmtPushCount q₁) (stmtPushCount q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k0 : K) (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      ((TM2.stepAux q v S).stk k0).length ≤ (S k0).length + stmtPushCount q := by
  induction q with
  | push k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih v (Function.update S k (g v :: S k))
    have h2 : (Function.update S k (g v :: S k) k0).length ≤ (S k0).length + 1 := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · omega
    omega
  | peek k g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | pop k g q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushCount]
    have h1 := ih (g v (S k).head?) (Function.update S k (S k).tail)
    have h2 : (Function.update S k (S k).tail k0).length ≤ (S k0).length := by
      dsimp only [Function.update]; split_ifs with h
      · subst h; simp
      · exact le_refl _
    omega
  | load g q ih =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [TM2.stepAux, stmtPushCount]
    cases g v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto g => intro v S; simp [TM2.stepAux, stmtPushCount]
  | halt => intro v S; simp [TM2.stepAux, stmtPushCount]

private def maxPush (tm : FinTM2) : ℕ :=
  Finset.sup (@Finset.univ tm.Λ tm.ΛFin) (fun l => stmtPushCount (tm.m l))

private lemma iter_stk_len_le (tm : FinTM2) (k0 : tm.K) :
    ∀ (t : ℕ) (cfg cfg' : tm.Cfg),
      (fun o => Option.bind o tm.step)^[t] (some cfg) = some cfg' →
      (cfg'.stk k0).length ≤ (cfg.stk k0).length + t * maxPush tm := by
  let : DecidableEq tm.K := tm.kDecidableEq
  intro t; induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; simp
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      have hstep : tm.step ⟨some l, v, S⟩ = some (TM2.stepAux (tm.m l) v S) := rfl
      rw [hstep] at h
      have h1 : ((TM2.stepAux (tm.m l) v S).stk k0).length ≤ (S k0).length + stmtPushCount (tm.m l) :=
        stepAux_stk_len_le k0 (tm.m l) v S
      have h2 : stmtPushCount (tm.m l) ≤ maxPush tm :=
        @Finset.le_sup _ _ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => stmtPushCount (tm.m l)) l
          (@Finset.mem_univ _ tm.ΛFin l)
      have h3 := ih (TM2.stepAux (tm.m l) v S) cfg' h
      dsimp only
      rw [Nat.succ_mul]; omega

private lemma output_bitEncode_len_le {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode f)
    (x : List Bool) :
    (bitEncode (f x)).length ≤
      (bitEncode x).length + maxPush M.tm * M.time.eval (bitEncode x).length := by
  let hm := M.outputsFun x
  have hstk : ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))).stk M.tm.k₁).length ≤
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk M.tm.k₁).length +
      hm.steps * maxPush M.tm :=
    iter_stk_len_le M.tm M.tm.k₁ hm.steps _ _ hm.evals_in_steps
  have hinit_all : ∀ k : M.tm.K,
      ((initList M.tm (List.map M.inputAlphabet.invFun (bitEncode x))).stk k).length ≤
      (bitEncode x).length := by
    intro k; dsimp only [initList]; split_ifs with h
    · subst h; simp
    · simp
  have hinit_k1 := hinit_all M.tm.k₁
  have hhalt_k1 :
      ((haltList M.tm (List.map M.outputAlphabet.invFun (bitEncode (f x)))).stk M.tm.k₁).length =
      (bitEncode (f x)).length := by simp [haltList]
  have hmul : hm.steps * maxPush M.tm ≤ M.time.eval (bitEncode x).length * maxPush M.tm :=
    Nat.mul_le_mul_right (maxPush M.tm) hm.steps_le_m
  have hcomm : M.time.eval (bitEncode x).length * maxPush M.tm =
      maxPush M.tm * M.time.eval (bitEncode x).length := by ring
  omega

private inductive CompLab | revG | revToL deriving DecidableEq
private instance : Fintype CompLab :=
  ⟨⟨[CompLab.revG, CompLab.revToL], by decide⟩, fun x => by cases x <;> simp⟩

section CompMachine

variable {g : List Bool → List Bool} {L : List Bool → Bool}
variable (Mg : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode g)
variable (ML : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode L)

local instance : DecidableEq Mg.tm.K := Mg.tm.kDecidableEq
local instance : Fintype Mg.tm.K := Mg.tm.kFin
local instance : Fintype Mg.tm.Λ := Mg.tm.ΛFin
local instance : Fintype Mg.tm.σ := Mg.tm.σFin
local instance : Fintype (Mg.tm.Γ Mg.tm.k₀) := Mg.tm.Γk₀Fin
local instance : DecidableEq ML.tm.K := ML.tm.kDecidableEq
local instance : Fintype ML.tm.K := ML.tm.kFin
local instance : Fintype ML.tm.Λ := ML.tm.ΛFin
local instance : Fintype ML.tm.σ := ML.tm.σFin
local instance : Fintype (ML.tm.Γ ML.tm.k₀) := ML.tm.Γk₀Fin

private abbrev CompK := Unit ⊕ (Mg.tm.K ⊕ ML.tm.K)
private abbrev CompΓ : CompK Mg ML → Type
  | .inl () => Bool
  | .inr (.inl k) => Mg.tm.Γ k
  | .inr (.inr k) => ML.tm.Γ k
private abbrev CompΛ := CompLab ⊕ (Mg.tm.Λ ⊕ ML.tm.Λ)
private abbrev Compσ := Option Bool ⊕ (Mg.tm.σ ⊕ ML.tm.σ)
private abbrev CompStmt := TM2.Stmt (CompΓ Mg ML) (CompΛ Mg ML) (Compσ Mg ML)

private def compOpt : Compσ Mg ML → Option Bool
  | .inl o => o
  | .inr _ => none

private def liftCompG : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ → CompStmt Mg ML
  | .push k g q => .push (.inr (.inl k)) (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mg.tm.initialState) (liftCompG q)
  | .peek k g q => .peek (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mg.tm.initialState o))) (liftCompG q)
  | .pop k g q => .pop (.inr (.inl k)) (fun s o => match s with
      | .inr (.inl v) => .inr (.inl (g v o))
      | _ => .inr (.inl (g Mg.tm.initialState o))) (liftCompG q)
  | .load g q => .load (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mg.tm.initialState))) (liftCompG q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inl v) => g v
      | _ => g Mg.tm.initialState) (liftCompG q₁) (liftCompG q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inl v) => .inr (.inl (g v))
      | _ => .inr (.inl (g Mg.tm.initialState)))
  | .halt => .load (fun _ => .inl none) (.goto fun _ => .inl .revG)

private def liftCompL : TM2.Stmt ML.tm.Γ ML.tm.Λ ML.tm.σ → CompStmt Mg ML
  | .push k g q => .push (.inr (.inr k)) (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g ML.tm.initialState) (liftCompL q)
  | .peek k g q => .peek (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g ML.tm.initialState o))) (liftCompL q)
  | .pop k g q => .pop (.inr (.inr k)) (fun s o => match s with
      | .inr (.inr v) => .inr (.inr (g v o))
      | _ => .inr (.inr (g ML.tm.initialState o))) (liftCompL q)
  | .load g q => .load (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g ML.tm.initialState))) (liftCompL q)
  | .branch g q₁ q₂ => .branch (fun s => match s with
      | .inr (.inr v) => g v
      | _ => g ML.tm.initialState) (liftCompL q₁) (liftCompL q₂)
  | .goto g => .goto (fun s => match s with
      | .inr (.inr v) => .inr (.inr (g v))
      | _ => .inr (.inr (g ML.tm.initialState)))
  | .halt => .load (fun _ => .inr (.inl Mg.tm.initialState)) .halt

private def compProg : CompΛ Mg ML → CompStmt Mg ML
  | .inl .revG =>
    .pop (.inr (.inl Mg.tm.k₁)) (fun _ x => .inl (x.map Mg.outputAlphabet.toFun))
      (.branch (fun s => (compOpt Mg ML s).isSome)
        (.push (.inl ()) (fun s => (compOpt Mg ML s).getD false)
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revG)))
        (.load (fun _ => .inl none) (.goto fun _ => .inl .revToL)))
  | .inl .revToL =>
    .pop (.inl ()) (fun _ x => .inl x)
      (.branch (fun s => (compOpt Mg ML s).isSome)
        (.push (.inr (.inr ML.tm.k₀)) (fun s => ML.inputAlphabet.invFun ((compOpt Mg ML s).getD false))
          (.load (fun _ => .inl none) (.goto fun _ => .inl .revToL)))
        (.load (fun _ => .inr (.inr ML.tm.initialState)) (.goto fun _ => .inr (.inr ML.tm.main))))
  | .inr (.inl l) => liftCompG Mg ML (Mg.tm.m l)
  | .inr (.inr l) => liftCompL Mg ML (ML.tm.m l)

private noncomputable abbrev compTM : FinTM2 where
  K := CompK Mg ML
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inr (.inl Mg.tm.k₀)
  k₁ := .inr (.inr ML.tm.k₁)
  Γ := CompΓ Mg ML
  Λ := CompΛ Mg ML
  main := .inr (.inl Mg.tm.main)
  ΛFin := inferInstance
  σ := Compσ Mg ML
  initialState := .inr (.inl Mg.tm.initialState)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := compProg Mg ML

private abbrev CompCfg := TM2.Cfg (CompΓ Mg ML) (CompΛ Mg ML) (Compσ Mg ML)

private def mkCompStk (tmp : List Bool) (sg : ∀ k, List (Mg.tm.Γ k))
    (sl : ∀ k, List (ML.tm.Γ k)) : ∀ k : CompK Mg ML, List (CompΓ Mg ML k)
  | .inl () => tmp
  | .inr (.inl k) => sg k
  | .inr (.inr k) => sl k

private def empG : ∀ k : Mg.tm.K, List (Mg.tm.Γ k) := fun _ => []
private def empL : ∀ k : ML.tm.K, List (ML.tm.Γ k) := fun _ => []

private def mkGK1 (xs : List (Mg.tm.Γ Mg.tm.k₁)) : ∀ k, List (Mg.tm.Γ k) :=
  fun k => if h : k = Mg.tm.k₁ then h ▸ xs else []
private def mkLK0 (xs : List (ML.tm.Γ ML.tm.k₀)) : ∀ k, List (ML.tm.Γ k) :=
  fun k => if h : k = ML.tm.k₀ then h ▸ xs else []

private lemma mkGK1_nil : mkGK1 Mg [] = empG Mg := by
  funext k; dsimp only [mkGK1, empG]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkGK1_at (xs) : mkGK1 Mg xs Mg.tm.k₁ = xs := by simp [mkGK1]
private lemma upd_mkGK1 (xs ys) : Function.update (mkGK1 Mg xs) Mg.tm.k₁ ys = mkGK1 Mg ys := by
  funext k; by_cases h : k = Mg.tm.k₁
  · subst h; simp [Function.update, mkGK1]
  · simp [Function.update, mkGK1, h]

private lemma mkLK0_nil : mkLK0 ML [] = empL ML := by
  funext k; dsimp only [mkLK0, empL]; split_ifs with h
  · subst h; rfl
  · rfl
private lemma mkLK0_at (xs) : mkLK0 ML xs ML.tm.k₀ = xs := by simp [mkLK0]
private lemma upd_mkLK0 (xs ys) : Function.update (mkLK0 ML xs) ML.tm.k₀ ys = mkLK0 ML ys := by
  funext k; by_cases h : k = ML.tm.k₀
  · subst h; simp [Function.update, mkLK0]
  · simp [Function.update, mkLK0, h]

private lemma cupd_tmp (tmp sg sl v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inl ()) v = mkCompStk Mg ML v sg sl := by
  funext j; rcases j with ⟨⟩ | (k | k) <;> rfl

private lemma cupd_g (tmp sg sl k v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inr (.inl k)) v =
    mkCompStk Mg ML tmp (Function.update sg k v) sl := by
  funext j; rcases j with ⟨⟩ | (j | j)
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkCompStk]
    · simp [Function.update, mkCompStk, h]
  · rfl

private lemma cupd_l (tmp sg sl k v) :
    Function.update (mkCompStk Mg ML tmp sg sl) (.inr (.inr k)) v =
    mkCompStk Mg ML tmp sg (Function.update sl k v) := by
  funext j; rcases j with ⟨⟩ | (j | j)
  · rfl
  · rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkCompStk]
    · simp [Function.update, mkCompStk, h]

private noncomputable def cIter (n : ℕ) (c : CompCfg Mg ML) : Option (CompCfg Mg ML) :=
  (fun o => Option.bind o (TM2.step (compProg Mg ML)))^[n] (some c)

private lemma cIter_succ (n : ℕ) (c₁ c₂ : CompCfg Mg ML) (h : TM2.step (compProg Mg ML) c₁ = some c₂) :
    cIter Mg ML (n + 1) c₁ = cIter Mg ML n c₂ := by
  dsimp only [cIter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma cIter_trans {n₁ n₂ : ℕ} {c₁ c₂ c₃ : CompCfg Mg ML}
    (h₁ : cIter Mg ML n₁ c₁ = some c₂) (h₂ : cIter Mg ML n₂ c₂ = some c₃) :
    cIter Mg ML (n₁ + n₂) c₁ = some c₃ := by
  dsimp only [cIter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

private def liftCompCfgG (c : Mg.tm.Cfg) : CompCfg Mg ML :=
  match c.l with
  | some l => ⟨some (.inr (.inl l)), .inr (.inl c.var), mkCompStk Mg ML [] c.stk (empL ML)⟩
  | none => ⟨some (.inl .revG), .inl none, mkCompStk Mg ML [] c.stk (empL ML)⟩

private def liftCompCfgL (c : ML.tm.Cfg) : CompCfg Mg ML :=
  match c.l with
  | some l => ⟨some (.inr (.inr l)), .inr (.inr c.var), mkCompStk Mg ML [] (empG Mg) c.stk⟩
  | none => ⟨none, .inr (.inl Mg.tm.initialState), mkCompStk Mg ML [] (empG Mg) c.stk⟩

private lemma stepAux_liftCompG (q : TM2.Stmt Mg.tm.Γ Mg.tm.Λ Mg.tm.σ) :
    ∀ (v : Mg.tm.σ) (S : ∀ k, List (Mg.tm.Γ k)),
      TM2.stepAux (liftCompG Mg ML q) (.inr (.inl v)) (mkCompStk Mg ML [] S (empL ML)) =
      liftCompCfgG Mg ML (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk, cupd_g]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftCompG, TM2.stepAux, mkCompStk, cupd_g]; exact ih _ _
  | load g q ih => intro v S; simp only [liftCompG, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftCompG, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma stepAux_liftCompL (q : TM2.Stmt ML.tm.Γ ML.tm.Λ ML.tm.σ) :
    ∀ (v : ML.tm.σ) (S : ∀ k, List (ML.tm.Γ k)),
      TM2.stepAux (liftCompL Mg ML q) (.inr (.inr v)) (mkCompStk Mg ML [] (empG Mg) S) =
      liftCompCfgL Mg ML (TM2.stepAux q v S) := by
  induction q with
  | push k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk, cupd_l]; exact ih v _
  | peek k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk]; exact ih _ S
  | pop k g q ih => intro v S; simp only [liftCompL, TM2.stepAux, mkCompStk, cupd_l]; exact ih _ _
  | load g q ih => intro v S; simp only [liftCompL, TM2.stepAux]; exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S; simp only [liftCompL, TM2.stepAux]; cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

private lemma run_compG :
    ∀ (t : ℕ) (c₁ c₂ : Mg.tm.Cfg),
      (fun o => Option.bind o Mg.tm.step)^[t] (some c₁) = some c₂ →
      cIter Mg ML t (liftCompCfgG Mg ML c₁) = some (liftCompCfgG Mg ML c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o Mg.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : Mg.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (compProg Mg ML) (liftCompCfgG Mg ML ⟨some l, v, S⟩) =
          some (liftCompCfgG Mg ML (TM2.stepAux (Mg.tm.m l) v S)) := by
        simp only [liftCompCfgG, TM2.step, compProg]
        exact congrArg some (stepAux_liftCompG Mg ML (Mg.tm.m l) v S)
      rw [cIter_succ Mg ML t _ _ hst]; exact ih _ c₂ h

private lemma run_compL :
    ∀ (t : ℕ) (c₁ c₂ : ML.tm.Cfg),
      (fun o => Option.bind o ML.tm.step)^[t] (some c₁) = some c₂ →
      cIter Mg ML t (liftCompCfgL Mg ML c₁) = some (liftCompCfgL Mg ML c₂) := by
  intro t; induction t with
  | zero => intro c₁ c₂ h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro c₁ c₂ h
    have hnone : ∀ m, (fun o => Option.bind o ML.tm.step)^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases c₁ with ⟨l, v, S⟩; cases l with
    | none => have : ML.tm.step ⟨none, v, S⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (compProg Mg ML) (liftCompCfgL Mg ML ⟨some l, v, S⟩) =
          some (liftCompCfgL Mg ML (TM2.stepAux (ML.tm.m l) v S)) := by
        simp only [liftCompCfgL, TM2.step, compProg]
        exact congrArg some (stepAux_liftCompL Mg ML (ML.tm.m l) v S)
      rw [cIter_succ Mg ML t _ _ hst]; exact ih _ c₂ h

private lemma run_compRevG :
    ∀ (xs acc : List Bool),
      cIter Mg ML (xs.length + 1)
        ⟨some (.inl .revG), .inl none,
          mkCompStk Mg ML acc (mkGK1 Mg (xs.map Mg.outputAlphabet.invFun)) (empL ML)⟩ =
      some ⟨some (.inl .revToL), .inl none,
        mkCompStk Mg ML (xs.reverse ++ acc) (empG Mg) (empL ML)⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cIter_succ Mg ML 0 _ _ ?_
    simp [TM2.step, compProg, TM2.stepAux, mkCompStk, mkGK1_at, upd_mkGK1,
      compOpt, cupd_g]
    rw [mkGK1_nil]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (compProg Mg ML)
        ⟨some (.inl .revG), .inl none,
          mkCompStk Mg ML acc (mkGK1 Mg ((b :: t).map Mg.outputAlphabet.invFun)) (empL ML)⟩ =
      some ⟨some (.inl .revG), .inl none,
        mkCompStk Mg ML (b :: acc) (mkGK1 Mg (t.map Mg.outputAlphabet.invFun)) (empL ML)⟩ := by
      simp [TM2.step, compProg, TM2.stepAux, mkCompStk, mkGK1_at, upd_mkGK1,
        compOpt, cupd_g, cupd_tmp]
    rw [cIter_succ Mg ML (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_compRevToL :
    ∀ (xs acc : List Bool),
      cIter Mg ML (xs.length + 1)
        ⟨some (.inl .revToL), .inl none,
          mkCompStk Mg ML xs (empG Mg) (mkLK0 ML (acc.map ML.inputAlphabet.invFun))⟩ =
      some ⟨some (.inr (.inr ML.tm.main)), .inr (.inr ML.tm.initialState),
        mkCompStk Mg ML [] (empG Mg) (mkLK0 ML ((xs.reverse ++ acc).map ML.inputAlphabet.invFun))⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine cIter_succ Mg ML 0 _ _ ?_
    simp [TM2.step, compProg, TM2.stepAux, mkCompStk, compOpt, cupd_tmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step (compProg Mg ML)
        ⟨some (.inl .revToL), .inl none,
          mkCompStk Mg ML (b :: t) (empG Mg) (mkLK0 ML (acc.map ML.inputAlphabet.invFun))⟩ =
      some ⟨some (.inl .revToL), .inl none,
        mkCompStk Mg ML t (empG Mg) (mkLK0 ML ((b :: acc).map ML.inputAlphabet.invFun))⟩ := by
      simp [TM2.step, compProg, TM2.stepAux, mkCompStk, compOpt, cupd_tmp, cupd_l,
        mkLK0_at, upd_mkLK0]
    rw [cIter_succ Mg ML (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private noncomputable def compTimePoly : Polynomial ℕ :=
  let q := Polynomial.X + Polynomial.C (maxPush Mg.tm) * Mg.time
  Mg.time + Polynomial.C 2 * q + Polynomial.C 4 + ML.time.comp q

private lemma comp_exists_steps (u : List Bool) :
    ∃ t ≤ (compTimePoly Mg ML).eval (bitEncode u).length,
      cIter Mg ML t (initList (compTM Mg ML) (List.map Mg.inputAlphabet.invFun (bitEncode u))) =
      some (haltList (compTM Mg ML) (List.map ML.outputAlphabet.invFun [L (g u)])) := by
  set N := (bitEncode u).length
  let hmg := Mg.outputsFun u
  let hml := ML.outputsFun (g u)
  have hInit : initList (compTM Mg ML) (List.map Mg.inputAlphabet.invFun (bitEncode u)) =
      liftCompCfgG Mg ML (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u))) := by
    dsimp only [initList, compTM, liftCompCfgG]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · dsimp only [mkCompStk]
      by_cases hj : j = Mg.tm.k₀
      · subst hj; simp
      · simp [hj]
    · rfl
  have hGHalt : liftCompCfgG Mg ML (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u)))) =
      ⟨some (.inl .revG), .inl none,
        mkCompStk Mg ML [] (mkGK1 Mg ((bitEncode (g u)).map Mg.outputAlphabet.invFun)) (empL ML)⟩ := by
    dsimp only [liftCompCfgG, haltList]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · dsimp only [mkCompStk, mkGK1]; split_ifs with h
      · subst h; rfl
      · rfl
    · rfl
  have hLInit : liftCompCfgL Mg ML (initList ML.tm (List.map ML.inputAlphabet.invFun (bitEncode (g u)))) =
      ⟨some (.inr (.inr ML.tm.main)), .inr (.inr ML.tm.initialState),
        mkCompStk Mg ML [] (empG Mg) (mkLK0 ML ((bitEncode (g u)).map ML.inputAlphabet.invFun))⟩ := by
    dsimp only [liftCompCfgL, initList]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · rfl
    · dsimp only [mkCompStk, mkLK0]; split_ifs with h
      · subst h; rfl
      · rfl
  have hLHalt : liftCompCfgL Mg ML (haltList ML.tm (List.map ML.outputAlphabet.invFun [L (g u)])) =
      haltList (compTM Mg ML) (List.map ML.outputAlphabet.invFun [L (g u)]) := by
    dsimp only [liftCompCfgL, haltList, compTM]; congr 1; funext j; rcases j with ⟨⟩ | (j | j)
    · rfl
    · rfl
    · dsimp only [mkCompStk]
      by_cases hj : j = ML.tm.k₁
      · subst hj; simp
      · simp [hj]
  have s1 : cIter Mg ML hmg.steps
        (liftCompCfgG Mg ML (initList Mg.tm (List.map Mg.inputAlphabet.invFun (bitEncode u)))) =
      some (liftCompCfgG Mg ML (haltList Mg.tm (List.map Mg.outputAlphabet.invFun (bitEncode (g u))))) :=
    run_compG Mg ML hmg.steps _ _ hmg.evals_in_steps
  rw [← hInit, hGHalt] at s1
  have s2 := run_compRevG Mg ML (bitEncode (g u)) []
  simp only [List.append_nil] at s2
  have s3 := run_compRevToL Mg ML (bitEncode (g u)).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_nil,
    mkLK0_nil] at s3
  have s4 : cIter Mg ML hml.steps
        (liftCompCfgL Mg ML (initList ML.tm (List.map ML.inputAlphabet.invFun (bitEncode (g u))))) =
      some (liftCompCfgL Mg ML (haltList ML.tm (List.map ML.outputAlphabet.invFun [L (g u)]))) :=
    run_compL Mg ML hml.steps _ _ hml.evals_in_steps
  rw [hLInit, hLHalt] at s4
  have cAll := cIter_trans Mg ML (cIter_trans Mg ML (cIter_trans Mg ML s1 s2) s3) s4
  have hG_le : (bitEncode (g u)).length ≤ N + maxPush Mg.tm * Mg.time.eval N :=
    output_bitEncode_len_le Mg u
  have hmg_le : hmg.steps ≤ Mg.time.eval N := hmg.steps_le_m
  have hml_le : hml.steps ≤ ML.time.eval (N + maxPush Mg.tm * Mg.time.eval N) :=
    hml.steps_le_m.trans (poly_eval_mono ML.time hG_le)
  have hPT : (compTimePoly Mg ML).eval N =
      Mg.time.eval N + 2 * (N + maxPush Mg.tm * Mg.time.eval N) + 4 +
      ML.time.eval (N + maxPush Mg.tm * Mg.time.eval N) := by
    simp only [compTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
  exact ⟨_, by rw [hPT]; omega, cAll⟩

private noncomputable def compComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode (fun u => L (g u)) where
  tm := compTM Mg ML
  inputAlphabet := Mg.inputAlphabet
  outputAlphabet := ML.outputAlphabet
  time := compTimePoly Mg ML
  outputsFun u :=
    { steps := (comp_exists_steps Mg ML u).choose
      evals_in_steps := (comp_exists_steps Mg ML u).choose_spec.2
      steps_le_m := (comp_exists_steps Mg ML u).choose_spec.1 }

end CompMachine

end OMA.PneNPR18H4R2H2R1H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1.H2 := by
  intro f L hf hL
  rcases hf with ⟨Mf⟩
  rcases hL with ⟨ML⟩
  exact ⟨OMA.PneNPR18H4R2H2R1H3R1H2.compComputable Mf ML⟩
