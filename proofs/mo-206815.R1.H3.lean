import OMAReductions.R_mo_206815_R1
import Mathlib

namespace Mo206815R1H3

open OMA.S_mo_206815 Turing StateTransition

/-! ### Binary encoding and suffix lemmas -/

private lemma bits_two_pow (m : ℕ) :
    (2 ^ m).bits = List.replicate m false ++ [true] := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpos : 2 ^ m ≠ 0 := by positivity
    have hbit : Nat.bit false (2 ^ m) = 2 ^ (m + 1) := by
      simp [Nat.bit, pow_succ, mul_comm]
    rw [← hbit, Nat.bits_append_bit _ _ (fun h => absurd h hpos), ih]
    rfl

private lemma number_two_pow (m : ℕ) :
    number (2 ^ m) = List.replicate m 0 ++ [1, 2] := by
  simp [number, bits_two_pow]

private lemma log_succ_eq_max_bits_length (k : ℕ) :
    Nat.log 2 k + 1 = max 1 k.bits.length := by
  by_cases hk : k = 0
  · subst hk
    decide
  · rw [Nat.size_eq_bits_len]
    have hpos : 1 ≤ k.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hk)
    have hlt : k < 2 ^ k.size := Nat.lt_size_self k
    have hle : 2 ^ (k.size - 1) ≤ k := by
      by_contra h
      push Not at h
      have hs : k.size ≤ k.size - 1 := Nat.size_le.mpr h
      omega
    have hlog : Nat.log 2 k = k.size - 1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by decide, hk⟩)]
      refine ⟨hle, ?_⟩
      rwa [Nat.sub_add_cancel hpos]
    omega

private lemma number_pow_log_succ (k : ℕ) :
    number (2 ^ (Nat.log 2 k + 1)) = List.replicate (max 1 k.bits.length) 0 ++ [1, 2] := by
  rw [log_succ_eq_max_bits_length, number_two_pow]

private lemma three_notMem_suffix_rev (s : Fin 5) (hs : s ≠ 3) (k : ℕ) :
    (3 : Fin 5) ∉ ([s] ++ number k).reverse := by
  simp only [List.mem_reverse, List.mem_append, List.mem_singleton, number, List.mem_map]
  rintro (rfl | ⟨b, _, hb⟩ | h2)
  · exact hs rfl
  · cases b <;> exact absurd hb (by decide)
  · exact absurd h2 (by decide)

private lemma two_notMem_bits_map (k : ℕ) :
    (2 : Fin 5) ∉ k.bits.map (fun b => if b then (1 : Fin 5) else 0) := by
  simp only [List.mem_map]
  rintro ⟨b, _, hb⟩
  cases b <;> exact absurd hb (by decide)

/-! ### Generic TM2 time and output-length bounds -/

private def pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q => pushBound q
  | .pop _ _ q => pushBound q
  | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushBound q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux, pushBound]
    omega
  | peek k' f q ih =>
    simpa [TM2.stepAux, pushBound] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux, pushBound]
    omega
  | load a q ih =>
    simpa [TM2.stepAux, pushBound] using ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]
    cases f v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    simp [TM2.stepAux, pushBound]
  | halt =>
    simp [TM2.stepAux, pushBound]

private def maxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => pushBound (tm.m l))

private lemma step_stk_length_le (tm : FinTM2) {c c' : tm.Cfg}
    (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  let _ := tm.ΛFin
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some lbl =>
      simp only [FinTM2.step, TM2.step] at h
      cases h
      have hle : pushBound (tm.m lbl) ≤ maxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushBound (tm.m l)) (Finset.mem_univ lbl)
      exact (stepAux_stk_length_le (tm.m lbl) v S k).trans (Nat.add_le_add_left hle _)

private lemma iterate_none {α : Type*} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma iterate_stk_length_le (tm : FinTM2) (t : ℕ) :
    ∀ {c c' : tm.Cfg}, (flip bind tm.step)^[t] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + t * maxPush tm := by
  induction t with
  | zero =>
    intro c c' h k
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    intro c c' h k
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[t] (tm.step c) = some c' at h
    cases hs : tm.step c with
    | none =>
      rw [hs, iterate_none] at h
      cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := step_stk_length_le tm hs k
      have h2 := ih h k
      have hm : (t + 1) * maxPush tm = t * maxPush tm + maxPush tm := by ring
      omega

private lemma tm2OutputsInTime_length_le (tm : FinTM2)
    {inp : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime tm inp (some out) m) :
    out.length ≤ inp.length + m * maxPush tm := by
  have h1 := iterate_stk_length_le tm h.steps h.evals_in_steps tm.k₁
  have hout : ((haltList tm out).stk tm.k₁).length = out.length := by
    simp [haltList]
  have hinp_all : ∀ k : tm.K, ((initList tm inp).stk k).length ≤ inp.length := by
    intro k
    unfold initList
    dsimp only
    split_ifs with hk
    · cases hk; exact le_rfl
    · simp
  have hinp := hinp_all tm.k₁
  rw [hout] at h1
  have hmul : h.steps * maxPush tm ≤ m * maxPush tm := Nat.mul_le_mul_right _ h.steps_le_m
  omega

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Generic TM2 subroutine lifting -/

private def liftStmt {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (embΓ : ∀ k, Γ₁ k ≃ Γ₂ (embK k))
    (embL : Λ₁ → Λ₂) (embσ : σ₁ → σ₂) (projσ : σ₂ → σ₁)
    (nextL : Option Λ₂) (nextσ : σ₂) :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt Γ₂ Λ₂ σ₂
  | .push k f q =>
      .push (embK k) (fun v => embΓ k (f (projσ v)))
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q)
  | .peek k f q =>
      .peek (embK k) (fun v o => embσ (f (projσ v) (o.map (embΓ k).symm)))
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q)
  | .pop k f q =>
      .pop (embK k) (fun v o => embσ (f (projσ v) (o.map (embΓ k).symm)))
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q)
  | .load a q =>
      .load (fun v => embσ (a (projσ v)))
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (projσ v))
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q₁)
        (liftStmt embK embΓ embL embσ projσ nextL nextσ q₂)
  | .goto f =>
      .goto (fun v => embL (f (projσ v)))
  | .halt =>
      match nextL with
      | some lbl => .load (fun _ => nextσ) (.goto (fun _ => lbl))
      | none => .load (fun _ => nextσ) .halt

private def RelS {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (embK : K₁ → K₂) (embΓ : ∀ k, Γ₁ k ≃ Γ₂ (embK k))
    (bg : ∀ k, List (Γ₂ k)) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) : Prop :=
  (∀ k₁, S₂ (embK k₁) = (S₁ k₁).map (embΓ k₁)) ∧
  (∀ k₂, (∀ k₁, k₂ ≠ embK k₁) → S₂ k₂ = bg k₂)

private def RelCfg {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (embΓ : ∀ k, Γ₁ k ≃ Γ₂ (embK k))
    (embL : Λ₁ → Λ₂) (embσ : σ₁ → σ₂) (nextL : Option Λ₂) (nextσ : σ₂)
    (bg : ∀ k, List (Γ₂ k)) (c₁ : TM2.Cfg Γ₁ Λ₁ σ₁) (c₂ : TM2.Cfg Γ₂ Λ₂ σ₂) : Prop :=
  RelS embK embΓ bg c₁.stk c₂.stk ∧
  c₂.l = (match c₁.l with | some l => some (embL l) | none => nextL) ∧
  c₂.var = (match c₁.l with | some _ => embσ c₁.var | none => nextσ)

private lemma stepAux_liftStmt
    {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (hembK : Function.Injective embK)
    (embΓ : ∀ k, Γ₁ k ≃ Γ₂ (embK k))
    (embL : Λ₁ → Λ₂) (embσ : σ₁ → σ₂) (projσ : σ₂ → σ₁)
    (hproj : ∀ v, projσ (embσ v) = v)
    (nextL : Option Λ₂) (nextσ : σ₂)
    (bg : ∀ k, List (Γ₂ k))
    (q : TM2.Stmt Γ₁ Λ₁ σ₁) (v : σ₁) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k))
    (hS : RelS embK embΓ bg S₁ S₂) :
    RelCfg embK embΓ embL embσ nextL nextσ bg
      (TM2.stepAux q v S₁)
      (TM2.stepAux (liftStmt embK embΓ embL embσ projσ nextL nextσ q) (embσ v) S₂) := by
  induction q generalizing v S₁ S₂ with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, hproj]
    apply ih v (Function.update S₁ k (f v :: S₁ k))
      (Function.update S₂ (embK k) (embΓ k (f v) :: S₂ (embK k)))
    refine ⟨?_, ?_⟩
    · intro k₁
      by_cases hk : k₁ = k
      · subst hk
        rw [Function.update_self, Function.update_self, hS.1 k₁]
        rfl
      · have hne : embK k₁ ≠ embK k := fun h => hk (hembK h)
        rw [Function.update_of_ne hne, Function.update_of_ne hk, hS.1 k₁]
    · intro k₂ hk₂
      rw [Function.update_of_ne (hk₂ k), hS.2 k₂ hk₂]
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, hproj]
    have hhead : (S₂ (embK k)).head?.map (embΓ k).symm = (S₁ k).head? := by
      rw [hS.1 k, List.head?_map, Option.map_map]
      simp
    rw [hhead]
    exact ih (f v (S₁ k).head?) S₁ S₂ hS
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, hproj]
    have hhead : (S₂ (embK k)).head?.map (embΓ k).symm = (S₁ k).head? := by
      rw [hS.1 k, List.head?_map, Option.map_map]
      simp
    rw [hhead]
    apply ih (f v (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
      (Function.update S₂ (embK k) (S₂ (embK k)).tail)
    refine ⟨?_, ?_⟩
    · intro k₁
      by_cases hk : k₁ = k
      · subst hk
        have htail : ((S₁ k₁).map (embΓ k₁)).tail = (S₁ k₁).tail.map (embΓ k₁) := by
          cases S₁ k₁ <;> rfl
        rw [Function.update_self, Function.update_self, hS.1 k₁, htail]
      · have hne : embK k₁ ≠ embK k := fun h => hk (hembK h)
        rw [Function.update_of_ne hne, Function.update_of_ne hk, hS.1 k₁]
    · intro k₂ hk₂
      rw [Function.update_of_ne (hk₂ k), hS.2 k₂ hk₂]
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux, hproj]
    exact ih (a v) S₁ S₂ hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hproj]
    cases f v
    · exact ih₂ v S₁ S₂ hS
    · exact ih₁ v S₁ S₂ hS
  | goto f =>
    simp only [liftStmt, TM2.stepAux, hproj, RelCfg]
    exact ⟨hS, trivial, trivial⟩
  | halt =>
    cases nextL with
    | none =>
      simp only [liftStmt, TM2.stepAux, RelCfg]
      exact ⟨hS, trivial, trivial⟩
    | some lbl =>
      simp only [liftStmt, TM2.stepAux, RelCfg]
      exact ⟨hS, trivial, trivial⟩

private lemma iterate_liftStmt
    {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (M₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (M₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
    (embK : K₁ → K₂) (hembK : Function.Injective embK)
    (embΓ : ∀ k, Γ₁ k ≃ Γ₂ (embK k))
    (embL : Λ₁ → Λ₂) (embσ : σ₁ → σ₂) (projσ : σ₂ → σ₁)
    (hproj : ∀ v, projσ (embσ v) = v)
    (nextL : Option Λ₂) (nextσ : σ₂)
    (hM : ∀ l, M₂ (embL l) = liftStmt embK embΓ embL embσ projσ nextL nextσ (M₁ l))
    (bg : ∀ k, List (Γ₂ k)) (t : ℕ) :
    ∀ {c₁ c₁' : TM2.Cfg Γ₁ Λ₁ σ₁} {c₂ : TM2.Cfg Γ₂ Λ₂ σ₂},
      RelCfg embK embΓ embL embσ nextL nextσ bg c₁ c₂ →
      (flip bind (TM2.step M₁))^[t] (some c₁) = some c₁' →
      ∃ c₂', (flip bind (TM2.step M₂))^[t] (some c₂) = some c₂' ∧
        RelCfg embK embΓ embL embσ nextL nextσ bg c₁' c₂' := by
  induction t with
  | zero =>
    intro c₁ c₁' c₂ hrel h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    exact ⟨c₂, rfl, hrel⟩
  | succ t ih =>
    intro c₁ c₁' c₂ hrel h
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step M₁))^[t] (TM2.step M₁ c₁) = some c₁' at h
    cases c₁ with
    | mk l₁ v₁ S₁ =>
      cases l₁ with
      | none =>
        simp only [TM2.step, iterate_none] at h
        cases h
      | some lbl =>
        simp only [TM2.step] at h
        rcases hrel with ⟨hS, hl2, hv2⟩
        cases c₂ with
        | mk l₂ v₂ S₂ =>
          dsimp only at hl2 hv2 hS
          subst hl2 hv2
          have hstep2 : TM2.step M₂ ⟨some (embL lbl), embσ v₁, S₂⟩ =
              some (TM2.stepAux (liftStmt embK embΓ embL embσ projσ nextL nextσ (M₁ lbl))
                (embσ v₁) S₂) := by
            simp [TM2.step, hM lbl]
          have hrel1 := stepAux_liftStmt embK hembK embΓ embL embσ projσ hproj
            nextL nextσ bg (M₁ lbl) v₁ S₁ S₂ hS
          obtain ⟨c₂', hc₂', hrel'⟩ := ih hrel1 h
          refine ⟨c₂', ?_, hrel'⟩
          rw [Function.iterate_succ_apply]
          change (flip bind (TM2.step M₂))^[t] (TM2.step M₂ ⟨some (embL lbl), embσ v₁, S₂⟩) = _
          rw [hstep2]
          exact hc₂'

/-! ### Generic stack-pouring helper -/

private def evalsTo_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsTo f a (some b) :=
  ⟨1, by simpa [Function.iterate_one, flip] using h⟩

private def pourStmt {K : Type} {Γ : K → Type} {Λ σf σg : Type}
    (src dst : K) (φ : Γ src → Fin 5) (ψ : Fin 5 → Γ dst)
    (loopLbl nextLbl : Λ) (nextVar : Option (Fin 5) ⊕ σf ⊕ σg) :
    TM2.Stmt Γ Λ (Option (Fin 5) ⊕ σf ⊕ σg) :=
  .pop src (fun _ o => Sum.inl (o.map φ)) <|
  .branch (fun v => match v with | .inl (some _) => true | _ => false)
    (.push dst (fun v => ψ (match v with | .inl (some a) => a | _ => 0)) <|
      .goto (fun _ => loopLbl))
    (.load (fun _ => nextVar) <| .goto (fun _ => nextLbl))

private def evals_pour {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σf σg : Type}
    (M : Λ → TM2.Stmt Γ Λ (Option (Fin 5) ⊕ σf ⊕ σg))
    (src dst : K) (hne : src ≠ dst)
    (φ : Γ src → Fin 5) (ψ : Fin 5 → Γ dst)
    (loopLbl nextLbl : Λ) (nextVar : Option (Fin 5) ⊕ σf ⊕ σg)
    (hM : M loopLbl = pourStmt src dst φ ψ loopLbl nextLbl nextVar)
    (xs : List (Γ src)) :
    ∀ (ys : List (Γ dst)) (v : Option (Fin 5) ⊕ σf ⊕ σg) (S : ∀ k, List (Γ k)),
      S src = xs → S dst = ys →
      EvalsToInTime (TM2.step M) ⟨some loopLbl, v, S⟩
        (some ⟨some nextLbl, nextVar,
          Function.update (Function.update S src []) dst ((xs.map (ψ ∘ φ)).reverse ++ ys)⟩)
        (xs.length + 1) := by
  induction xs with
  | nil =>
    intro ys v S hsrc hdst
    have hstep : TM2.step M ⟨some loopLbl, v, S⟩ =
        some ⟨some nextLbl, nextVar,
          Function.update (Function.update S src []) dst ((List.nil.map (ψ ∘ φ)).reverse ++ ys)⟩ := by
      simp only [TM2.step, hM, pourStmt, TM2.stepAux, hsrc, List.head?_nil, Option.map_none,
        List.tail_nil, cond_false, List.map_nil, List.reverse_nil, List.nil_append]
      congr 2
      funext k
      by_cases hk : k = dst
      · subst hk
        simp [Function.update_of_ne hne.symm, hdst]
      · simp [Function.update_of_ne hk]
    exact ⟨evalsTo_one hstep, le_rfl⟩
  | cons x xs ih =>
    intro ys v S hsrc hdst
    let S₁ := Function.update (Function.update S src xs) dst (ψ (φ x) :: ys)
    have hstep : TM2.step M ⟨some loopLbl, v, S⟩ =
        some ⟨some loopLbl, Sum.inl (some (φ x)), S₁⟩ := by
      simp only [TM2.step, hM, pourStmt, TM2.stepAux, hsrc, List.head?_cons, Option.map_some,
        List.tail_cons, cond_true, S₁]
      congr 2
      funext k
      by_cases hk : k = dst
      · subst hk
        simp [Function.update_of_ne hne.symm, hdst]
      · simp [Function.update_of_ne hk]
    have hS1_src : S₁ src = xs := by
      simp [S₁, Function.update_of_ne hne]
    have hS1_dst : S₁ dst = ψ (φ x) :: ys := by
      simp [S₁]
    have hrest := ih (ψ (φ x) :: ys) (Sum.inl (some (φ x))) S₁ hS1_src hS1_dst
    have hstk : Function.update (Function.update S₁ src []) dst
          ((xs.map (ψ ∘ φ)).reverse ++ (ψ (φ x) :: ys)) =
        Function.update (Function.update S src []) dst
          (((x :: xs).map (ψ ∘ φ)).reverse ++ ys) := by
      funext k
      by_cases hkd : k = dst
      · subst hkd
        simp [Function.comp_apply]
      · by_cases hks : k = src
        · subst hks
          simp [Function.update_of_ne hne]
        · simp [S₁, Function.update_of_ne hkd, Function.update_of_ne hks]
    rw [hstk] at hrest
    have hcomb := EvalsToInTime.trans (TM2.step M) 1 (xs.length + 1)
      ⟨some loopLbl, v, S⟩ ⟨some loopLbl, Sum.inl (some (φ x)), S₁⟩ _
      ⟨evalsTo_one hstep, le_rfl⟩ hrest
    exact ⟨hcomb.toEvalsTo, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomb.steps_le_m⟩

private def evals_pour_to {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σf σg : Type}
    (M : Λ → TM2.Stmt Γ Λ (Option (Fin 5) ⊕ σf ⊕ σg))
    (src dst : K) (hne : src ≠ dst)
    (φ : Γ src → Fin 5) (ψ : Fin 5 → Γ dst)
    (loopLbl nextLbl : Λ) (nextVar : Option (Fin 5) ⊕ σf ⊕ σg)
    (hM : M loopLbl = pourStmt src dst φ ψ loopLbl nextLbl nextVar)
    (xs : List (Γ src)) (ys : List (Γ dst)) (v : Option (Fin 5) ⊕ σf ⊕ σg)
    (S S' : ∀ k, List (Γ k)) (hsrc : S src = xs) (hdst : S dst = ys)
    (hS' : ∀ k, Function.update (Function.update S src []) dst ((xs.map (ψ ∘ φ)).reverse ++ ys) k = S' k) :
    EvalsToInTime (TM2.step M) ⟨some loopLbl, v, S⟩ (some ⟨some nextLbl, nextVar, S'⟩) (xs.length + 1) := by
  have h := evals_pour M src dst hne φ ψ loopLbl nextLbl nextVar hM xs ys v S hsrc hdst
  rw [show Function.update (Function.update S src []) dst ((xs.map (ψ ∘ φ)).reverse ++ ys) = S' from funext hS'] at h
  exact h

/-! ### Combined machine for H3 -/

private inductive AuxK
  | inStk
  | revStk
  | savedStk
  | tmpStk
  deriving DecidableEq

private instance : Fintype AuxK :=
  ⟨{.inStk, .revStk, .savedStk, .tmpStk}, fun x => by cases x <;> simp⟩

private inductive AuxΛ
  | step1
  | step2
  | step3_init
  | step3_first
  | step3_rest
  | step4
  | step6
  | step7
  | step8
  deriving DecidableEq

private instance : Fintype AuxΛ :=
  ⟨{.step1, .step2, .step3_init, .step3_first, .step3_rest, .step4, .step6, .step7, .step8},
    fun x => by cases x <;> simp⟩

section Machine

variable {X : Type} {front : X → List (Fin 5)} {z : X → ℤ} {f : X → ℕ} {g : ℕ × ℤ → Bool}
variable (Mf : TM2ComputableInPolyTime
  (fun x => front x ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 (z x).natAbs + 1)))
  number f)
variable (Mg : TM2ComputableInPolyTime
  (fun u : ℕ × ℤ => number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs)
  (fun b : Bool => [b]) g)

private abbrev BigK := AuxK ⊕ Mf.tm.K ⊕ Mg.tm.K

private abbrev BigΓ : BigK Mf Mg → Type
  | .inl _ => Fin 5
  | .inr (.inl k) => Mf.tm.Γ k
  | .inr (.inr k) => Mg.tm.Γ k

private abbrev BigΛ := AuxΛ ⊕ Mf.tm.Λ ⊕ Mg.tm.Λ
private abbrev Bigσ := Option (Fin 5) ⊕ Mf.tm.σ ⊕ Mg.tm.σ

private lemma list_map_equiv_refl {α : Type*} (l : List α) :
    l.map (Equiv.refl α) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private abbrev embKF : Mf.tm.K → BigK Mf Mg := fun k => .inr (.inl k)
private abbrev embKG : Mg.tm.K → BigK Mf Mg := fun k => .inr (.inr k)
private abbrev embLF : Mf.tm.Λ → BigΛ Mf Mg := fun l => .inr (.inl l)
private abbrev embLG : Mg.tm.Λ → BigΛ Mf Mg := fun l => .inr (.inr l)
private abbrev embσF : Mf.tm.σ → Bigσ Mf Mg := fun v => .inr (.inl v)
private abbrev embσG : Mg.tm.σ → Bigσ Mf Mg := fun v => .inr (.inr v)

private abbrev getAux : Bigσ Mf Mg → Fin 5
  | .inl (some a) => a
  | _ => 0

private def projσF : Bigσ Mf Mg → Mf.tm.σ
  | .inr (.inl v) => v
  | _ => Mf.tm.initialState

private def projσG : Bigσ Mf Mg → Mg.tm.σ
  | .inr (.inr v) => v
  | _ => Mg.tm.initialState

private def bigM : BigΛ Mf Mg → TM2.Stmt (BigΓ Mf Mg) (BigΛ Mf Mg) (Bigσ Mf Mg)
  | .inl .step1 =>
      pourStmt (.inl .inStk) (.inl .revStk) id id (.inl .step1) (.inl .step2) (.inl none)
  | .inl .step2 =>
      .pop (.inl .revStk) (fun _ o => .inl o) <|
      .branch (fun v => match v with | .inl (some a) => decide (a = 3) | _ => true)
        (.goto (fun _ => .inl .step3_init))
        (.push (.inl .savedStk) (getAux Mf Mg) <| .goto (fun _ => .inl .step2))
  | .inl .step3_init =>
      .push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 2) <|
      .push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 1) <|
      .pop (.inl .savedStk) (fun _ o => .inl o) <|
      .push (.inl .tmpStk) (getAux Mf Mg) <|
      .goto (fun _ => .inl .step3_first)
  | .inl .step3_first =>
      .pop (.inl .savedStk) (fun _ o => .inl o) <|
      .push (.inl .tmpStk) (getAux Mf Mg) <|
      .push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 0) <|
      .branch (fun v => decide (getAux Mf Mg v = 2))
        (.push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 0) <|
         .push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 3) <|
         .goto (fun _ => .inl .step4))
        (.goto (fun _ => .inl .step3_rest))
  | .inl .step3_rest =>
      .pop (.inl .savedStk) (fun _ o => .inl o) <|
      .push (.inl .tmpStk) (getAux Mf Mg) <|
      .branch (fun v => decide (getAux Mf Mg v = 2))
        (.push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 0) <|
         .push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 3) <|
         .goto (fun _ => .inl .step4))
        (.push (embKF Mf Mg Mf.tm.k₀) (fun _ => Mf.inputAlphabet.invFun 0) <|
         .goto (fun _ => .inl .step3_rest))
  | .inl .step4 =>
      pourStmt (.inl .revStk) (embKF Mf Mg Mf.tm.k₀) id Mf.inputAlphabet.invFun
        (.inl .step4) (embLF Mf Mg Mf.tm.main) (embσF Mf Mg Mf.tm.initialState)
  | .inl .step6 =>
      pourStmt (.inl .tmpStk) (embKG Mf Mg Mg.tm.k₀) id Mg.inputAlphabet.invFun
        (.inl .step6) (.inl .step7) (.inl none)
  | .inl .step7 =>
      pourStmt (embKF Mf Mg Mf.tm.k₁) (.inl .revStk) Mf.outputAlphabet id
        (.inl .step7) (.inl .step8) (.inl none)
  | .inl .step8 =>
      pourStmt (.inl .revStk) (embKG Mf Mg Mg.tm.k₀) id Mg.inputAlphabet.invFun
        (.inl .step8) (embLG Mf Mg Mg.tm.main) (embσG Mf Mg Mg.tm.initialState)
  | .inr (.inl l) =>
      liftStmt (embKF Mf Mg) (fun _ => Equiv.refl _)
        (embLF Mf Mg) (embσF Mf Mg) (projσF Mf Mg)
        (some (.inl .step6)) (.inl none) (Mf.tm.m l)
  | .inr (.inr l) =>
      liftStmt (embKG Mf Mg) (fun _ => Equiv.refl _)
        (embLG Mf Mg) (embσG Mf Mg) (projσG Mf Mg)
        none (.inl none) (Mg.tm.m l)

private def bigTM : FinTM2 :=
  letI := Mf.tm.kFin
  letI := Mg.tm.kFin
  letI := Mf.tm.ΛFin
  letI := Mg.tm.ΛFin
  letI := Mf.tm.σFin
  letI := Mg.tm.σFin
  { K := BigK Mf Mg
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := .inl .inStk
    k₁ := embKG Mf Mg Mg.tm.k₁
    Γ := BigΓ Mf Mg
    Λ := BigΛ Mf Mg
    main := .inl .step1
    ΛFin := inferInstance
    σ := Bigσ Mf Mg
    initialState := .inl none
    σFin := inferInstance
    Γk₀Fin := inferInstanceAs (Fintype (Fin 5))
    m := bigM Mf Mg }

private def mkStk (sIn sRev sSaved sTmp : List (Fin 5))
    (sf : ∀ k, List (Mf.tm.Γ k)) (sg : ∀ k, List (Mg.tm.Γ k)) :
    ∀ k : BigK Mf Mg, List (BigΓ Mf Mg k)
  | .inl .inStk => sIn
  | .inl .revStk => sRev
  | .inl .savedStk => sSaved
  | .inl .tmpStk => sTmp
  | .inr (.inl k) => sf k
  | .inr (.inr k) => sg k

private def emptyF : ∀ k, List (Mf.tm.Γ k) := fun _ => []
private def emptyG : ∀ k, List (Mg.tm.Γ k) := fun _ => []

private def singleF (k₀ : Mf.tm.K) (l : List (Mf.tm.Γ k₀)) : ∀ k, List (Mf.tm.Γ k) :=
  Function.update (emptyF Mf) k₀ l

private def singleG (k₀ : Mg.tm.K) (l : List (Mg.tm.Γ k₀)) : ∀ k, List (Mg.tm.Γ k) :=
  Function.update (emptyG Mg) k₀ l

private lemma initList_bigTM_eq (inp : List (Fin 5)) :
    initList (bigTM Mf Mg) inp =
      (⟨some (.inl .step1), .inl none,
        mkStk Mf Mg inp [] [] [] (emptyF Mf) (emptyG Mg)⟩ :
        TM2.Cfg (BigΓ Mf Mg) (BigΛ Mf Mg) (Bigσ Mf Mg)) := by
  unfold initList bigTM
  dsimp only
  congr 1
  funext k
  rcases k with a | k | k
  · cases a <;> rfl
  · rfl
  · rfl

private def powTail (m : ℕ) : List (Fin 5) :=
  [3, 0] ++ List.replicate (max 1 m) 0 ++ [1, 2]

private lemma haltList_bigTM_eq (out : List (Mg.tm.Γ Mg.tm.k₁)) :
    haltList (bigTM Mf Mg) out =
      (⟨none, .inl none,
        mkStk Mf Mg [] [] [] [] (emptyF Mf) (haltList Mg.tm out).stk⟩ :
        TM2.Cfg (BigΓ Mf Mg) (BigΛ Mf Mg) (Bigσ Mf Mg)) := by
  change (⟨none, .inl none, _⟩ : TM2.Cfg (BigΓ Mf Mg) (BigΛ Mf Mg) (Bigσ Mf Mg)) = _
  congr 1
  funext k
  rcases k with a | k | k
  · cases a <;> rfl
  · rfl
  · dsimp only [mkStk, haltList]
    split
    · rename_i hk1
      have hk : k = Mg.tm.k₁ := Sum.inr.inj (Sum.inr.inj hk1)
      subst hk
      simp; rfl
    · rename_i hk1
      have hk : k ≠ Mg.tm.k₁ := fun h => hk1 (by rw [h]; rfl)
      simp [dif_neg hk]; rfl

private lemma initList_subF_stk (inp : List (Mf.tm.Γ Mf.tm.k₀)) :
    (initList Mf.tm inp).stk = singleF Mf Mf.tm.k₀ inp := by
  funext k
  unfold initList singleF emptyF
  dsimp only
  by_cases hk : k = Mf.tm.k₀
  · subst hk; simp
  · simp [dif_neg hk, Function.update_of_ne hk]

private lemma initList_subG_stk (inp : List (Mg.tm.Γ Mg.tm.k₀)) :
    (initList Mg.tm inp).stk = singleG Mg Mg.tm.k₀ inp := by
  funext k
  unfold initList singleG emptyG
  dsimp only
  by_cases hk : k = Mg.tm.k₀
  · subst hk; simp
  · simp [dif_neg hk, Function.update_of_ne hk]

private def evals_step2 (xs rest : List (Fin 5)) (h3 : (3 : Fin 5) ∉ xs) :
    ∀ (v : Bigσ Mf Mg) (ys : List (Fin 5)),
      EvalsToInTime (TM2.step (bigM Mf Mg))
        ⟨some (.inl .step2), v, mkStk Mf Mg [] (xs ++ 3 :: rest) ys [] (emptyF Mf) (emptyG Mg)⟩
        (some ⟨some (.inl .step3_init), .inl (some 3),
          mkStk Mf Mg [] rest (xs.reverse ++ ys) [] (emptyF Mf) (emptyG Mg)⟩)
        (xs.length + 1) := by
  induction xs with
  | nil =>
    intro v ys
    refine ⟨evalsTo_one ?_, le_rfl⟩
    dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, List.nil_append, List.head?, List.tail]
    rw [decide_eq_true rfl]; dsimp only [cond]
    apply congrArg some; congr 1; funext k
    rcases k with a | k | k
    · cases a <;> simp [Function.update, mkStk]
    · simp [Function.update, mkStk]
    · simp [Function.update, mkStk]
  | cons x xs ih =>
    intro v ys
    have hx3 : x ≠ 3 := fun h => h3 (by simp [h])
    have hxs3 : (3 : Fin 5) ∉ xs := fun h => h3 (List.mem_cons_of_mem x h)
    have hstep : TM2.step (bigM Mf Mg)
        ⟨some (.inl .step2), v,
          mkStk Mf Mg [] ((x :: xs) ++ 3 :: rest) ys [] (emptyF Mf) (emptyG Mg)⟩ =
        some ⟨some (.inl .step2), .inl (some x),
          mkStk Mf Mg [] (xs ++ 3 :: rest) (x :: ys) [] (emptyF Mf) (emptyG Mg)⟩ := by
      dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, List.cons_append, List.head?, List.tail]
      rw [decide_eq_false hx3]; dsimp only [cond]
      apply congrArg some; congr 1; funext k
      rcases k with a | k | k
      · cases a <;> simp [Function.update, mkStk]
      · simp [Function.update, mkStk]
      · simp [Function.update, mkStk]
    have hcomb := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) 1 (xs.length + 1) _ _ _
      ⟨evalsTo_one hstep, le_rfl⟩ (ih hxs3 (.inl (some x)) (x :: ys))
    have hstk : mkStk Mf Mg [] rest (xs.reverse ++ x :: ys) [] (emptyF Mf) (emptyG Mg) =
        mkStk Mf Mg [] rest ((x :: xs).reverse ++ ys) [] (emptyF Mf) (emptyG Mg) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hstk] at hcomb
    exact ⟨hcomb.toEvalsTo, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomb.steps_le_m⟩

private def evals_step3_rest (rev sTmp : List (Fin 5)) (bs : List (Fin 5)) (h2 : (2 : Fin 5) ∉ bs) :
    ∀ (v : Bigσ Mf Mg) (acc : List (Mf.tm.Γ Mf.tm.k₀)),
      EvalsToInTime (TM2.step (bigM Mf Mg))
        ⟨some (.inl .step3_rest), v,
          mkStk Mf Mg [] rev (bs ++ [2]) sTmp (singleF Mf Mf.tm.k₀ acc) (emptyG Mg)⟩
        (some ⟨some (.inl .step4), .inl (some 2),
          mkStk Mf Mg [] rev [] ([2] ++ bs.reverse ++ sTmp)
            (singleF Mf Mf.tm.k₀
              ([Mf.inputAlphabet.invFun 3, Mf.inputAlphabet.invFun 0] ++
                List.replicate bs.length (Mf.inputAlphabet.invFun 0) ++ acc))
            (emptyG Mg)⟩)
        (bs.length + 1) := by
  induction bs generalizing sTmp with
  | nil =>
    intro v acc
    refine ⟨evalsTo_one ?_, le_rfl⟩
    dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, embKF,
      List.nil_append, List.head?, List.tail]
    rw [decide_eq_true rfl]; dsimp only [cond]
    apply congrArg some; congr 1; funext k
    rcases k with a | k | k
    · cases a <;> simp [Function.update, mkStk]
    · by_cases hk : k = Mf.tm.k₀; · { subst hk; simp [Function.update, mkStk, singleF] }; · simp [Function.update, mkStk, singleF, hk]
    · simp [Function.update, mkStk]
  | cons b bs ih =>
    intro v acc
    have hb2 : b ≠ 2 := fun h => h2 (by simp [h])
    have hbs2 : (2 : Fin 5) ∉ bs := fun h => h2 (List.mem_cons_of_mem b h)
    have hstep : TM2.step (bigM Mf Mg)
        ⟨some (.inl .step3_rest), v,
          mkStk Mf Mg [] rev ((b :: bs) ++ [2]) sTmp (singleF Mf Mf.tm.k₀ acc) (emptyG Mg)⟩ =
        some ⟨some (.inl .step3_rest), .inl (some b),
          mkStk Mf Mg [] rev (bs ++ [2]) (b :: sTmp)
            (singleF Mf Mf.tm.k₀ (Mf.inputAlphabet.invFun 0 :: acc)) (emptyG Mg)⟩ := by
      dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, embKF,
        List.cons_append, List.head?, List.tail]
      rw [decide_eq_false hb2]; dsimp only [cond]
      apply congrArg some; congr 1; funext k
      rcases k with a | k | k
      · cases a <;> simp [Function.update, mkStk]
      · by_cases hk : k = Mf.tm.k₀; · { subst hk; simp [Function.update, mkStk, singleF] }; · simp [Function.update, mkStk, singleF, hk]
      · simp [Function.update, mkStk]
    have hcomb := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) 1 (bs.length + 1) _ _ _
      ⟨evalsTo_one hstep, le_rfl⟩
      (ih (b :: sTmp) hbs2 (.inl (some b)) (Mf.inputAlphabet.invFun 0 :: acc))
    have hstk :
        mkStk Mf Mg [] rev [] ([2] ++ bs.reverse ++ (b :: sTmp))
          (singleF Mf Mf.tm.k₀
            ([Mf.inputAlphabet.invFun 3, Mf.inputAlphabet.invFun 0] ++
              List.replicate bs.length (Mf.inputAlphabet.invFun 0) ++
              (Mf.inputAlphabet.invFun 0 :: acc)))
          (emptyG Mg) =
        mkStk Mf Mg [] rev [] ([2] ++ (b :: bs).reverse ++ sTmp)
          (singleF Mf Mf.tm.k₀
            ([Mf.inputAlphabet.invFun 3, Mf.inputAlphabet.invFun 0] ++
              List.replicate (b :: bs).length (Mf.inputAlphabet.invFun 0) ++ acc))
          (emptyG Mg) := by
      congr 1
      · simp [List.reverse_cons, List.append_assoc]
      · funext k
        by_cases hk : k = Mf.tm.k₀
        · subst hk; simp [singleF, List.replicate_succ', List.append_assoc]
        · simp [singleF, Function.update_of_ne hk]
    rw [hstk] at hcomb
    exact ⟨hcomb.toEvalsTo, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomb.steps_le_m⟩

private def evals_step3 (rev : List (Fin 5)) (s : Fin 5) (bs : List (Fin 5))
    (h2 : (2 : Fin 5) ∉ bs) (v : Bigσ Mf Mg) :
    EvalsToInTime (TM2.step (bigM Mf Mg))
      ⟨some (.inl .step3_init), v,
        mkStk Mf Mg [] rev ([s] ++ bs ++ [2]) [] (emptyF Mf) (emptyG Mg)⟩
      (some ⟨some (.inl .step4), .inl (some 2),
        mkStk Mf Mg [] rev [] ([s] ++ bs ++ [2]).reverse
          (singleF Mf Mf.tm.k₀ ((powTail bs.length).map Mf.inputAlphabet.invFun))
          (emptyG Mg)⟩)
      (bs.length + 2) := by
  have hinit : TM2.step (bigM Mf Mg)
      ⟨some (.inl .step3_init), v,
        mkStk Mf Mg [] rev ([s] ++ bs ++ [2]) [] (emptyF Mf) (emptyG Mg)⟩ =
      some ⟨some (.inl .step3_first), .inl (some s),
        mkStk Mf Mg [] rev (bs ++ [2]) [s]
          (singleF Mf Mf.tm.k₀ [Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2])
          (emptyG Mg)⟩ := by
    dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, embKF,
      List.singleton_append, List.cons_append, List.head?, List.tail]
    apply congrArg some; congr 1; funext k
    rcases k with a | k | k
    · cases a <;> simp [Function.update, mkStk]
    · by_cases hk : k = Mf.tm.k₀; · { subst hk; simp [Function.update, mkStk, singleF, emptyF] }; · simp [Function.update, mkStk, singleF, emptyF, hk]
    · simp [Function.update, mkStk]
  cases bs with
  | nil =>
    have hfirst : TM2.step (bigM Mf Mg)
        ⟨some (.inl .step3_first), .inl (some s),
          mkStk Mf Mg [] rev ([] ++ [2]) [s]
            (singleF Mf Mf.tm.k₀ [Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2])
            (emptyG Mg)⟩ =
        some ⟨some (.inl .step4), .inl (some 2),
          mkStk Mf Mg [] rev [] ([s] ++ [] ++ [2]).reverse
            (singleF Mf Mf.tm.k₀ ((powTail 0).map Mf.inputAlphabet.invFun))
            (emptyG Mg)⟩ := by
      dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, embKF,
        List.nil_append, List.head?, List.tail]
      rw [decide_eq_true rfl]; dsimp only [cond]
      apply congrArg some; congr 1; funext k
      rcases k with a | k | k
      · cases a <;> simp [Function.update, mkStk]
      · by_cases hk : k = Mf.tm.k₀; · { subst hk; simp [Function.update, mkStk, singleF, powTail] }; · simp [Function.update, mkStk, singleF, hk]
      · simp [Function.update, mkStk]
    have hcomb := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) 1 1 _ _ _
      ⟨evalsTo_one hinit, le_rfl⟩ ⟨evalsTo_one hfirst, le_rfl⟩
    exact ⟨hcomb.toEvalsTo, by simpa using hcomb.steps_le_m⟩
  | cons b bs =>
    have hb2 : b ≠ 2 := fun h => h2 (by simp [h])
    have hbs2 : (2 : Fin 5) ∉ bs := fun h => h2 (List.mem_cons_of_mem b h)
    have hfirst : TM2.step (bigM Mf Mg)
        ⟨some (.inl .step3_first), .inl (some s),
          mkStk Mf Mg [] rev ((b :: bs) ++ [2]) [s]
            (singleF Mf Mf.tm.k₀ [Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2])
            (emptyG Mg)⟩ =
        some ⟨some (.inl .step3_rest), .inl (some b),
          mkStk Mf Mg [] rev (bs ++ [2]) [b, s]
            (singleF Mf Mf.tm.k₀
              [Mf.inputAlphabet.invFun 0, Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2])
            (emptyG Mg)⟩ := by
      dsimp only [TM2.step, bigM, TM2.stepAux, mkStk, getAux, embKF,
        List.cons_append, List.head?, List.tail]
      rw [decide_eq_false hb2]; dsimp only [cond]
      apply congrArg some; congr 1; funext k
      rcases k with a | k | k
      · cases a <;> simp [Function.update, mkStk]
      · by_cases hk : k = Mf.tm.k₀; · { subst hk; simp [Function.update, mkStk, singleF] }; · simp [Function.update, mkStk, singleF, hk]
      · simp [Function.update, mkStk]
    have h12 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) 1 1 _ _ _
      ⟨evalsTo_one hinit, le_rfl⟩ ⟨evalsTo_one hfirst, le_rfl⟩
    have hcomb := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) 2 (bs.length + 1) _ _ _ h12
      (evals_step3_rest Mf Mg rev [b, s] bs hbs2 (.inl (some b))
        [Mf.inputAlphabet.invFun 0, Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2])
    have hstk :
        mkStk Mf Mg [] rev [] ([2] ++ bs.reverse ++ [b, s])
          (singleF Mf Mf.tm.k₀
            ([Mf.inputAlphabet.invFun 3, Mf.inputAlphabet.invFun 0] ++
              List.replicate bs.length (Mf.inputAlphabet.invFun 0) ++
              [Mf.inputAlphabet.invFun 0, Mf.inputAlphabet.invFun 1, Mf.inputAlphabet.invFun 2]))
          (emptyG Mg) =
        mkStk Mf Mg [] rev [] ([s] ++ (b :: bs) ++ [2]).reverse
          (singleF Mf Mf.tm.k₀ ((powTail (b :: bs).length).map Mf.inputAlphabet.invFun))
          (emptyG Mg) := by
      congr 1
      · simp [List.reverse_cons, List.append_assoc]
      · funext k
        by_cases hk : k = Mf.tm.k₀
        · subst hk; simp [singleF, powTail, List.replicate_succ', List.map_replicate]
        · simp [singleF, Function.update_of_ne hk]
    rw [hstk] at hcomb
    exact ⟨hcomb.toEvalsTo, by simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcomb.steps_le_m⟩

private def evals_runF (sTmp : List (Fin 5)) (inp : List (Mf.tm.Γ Mf.tm.k₀))
    (out : List (Mf.tm.Γ Mf.tm.k₁)) (m : ℕ)
    (hrun : TM2OutputsInTime Mf.tm inp (some out) m) :
    EvalsToInTime (TM2.step (bigM Mf Mg))
      ⟨some (embLF Mf Mg Mf.tm.main), embσF Mf Mg Mf.tm.initialState,
        mkStk Mf Mg [] [] [] sTmp (singleF Mf Mf.tm.k₀ inp) (emptyG Mg)⟩
      (some ⟨some (.inl .step6), .inl none,
        mkStk Mf Mg [] [] [] sTmp (singleF Mf Mf.tm.k₁ out) (emptyG Mg)⟩)
      m :=
  ⟨⟨hrun.steps, by
    let bg := mkStk Mf Mg [] [] [] sTmp (emptyF Mf) (emptyG Mg)
    have hrel0 : RelCfg (embKF Mf Mg) (fun _ => Equiv.refl _)
        (embLF Mf Mg) (embσF Mf Mg)
        (some (.inl .step6)) (.inl none) bg
        (initList Mf.tm inp)
        ⟨some (embLF Mf Mg Mf.tm.main), embσF Mf Mg Mf.tm.initialState,
          mkStk Mf Mg [] [] [] sTmp (singleF Mf Mf.tm.k₀ inp) (emptyG Mg)⟩ := by
      refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
      · intro k₁
        simp [embKF, mkStk, initList_subF_stk]
      · intro k₂ hk₂
        rcases k₂ with a | k | k
        · cases a <;> rfl
        · exact absurd rfl (hk₂ k)
        · rfl
    obtain ⟨c₂', hc₂', hrel'⟩ := iterate_liftStmt Mf.tm.m (bigM Mf Mg)
      (embKF Mf Mg) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      (fun _ => Equiv.refl _) (embLF Mf Mg) (embσF Mf Mg)
      (projσF Mf Mg) (fun _ => rfl) (some (.inl .step6)) (.inl none)
      (fun _ => rfl) bg hrun.steps hrel0 hrun.evals_in_steps
    have hc2_eq : c₂' = ⟨some (.inl .step6), .inl none,
        mkStk Mf Mg [] [] [] sTmp (singleF Mf Mf.tm.k₁ out) (emptyG Mg)⟩ := by
      rcases hrel' with ⟨⟨h1, h2⟩, hl, hv⟩
      cases c₂' with
      | mk l v S =>
        dsimp only [haltList] at hl hv h1 h2
        subst hl hv
        congr 1
        funext k
        rcases k with a | k | k
        · cases a <;> exact h2 (.inl _) (fun _ h => by cases h)
        · have hk1 := h1 k
          rw [list_map_equiv_refl] at hk1
          rw [hk1]
          unfold singleF emptyF
          dsimp only [mkStk]
          by_cases hk : k = Mf.tm.k₁
          · subst hk; simp
          · simp [dif_neg hk, Function.update_of_ne hk]
        · exact h2 (.inr (.inr k)) (fun _ h => by cases h)
    rw [hc2_eq] at hc₂'
    exact hc₂'⟩, hrun.steps_le_m⟩

private def evals_runG (inp : List (Mg.tm.Γ Mg.tm.k₀))
    (out : List (Mg.tm.Γ Mg.tm.k₁)) (m : ℕ)
    (hrun : TM2OutputsInTime Mg.tm inp (some out) m) :
    EvalsToInTime (TM2.step (bigM Mf Mg))
      ⟨some (embLG Mf Mg Mg.tm.main), embσG Mf Mg Mg.tm.initialState,
        mkStk Mf Mg [] [] [] [] (emptyF Mf) (singleG Mg Mg.tm.k₀ inp)⟩
      (some ⟨none, .inl none,
        mkStk Mf Mg [] [] [] [] (emptyF Mf) (haltList Mg.tm out).stk⟩)
      m :=
  ⟨⟨hrun.steps, by
    let bg := mkStk Mf Mg [] [] [] [] (emptyF Mf) (emptyG Mg)
    have hrel0 : RelCfg (embKG Mf Mg) (fun _ => Equiv.refl _)
        (embLG Mf Mg) (embσG Mf Mg)
        none (.inl none) bg
        (initList Mg.tm inp)
        ⟨some (embLG Mf Mg Mg.tm.main), embσG Mf Mg Mg.tm.initialState,
          mkStk Mf Mg [] [] [] [] (emptyF Mf) (singleG Mg Mg.tm.k₀ inp)⟩ := by
      refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
      · intro k₁
        simp [embKG, mkStk, initList_subG_stk]
      · intro k₂ hk₂
        rcases k₂ with a | k | k
        · cases a <;> rfl
        · rfl
        · exact absurd rfl (hk₂ k)
    obtain ⟨c₂', hc₂', hrel'⟩ := iterate_liftStmt Mg.tm.m (bigM Mf Mg)
      (embKG Mf Mg) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
      (fun _ => Equiv.refl _) (embLG Mf Mg) (embσG Mf Mg)
      (projσG Mf Mg) (fun _ => rfl) none (.inl none)
      (fun _ => rfl) bg hrun.steps hrel0 hrun.evals_in_steps
    have hc2_eq : c₂' = ⟨none, .inl none,
        mkStk Mf Mg [] [] [] [] (emptyF Mf) (haltList Mg.tm out).stk⟩ := by
      rcases hrel' with ⟨⟨h1, h2⟩, hl, hv⟩
      cases c₂' with
      | mk l v S =>
        dsimp only [haltList] at hl hv h1 h2
        subst hl hv
        congr 1
        funext k
        rcases k with a | k | k
        · cases a <;> exact h2 (.inl _) (fun _ h => by cases h)
        · exact h2 (.inr (.inl k)) (fun _ h => by cases h)
        · have hk1 := h1 k
          rw [list_map_equiv_refl] at hk1
          exact hk1
    rw [hc2_eq] at hc₂'
    exact hc₂'⟩, hrun.steps_le_m⟩

private noncomputable def totalTimePoly : Polynomial ℕ :=
  let Qf : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  let Tf : Polynomial ℕ := Mf.time.comp Qf
  let LoutF : Polynomial ℕ := Qf + Tf * Polynomial.C (maxPush Mf.tm)
  let Qg : Polynomial ℕ := LoutF + Polynomial.X
  let Tg : Polynomial ℕ := Mg.time.comp Qg
  Polynomial.C 5 * Polynomial.X + Polynomial.C 8 + Tf + Polynomial.C 2 * LoutF + Tg

private noncomputable def bigTM_outputs (x : X) :
    TM2OutputsInTime (bigTM Mf Mg)
      ((front x ++ [3] ++ [if z x < 0 then 4 else 0] ++ number (z x).natAbs).map
        (Equiv.refl (Fin 5)).invFun)
      (some (([g (f x, z x)]).map Mg.outputAlphabet.invFun))
      ((totalTimePoly Mf Mg).eval
        (front x ++ [3] ++ [if z x < 0 then 4 else 0] ++ number (z x).natAbs).length) := by
  let s : Fin 5 := if z x < 0 then 4 else 0
  let k : ℕ := (z x).natAbs
  let bs : List (Fin 5) := k.bits.map (fun b => if b then 1 else 0)
  let suf : List (Fin 5) := [s] ++ number k
  let inp : List (Fin 5) := front x ++ [3] ++ [s] ++ number k
  let inF : List (Fin 5) := front x ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 k + 1))
  let inG : List (Fin 5) := number (f x) ++ [s] ++ number k
  let n : ℕ := inp.length
  have hs3 : s ≠ 3 := by
    dsimp only [s]
    split_ifs <;> decide
  have hsuf_eq : suf = [s] ++ bs ++ [2] := by
    simp [suf, number, bs]
  have hinp_eq : inp = front x ++ [3] ++ suf := by
    simp [inp, suf, List.append_assoc]
  have hinF_eq : inF = front x ++ powTail bs.length := by
    have hlen : bs.length = k.bits.length := by simp [bs]
    simp [inF, powTail, number_pow_log_succ, hlen, List.append_assoc]
  have h1 := evals_pour_to (bigM Mf Mg) (.inl .inStk) (.inl .revStk) (by intro h; cases h) id id
    (.inl .step1) (.inl .step2) (.inl none) rfl inp [] (.inl none)
    (mkStk Mf Mg inp [] [] [] (emptyF Mf) (emptyG Mg))
    (mkStk Mf Mg [] (suf.reverse ++ 3 :: (front x).reverse) [] [] (emptyF Mf) (emptyG Mg)) rfl rfl
    (by rintro (a | idx | idx)
        · cases a <;> simp [Function.update, mkStk, hinp_eq, List.reverse_append, List.append_assoc]
        · simp [Function.update, mkStk]
        · simp [Function.update, mkStk])
  have h2 := evals_step2 Mf Mg suf.reverse (front x).reverse
    (three_notMem_suffix_rev s hs3 k) (.inl none) []
  simp only [List.reverse_reverse, List.append_nil, hsuf_eq] at h2
  have h3 := evals_step3 Mf Mg (front x).reverse s bs (two_notMem_bits_map k) (.inl (some 3))
  have h4 := evals_pour_to (bigM Mf Mg) (.inl .revStk) (embKF Mf Mg Mf.tm.k₀) (by intro h; cases h)
    id Mf.inputAlphabet.invFun (.inl .step4) (embLF Mf Mg Mf.tm.main)
    (embσF Mf Mg Mf.tm.initialState) rfl (front x).reverse
    ((powTail bs.length).map Mf.inputAlphabet.invFun) (.inl (some 2))
    (mkStk Mf Mg [] (front x).reverse [] ([s] ++ bs ++ [2]).reverse
      (singleF Mf Mf.tm.k₀ ((powTail bs.length).map Mf.inputAlphabet.invFun)) (emptyG Mg))
    (mkStk Mf Mg [] [] [] suf.reverse (singleF Mf Mf.tm.k₀ (inF.map Mf.inputAlphabet.invFun))
      (emptyG Mg)) rfl (by simp [embKF, mkStk, singleF])
    (by rintro (a | idx | idx)
        · cases a <;> simp [Function.update, mkStk, embKF, hsuf_eq]
        · by_cases hk : idx = Mf.tm.k₀
          · subst hk
            simp [Function.update, mkStk, embKF, singleF, hinF_eq, List.map_reverse,
              List.reverse_reverse, List.map_append]
          · simp [Function.update, mkStk, embKF, singleF, hk]
        · simp [Function.update, mkStk, embKF])
  have hrunF := Mf.outputsFun x
  have h5 := evals_runF Mf Mg suf.reverse (inF.map Mf.inputAlphabet.invFun)
    ((number (f x)).map Mf.outputAlphabet.invFun) (Mf.time.eval inF.length) hrunF
  have h6 := evals_pour_to (bigM Mf Mg) (.inl .tmpStk) (embKG Mf Mg Mg.tm.k₀) (by intro h; cases h)
    id Mg.inputAlphabet.invFun (.inl .step6) (.inl .step7) (.inl none) rfl suf.reverse [] (.inl none)
    (mkStk Mf Mg [] [] [] suf.reverse
      (singleF Mf Mf.tm.k₁ ((number (f x)).map Mf.outputAlphabet.invFun)) (emptyG Mg))
    (mkStk Mf Mg [] [] [] []
      (singleF Mf Mf.tm.k₁ ((number (f x)).map Mf.outputAlphabet.invFun))
      (singleG Mg Mg.tm.k₀ (suf.map Mg.inputAlphabet.invFun))) rfl rfl
    (by rintro (a | idx | idx)
        · cases a <;> simp [Function.update, mkStk, embKG]
        · simp [Function.update, mkStk, embKG]
        · by_cases hk : idx = Mg.tm.k₀
          · subst hk
            simp [Function.update, mkStk, embKG, singleG, List.map_reverse, List.reverse_reverse]
          · simp [Function.update, mkStk, embKG, singleG, emptyG, hk])
  have h7 := evals_pour_to (bigM Mf Mg) (embKF Mf Mg Mf.tm.k₁) (.inl .revStk) (by intro h; cases h)
    Mf.outputAlphabet id (.inl .step7) (.inl .step8) (.inl none) rfl
    ((number (f x)).map Mf.outputAlphabet.invFun) [] (.inl none)
    (mkStk Mf Mg [] [] [] []
      (singleF Mf Mf.tm.k₁ ((number (f x)).map Mf.outputAlphabet.invFun))
      (singleG Mg Mg.tm.k₀ (suf.map Mg.inputAlphabet.invFun)))
    (mkStk Mf Mg [] (number (f x)).reverse [] [] (emptyF Mf)
      (singleG Mg Mg.tm.k₀ (suf.map Mg.inputAlphabet.invFun)))
    (by simp [embKF, mkStk, singleF]) rfl
    (by rintro (a | idx | idx)
        · cases a <;> simp [Function.update, mkStk, embKF, List.map_map, Function.comp_def]
        · by_cases hk : idx = Mf.tm.k₁
          · subst hk; simp [Function.update, mkStk, embKF, emptyF]
          · simp [Function.update, mkStk, embKF, singleF, emptyF, hk]
        · simp [Function.update, mkStk, embKF])
  have h8 := evals_pour_to (bigM Mf Mg) (.inl .revStk) (embKG Mf Mg Mg.tm.k₀) (by intro h; cases h)
    id Mg.inputAlphabet.invFun (.inl .step8) (embLG Mf Mg Mg.tm.main)
    (embσG Mf Mg Mg.tm.initialState) rfl (number (f x)).reverse (suf.map Mg.inputAlphabet.invFun)
    (.inl none)
    (mkStk Mf Mg [] (number (f x)).reverse [] [] (emptyF Mf)
      (singleG Mg Mg.tm.k₀ (suf.map Mg.inputAlphabet.invFun)))
    (mkStk Mf Mg [] [] [] [] (emptyF Mf) (singleG Mg Mg.tm.k₀ (inG.map Mg.inputAlphabet.invFun)))
    rfl (by simp [embKG, mkStk, singleG])
    (by rintro (a | idx | idx)
        · cases a <;> simp [Function.update, mkStk, embKG]
        · simp [Function.update, mkStk, embKG]
        · by_cases hk : idx = Mg.tm.k₀
          · subst hk
            simp [Function.update, mkStk, embKG, singleG, inG, suf, List.map_reverse,
              List.reverse_reverse, List.map_append, List.append_assoc]
          · simp [Function.update, mkStk, embKG, singleG, hk])
  have hrunG := Mg.outputsFun (f x, z x)
  have h9 := evals_runG Mf Mg (inG.map Mg.inputAlphabet.invFun)
    (([g (f x, z x)]).map Mg.outputAlphabet.invFun) (Mg.time.eval inG.length) hrunG
  have h12 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h1 h2
  have h13 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h12 h3
  have h14 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h13 h4
  have h15 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h14 h5
  have h16 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h15 h6
  have h17 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h16 h7
  have h18 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h17 h8
  have h19 := EvalsToInTime.trans (TM2.step (bigM Mf Mg)) _ _ _ _ _ h18 h9
  have hn_eq : n = (front x).length + bs.length + 3 := by
    simp [n, inp, number, bs]
    omega
  have hsuf_le : suf.length ≤ n := by
    simp [suf, n, inp]
  have hbs_le : bs.length ≤ n := by omega
  have hfront_le : (front x).length ≤ n := by omega
  have hinF_le : inF.length ≤ n + 2 := by
    simp [hinF_eq, powTail]
    omega
  have hTf : Mf.time.eval inF.length ≤ (Mf.time.comp (Polynomial.X + Polynomial.C 2)).eval n := by
    rw [Polynomial.eval_comp]
    simpa using poly_eval_mono Mf.time hinF_le
  have houtF_len : (number (f x)).length ≤
      inF.length + Mf.time.eval inF.length * maxPush Mf.tm := by
    have hlen := tm2OutputsInTime_length_le Mf.tm hrunF
    simpa only [List.length_map] using hlen
  have hLoutF_val : (number (f x)).length ≤
      (n + 2) + (Mf.time.comp (Polynomial.X + Polynomial.C 2)).eval n * maxPush Mf.tm := by
    have hmul : Mf.time.eval inF.length * maxPush Mf.tm ≤
        (Mf.time.comp (Polynomial.X + Polynomial.C 2)).eval n * maxPush Mf.tm :=
      Nat.mul_le_mul_right _ hTf
    omega
  have hinG_le : inG.length ≤
      (((Polynomial.X + Polynomial.C 2) +
        (Mf.time.comp (Polynomial.X + Polynomial.C 2)) * Polynomial.C (maxPush Mf.tm)) +
        Polynomial.X).eval n := by
    have hinG_eq : inG.length = (number (f x)).length + suf.length := by
      simp [inG, suf]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hTg : Mg.time.eval inG.length ≤
      (Mg.time.comp (((Polynomial.X + Polynomial.C 2) +
        (Mf.time.comp (Polynomial.X + Polynomial.C 2)) * Polynomial.C (maxPush Mf.tm)) +
        Polynomial.X)).eval n := by
    rw [Polynomial.eval_comp]
    exact poly_eval_mono Mg.time hinG_le
  have htime : h19.steps ≤ (totalTimePoly Mf Mg).eval n := by
    have hle := h19.steps_le_m
    simp only [List.length_reverse, List.length_map, ← hsuf_eq] at hle
    unfold totalTimePoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine ⟨⟨h19.steps, ?_⟩, htime⟩
  have hinit_eq :
      initList (bigTM Mf Mg) (inp.map (Equiv.refl (Fin 5)).invFun) =
        ⟨some (.inl .step1), .inl none,
          mkStk Mf Mg inp [] [] [] (emptyF Mf) (emptyG Mg)⟩ := by
    have hm : inp.map (Equiv.refl (Fin 5)).invFun = inp := list_map_equiv_refl inp
    exact (congrArg (initList (bigTM Mf Mg)) hm).trans (initList_bigTM_eq Mf Mg inp)
  have hhalt_eq :
      haltList (bigTM Mf Mg) (([g (f x, z x)]).map Mg.outputAlphabet.invFun) =
        ⟨none, .inl none,
          mkStk Mf Mg [] [] [] [] (emptyF Mf)
            (haltList Mg.tm (([g (f x, z x)]).map Mg.outputAlphabet.invFun)).stk⟩ :=
    haltList_bigTM_eq Mf Mg _
  change (flip bind (TM2.step (bigM Mf Mg)))^[h19.steps]
      (some (initList (bigTM Mf Mg) (inp.map (Equiv.refl (Fin 5)).invFun))) =
    some (haltList (bigTM Mf Mg) (([g (f x, z x)]).map Mg.outputAlphabet.invFun))
  rw [hinit_eq, hhalt_eq]
  exact h19.evals_in_steps

private noncomputable def bigComputable :
    TM2ComputableInPolyTime
      (fun x => front x ++ [3] ++ [if z x < 0 then 4 else 0] ++ number (z x).natAbs)
      (fun b : Bool => [b])
      (fun x => g (f x, z x)) where
  tm := bigTM Mf Mg
  inputAlphabet := Equiv.refl (Fin 5)
  outputAlphabet := Mg.outputAlphabet
  time := totalTimePoly Mf Mg
  outputsFun := bigTM_outputs Mf Mg

private lemma bigTM_finite (hf : ∀ k, Finite (Mf.tm.Γ k)) (hg : ∀ k, Finite (Mg.tm.Γ k)) :
    ∀ k, Finite ((bigTM Mf Mg).Γ k)
  | .inl _ => inferInstanceAs (Finite (Fin 5))
  | .inr (.inl k) => hf k
  | .inr (.inr k) => hg k

end Machine

end Mo206815R1H3

theorem OMA.solution : OMA.R_mo_206815_R1.H3 := by
  intro X front z f g ⟨Mf, hf⟩ ⟨Mg, hg⟩
  exact ⟨Mo206815R1H3.bigComputable Mf Mg, Mo206815R1H3.bigTM_finite Mf Mg hf hg⟩
