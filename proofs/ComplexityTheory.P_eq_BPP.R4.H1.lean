import OMAReductions.R_ComplexityTheory_P_eq_BPP_R4

-- Credit: @MatEE404
-- Credit: @mcmorrod-web
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.NP_ne_coNP.R1.H1.lean (via LTS Wiki)

/-!
# Proof of `OMA.R_ComplexityTheory_P_eq_BPP_R4.H1`

Direct `FinTM2` preprocessor showing that if `L : List Bool → Bool` is computable in polynomial
time, then `(x, y) ↦ L x` is computable in polynomial time.
-/

namespace FstPoly

open ComplexityTheory BitstringEncoding Turing StateTransition Function List

local instance (M : FinTM2) : Fintype M.K := M.kFin
local instance (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance (M : FinTM2) : Fintype M.σ := M.σFin

lemma poly_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => simpa using Nat.add_le_add hp hq
  | monomial _ _ => simpa using Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iter_none {α : Type} (f : α → Option α) : ∀ n, (flip bind f)^[n] none = none
  | 0 => rfl | n + 1 => by rw [iterate_succ_apply]; exact iter_none f n

section
variable {M : FinTM2}

def Γ' (M : FinTM2) : Bool ⊕ M.K → Type | .inl _ => Bool | .inr k => M.Γ k

def stk (M : FinTM2) (a b : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (Γ' M k)
  | .inl false => a | .inl true => b | .inr k => S k

lemma upd_inr [DecidableEq (Bool ⊕ M.K)] (a b : List Bool) (S : ∀ k, List (M.Γ k))
    (k : M.K) (u : List (M.Γ k)) :
    update (stk M a b S) (.inr k) u = stk M a b (update S k u) := by
  funext j; rcases j with (_ | _) | j
  · simp [update, stk, Γ']
  · simp [update, stk, Γ']
  · by_cases h : j = k
    · subst h; exact (update_self (.inr j) u (stk M a b S)).trans (update_self j u S).symm
    · simp [stk, Γ', update, h]

def liftS : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Γ' M) (Fin 3 ⊕ M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftS q)
  | .peek k f q => .peek (.inr k) (fun v o => (v.1, f v.2 o)) (liftS q)
  | .pop k f q => .pop (.inr k) (fun v o => (v.1, f v.2 o)) (liftS q)
  | .load f q => .load (fun v => (v.1, f v.2)) (liftS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2) (liftS q₁) (liftS q₂)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

variable {inv : Bool → M.Γ M.k₀}

def tm (M : FinTM2) (inv : Bool → M.Γ M.k₀) : FinTM2 where
  K := Bool ⊕ M.K; k₀ := .inl false; k₁ := .inr M.k₁; Γ := Γ' M
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Fin 3 ⊕ M.Λ; main := .inl 0; σ := Option Bool × M.σ; initialState := (none, M.initialState)
  m
    | .inl 0 => .pop (.inl false) (fun v o => (o, v.2)) <| .branch (fun v => v.1 == some true)
        (.pop (.inl false) (fun v o => (o, v.2)) <|
          .push (.inl true) (fun v => v.1.getD false) (.goto fun _ => .inl 0))
        (.goto fun _ => .inl 1)
    | .inl 1 => .pop (.inl false) (fun v o => (o, v.2)) <|
        .branch (fun v => v.1.isSome) (.goto fun _ => .inl 1) (.goto fun _ => .inl 2)
    | .inl 2 => .pop (.inl true) (fun v o => (o, v.2)) <| .branch (fun v => v.1.isSome)
        (.push (.inr M.k₀) (fun v => inv (v.1.getD false)) (.goto fun _ => .inl 2))
        (.goto fun _ => .inr M.main)
    | .inr l => liftS (M.m l)

def liftC (inv : Bool → M.Γ M.k₀) (c : M.Cfg) : (tm M inv).Cfg :=
  ⟨c.l.map Sum.inr, (none, c.var), stk M [] [] c.stk⟩

abbrev cfg (inv : Bool → M.Γ M.k₀) (l : Fin 3 ⊕ M.Λ) (o : Option Bool) (a b : List Bool)
    (S : ∀ k, List (M.Γ k)) : (tm M inv).Cfg := ⟨some l, (o, M.initialState), stk M a b S⟩

abbrev run (inv : Bool → M.Γ M.k₀) (n : ℕ) (c : (tm M inv).Cfg) :=
  (flip bind (tm M inv).step)^[n] (some c)

lemma stk_eq {l v} {s₁ s₂ : ∀ k : Bool ⊕ M.K, List (Γ' M k)} (h : ∀ k, s₁ k = s₂ k) :
    (some (TM2.Cfg.mk l v s₁) : Option (tm M inv).Cfg) = some (TM2.Cfg.mk l v s₂) :=
  congrArg (fun s => some (TM2.Cfg.mk l v s)) (funext h)

lemma iter_step {n} {a b c : (tm M inv).Cfg}
    (h1 : (tm M inv).step a = some b) (h2 : run inv n b = some c) : run inv (n + 1) a = some c := by
  dsimp only [run]; rw [iterate_succ_apply]
  change (flip bind (tm M inv).step)^[n] ((tm M inv).step a) = _; rw [h1]; exact h2

lemma run_add {n₁ n₂} {c d : (tm M inv).Cfg} (h₁ : run inv n₁ c = some d) :
    run inv (n₂ + n₁) c = run inv n₂ d := by
  dsimp only [run]; rw [iterate_add_apply]; exact congrArg _ h₁

lemma step_liftS (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftS q) (none, v) (stk M [] [] S) = liftC inv (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftS, TM2.stepAux, stk]
    exact (congrArg (TM2.stepAux (liftS q) (none, v)) (upd_inr [] [] S k (f v :: S k))).trans (ih v _)
  | peek _ _ _ ih => simp only [liftS, TM2.stepAux, stk]; exact ih _ S
  | pop k f q ih =>
    simp only [liftS, TM2.stepAux, stk]
    exact (congrArg (TM2.stepAux (liftS q) (none, f v (S k).head?))
      (upd_inr [] [] S k (S k).tail)).trans (ih _ _)
  | load _ _ ih => simp only [liftS, TM2.stepAux]; exact ih _ S
  | branch f _ _ ih₁ ih₂ => simp only [liftS, TM2.stepAux]; cases f v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ => rfl
  | halt => rfl

lemma iter_liftC : ∀ n (c : M.Cfg), run inv n (liftC inv c) =
    ((flip bind M.step)^[n] (some c)).map (liftC inv)
  | 0, _ => rfl
  | n + 1, ⟨none, _, _⟩ => by
    dsimp only [run]; rw [iterate_succ_apply, iterate_succ_apply]
    change (flip bind (tm M inv).step)^[n] none = ((flip bind M.step)^[n] none).map _
    rw [iter_none, iter_none]; rfl
  | n + 1, ⟨some l, v, S⟩ => by
    dsimp only [run]; rw [iterate_succ_apply, iterate_succ_apply]
    exact (congrArg ((flip bind (tm M inv).step)^[n] ∘ some) (step_liftS (M.m l) v S)).trans (iter_liftC n _)

lemma run_parse (S : ∀ k, List (M.Γ k)) (s r acc : List Bool) (o : Option Bool) :
    run inv (s.length + 1) (cfg inv (.inl 0) o (delimit s ++ r) acc S) =
    some (cfg inv (.inl 1) (some false) r (s.reverse ++ acc) S) := by
  induction s generalizing o acc with
  | nil =>
    change some (TM2.Cfg.mk (some (Sum.inl 1)) (some false, M.initialState)
      (update (stk M (false :: r) acc S) (Sum.inl false) r)) = _
    exact stk_eq fun k => by rcases k with (_ | _) | k <;> simp [update, stk] <;> rfl
  | cons b s ih =>
    rw [length_cons, Nat.add_right_comm]
    refine iter_step (b := cfg inv (.inl 0) (some b) (delimit s ++ r) (b :: acc) S) ?_
      (by simpa [reverse_cons] using ih (b :: acc) (some b))
    dsimp [FinTM2.step, TM2.step, tm, Γ', TM2.stepAux, delimit, stk]
    simp only [beq_self_eq_true, cond_true, head?, tail]
    exact stk_eq fun k => by rcases k with (_ | _) | k <;> simp [update, stk] <;> rfl

lemma run_drain (S : ∀ k, List (M.Γ k)) (r acc : List Bool) (o : Option Bool) :
    run inv (r.length + 1) (cfg inv (.inl 1) o r acc S) =
    some (cfg inv (.inl 2) none [] acc S) := by
  induction r generalizing o with
  | nil =>
    dsimp [run, flip, FinTM2.step, TM2.step, tm, Γ', TM2.stepAux, stk]
    exact stk_eq fun k => by rcases k with (_ | _) | k <;> simp [update, stk] <;> rfl
  | cons b r ih =>
    rw [length_cons, Nat.add_right_comm]
    refine iter_step (b := cfg inv (.inl 1) (some b) r acc S) ?_ (ih (some b))
    dsimp [FinTM2.step, TM2.step, tm, Γ', TM2.stepAux, stk]
    exact stk_eq fun k => by rcases k with (_ | _) | k <;> simp [update, stk] <;> rfl

def k0S (M : FinTM2) (u : List (M.Γ M.k₀)) : ∀ k, List (M.Γ k) :=
  fun k => @dite (List (M.Γ k)) (k = M.k₀) (M.kDecidableEq k M.k₀) (fun h => by rw [h]; exact u) fun _ => []

lemma run_copy (t : List Bool) (u : List (M.Γ M.k₀)) (o : Option Bool) :
    run inv (t.length + 1) (cfg inv (.inl 2) o [] t (k0S M u)) =
    some (cfg inv (.inr M.main) none [] [] (k0S M (t.reverse.map inv ++ u))) := by
  induction t generalizing u o with
  | nil =>
    dsimp [run, flip, FinTM2.step, TM2.step, tm, Γ', TM2.stepAux, stk]
    exact stk_eq fun k => by rcases k with (_ | _) | k <;> simp [update, stk] <;> rfl
  | cons b t ih =>
    rw [length_cons, Nat.add_right_comm]
    refine iter_step (b := cfg inv (.inl 2) (some b) [] t (k0S M (inv b :: u))) ?_
      (by simpa [reverse_cons] using ih (inv b :: u) (some b))
    dsimp [FinTM2.step, TM2.step, tm, Γ', TM2.stepAux, stk]
    exact stk_eq fun k => by
      rcases k with (_ | _) | k
      · simp [update, stk]; rfl
      · simp [update, stk]; rfl
      · by_cases h : k = M.k₀ <;> [subst h; skip] <;> simp [update, stk, k0S, *] <;> rfl

end

theorem main : OMA.R_ComplexityTheory_P_eq_BPP_R4.H1 := by
  rintro L ⟨⟨⟨N, e₀, e₁⟩, q, hM⟩⟩
  let f := e₀.invFun; let g := e₁.invFun
  refine ⟨⟨⟨tm N f, Equiv.refl Bool, e₁⟩, q + .X + .C 2, fun p => ?_⟩⟩
  let s := bitEncode p.1; let r := bitEncode p.2; have h := hM p.1
  have hinit : initList (tm N f) (map (Equiv.refl Bool).invFun (bitEncode p)) =
      cfg f (.inl 0) none (delimit s ++ r) [] (fun _ => []) :=
    congrArg (TM2.Cfg.mk _ _) (funext fun
      | .inl false => by change (bitEncode p).map id = delimit s ++ r; rw [map_id]; rfl
      | .inl true => rfl | .inr _ => rfl)
  have hhalt : liftC f (haltList N (map g (bitEncode (L p.1)))) =
      haltList (tm N f) (map g (bitEncode (L p.1))) :=
    congrArg (TM2.Cfg.mk _ _) (funext fun
      | .inl false | .inl true => rfl
      | .inr k => by
        by_cases hk : k = N.k₁
        · subst hk
          have hs : ∀ (Q : FinTM2) (u : List (Q.Γ Q.k₁)), (haltList Q u).stk Q.k₁ = u := fun _ _ => by simp [haltList]
          exact (hs N _).trans (hs (tm N f) _).symm
        · simp [haltList, tm, Γ', stk, hk])
  have hk0 : (fun _ : N.K => ([] : List (N.Γ _))) = k0S N [] := by
    funext k; dsimp [k0S]; split_ifs with hk <;> [subst hk; skip] <;> rfl
  refine ⟨⟨h.steps + (s.length + 1) + (r.length + 1) + (s.length + 1), ?_⟩, ?_⟩
  · change run f _ (initList (tm N f) (map (Equiv.refl Bool).invFun (bitEncode p))) =
      some (haltList (tm N f) (map g (bitEncode (L p.1))))
    rw [hinit, run_add (run_parse ..), run_add (run_drain ..), append_nil, hk0]
    have hc := run_copy (inv := f) s.reverse [] none
    rw [length_reverse, reverse_reverse, append_nil] at hc
    rw [run_add hc]
    have hMe : (flip bind N.step)^[h.steps] (some (initList N (map f s))) =
        some (haltList N (map g (bitEncode (L p.1)))) := h.evals_in_steps
    change run f h.steps (liftC f (initList N (map f s))) = _
    rw [iter_liftC, hMe, Option.map_some, hhalt]
  · change h.steps + (s.length + 1) + (r.length + 1) + (s.length + 1) ≤ (q + .X + .C 2).eval (bitEncode p).length
    have : (bitEncode p).length = 2 * s.length + 1 + r.length := by change (delimit s ++ r).length = _; simp [length_delimit]
    have := poly_mono q (show s.length ≤ (bitEncode p).length by omega)
    have : h.steps ≤ q.eval s.length := h.steps_le_m
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega

end FstPoly

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R4.H1 := FstPoly.main
