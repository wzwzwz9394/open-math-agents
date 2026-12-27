import OMAReductions.R_mo_415994_R1_H2_R1
import Mathlib
-- Source: cover_residues and allowed_bound adapted from proofs/mo-415994.R1.H1.lean
-- Source: Prog, Exec, EB, compileProg, compileProg_outputs adapted from proofs/mo-415994.R1.H3.lean
open Function (update update_self update_of_ne)
namespace OMA.TM2Build
open Turing StateTransition
inductive Prog (K : Type) (Γ : K → Type) (σ : Type) where
 | nop
 | seq (p q : Prog K Γ σ)
 | push (k : K) (f : σ → Γ k)
 | pop (k : K) (f : σ → Option (Γ k) → σ)
 | peek (k : K) (f : σ → Option (Γ k) → σ)
 | load (f : σ → σ)
 | ite (c : σ → Bool) (p q : Prog K Γ σ)
 | while (c : σ → Bool) (body : Prog K Γ σ)
def Prog.Label {K : Type} {Γ : K → Type} {σ : Type} : Prog K Γ σ → Type
 | .nop => Empty
 | .seq p q => p.Label ⊕ q.Label
 | .push _ _ => Unit
 | .pop _ _ => Unit
 | .peek _ _ => Unit
 | .load _ => Unit
 | .ite _ p q => Unit ⊕ p.Label ⊕ q.Label
 | .while _ body => Unit ⊕ body.Label
local instance Prog.labelFintype {K : Type} {Γ : K → Type} {σ : Type} :
  (p : Prog K Γ σ) → Fintype p.Label
 | .nop => inferInstanceAs (Fintype Empty)
 | .seq p q => @instFintypeSum _ _ p.labelFintype q.labelFintype
 | .push _ _ => inferInstanceAs (Fintype Unit)
 | .pop _ _ => inferInstanceAs (Fintype Unit)
 | .peek _ _ => inferInstanceAs (Fintype Unit)
 | .load _ => inferInstanceAs (Fintype Unit)
 | .ite _ p q =>
   @instFintypeSum _ _ (inferInstanceAs (Fintype Unit))
    (@instFintypeSum _ _ p.labelFintype q.labelFintype)
 | .while _ body =>
   @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) body.labelFintype
def xg {K : Type} {Γ : K → Type} {Λ σ : Type} (next : Option Λ) :
  TM2.Stmt Γ Λ σ :=
 match next with
 | none => .halt
 | some l => .goto (fun _ => l)
lemma j9 {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
  (next : Option Λ) (v : σ) (S : ∀ k, List (Γ k)) :
  TM2.stepAux (xg next) v S = ⟨next, v, S⟩ := by
 cases next <;> rfl
def Prog.entry {K : Type} {Γ : K → Type} {σ Λ : Type} :
  (p : Prog K Γ σ) → (p.Label → Λ) → Option Λ → Option Λ
 | .nop, _, next => next
 | .seq p q, emb, next => p.entry (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next)
 | .push _ _, emb, _ => some (emb ())
 | .pop _ _, emb, _ => some (emb ())
 | .peek _ _, emb, _ => some (emb ())
 | .load _, emb, _ => some (emb ())
 | .ite _ _ _, emb, _ => some (emb (Sum.inl ()))
 | .while _ _, emb, _ => some (emb (Sum.inl ()))
def Prog.emit {K : Type} {Γ : K → Type} {σ Λ : Type} :
  (p : Prog K Γ σ) → (p.Label → Λ) → Option Λ → p.Label → TM2.Stmt Γ Λ σ
 | .nop, _, _, l => Empty.elim l
 | .seq p q, emb, next, Sum.inl l =>
   p.emit (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) l
 | .seq _ q, emb, next, Sum.inr l =>
   q.emit (emb ∘ Sum.inr) next l
 | .push k f, _, next, () => .push k f (xg next)
 | .pop k f, _, next, () => .pop k f (xg next)
 | .peek k f, _, next, () => .peek k f (xg next)
 | .load f, _, next, () => .load f (xg next)
 | .ite c p q, emb, next, Sum.inl () =>
   .branch c
    (xg (p.entry (emb ∘ Sum.inr ∘ Sum.inl) next))
    (xg (q.entry (emb ∘ Sum.inr ∘ Sum.inr) next))
 | .ite _ p _, emb, next, Sum.inr (Sum.inl l) =>
   p.emit (emb ∘ Sum.inr ∘ Sum.inl) next l
 | .ite _ _ q, emb, next, Sum.inr (Sum.inr l) =>
   q.emit (emb ∘ Sum.inr ∘ Sum.inr) next l
 | .while c body, emb, next, Sum.inl () =>
   .branch c
    (xg (body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ())))))
    (xg next)
 | .while _ body, emb, _, Sum.inr l =>
   body.emit (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) l
def xe {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
  (M : Λ → TM2.Stmt Γ Λ σ) (c₁ : TM2.Cfg Γ Λ σ) (t : ℕ) (c₂ : TM2.Cfg Γ Λ σ) : Prop :=
 (flip bind (TM2.step M))^[t] (some c₁) = some c₂
lemma wm {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
 (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : xe M c 0 c := rfl
lemma jm {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
  {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ : TM2.Cfg Γ Λ σ}
  (h : TM2.step M c₁ = some c₂) : xe M c₁ 1 c₂ := by
 simp [xe, flip, h]
lemma x9 {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
  {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ c₃ : TM2.Cfg Γ Λ σ} {t₁ t₂ : ℕ}
  (h1 : xe M c₁ t₁ c₂) (h2 : xe M c₂ t₂ c₃) :
  xe M c₁ (t₁ + t₂) c₃ := by
 unfold xe at *
 rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]
inductive Exec {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K] :
  Prog K Γ σ → σ × (∀ k, List (Γ k)) → ℕ → σ × (∀ k, List (Γ k)) → Prop
 | nop (v : σ) (S : ∀ k, List (Γ k)) :
   Exec .nop (v, S) 0 (v, S)
 | push (k : K) (f : σ → Γ k) (v : σ) (S : ∀ k, List (Γ k)) :
   Exec (.push k f) (v, S) 1 (v, update S k (f v :: S k))
 | pop (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
   Exec (.pop k f) (v, S) 1 (f v (S k).head?, update S k (S k).tail)
 | peek (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
   Exec (.peek k f) (v, S) 1 (f v (S k).head?, S)
 | load (f : σ → σ) (v : σ) (S : ∀ k, List (Γ k)) :
   Exec (.load f) (v, S) 1 (f v, S)
 | seq {p q : Prog K Γ σ} {s₀ s₁ s₂ : σ × (∀ k, List (Γ k))} {t₁ t₂ : ℕ}
   (hp : Exec p s₀ t₁ s₁) (hq : Exec q s₁ t₂ s₂) :
   Exec (.seq p q) s₀ (t₁ + t₂) s₂
 | ite_true {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {t : ℕ}
   {s' : σ × (∀ k, List (Γ k))}
   (hc : c v = true) (hp : Exec p (v, S) t s') :
   Exec (.ite c p q) (v, S) (1 + t) s'
 | ite_false {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {t : ℕ}
   {s' : σ × (∀ k, List (Γ k))}
   (hc : c v = false) (hq : Exec q (v, S) t s') :
   Exec (.ite c p q) (v, S) (1 + t) s'
 | while_false {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
   (hc : c v = false) :
   Exec (.while c body) (v, S) 1 (v, S)
 | while_true {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
   {s₁ s₂ : σ × (∀ k, List (Γ k))} {t₁ t₂ : ℕ}
   (hc : c v = true) (hb : Exec body (v, S) t₁ s₁) (hw : Exec (.while c body) s₁ t₂ s₂) :
   Exec (.while c body) (v, S) (1 + t₁ + t₂) s₂
def EB {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  (p : Prog K Γ σ) (s₀ : σ × (∀ k, List (Γ k))) (B : ℕ)
  (s₁ : σ × (∀ k, List (Γ k))) : Prop :=
 ∃ t, t ≤ B ∧ Exec p s₀ t s₁
lemma eM {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {p : Prog K Γ σ} {s₀ s₁ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
  (h : EB p s₀ B₁ s₁) (hle : B₁ ≤ B₂) : EB p s₀ B₂ s₁ :=
 let ⟨t, ht, hex⟩ := h; ⟨t, ht.trans hle, hex⟩
lemma eNp {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
 (v : σ) (S : ∀ k, List (Γ k)) :
 EB (.nop : Prog K Γ σ) (v, S) 0 (v, S) := ⟨0, le_rfl, .nop v S⟩
lemma ePu {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  (k : K) (f : σ → Γ k) (v : σ) (S : ∀ k, List (Γ k)) :
  EB (.push k f) (v, S) 1 (v, update S k (f v :: S k)) :=
 ⟨1, le_rfl, .push k f v S⟩
lemma ePo {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
  EB (.pop k f) (v, S) 1 (f v (S k).head?, update S k (S k).tail) :=
 ⟨1, le_rfl, .pop k f v S⟩
lemma ePk {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  (k : K) (f : σ → Option (Γ k) → σ) (v : σ) (S : ∀ k, List (Γ k)) :
  EB (.peek k f) (v, S) 1 (f v (S k).head?, S) :=
 ⟨1, le_rfl, .peek k f v S⟩
lemma eLd {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  (f : σ → σ) (v : σ) (S : ∀ k, List (Γ k)) :
  EB (.load f) (v, S) 1 (f v, S) :=
 ⟨1, le_rfl, .load f v S⟩
lemma eS {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {p q : Prog K Γ σ} {s₀ s₁ s₂ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
  (hp : EB p s₀ B₁ s₁) (hq : EB q s₁ B₂ s₂) :
  EB (.seq p q) s₀ (B₁ + B₂) s₂ := by
 obtain ⟨t₁, h₁, e₁⟩ := hp; obtain ⟨t₂, h₂, e₂⟩ := hq
 exact ⟨t₁ + t₂, Nat.add_le_add h₁ h₂, .seq e₁ e₂⟩
lemma eIT {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {B : ℕ}
  {s' : σ × (∀ k, List (Γ k))} (hc : c v = true) (hp : EB p (v, S) B s') :
  EB (.ite c p q) (v, S) (1 + B) s' := by
 obtain ⟨t, ht, hex⟩ := hp; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_true hc hex⟩
lemma eIF {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {c : σ → Bool} {p q : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} {B : ℕ}
  {s' : σ × (∀ k, List (Γ k))} (hc : c v = false) (hq : EB q (v, S) B s') :
  EB (.ite c p q) (v, S) (1 + B) s' := by
 obtain ⟨t, ht, hex⟩ := hq; exact ⟨1 + t, Nat.add_le_add_left ht 1, .ite_false hc hex⟩
lemma z5 {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)} (hc : c v = false) :
  EB (.while c body) (v, S) 1 (v, S) :=
 ⟨1, le_rfl, .while_false hc⟩
lemma z3 {K : Type} {Γ : K → Type} {σ : Type} [DecidableEq K]
  {c : σ → Bool} {body : Prog K Γ σ} {v : σ} {S : ∀ k, List (Γ k)}
  {s₁ s₂ : σ × (∀ k, List (Γ k))} {B₁ B₂ : ℕ}
  (hc : c v = true) (hb : EB body (v, S) B₁ s₁)
  (hw : EB (.while c body) s₁ B₂ s₂) :
  EB (.while c body) (v, S) (1 + B₁ + B₂) s₂ := by
 obtain ⟨t₁, h₁, e₁⟩ := hb; obtain ⟨t₂, h₂, e₂⟩ := hw
 exact ⟨1 + t₁ + t₂, by omega, .while_true hc e₁ e₂⟩
lemma yw {K : Type} {Γ : K → Type} {σ Λ : Type} [DecidableEq K]
  {p : Prog K Γ σ} {s₁ s₂ : σ × (∀ k, List (Γ k))} {t : ℕ}
  (hex : Exec p s₁ t s₂) :
  ∀ (M : Λ → TM2.Stmt Γ Λ σ) (emb : p.Label → Λ) (next : Option Λ),
   (∀ l : p.Label, M (emb l) = p.emit emb next l) →
   xe M ⟨p.entry emb next, s₁.1, s₁.2⟩ t ⟨next, s₂.1, s₂.2⟩ := by
 induction hex with
 | nop v S =>
  intro M emb next _; exact wm M _
 | push k f v S =>
  intro M emb next hM
  refine jm ?_
  simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, j9]
 | pop k f v S =>
  intro M emb next hM
  refine jm ?_
  simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, j9]
 | peek k f v S =>
  intro M emb next hM
  refine jm ?_
  simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, j9]
 | load f v S =>
  intro M emb next hM
  refine jm ?_
  simp only [Prog.entry, TM2.step, hM (), Prog.emit, TM2.stepAux, j9]
 | @seq p q s₀ s₁ s₂ t₁ t₂ _ _ ihp ihq =>
  intro M emb next hM
  have h1 := ihp M (emb ∘ Sum.inl) (q.entry (emb ∘ Sum.inr) next) (fun l => hM (Sum.inl l))
  have h2 := ihq M (emb ∘ Sum.inr) next (fun l => hM (Sum.inr l))
  exact x9 h1 h2
 | @ite_true c p q v S t s' hc _ ihp =>
  intro M emb next hM
  have h0 : xe M ⟨some (emb (Sum.inl ())), v, S⟩ 1
    ⟨p.entry (emb ∘ Sum.inr ∘ Sum.inl) next, v, S⟩ := by
   refine jm ?_
   simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, j9]
  have h1 := ihp M (emb ∘ Sum.inr ∘ Sum.inl) next (fun l => hM (Sum.inr (Sum.inl l)))
  exact x9 h0 h1
 | @ite_false c p q v S t s' hc _ ihq =>
  intro M emb next hM
  have h0 : xe M ⟨some (emb (Sum.inl ())), v, S⟩ 1
    ⟨q.entry (emb ∘ Sum.inr ∘ Sum.inr) next, v, S⟩ := by
   refine jm ?_
   simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false, j9]
  have h1 := ihq M (emb ∘ Sum.inr ∘ Sum.inr) next (fun l => hM (Sum.inr (Sum.inr l)))
  exact x9 h0 h1
 | @while_false c body v S hc =>
  intro M emb next hM
  refine jm ?_
  simp only [Prog.entry, TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_false,
   j9]
 | @while_true c body v S s₁ s₂ t₁ t₂ hc _ _ ihb ihw =>
  intro M emb next hM
  have h0 : xe M ⟨some (emb (Sum.inl ())), v, S⟩ 1
    ⟨body.entry (emb ∘ Sum.inr) (some (emb (Sum.inl ()))), v, S⟩ := by
   refine jm ?_
   simp only [TM2.step, hM (Sum.inl ()), Prog.emit, TM2.stepAux, hc, cond_true, j9]
  have h1 := ihb M (emb ∘ Sum.inr) (some (emb (Sum.inl ()))) (fun l => hM (Sum.inr l))
  have h2 := ihw M emb next hM
  exact x9 (x9 h0 h1) h2
def compileProg {K : Type} [DecidableEq K] [Fintype K]
  (Γ : K → Type) (k₀ k₁ : K) [Fintype (Γ k₀)]
  {σ : Type} [Fintype σ] (v₀ : σ) (p : Prog K Γ σ) : FinTM2 where
 K := K
 kDecidableEq := inferInstance
 kFin := inferInstance
 k₀ := k₀
 k₁ := k₁
 Γ := Γ
 Λ := Unit ⊕ p.Label
 main := Sum.inl ()
 ΛFin := @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) p.labelFintype
 σ := σ
 initialState := v₀
 σFin := inferInstance
 Γk₀Fin := inferInstance
 m := fun l => match l with
  | Sum.inl () => xg (p.entry Sum.inr none)
  | Sum.inr lp => p.emit Sum.inr none lp
lemma compileProg_outputs {K : Type} [DecidableEq K] [Fintype K]
  (Γ : K → Type) (k₀ k₁ : K) [Fintype (Γ k₀)]
  {σ : Type} [Fintype σ] (v₀ : σ) (p : Prog K Γ σ)
  (inp : List (Γ k₀)) (out : List (Γ k₁)) (t bound : ℕ)
  (ht : t + 1 ≤ bound)
  (hex : Exec p (v₀, update (fun _ => []) k₀ inp) t
     (v₀, update (fun _ => []) k₁ out)) :
  Nonempty (TM2OutputsInTime (compileProg Γ k₀ k₁ v₀ p) inp (some out) bound) := by
 let tm := compileProg Γ k₀ k₁ v₀ p
 have hinit : initList tm inp = ⟨some (Sum.inl ()), v₀, update (fun _ => []) k₀ inp⟩ := by
  unfold initList
  congr 1
  funext (k : K)
  by_cases hk : k = k₀
  · subst hk; simp only [tm, compileProg, dite_true, update_self]; rfl
  · simp [tm, compileProg, update, hk]
 have hhalt : haltList tm out = ⟨none, v₀, update (fun _ => []) k₁ out⟩ := by
  unfold haltList
  congr 1
  funext (k : K)
  by_cases hk : k = k₁
  · subst hk; simp only [tm, compileProg, dite_true, update_self]; rfl
  · simp [tm, compileProg, update, hk]
 have h0 : xe tm.m (initList tm inp) 1
    ⟨p.entry Sum.inr none, v₀, update (fun _ => []) k₀ inp⟩ := by
  rw [hinit]
  refine jm ?_
  change some (TM2.stepAux (xg (p.entry Sum.inr none)) v₀
    (update (fun _ => []) k₀ inp)) = _
  rw [j9]
  rfl
 have h1 : xe tm.m ⟨p.entry Sum.inr none, v₀, update (fun _ => []) k₀ inp⟩ t
    (haltList tm out) := by
  rw [hhalt]
  exact yw hex tm.m Sum.inr none (fun _ => rfl)
 have htot : xe tm.m (initList tm inp) (1 + t) (haltList tm out) := x9 h0 h1
 exact ⟨⟨⟨1 + t, htot⟩, by dsimp only; omega⟩⟩
def bitsVal : List Bool → ℕ
 | [] => 0
 | b :: bs => b.toNat + 2 * bitsVal bs
lemma xi (a b : List Bool) :
  bitsVal (a ++ b) = bitsVal a + 2 ^ a.length * bitsVal b := by
 induction a with
 | nil => simp [bitsVal]
 | cons x xs ih =>
  simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]
  ring
lemma bitsVal_lt (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
 induction bs with
 | nil => simp [bitsVal]
 | cons x xs ih =>
  simp only [bitsVal, List.length_cons, pow_succ]
  cases x <;> simp <;> omega
lemma bitsVal_bits (n : ℕ) : bitsVal n.bits = n := by
 induction n using Nat.binaryRec with
 | zero => simp [bitsVal]
 | bit b n ih =>
  by_cases h : b = false ∧ n = 0
  · rcases h with ⟨rfl, rfl⟩; simp [bitsVal]
  · have hb : (Nat.bit b n).bits = b :: n.bits := by
     cases b with
     | false =>
      have hn : n ≠ 0 := fun h0 => h ⟨rfl, h0⟩
      rw [Nat.bits_append_bit n false (fun h0 => absurd h0 hn)]
     | true =>
      rw [Nat.bits_append_bit n true (by intro _; rfl)]
    rw [hb, bitsVal, ih]
    cases b <;> simp [Nat.bit] <;> omega
def holdsNat (s : List (Option Bool)) (n L : ℕ) : Prop :=
 ∃ bs : List Bool, s = bs.map some ∧ bitsVal bs = n ∧ bs.length ≤ L
def holdsList (s : List (Option Bool)) (xs : List ℕ) (L : ℕ) : Prop :=
 ∃ bss : List (List Bool),
  s = bss.flatMap (fun bs => none :: bs.map some) ∧
  bss.map bitsVal = xs ∧
  (∀ bs ∈ bss, bs.length ≤ L)
lemma holdsNat_nil (L : ℕ) : holdsNat [] 0 L := ⟨[], rfl, rfl, Nat.zero_le L⟩
lemma holdsNat_mono {s : List (Option Bool)} {n L₁ L₂ : ℕ}
  (h : holdsNat s n L₁) (hle : L₁ ≤ L₂) : holdsNat s n L₂ :=
 let ⟨bs, h1, h2, h3⟩ := h; ⟨bs, h1, h2, h3.trans hle⟩
lemma holdsNat_len_le {s : List (Option Bool)} {n L : ℕ}
  (h : holdsNat s n L) : s.length ≤ L := by
 obtain ⟨bs, rfl, _, hl⟩ := h; simpa using hl
lemma holdsNat_val_lt {s : List (Option Bool)} {n L : ℕ}
  (h : holdsNat s n L) : n < 2 ^ L := by
 obtain ⟨bs, _, rfl, hl⟩ := h
 exact (bitsVal_lt bs).trans_le (Nat.pow_le_pow_right (by decide) hl)
lemma holdsList_nil (L : ℕ) : holdsList [] [] L := ⟨[], rfl, rfl, by simp⟩
lemma holdsList_mono {s : List (Option Bool)} {xs : List ℕ} {L₁ L₂ : ℕ}
  (h : holdsList s xs L₁) (hle : L₁ ≤ L₂) : holdsList s xs L₂ :=
 let ⟨bss, h1, h2, h3⟩ := h; ⟨bss, h1, h2, fun bs hb => (h3 bs hb).trans hle⟩
structure Reg where
 a : Option (Option Bool) := none
 b : Option (Option Bool) := none
 inb : Option Bool := none
 c : Bool := false
 d : Bool := false
 e : Bool := false
 cmp : Fin 3 := 1
 deriving DecidableEq
private def regEquiv :
  Reg ≃ Option (Option Bool) × Option (Option Bool) × Option Bool × Bool × Bool × Bool × Fin 3 where
 toFun r := (r.a, r.b, r.inb, r.c, r.d, r.e, r.cmp)
 invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
 left_inv _ := rfl
 right_inv _ := rfl
instance : Fintype Reg := Fintype.ofEquiv _ regEquiv.symm
def aBit (r : Reg) : Bool :=
 match r.a with | some (some x) => x | _ => false
def bBit (r : Reg) : Bool :=
 match r.b with | some (some x) => x | _ => false
def zh (x : Option (Option Bool)) : Bool :=
 match x with | some (some _) => true | _ => false
abbrev jt (K : Type) := Prog K (fun _ => Option Bool) Reg
abbrev zr (K : Type) := ∀ _ : K, List (Option Bool)
def seqs {K : Type} {Γ : K → Type} {σ : Type} : List (Prog K Γ σ) → Prog K Γ σ
 | [] => .nop
 | [p] => p
 | p :: ps => .seq p (seqs ps)
abbrev z6 {K : Type} (k : K) : jt K := .peek k (fun r x => { r with a := x })
abbrev zu {K : Type} (k : K) : jt K := .pop k (fun r x => { r with a := x })
abbrev xl {K : Type} (k : K) : jt K := .pop k (fun r x => { r with b := x })
def xu {K : Type} (k : K) (body : jt K) : jt K :=
 .seq (z6 k) (.while (fun r => zh r.a) (.seq body (z6 k)))
def z0 {K : Type} (k : K) : jt K :=
 .seq (z6 k) (.while (fun r => r.a.isSome) (.seq (zu k) (z6 k)))
lemma z1 {K : Type} [DecidableEq K] (k : K) (r : Reg) (S : zr K) :
  ∃ r', EB (z0 k) (r, S) (3 * (S k).length + 2) (r', update S k []) := by
 suffices h : ∀ (xs : List (Option Bool)) (r : Reg) (S : zr K), S k = xs →
   ∃ r', EB (.while (fun r : Reg => r.a.isSome) (.seq (zu k) (z6 k)))
    ({ r with a := xs.head? }, S) (3 * xs.length + 1) (r', update S k []) by
  obtain ⟨r', hr'⟩ := h (S k) r S rfl
  exact ⟨r', eM (eS (ePk k _ r S) hr') (by omega)⟩
 intro xs
 induction xs with
 | nil =>
  intro r S hS
  refine ⟨{ r with a := none }, ?_⟩
  have hupd : update S k [] = S := by funext j; by_cases hj : j = k <;> simp [hj, hS]
  rw [hupd]
  exact eM (z5 (by simp)) (by omega)
 | cons x rest ih =>
  intro r S hS
  let S1 := update S k rest
  let r1 : Reg := { r with a := some x }
  have hpop : EB (zu k) (r1, S) 1 (r1, S1) := by
   have := ePo k (fun r x => { r with a := x }) r1 S
   simpa [hS, r1, S1] using this
  have hpk : EB (z6 k) (r1, S1) 1 ({ r1 with a := rest.head? }, S1) := by
   have := ePk k (fun r x => { r with a := x }) r1 S1
   simpa [S1] using this
  obtain ⟨r', hr'⟩ := ih r1 S1 (by simp [S1])
  have hupd : update S1 k [] = update S k [] := by
   simp [S1]
  rw [hupd] at hr'
  refine ⟨r', eM (z3 (by simp) (eS hpop hpk) hr') (by simp; omega)⟩
def pClearBits {K : Type} (k : K) : jt K :=
 xu k (zu k)
def jg {K : Type} (src dst : K) : jt K :=
 xu src (.seq (zu src) (.push dst (fun r => some (aBit r))))
lemma jh {K : Type} [DecidableEq K] {src dst : K} (hne : src ≠ dst)
  (bs : List Bool) (rest : List (Option Bool)) (ds : List (Option Bool))
  (hrest : zh rest.head? = false)
  (r : Reg) (S : zr K) (hS : S src = bs.map some ++ rest) (hD : S dst = ds) :
  ∃ r', EB (jg src dst) (r, S) (4 * bs.length + 2)
   (r', update (update S src rest) dst (bs.reverse.map some ++ ds)) := by
 suffices h : ∀ (bs : List Bool) (ds : List (Option Bool)) (r : Reg) (S : zr K),
   S src = bs.map some ++ rest → S dst = ds →
   ∃ r', EB (.while (fun r : Reg => zh r.a)
       (.seq (.seq (zu src) (.push dst (fun r => some (aBit r)))) (z6 src)))
     ({ r with a := (bs.map some ++ rest).head? }, S) (4 * bs.length + 1)
     (r', update (update S src rest) dst (bs.reverse.map some ++ ds)) by
  obtain ⟨r', hr'⟩ := h bs ds r S hS hD
  exact ⟨r', eM (eS (by simpa [hS] using ePk src (fun r x => { r with a := x }) r S) hr') (by omega)⟩
 intro bs
 induction bs with
 | nil =>
  intro ds r S hS hD
  refine ⟨{ r with a := rest.head? }, ?_⟩
  have hupd : update (update S src rest) dst ds = S := by
   funext j
   by_cases hj1 : j = dst
   · subst hj1; simp [hD]
   · by_cases hj2 : j = src
     · subst hj2; simp [hj1, hS]
     · simp [hj1, hj2]
  simpa [hupd] using eM (z5 (by simpa using hrest)) (by omega)
 | cons b bs' ih =>
  intro ds r S hS hD
  let r1 : Reg := { r with a := some (some b) }
  let S1 := update S src (bs'.map some ++ rest)
  let S2 := update S1 dst (some b :: ds)
  have hpop : EB (zu src) (r1, S) 1 (r1, S1) := by
   simpa [hS, r1, S1] using ePo src (fun r x => { r with a := x }) r1 S
  have hpu : EB (.push dst (fun r => some (aBit r))) (r1, S1) 1 (r1, S2) := by
   have hds : S1 dst = ds := by simp [S1, hne.symm, hD]
   simpa [r1, aBit, S2, hds] using ePu dst (fun r : Reg => some (aBit r)) r1 S1
  have hpk : EB (z6 src) (r1, S2) 1 ({ r1 with a := (bs'.map some ++ rest).head? }, S2) := by
   have hs : S2 src = bs'.map some ++ rest := by simp [S2, S1, hne]
   simpa [hs] using ePk src (fun r x => { r with a := x }) r1 S2
  obtain ⟨r', hr'⟩ := ih (some b :: ds) r1 S2 (by simp [S2, S1, hne]) (by simp [S2])
  have hupd : update (update S2 src rest) dst (bs'.reverse.map some ++ some b :: ds) =
     update (update S src rest) dst ((b :: bs').reverse.map some ++ ds) := by
   funext j
   by_cases hj1 : j = dst
   · subst hj1; simp [List.reverse_cons]
   · by_cases hj2 : j = src
     · subst hj2; simp [hj1]
     · simp [hj1, hj2, S2, S1]
  rw [hupd] at hr'
  refine ⟨r', eM (z3 (by simp [zh]) (eS (eS hpop hpu) hpk) hr') (by simp; omega)⟩
def xf {K : Type} (src dst tmp : K) : jt K :=
 .seq (jg src tmp)
  (xu tmp (.seq (.seq (zu tmp) (.push src (fun r => some (aBit r))))
   (.push dst (fun r => some (aBit r)))))
lemma xd {K : Type} [DecidableEq K] {src dst tmp : K}
  (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
  (bs : List Bool) (r : Reg) (S : zr K)
  (hS : S src = bs.map some) (hD : S dst = []) (hT : S tmp = []) :
  ∃ r', EB (xf src dst tmp) (r, S) (9 * bs.length + 4)
   (r', update S dst (bs.map some)) := by
 have hm := jh hst bs [] [] (by simp [zh]) r S (by simpa using hS) hT
 obtain ⟨r1, hr1⟩ := hm
 let S1 := update (update S src []) tmp (bs.reverse.map some)
 have hr1' : EB (jg src tmp) (r, S) (4 * bs.length + 2) (r1, S1) := by simpa [S1] using hr1
 suffices h2 : ∀ (cs : List Bool) (sa da : List (Option Bool)) (r : Reg) (T : zr K),
   T tmp = cs.map some → T src = sa → T dst = da →
   ∃ r', EB (.while (fun r : Reg => zh r.a)
       (.seq (.seq (.seq (zu tmp) (.push src (fun r => some (aBit r))))
         (.push dst (fun r => some (aBit r)))) (z6 tmp)))
     ({ r with a := (cs.map some).head? }, T) (5 * cs.length + 1)
     (r', update (update (update T tmp []) src (cs.reverse.map some ++ sa))
       dst (cs.reverse.map some ++ da)) by
  have hpk0 := ePk tmp (fun r x => { r with a := x }) r1 S1
  have htmp1 : S1 tmp = bs.reverse.map some := by simp [S1]
  have hsrc1 : S1 src = [] := by simp [S1, hst]
  have hdst1 : S1 dst = [] := by simp [S1, hsd.symm, hdt, hD]
  obtain ⟨r2, hr2⟩ := h2 bs.reverse [] [] r1 S1 htmp1 hsrc1 hdst1
  have hupd : update (update (update S1 tmp []) src (bs.reverse.reverse.map some ++ []))
     dst (bs.reverse.reverse.map some ++ []) = update S dst (bs.map some) := by
   funext j
   by_cases hj1 : j = dst
   · subst hj1; simp
   · by_cases hj2 : j = src
     · subst hj2; simp [hj1, hS]
     · by_cases hj3 : j = tmp
       · subst hj3; simp [hj1, hj2, hT]
       · simp [hj1, hj2, hj3, S1]
  rw [hupd] at hr2
  have hpk0' : EB (z6 tmp) (r1, S1) 1 ({ r1 with a := (bs.reverse.map some).head? }, S1) := by
   simpa [htmp1] using hpk0
  exact ⟨r2, eM (eS hr1' (eS hpk0' hr2)) (by simp [List.length_reverse]; omega)⟩
 intro cs
 induction cs with
 | nil =>
  intro sa da r T ht hs hd
  refine ⟨{ r with a := none }, ?_⟩
  have hu : update (update (update T tmp []) src ([] ++ sa)) dst ([] ++ da) = T := by
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp [hd]
   by_cases hj2 : j = src; · subst hj2; simp [hj1, hs]
   by_cases hj3 : j = tmp; · subst hj3; simp [hj1, hj2, ht]
   simp [hj1, hj2, hj3]
  have h0 := z5 (c := fun r : Reg => zh r.a)
   (body := (.seq (.seq (.seq (zu tmp) (.push src (fun r => some (aBit r))))
     (.push dst (fun r => some (aBit r)))) (z6 tmp)))
   (v := { r with a := none }) (S := T) (by rfl)
  have hu' : update (update (update T tmp []) src (([] : List Bool).reverse.map some ++ sa))
     dst (([] : List Bool).reverse.map some ++ da) = T := by simpa using hu
  simpa only [List.map_nil, List.head?_nil, List.length_nil, mul_zero, zero_add, hu'] using h0
 | cons c cs' ih =>
  intro sa da r T ht hs hd
  let r1 : Reg := { r with a := some (some c) }
  let T1 := update T tmp (cs'.map some)
  let T2 := update T1 src (some c :: sa)
  let T3 := update T2 dst (some c :: da)
  have hpop : EB (zu tmp) (r1, T) 1 (r1, T1) := by
   simpa [ht, r1, T1] using ePo tmp (fun r x => { r with a := x }) r1 T
  have hp1 : EB (.push src (fun r => some (aBit r))) (r1, T1) 1 (r1, T2) := by
   simpa [r1, aBit, T2, T1, hst, hs] using ePu src (fun r : Reg => some (aBit r)) r1 T1
  have hp2 : EB (.push dst (fun r => some (aBit r))) (r1, T2) 1 (r1, T3) := by
   simpa [r1, aBit, T3, T2, T1, hsd.symm, hdt, hd] using ePu dst (fun r : Reg => some (aBit r)) r1 T2
  have hpk : EB (z6 tmp) (r1, T3) 1 ({ r1 with a := (cs'.map some).head? }, T3) := by
   have : T3 tmp = cs'.map some := by simp [T3, T2, T1, hdt.symm, hst.symm]
   simpa [this] using ePk tmp (fun r x => { r with a := x }) r1 T3
  obtain ⟨r', hr'⟩ := ih (some c :: sa) (some c :: da) r1 T3
   (by simp [T3, T2, T1, hdt.symm, hst.symm])
   (by simp [T3, T2, hsd])
   (by simp [T3])
  have hu : update (update (update T3 tmp []) src (cs'.reverse.map some ++ some c :: sa))
     dst (cs'.reverse.map some ++ some c :: da) =
     update (update (update T tmp []) src ((c :: cs').reverse.map some ++ sa))
     dst ((c :: cs').reverse.map some ++ da) := by
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp [List.reverse_cons]
   by_cases hj2 : j = src; · subst hj2; simp [hj1, List.reverse_cons]
   by_cases hj3 : j = tmp; · subst hj3; simp [hj1, hj2]
   simp [hj1, hj2, hj3, T3, T2, T1]
  rw [hu] at hr'
  refine ⟨r', eM (z3 (by simp [zh]) (eS (eS (eS hpop hp1) hp2) hpk) hr') (by simp; omega)⟩
def y5 {K : Type} (dst : K) : List Bool → jt K
 | [] => .nop
 | b :: bs => .seq (y5 dst bs) (.push dst (fun _ => some b))
lemma eb_pushBits {K : Type} [DecidableEq K] (dst : K) (bs : List Bool) (ds : List (Option Bool))
  (r : Reg) (S : zr K) (hD : S dst = ds) :
  EB (y5 dst bs) (r, S) bs.length (r, update S dst (bs.map some ++ ds)) := by
 induction bs generalizing ds with
 | nil =>
  have : update S dst ds = S := by funext j; by_cases hj : j = dst <;> simp [hj, hD]
  simpa [y5, this] using eNp r S
 | cons b bs' ih =>
  have h1 := ih ds hD
  have h2 := ePu dst (fun _ : Reg => some b) r (update S dst (bs'.map some ++ ds))
  have hu : update (update S dst (bs'.map some ++ ds)) dst (some b :: (bs'.map some ++ ds)) =
    update S dst ((b :: bs').map some ++ ds) := by
   funext j; by_cases hj : j = dst <;> simp [hj]
  have h12 := eS h1 (by simpa [hu] using h2)
  exact eM h12 (by simp [List.length_cons])
def z8 {K : Type} (dst : K) (n : ℕ) : jt K :=
 .seq (z0 dst) (y5 dst n.bits)
lemma zb {K : Type} [DecidableEq K] (dst : K) (n : ℕ) (r : Reg) (S : zr K) :
  ∃ r', EB (z8 dst n) (r, S) (3 * (S dst).length + 2 + n.bits.length)
   (r', update S dst (n.bits.map some)) := by
 obtain ⟨r1, hr1⟩ := z1 dst r S
 have h2 := eb_pushBits dst n.bits [] r1 (update S dst []) (by simp)
 exact ⟨r1, eM (eS hr1 (by simpa using h2)) (by omega)⟩
def pCmp {K : Type} (a b : K) : jt K :=
 .seq (.load (fun r => { r with cmp := 1 }))
  (.seq (zu a) (.seq (xl b)
   (.while (fun r => r.a.isSome || r.b.isSome)
    (.seq (.load (fun r =>
     let xa := aBit r
     let xb := bBit r
     if xa == xb then r else { r with cmp := if xa then 2 else 0 }))
     (.seq (zu a) (xl b))))))
def z7 (a b : ℕ) : Fin 3 :=
 if a < b then 0 else if a = b then 1 else 2
private def jr (c : Fin 3) : List Bool → List Bool → Fin 3
 | [], [] => c
 | x :: xs, y :: ys => jr (if x == y then c else if x then 2 else 0) xs ys
 | x :: xs, [] => jr (if x == false then c else 2) xs []
 | [], y :: ys => jr (if false == y then c else 0) [] ys
private lemma wy (cur : Fin 3) (bs cs : List Bool) :
  jr cur bs cs =
  if bitsVal bs < bitsVal cs then 0
  else if bitsVal bs = bitsVal cs then cur
  else 2 := by
 induction bs generalizing cur cs with
 | nil =>
  induction cs generalizing cur with
  | nil => simp [jr, bitsVal]
  | cons y ys ih =>
   simp only [jr, bitsVal, ih]
   cases y <;> simp <;> try (split_ifs <;> first | rfl | omega)
   all_goals omega
 | cons x xs ih =>
  cases cs with
  | nil =>
   simp only [jr, bitsVal, ih]
   cases x <;> simp <;> try (split_ifs <;> first | rfl | omega)
   all_goals omega
  | cons y ys =>
   simp only [jr, bitsVal, ih]
   cases x <;> cases y <;> simp <;> try (split_ifs <;> first | rfl | omega)
   all_goals omega
lemma eb_cmp {K : Type} [DecidableEq K] {a b : K} (hab : a ≠ b)
  (bs cs : List Bool) (r : Reg) (S : zr K)
  (hA : S a = bs.map some) (hB : S b = cs.map some) :
  ∃ r', EB (pCmp a b) (r, S) (4 * (bs.length + cs.length) + 4)
   (r', update (update S a []) b []) ∧
   r'.cmp = z7 (bitsVal bs) (bitsVal cs) := by
 suffices h : ∀ (bs cs : List Bool) (r : Reg) (T : zr K),
   T a = (bs.map some).tail → T b = (cs.map some).tail →
   r.a = (bs.map some).head? → r.b = (cs.map some).head? →
   ∃ r', EB (.while (fun r : Reg => r.a.isSome || r.b.isSome)
    (.seq (.load (fun r =>
     let xa := aBit r; let xb := bBit r
     if xa == xb then r else { r with cmp := if xa then 2 else 0 }))
     (.seq (zu a) (xl b))))
    (r, T) (4 * (bs.length + cs.length) + 1)
    (r', update (update T a []) b []) ∧
   r'.cmp = jr r.cmp bs cs by
  let r0 : Reg := { r with cmp := 1 }
  let r1 : Reg := { r0 with a := (bs.map some).head? }
  let r2 : Reg := { r1 with b := (cs.map some).head? }
  let T1 := update S a (bs.map some).tail
  let T2 := update T1 b (cs.map some).tail
  have h0 := eLd (fun r : Reg => { r with cmp := 1 }) r S
  have h1 : EB (zu a) (r0, S) 1 (r1, T1) := by
   simpa [r1, r0, T1, hA] using ePo a (fun r x => { r with a := x }) r0 S
  have h2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
   have : T1 b = cs.map some := by simp [T1, hab.symm, hB]
   simpa [r2, r1, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
  obtain ⟨r', hr', hcmp⟩ := h bs cs r2 T2 (by simp [T2, T1, hab]) (by simp [T2]) rfl rfl
  have hupd : update (update T2 a []) b [] =
    update (update S a []) b [] := by
   funext j; by_cases hj1 : j = b; · subst hj1; simp
   by_cases hj2 : j = a; · subst hj2; simp [hj1]
   simp [hj1, hj2, T2, T1]
  rw [hupd] at hr'
  refine ⟨r', eM (eS h0 (eS h1 (eS h2 hr'))) (by omega), ?_⟩
  rw [hcmp]
  simpa [r2, r1, r0, z7] using wy 1 bs cs
 intro bs
 induction bs with
 | nil =>
  intro cs
  induction cs with
  | nil =>
   intro r T ha hb hra hrb
   have ha' : T a = [] := by simpa using ha
   have hb' : T b = [] := by simpa using hb
   have hu : update (update T a []) b [] = T := by
    funext j; by_cases hj1 : j = b; · subst hj1; simp [hb']
    by_cases hj2 : j = a; · subst hj2; simp [hj1, ha']
    simp [hj1, hj2]
   refine ⟨r, ?_, by simp [jr]⟩
   simpa [hu] using z5 (c := fun r : Reg => r.a.isSome || r.b.isSome)
    (by simp [hra, hrb])
  | cons y ys ih =>
   intro r T ha hb hra hrb
   let rL : Reg := if false == y then r else { r with cmp := 0 }
   let r1 : Reg := { rL with a := none }
   let r2 : Reg := { r1 with b := (ys.map some).head? }
   let T1 := update T a []
   let T2 := update T1 b (ys.map some).tail
   have hld : EB (.load (fun r : Reg =>
     let xa := aBit r; let xb := bBit r
     if xa == xb then r else { r with cmp := if xa then 2 else 0 })) (r, T) 1 (rL, T) := by
    have := eLd (fun r : Reg => let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) r T
    have heq : (let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) = rL := by
     dsimp only [rL, aBit, bBit]; rw [hra, hrb]; cases y <;> rfl
    rwa [heq] at this
   have hp1 : EB (zu a) (rL, T) 1 (r1, T1) := by
    simpa [r1, T1, ha] using ePo a (fun r x => { r with a := x }) rL T
   have hp2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
    have : T1 b = ys.map some := by simpa [T1, hab.symm] using hb
    simpa [r2, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
   obtain ⟨r', hr', hcmp⟩ := ih r2 T2 (by simp [T2, T1, hab]) (by simp [T2]) rfl rfl
   have hu : update (update T2 a []) b [] =
     update (update T a []) b [] := by
    funext j; by_cases hj1 : j = b; · subst hj1; simp
    by_cases hj2 : j = a; · subst hj2; simp [hj1]
    simp [hj1, hj2, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hrb]) (eS hld (eS hp1 hp2)) hr') (by simp; omega), ?_⟩
   rw [hcmp]; cases y <;> simp [r2, r1, rL, jr]
 | cons x xs ih =>
  intro cs
  cases cs with
  | nil =>
   intro r T ha hb hra hrb
   let rL : Reg := if x == false then r else { r with cmp := 2 }
   let r1 : Reg := { rL with a := (xs.map some).head? }
   let r2 : Reg := { r1 with b := none }
   let T1 := update T a (xs.map some).tail
   let T2 := update T1 b []
   have hld : EB (.load (fun r : Reg =>
     let xa := aBit r; let xb := bBit r
     if xa == xb then r else { r with cmp := if xa then 2 else 0 })) (r, T) 1 (rL, T) := by
    have := eLd (fun r : Reg => let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) r T
    have heq : (let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) = rL := by
     dsimp only [rL, aBit, bBit]; rw [hra, hrb]; cases x <;> rfl
    rwa [heq] at this
   have hp1 : EB (zu a) (rL, T) 1 (r1, T1) := by
    simpa [r1, T1, ha] using ePo a (fun r x => { r with a := x }) rL T
   have hp2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
    have : T1 b = [] := by simpa [T1, hab.symm] using hb
    simpa [r2, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
   obtain ⟨r', hr', hcmp⟩ := ih [] r2 T2 (by simp [T2, T1, hab]) (by simp [T2]) rfl rfl
   have hu : update (update T2 a []) b [] =
     update (update T a []) b [] := by
    funext j; by_cases hj1 : j = b; · subst hj1; simp
    by_cases hj2 : j = a; · subst hj2; simp [hj1]
    simp [hj1, hj2, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hra]) (eS hld (eS hp1 hp2)) hr') (by simp; omega), ?_⟩
   rw [hcmp]; cases x <;> simp [r2, r1, rL, jr]
  | cons y ys =>
   intro r T ha hb hra hrb
   let rL : Reg := if x == y then r else { r with cmp := if x then 2 else 0 }
   let r1 : Reg := { rL with a := (xs.map some).head? }
   let r2 : Reg := { r1 with b := (ys.map some).head? }
   let T1 := update T a (xs.map some).tail
   let T2 := update T1 b (ys.map some).tail
   have hld : EB (.load (fun r : Reg =>
     let xa := aBit r; let xb := bBit r
     if xa == xb then r else { r with cmp := if xa then 2 else 0 })) (r, T) 1 (rL, T) := by
    have := eLd (fun r : Reg => let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) r T
    have heq : (let xa := aBit r; let xb := bBit r
      if xa == xb then r else { r with cmp := if xa then 2 else 0 }) = rL := by
     dsimp only [rL, aBit, bBit]; rw [hra, hrb]; cases x <;> cases y <;> rfl
    rwa [heq] at this
   have hp1 : EB (zu a) (rL, T) 1 (r1, T1) := by
    simpa [r1, T1, ha] using ePo a (fun r x => { r with a := x }) rL T
   have hp2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
    have : T1 b = ys.map some := by simpa [T1, hab.symm] using hb
    simpa [r2, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
   obtain ⟨r', hr', hcmp⟩ := ih ys r2 T2 (by simp [T2, T1, hab]) (by simp [T2]) rfl rfl
   have hu : update (update T2 a []) b [] =
     update (update T a []) b [] := by
    funext j; by_cases hj1 : j = b; · subst hj1; simp
    by_cases hj2 : j = a; · subst hj2; simp [hj1]
    simp [hj1, hj2, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hra]) (eS hld (eS hp1 hp2)) hr') (by simp; omega), ?_⟩
   rw [hcmp]; cases x <;> cases y <;> simp [r2, r1, rL, jr]
def zn : List Bool → List Bool → Bool → List Bool
 | [], [], false => []
 | [], [], true => [true]
 | x :: xs, [], c => (xor x c) :: zn xs [] (x && c)
 | [], y :: ys, c => (xor y c) :: zn [] ys (y && c)
 | x :: xs, y :: ys, c =>
  (xor (xor x y) c) :: zn xs ys ((x && y) || (x && c) || (y && c))
lemma vz (xs ys : List Bool) (c : Bool) :
  bitsVal (zn xs ys c) = bitsVal xs + bitsVal ys + c.toNat := by
 induction xs generalizing ys c with
 | nil =>
  induction ys generalizing c with
  | nil => cases c <;> simp [zn, bitsVal]
  | cons y ys ih =>
   simp only [zn, bitsVal, ih]
   cases y <;> cases c <;> simp <;> omega
 | cons x xs ih =>
  cases ys with
  | nil =>
   simp only [zn, bitsVal, ih]
   cases x <;> cases c <;> simp <;> omega
  | cons y ys =>
   simp only [zn, bitsVal, ih]
   cases x <;> cases y <;> cases c <;> simp <;> omega
lemma xr (xs ys : List Bool) (c : Bool) :
  (zn xs ys c).length ≤ max xs.length ys.length + 1 := by
 induction xs generalizing ys c with
 | nil =>
  induction ys generalizing c with
  | nil => cases c <;> simp [zn]
  | cons y ys ih =>
   have := ih (y && c)
   simp only [zn, List.length_cons, List.length_nil] at this ⊢
   omega
 | cons x xs ih =>
  cases ys with
  | nil =>
   have := ih [] (x && c)
   simp only [zn, List.length_cons, List.length_nil] at this ⊢
   omega
  | cons y ys =>
   have := ih ys ((x && y) || (x && c) || (y && c))
   simp only [zn, List.length_cons] at this ⊢
   omega
def zv : List Bool → List Bool → Bool → List Bool
 | [], _, _ => []
 | x :: xs, [], bw => (xor x bw) :: zv xs [] (!x && bw)
 | x :: xs, y :: ys, bw =>
  (xor (xor x y) bw) :: zv xs ys ((!x && y) || (!x && bw) || (y && bw))
lemma vy (xs ys : List Bool) (bw : Bool)
  (h : bitsVal ys + bw.toNat ≤ bitsVal xs) :
  bitsVal (zv xs ys bw) = bitsVal xs - (bitsVal ys + bw.toNat) := by
 induction xs generalizing ys bw with
 | nil =>
  simp only [zv, bitsVal] at h ⊢; omega
 | cons x xs ih =>
  cases ys with
  | nil =>
   have h' : bitsVal [] + (!x && bw).toNat ≤ bitsVal xs := by
    cases x <;> cases bw <;> simp [bitsVal, Bool.toNat] at h ⊢ <;> omega
   simp only [zv, bitsVal, ih [] (!x && bw) h']
   cases x <;> cases bw <;> simp [bitsVal] at h ⊢ <;> omega
  | cons y ys =>
   have h' : bitsVal ys + ((!x && y) || (!x && bw) || (y && bw)).toNat ≤ bitsVal xs := by
    cases x <;> cases y <;> cases bw <;> simp [bitsVal, Bool.toNat] at h ⊢ <;> omega
   simp only [zv, bitsVal, ih ys _ h']
   cases x <;> cases y <;> cases bw <;> simp [bitsVal] at h ⊢ <;> omega
lemma xq (xs ys : List Bool) (bw : Bool) :
  (zv xs ys bw).length = xs.length := by
 induction xs generalizing ys bw with
 | nil => simp [zv]
 | cons x xs ih =>
  cases ys with
  | nil => simp [zv, ih]
  | cons y ys => simp [zv, ih]
def v6 {K : Type} (dst b tmp : K) : jt K :=
 .seq (.load (fun r => { r with c := false }))
  (.seq (zu dst) (.seq (xl b)
   (.seq (.while (fun r => r.a.isSome || r.b.isSome || r.c)
    (.seq (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c)))
     (.seq (.load (fun r =>
      let xa := aBit r; let xb := bBit r; let c := r.c
      { r with c := (xa && xb) || (xa && c) || (xb && c) }))
      (.seq (zu dst) (xl b)))))
    (jg tmp dst))))
lemma wb {K : Type} [DecidableEq K] {dst b tmp : K}
  (hdb : dst ≠ b) (hdt : dst ≠ tmp) (hbt : b ≠ tmp)
  (xs ys : List Bool) (r : Reg) (S : zr K)
  (hD : S dst = xs.map some) (hB : S b = ys.map some) (hT : S tmp = []) :
  ∃ r', EB (v6 dst b tmp) (r, S) (9 * (max xs.length ys.length + 1) + 4 * (max xs.length ys.length + 1) + 8)
   (r', update (update S b []) dst ((zn xs ys false).map some)) := by
 suffices h : ∀ (xs ys : List Bool) (c : Bool) (acc : List Bool) (r : Reg) (T : zr K),
   T dst = (xs.map some).tail → T b = (ys.map some).tail → T tmp = acc.map some →
   r.a = (xs.map some).head? → r.b = (ys.map some).head? → r.c = c →
   ∃ r', EB (.while (fun r : Reg => r.a.isSome || r.b.isSome || r.c)
    (.seq (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c)))
     (.seq (.load (fun r =>
       let xa := aBit r; let xb := bBit r; let c := r.c
       { r with c := (xa && xb) || (xa && c) || (xb && c) }))
       (.seq (zu dst) (xl b)))))
    (r, T) (5 * (max xs.length ys.length + 1) + 1)
    (r', update (update (update T dst []) b [])
     tmp ((zn xs ys c).reverse.map some ++ acc.map some)) by
  let r0 : Reg := { r with c := false }
  let r1 : Reg := { r0 with a := (xs.map some).head? }
  let r2 : Reg := { r1 with b := (ys.map some).head? }
  let T1 := update S dst (xs.map some).tail
  let T2 := update T1 b (ys.map some).tail
  have h0 := eLd (fun r : Reg => { r with c := false }) r S
  have h1 : EB (zu dst) (r0, S) 1 (r1, T1) := by
   simpa [r1, r0, T1, hD] using ePo dst (fun r x => { r with a := x }) r0 S
  have h2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
   have : T1 b = ys.map some := by simp [T1, hdb.symm, hB]
   simpa [r2, r1, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
  obtain ⟨r3, hr3⟩ := h xs ys false [] r2 T2
   (by simp [T2, T1, hdb]) (by simp [T2]) (by simp [T2, T1, hdt.symm, hbt.symm, hT]) rfl rfl rfl
  let T3 := update (update (update T2 dst []) b [])
   tmp ((zn xs ys false).reverse.map some ++ [])
  have hm := jh hdt.symm (zn xs ys false).reverse [] [] (by simp [zh]) r3 T3
   (by simp [T3]) (by simp [T3, hdt, hdb])
  obtain ⟨r4, hr4⟩ := hm
  have hupd : update (update T3 tmp []) dst
    ((zn xs ys false).reverse.reverse.map some ++ []) =
    update (update S b []) dst ((zn xs ys false).map some) := by
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp
   by_cases hj2 : j = b; · subst hj2; simp [T3, hbt, hj1]
   by_cases hj3 : j = tmp; · subst hj3; simp [hj1, hj2, hT]
   simp [hj1, hj2, hj3, T3, T2, T1]
  rw [hupd] at hr4
  have hlen := xr xs ys false
  exact ⟨r4, eM (eS h0 (eS h1 (eS h2 (eS hr3 hr4)))) (by simp; omega)⟩
 intro xs
 induction xs with
 | nil =>
  intro ys
  induction ys with
  | nil =>
   intro c acc r T hd hb ht hra hrb hrc
   cases c with
   | false =>
    have hu : update (update (update T dst []) b [])
       tmp ([] ++ acc.map some) = T := by
     funext j
     by_cases hj1 : j = tmp; · subst hj1; simpa using ht.symm
     by_cases hj2 : j = b; · subst hj2; simpa [hj1] using hb.symm
     by_cases hj3 : j = dst; · subst hj3; simpa [hj1, hj2] using hd.symm
     simp [hj1, hj2, hj3]
    have hu' : update (update (update T dst []) b []) tmp ((zn [] [] false).reverse.map some ++ acc.map some) = T := by simpa [zn] using hu
    exact ⟨r, by rw [hu']; exact eM (z5 (c := fun r : Reg => r.a.isSome || r.b.isSome || r.c) (v := r) (S := T) (by simp [hra, hrb, hrc])) (by simp)⟩
   | true =>
    let rL : Reg := { r with c := false }
    let r1 : Reg := { rL with a := none }
    let r2 : Reg := { r1 with b := none }
    let T1 := update T tmp (some true :: acc.map some)
    let T2 := update T1 dst []
    let T3 := update T2 b []
    have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
     simpa [hra, hrb, hrc, aBit, bBit, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
    have hld : EB (.load (fun r =>
       let xa := aBit r; let xb := bBit r; let c := r.c
       { r with c := (xa && xb) || (xa && c) || (xb && c) })) (r, T1) 1 (rL, T1) := by
     simpa [hra, hrb, hrc, aBit, bBit, rL] using
       eLd (fun r =>
         let xa := aBit r; let xb := bBit r; let c := r.c
         { r with c := (xa && xb) || (xa && c) || (xb && c) }) r T1
    have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
     have : T1 dst = [] := by simpa [T1, hdt] using hd
     simpa [r1, T2, this] using ePo dst _ rL T1
    have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
     have : T2 b = [] := by simpa [T2, T1, hdb.symm, hbt] using hb
     simpa [r2, T3, this] using ePo b _ r1 T2
    have hu : update (update (update T dst []) b [])
       tmp (([true] : List Bool).reverse.map some ++ acc.map some) = T3 := by
     funext j
     by_cases hj1 : j = b; · subst hj1; simp [T3, hbt]
     by_cases hj2 : j = dst; · subst hj2; simp [hj1, T3, T2, hdt]
     by_cases hj3 : j = tmp; · subst hj3; simp [hj1, hj2, T3, T2, T1]
     simp [hj1, hj2, hj3, T3, T2, T1]
    simp only [zn]
    rw [hu]
    exact ⟨r2, eM (z3 (by simp [hrc]) (eS hpu (eS hld (eS hp1 hp2))) (z5 (by simp [r2, r1, rL]))) (by simp)⟩
  | cons y ys ih =>
   intro c acc r T hd hb ht hra hrb hrc
   let bt := xor y c
   let c' := y && c
   let rL : Reg := { r with c := c' }
   let r1 : Reg := { rL with a := none }
   let r2 : Reg := { r1 with b := (ys.map some).head? }
   let T1 := update T tmp (some bt :: acc.map some)
   let T2 := update T1 dst []
   let T3 := update T2 b (ys.map some).tail
   have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
   have hld : EB (.load (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) })) (r, T1) 1 (rL, T1) := by
    have : ((false && y) || (false && c) || (y && c)) = c' := by simp [c']
    simpa [hra, hrb, hrc, aBit, bBit, rL, this] using eLd (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) }) r T1
   have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = [] := by simpa [T1, hdt] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
    have : T2 b = ys.map some := by simpa [T2, T1, hdb.symm, hbt] using hb
    simpa [r2, T3, this] using ePo b _ r1 T2
   obtain ⟨r', hr'⟩ := ih c' (bt :: acc) r2 T3
    (by simp [T3, T2, hdb]) (by simp [T3]) (by simp [T3, T2, T1, hdt.symm, hbt.symm])
    rfl rfl rfl
   have hu : update (update (update T3 dst []) b [])
     tmp ((zn [] ys c').reverse.map some ++ (bt :: acc).map some) =
     update (update (update T dst []) b [])
     tmp ((zn [] (y :: ys) c).reverse.map some ++ acc.map some) := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simp [zn, bt, c', List.reverse_cons]
    by_cases hj2 : j = b; · subst hj2; simp only [update_of_ne hj1, update_self]
    by_cases hj3 : j = dst; · subst hj3; simp [hj1, hj2]
    simp [hj1, hj2, hj3, T3, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hrb]) (eS hpu (eS hld (eS hp1 hp2))) hr') (by simp; omega)⟩
 | cons x xs ih =>
  intro ys c acc r T hd hb ht hra hrb hrc
  cases ys with
  | nil =>
   let bt := xor x c
   let c' := x && c
   let rL : Reg := { r with c := c' }
   let r1 : Reg := { rL with a := (xs.map some).head? }
   let r2 : Reg := { r1 with b := none }
   let T1 := update T tmp (some bt :: acc.map some)
   let T2 := update T1 dst (xs.map some).tail
   let T3 := update T2 b []
   have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
   have hld : EB (.load (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) })) (r, T1) 1 (rL, T1) := by
    have : ((x && false) || (x && c) || (false && c)) = c' := by simp [c']
    simpa [hra, hrb, hrc, aBit, bBit, rL, this] using eLd (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) }) r T1
   have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = xs.map some := by simpa [T1, hdt] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
    have : T2 b = [] := by simpa [T2, T1, hdb.symm, hbt] using hb
    simpa [r2, T3, this] using ePo b _ r1 T2
   obtain ⟨r', hr'⟩ := ih [] c' (bt :: acc) r2 T3
    (by simp [T3, T2, hdb]) (by simp [T3]) (by simp [T3, T2, T1, hdt.symm, hbt.symm])
    rfl rfl rfl
   have hu : update (update (update T3 dst []) b [])
     tmp ((zn xs [] c').reverse.map some ++ (bt :: acc).map some) =
     update (update (update T dst []) b [])
     tmp ((zn (x :: xs) [] c).reverse.map some ++ acc.map some) := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simp [zn, bt, c', List.reverse_cons]
    by_cases hj2 : j = b; · subst hj2; simp only [update_of_ne hj1, update_self]
    by_cases hj3 : j = dst; · subst hj3; simp [hj1, hj2]
    simp [hj1, hj2, hj3, T3, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hra]) (eS hpu (eS hld (eS hp1 hp2))) hr') (by simp; omega)⟩
  | cons y ys =>
   let bt := xor (xor x y) c
   let c' := (x && y) || (x && c) || (y && c)
   let rL : Reg := { r with c := c' }
   let r1 : Reg := { rL with a := (xs.map some).head? }
   let r2 : Reg := { r1 with b := (ys.map some).head? }
   let T1 := update T tmp (some bt :: acc.map some)
   let T2 := update T1 dst (xs.map some).tail
   let T3 := update T2 b (ys.map some).tail
   have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
   have hld : EB (.load (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) })) (r, T1) 1 (rL, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, rL, c'] using eLd (fun r =>
     let xa := aBit r; let xb := bBit r; let c := r.c
     { r with c := (xa && xb) || (xa && c) || (xb && c) }) r T1
   have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = xs.map some := by simpa [T1, hdt] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
    have : T2 b = ys.map some := by simpa [T2, T1, hdb.symm, hbt] using hb
    simpa [r2, T3, this] using ePo b _ r1 T2
   obtain ⟨r', hr'⟩ := ih ys c' (bt :: acc) r2 T3
    (by simp [T3, T2, hdb]) (by simp [T3]) (by simp [T3, T2, T1, hdt.symm, hbt.symm])
    rfl rfl rfl
   have hu : update (update (update T3 dst []) b [])
     tmp ((zn xs ys c').reverse.map some ++ (bt :: acc).map some) =
     update (update (update T dst []) b [])
     tmp ((zn (x :: xs) (y :: ys) c).reverse.map some ++ acc.map some) := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simp [zn, bt, c', List.reverse_cons]
    by_cases hj2 : j = b; · subst hj2; simp only [update_of_ne hj1, update_self]
    by_cases hj3 : j = dst; · subst hj3; simp [hj1, hj2]
    simp [hj1, hj2, hj3, T3, T2, T1]
   rw [hu] at hr'
   refine ⟨r', eM (z3 (by simp [hra]) (eS hpu (eS hld (eS hp1 hp2))) hr') (by simp; omega)⟩
def zi : List Bool → List Bool
 | [] => []
 | false :: xs => zi xs
 | true :: xs => true :: xs
def jx (bs : List Bool) : List Bool :=
 (zi bs.reverse).reverse
lemma v2 (xs : List Bool) :
  (zi xs).head? ≠ some false := by
 induction xs with
 | nil => simp [zi]
 | cons b bs ih => cases b <;> simp [zi, ih]
lemma xx (xs : List Bool) :
  bitsVal (zi xs).reverse = bitsVal xs.reverse := by
 induction xs with
 | nil => simp [zi]
 | cons b bs ih =>
  cases b with
  | false =>
   simp only [zi, ih, List.reverse_cons, xi, bitsVal, Bool.toNat_false, mul_zero, add_zero]
  | true => simp [zi]
lemma yf (bs : List Bool) :
  bitsVal (jx bs) = bitsVal bs := by
 simpa [jx] using xx bs.reverse
lemma v3 (bs : List Bool) (h : bs.getLast? ≠ some false) :
  bs = (bitsVal bs).bits := by
 induction bs with
 | nil => simp [bitsVal]
 | cons x xs ih =>
  cases xs with
  | nil =>
   cases x with
   | false => simp at h
   | true => decide
  | cons y ys =>
   have h' : (y :: ys).getLast? ≠ some false := by simpa using h
   have hih := ih h'
   have hnz : bitsVal (y :: ys) ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_bits] at hih
    exact absurd hih (List.cons_ne_nil y ys)
   have hb : bitsVal (x :: y :: ys) = Nat.bit x (bitsVal (y :: ys)) := by
    cases x <;> simp [bitsVal, Nat.bit] <;> omega
   rw [hb, Nat.bits_append_bit (bitsVal (y :: ys)) x (fun h0 => absurd h0 hnz), ← hih]
lemma yd (bs : List Bool) :
  jx bs = (bitsVal bs).bits := by
 have hlast : (jx bs).getLast? ≠ some false := by
  unfold jx
  rw [List.getLast?_reverse]
  exact v2 bs.reverse
 rw [v3 _ hlast, yf]
lemma y3 (bs : List Bool) : (jx bs).length ≤ bs.length := by
 have hle : ∀ xs : List Bool, (zi xs).length ≤ xs.length := by
  intro xs; induction xs with
  | nil => simp [zi]
  | cons b bs ih => cases b <;> simp [zi] <;> omega
 simpa [jx] using hle bs.reverse
def yr {K : Type} (dst tmp : K) : jt K :=
 seqs [
  jg dst tmp,
  .seq (z6 tmp)
   (.while (fun r => zh r.a && !aBit r)
    (.seq (zu tmp) (z6 tmp))),
  jg tmp dst
 ]
lemma vq {K : Type} [DecidableEq K] {dst tmp : K} (hne : dst ≠ tmp)
  (bs : List Bool) (r : Reg) (S : zr K)
  (hD : S dst = bs.map some) (hT : S tmp = []) :
  ∃ r', EB (yr dst tmp) (r, S) (11 * bs.length + 6)
   (r', update S dst ((bitsVal bs).bits.map some)) := by
 obtain ⟨r1, hr1⟩ := jh hne bs [] [] (by simp [zh]) r S (by simpa using hD) hT
 let S1 := update (update S dst []) tmp (bs.reverse.map some)
 have hr1' : EB (jg dst tmp) (r, S) (4 * bs.length + 2) (r1, S1) := by simpa [S1] using hr1
 suffices hstrip : ∀ (cs : List Bool) (r : Reg) (T : zr K), T tmp = cs.map some →
   ∃ r', EB (.while (fun r : Reg => zh r.a && !aBit r)
    (.seq (zu tmp) (z6 tmp)))
    ({ r with a := (cs.map some).head? }, T) (3 * cs.length + 1)
    (r', update T tmp ((zi cs).map some)) by
  have hpk := ePk tmp (fun r x => { r with a := x }) r1 S1
  have hT1 : S1 tmp = bs.reverse.map some := by simp [S1]
  obtain ⟨r2, hr2⟩ := hstrip bs.reverse r1 S1 hT1
  let S2 := update S1 tmp ((zi bs.reverse).map some)
  obtain ⟨r3, hr3⟩ := jh hne.symm (zi bs.reverse) [] [] (by simp [zh])
   r2 S2 (by simp [S2]) (by simp [S2, S1, hne])
  have hu : update (update S2 tmp []) dst ((jx bs).map some ++ []) =
    update S dst ((bitsVal bs).bits.map some) := by
   rw [yd]
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp
   by_cases hj2 : j = tmp; · subst hj2; simp [hj1, hT]
   simp [hj1, hj2, S2, S1]
  have hlen := y3 bs
  have hlen' : (zi bs.reverse).length ≤ bs.length := by simpa [jx] using hlen
  have hpk' : EB (z6 tmp) (r1, S1) 1 ({ r1 with a := (bs.reverse.map some).head? }, S1) := by
   simpa [hT1] using hpk
  rw [show (zi bs.reverse).reverse = jx bs from rfl] at hr3
  rw [hu] at hr3
  exact ⟨r3, eM (eS hr1' (eS (eS hpk' hr2) hr3)) (by simp [List.length_reverse]; omega)⟩
 intro cs
 induction cs with
 | nil =>
  intro r T hT
  have hu : update T tmp ((zi []).map some) = T := by
   funext j; by_cases hj : j = tmp <;> simp [hj, hT, zi]
  refine ⟨{ r with a := none }, ?_⟩
  rw [hu]
  exact z5 (by simp [zh])
 | cons b cs' ih =>
  intro r T hT
  cases b with
  | true =>
   have hu : update T tmp ((zi (true :: cs')).map some) = T := by
    funext j; by_cases hj : j = tmp <;> simp [hj, hT, zi]
   refine ⟨{ r with a := some (some true) }, ?_⟩
   rw [hu]
   exact eM (z5 (by simp [zh, aBit])) (by omega)
  | false =>
   let r1 : Reg := { r with a := some (some false) }
   let T1 := update T tmp (cs'.map some)
   have hpo : EB (zu tmp) (r1, T) 1 (r1, T1) := by
    simpa [r1, T1, hT] using ePo tmp (fun r x => { r with a := x }) r1 T
   have hpk : EB (z6 tmp) (r1, T1) 1 ({ r1 with a := (cs'.map some).head? }, T1) := by
    simpa [T1] using ePk tmp (fun r x => { r with a := x }) r1 T1
   obtain ⟨r', hr'⟩ := ih r1 T1 (by simp [T1])
   have hu : update T1 tmp ((zi cs').map some) =
     update T tmp ((zi (false :: cs')).map some) := by
    simp [T1, zi]
   rw [hu] at hr'
   exact ⟨r', eM (z3 (by simp [r1, zh, aBit]) (eS hpo hpk) hr') (by simp; omega)⟩
def v5 {K : Type} (dst b tmp : K) : jt K :=
 .seq (.load (fun r => { r with c := false }))
  (.seq (zu dst) (.seq (xl b)
   (.seq (.while (fun r => r.a.isSome)
    (.seq (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c)))
     (.seq (.load (fun r =>
      let xa := aBit r; let xb := bBit r; let bw := r.c
      { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) }))
      (.seq (zu dst) (xl b)))))
    (.seq (z0 b) (jg tmp dst)))))
lemma wa {K : Type} [DecidableEq K] {dst b tmp : K}
  (hdb : dst ≠ b) (hdt : dst ≠ tmp) (hbt : b ≠ tmp)
  (xs ys : List Bool) (hle : bitsVal ys ≤ bitsVal xs)
  (r : Reg) (S : zr K)
  (hD : S dst = xs.map some) (hB : S b = ys.map some) (hT : S tmp = []) :
  ∃ r', EB (v5 dst b tmp) (r, S) (12 * xs.length + 3 * ys.length + 12)
   (r', update (update S b []) dst ((zv xs ys false).map some)) := by
 suffices h : ∀ (xs ys : List Bool) (bw : Bool) (acc : List Bool) (r : Reg) (T : zr K),
   T dst = (xs.map some).tail → T b = (ys.map some).tail → T tmp = acc.map some →
   r.a = (xs.map some).head? → r.b = (ys.map some).head? → r.c = bw →
   ∃ r' rem, rem.length ≤ ys.length ∧
    EB (.while (fun r : Reg => r.a.isSome)
    (.seq (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c)))
     (.seq (.load (fun r =>
       let xa := aBit r; let xb := bBit r; let bw := r.c
       { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) }))
       (.seq (zu dst) (xl b)))))
    (r, T) (5 * xs.length + 1)
    (r', update (update (update T dst []) b rem)
     tmp ((zv xs ys bw).reverse.map some ++ acc.map some)) by
  let r0 : Reg := { r with c := false }
  let r1 : Reg := { r0 with a := (xs.map some).head? }
  let r2 : Reg := { r1 with b := (ys.map some).head? }
  let T1 := update S dst (xs.map some).tail
  let T2 := update T1 b (ys.map some).tail
  have h0 := eLd (fun r : Reg => { r with c := false }) r S
  have h1 : EB (zu dst) (r0, S) 1 (r1, T1) := by
   simpa [r1, r0, T1, hD] using ePo dst (fun r x => { r with a := x }) r0 S
  have h2 : EB (xl b) (r1, T1) 1 (r2, T2) := by
   have : T1 b = ys.map some := by simp [T1, hdb.symm, hB]
   simpa [r2, r1, T2, this] using ePo b (fun r x => { r with b := x }) r1 T1
  obtain ⟨r3, rem, hrem, hr3⟩ := h xs ys false [] r2 T2
   (by simp [T2, T1, hdb]) (by simp [T2]) (by simp [T2, T1, hdt.symm, hbt.symm, hT]) rfl rfl rfl
  let T3 := update (update (update T2 dst []) b rem)
   tmp ((zv xs ys false).reverse.map some ++ [])
  obtain ⟨r4, hr4⟩ := z1 b r3 T3
  let T4 := update T3 b []
  obtain ⟨r5, hr5⟩ := jh hdt.symm (zv xs ys false).reverse [] [] (by simp [zh]) r4 T4
   (by simp only [T4, T3, update_of_ne hbt.symm, update_self]) (by simp only [T4, T3, update_of_ne hdt, update_of_ne hdb, update_self])
  have hu : update (update T4 tmp []) dst ((zv xs ys false).reverse.reverse.map some ++ []) =
    update (update S b []) dst ((zv xs ys false).map some) := by
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp
   by_cases hj2 : j = b; · subst hj2; simp [T4, hbt, hj1]
   by_cases hj3 : j = tmp; · subst hj3; simp [hj1, hj2, hT]
   simp [hj1, hj2, hj3, T4, T3, T2, T1]
  rw [hu] at hr5
  have hlen_b : (T3 b).length ≤ ys.length := by
   have : T3 b = rem := by simp only [T3, update_of_ne hbt, update_self]
   rw [this]; exact hrem
  have hlen_s := xq xs ys false
  exact ⟨r5, eM (eS h0 (eS h1 (eS h2 (eS hr3 (eS hr4 hr5))))) (by simp [hlen_s]; omega)⟩
 intro xs
 induction xs with
 | nil =>
  intro ys bw acc r T hd hb ht hra hrb hrc
  have hu : update (update (update T dst []) b (ys.map some).tail)
    tmp ([] ++ acc.map some) = T := by
   funext j
   by_cases hj1 : j = tmp; · subst hj1; simpa using ht.symm
   by_cases hj2 : j = b; · subst hj2; simpa [hj1] using hb.symm
   by_cases hj3 : j = dst; · subst hj3; simpa [hj1, hj2] using hd.symm
   simp [hj1, hj2, hj3]
  have hrem : (ys.map some).tail.length ≤ ys.length := by
   cases ys <;> simp
  have hu' : update (update (update T dst []) b (ys.map some).tail) tmp ((zv [] ys bw).reverse.map some ++ acc.map some) = T := by simpa [zv] using hu
  exact ⟨r, (ys.map some).tail, hrem, by rw [hu']; exact z5 (by simp [hra])⟩
 | cons x xs' ih =>
  intro ys bw acc r T hd hb ht hra hrb hrc
  cases ys with
  | nil =>
   let bt := xor x bw
   let bw' := !x && bw
   let rL : Reg := { r with c := bw' }
   let r1 : Reg := { rL with a := (xs'.map some).head? }
   let r2 : Reg := { r1 with b := none }
   let T1 := update T tmp (some bt :: acc.map some)
   let T2 := update T1 dst (xs'.map some).tail
   let T3 := update T2 b []
   have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
   have hld : EB (.load (fun r =>
     let xa := aBit r; let xb := bBit r; let bw := r.c
     { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) })) (r, T1) 1 (rL, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, rL, bw'] using
     eLd (fun r =>
       let xa := aBit r; let xb := bBit r; let bw := r.c
       { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) }) r T1
   have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = xs'.map some := by simpa [T1, hdt] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
    have : T2 b = [] := by simpa [T2, T1, hdb.symm, hbt] using hb
    simpa [r2, T3, this] using ePo b _ r1 T2
   obtain ⟨r', rem, hrem, hr'⟩ := ih [] bw' (bt :: acc) r2 T3
    (by simp [T3, T2, hdb]) (by simp [T3]) (by simp [T3, T2, T1, hdt.symm, hbt.symm])
    rfl rfl rfl
   have hu : update (update (update T3 dst []) b rem)
     tmp ((zv xs' [] bw').reverse.map some ++ (bt :: acc).map some) =
     update (update (update T dst []) b rem)
     tmp ((zv (x :: xs') [] bw).reverse.map some ++ acc.map some) := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simp [zv, bt, bw', List.reverse_cons]
    by_cases hj2 : j = b; · subst hj2; simp only [update_of_ne hj1, update_self]
    by_cases hj3 : j = dst; · subst hj3; simp [hj1, hj2]
    simp [hj1, hj2, hj3, T3, T2, T1]
   rw [hu] at hr'
   exact ⟨r', rem, hrem, eM (z3 (by simp [hra]) (eS hpu (eS hld (eS hp1 hp2))) hr')
    (by simp only [List.length_cons]; omega)⟩
  | cons y ys' =>
   let bt := xor (xor x y) bw
   let bw' := (!x && y) || (!x && bw) || (y && bw)
   let rL : Reg := { r with c := bw' }
   let r1 : Reg := { rL with a := (xs'.map some).head? }
   let r2 : Reg := { r1 with b := (ys'.map some).head? }
   let T1 := update T tmp (some bt :: acc.map some)
   let T2 := update T1 dst (xs'.map some).tail
   let T3 := update T2 b (ys'.map some).tail
   have hpu : EB (.push tmp (fun r => some (xor (xor (aBit r) (bBit r)) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (xor (aBit r) (bBit r)) r.c)) r T
   have hld : EB (.load (fun r =>
     let xa := aBit r; let xb := bBit r; let bw := r.c
     { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) })) (r, T1) 1 (rL, T1) := by
    simpa [hra, hrb, hrc, aBit, bBit, rL, bw'] using
     eLd (fun r =>
       let xa := aBit r; let xb := bBit r; let bw := r.c
       { r with c := (!xa && xb) || (!xa && bw) || (xb && bw) }) r T1
   have hp1 : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = xs'.map some := by simpa [T1, hdt] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hp2 : EB (xl b) (r1, T2) 1 (r2, T3) := by
    have : T2 b = ys'.map some := by simpa [T2, T1, hdb.symm, hbt] using hb
    simpa [r2, T3, this] using ePo b _ r1 T2
   obtain ⟨r', rem, hrem, hr'⟩ := ih ys' bw' (bt :: acc) r2 T3
    (by simp [T3, T2, hdb]) (by simp [T3]) (by simp [T3, T2, T1, hdt.symm, hbt.symm])
    rfl rfl rfl
   have hu : update (update (update T3 dst []) b rem)
     tmp ((zv xs' ys' bw').reverse.map some ++ (bt :: acc).map some) =
     update (update (update T dst []) b rem)
     tmp ((zv (x :: xs') (y :: ys') bw).reverse.map some ++ acc.map some) := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simp [zv, bt, bw', List.reverse_cons]
    by_cases hj2 : j = b; · subst hj2; simp only [update_of_ne hj1, update_self]
    by_cases hj3 : j = dst; · subst hj3; simp [hj1, hj2]
    simp [hj1, hj2, hj3, T3, T2, T1]
   rw [hu] at hr'
   exact ⟨r', rem, by simp at hrem ⊢; omega, eM (z3 (by simp [hra]) (eS hpu (eS hld (eS hp1 hp2))) hr') (by simp; omega)⟩
def pInc {K : Type} (dst tmp : K) : jt K :=
 .seq (.load (fun r => { r with c := true }))
  (.seq (zu dst)
   (.seq (.while (fun r => r.a.isSome || r.c)
    (.seq (.push tmp (fun r => some (xor (aBit r) r.c)))
     (.seq (.load (fun r => { r with c := aBit r && r.c }))
      (zu dst))))
    (jg tmp dst)))
lemma eb_inc {K : Type} [DecidableEq K] {dst tmp : K} (hne : dst ≠ tmp)
  (xs : List Bool) (r : Reg) (S : zr K)
  (hD : S dst = xs.map some) (hT : S tmp = []) :
  ∃ r' ys, EB (pInc dst tmp) (r, S) (9 * xs.length + 16)
   (r', update S dst (ys.map some)) ∧
   bitsVal ys = bitsVal xs + 1 ∧ ys.length ≤ xs.length + 1 := by
 suffices h : ∀ (xs : List Bool) (c : Bool) (acc : List Bool) (r : Reg) (T : zr K),
   T dst = (xs.map some).tail → T tmp = acc.map some →
   r.a = (xs.map some).head? → r.c = c →
   ∃ r' zs, EB (.while (fun r : Reg => r.a.isSome || r.c)
    (.seq (.push tmp (fun r => some (xor (aBit r) r.c)))
     (.seq (.load (fun r => { r with c := aBit r && r.c }))
      (zu dst))))
    (r, T) (4 * (xs.length + 1) + 1)
    (r', update (update T dst []) tmp (zs.reverse.map some ++ acc.map some)) ∧
   bitsVal zs = bitsVal xs + c.toNat ∧ zs.length ≤ xs.length + 1 by
  let r0 : Reg := { r with c := true }
  let r1 : Reg := { r0 with a := (xs.map some).head? }
  let T1 := update S dst (xs.map some).tail
  have h0 := eLd (fun r : Reg => { r with c := true }) r S
  have h1 : EB (zu dst) (r0, S) 1 (r1, T1) := by
   simpa [r1, r0, T1, hD] using ePo dst (fun r x => { r with a := x }) r0 S
  obtain ⟨r2, zs, hr2, hzv, hzl⟩ := h xs true [] r1 T1
   (by simp [T1]) (by simp [T1, hne.symm, hT]) rfl rfl
  let T2 := update (update T1 dst []) tmp (zs.reverse.map some ++ [])
  obtain ⟨r3, hr3⟩ := jh hne.symm zs.reverse [] [] (by simp [zh]) r2 T2
   (by simp [T2]) (by simp [T2, hne])
  have hu : update (update T2 tmp []) dst (zs.reverse.reverse.map some ++ []) =
    update S dst (zs.map some) := by
   funext j
   by_cases hj1 : j = dst; · subst hj1; simp
   by_cases hj2 : j = tmp; · subst hj2; simp [hj1, hT]
   simp [hj1, hj2, T2, T1]
  rw [hu] at hr3
  exact ⟨r3, zs, eM (eS h0 (eS h1 (eS hr2 hr3))) (by simp; omega), by simpa using hzv, hzl⟩
 intro xs
 induction xs with
 | nil =>
  intro c acc r T hd ht hra hrc
  cases c with
  | false =>
   have hu : update (update T dst []) tmp ([] ++ acc.map some) = T := by
    funext j
    by_cases hj1 : j = tmp; · subst hj1; simpa using ht.symm
    by_cases hj2 : j = dst; · subst hj2; simpa [hj1] using hd.symm
    simp [hj1, hj2]
   have hu' : update (update T dst []) tmp (([] : List Bool).reverse.map some ++ acc.map some) = T := by simpa using hu
   exact ⟨r, [], by rw [hu']; exact eM (z5 (c := fun r : Reg => r.a.isSome || r.c) (v := r) (S := T) (by simp [hra, hrc])) (by simp),
    by simp [bitsVal], by simp⟩
  | true =>
   let rL : Reg := { r with c := false }
   let r1 : Reg := { rL with a := none }
   let T1 := update T tmp (some true :: acc.map some)
   let T2 := update T1 dst []
   have hpu : EB (.push tmp (fun r => some (xor (aBit r) r.c))) (r, T) 1 (r, T1) := by
    simpa [hra, hrc, aBit, T1, ht] using ePu tmp (fun r : Reg => some (xor (aBit r) r.c)) r T
   have hld : EB (.load (fun r => { r with c := aBit r && r.c })) (r, T1) 1 (rL, T1) := by
    simpa [hra, hrc, aBit, rL] using eLd (fun r : Reg => { r with c := aBit r && r.c }) r T1
   have hpo : EB (zu dst) (rL, T1) 1 (r1, T2) := by
    have : T1 dst = [] := by simpa [T1, hne] using hd
    simpa [r1, T2, this] using ePo dst _ rL T1
   have hu : update (update T dst []) tmp (([true] : List Bool).reverse.map some ++ acc.map some) = T2 := by
    funext j
    by_cases hj1 : j = dst; · subst hj1; simp [T2, hne]
    by_cases hj2 : j = tmp; · subst hj2; simp [hj1, T2, T1]
    simp [hj1, hj2, T2, T1]
   exact ⟨r1, [true], by rw [hu]; exact eM (z3 (by simp [hrc]) (eS hpu (eS hld hpo)) (z5 (by simp [r1, rL]))) (by simp),
    by simp [bitsVal], by simp⟩
 | cons x xs' ih =>
  intro c acc r T hd ht hra hrc
  let bt := xor x c
  let c' := x && c
  let rL : Reg := { r with c := c' }
  let r1 : Reg := { rL with a := (xs'.map some).head? }
  let T1 := update T tmp (some bt :: acc.map some)
  let T2 := update T1 dst (xs'.map some).tail
  have hpu : EB (.push tmp (fun r => some (xor (aBit r) r.c))) (r, T) 1 (r, T1) := by
   simpa [hra, hrc, aBit, bt, T1, ht] using ePu tmp (fun r : Reg => some (xor (aBit r) r.c)) r T
  have hld : EB (.load (fun r => { r with c := aBit r && r.c })) (r, T1) 1 (rL, T1) := by
   simpa [hra, hrc, aBit, rL, c'] using eLd (fun r : Reg => { r with c := aBit r && r.c }) r T1
  have hpo : EB (zu dst) (rL, T1) 1 (r1, T2) := by
   have : T1 dst = xs'.map some := by simpa [T1, hne] using hd
   simpa [r1, T2, this] using ePo dst _ rL T1
  obtain ⟨r', zs, hr', hzv, hzl⟩ := ih c' (bt :: acc) r1 T2
   (by simp [T2]) (by simp [T2, T1, hne.symm]) rfl rfl
  have hu : update (update T2 dst []) tmp (zs.reverse.map some ++ (bt :: acc).map some) =
    update (update T dst []) tmp ((bt :: zs).reverse.map some ++ acc.map some) := by
   funext j
   by_cases hj1 : j = tmp; · subst hj1; simp [List.reverse_cons]
   by_cases hj2 : j = dst; · subst hj2; simp [hj1]
   simp [hj1, hj2, T2, T1]
  rw [hu] at hr'
  refine ⟨r', bt :: zs, eM (z3 (by simp [hra]) (eS hpu (eS hld hpo)) hr') (by simp; omega), ?_, by simp; omega⟩
  simp only [bitsVal, hzv]
  cases x <;> cases c <;> simp [bt, c'] <;> omega
def pMul {K : Type} (a b dst rA rB tmp : K) : jt K :=
 seqs [
  z0 dst, z0 rA, z0 rB, z0 tmp,
  jg a rA,
  xu rA (seqs [
   zu rA,
   .push dst (fun _ => some false),
   .ite (fun r => aBit r)
    (.seq (xf b rB tmp) (v6 dst rB tmp))
    .nop
  ])
 ]
lemma eb_mul {K : Type} [DecidableEq K] {a b dst rA rB tmp : K}
  (h1 : a ≠ b) (h2 : a ≠ dst) (h3 : a ≠ rA) (h4 : a ≠ rB) (h5 : a ≠ tmp)
  (h6 : b ≠ dst) (h7 : b ≠ rA) (h8 : b ≠ rB) (h9 : b ≠ tmp)
  (h10 : dst ≠ rA) (h11 : dst ≠ rB) (h12 : dst ≠ tmp)
  (h13 : rA ≠ rB) (h14 : rA ≠ tmp) (h15 : rB ≠ tmp)
  (xs ys : List Bool) (r : Reg) (S : zr K)
  (hA : S a = xs.map some) (hB : S b = ys.map some)
  (hD : S dst = []) (hRA : S rA = []) (hRB : S rB = []) (hT : S tmp = []) :
  ∃ r' zs, EB (pMul a b dst rA rB tmp) (r, S) (50 * (xs.length + 1) * (xs.length + ys.length + 1))
   (r', update (update S a []) dst (zs.map some)) ∧
   bitsVal zs = bitsVal xs * bitsVal ys ∧ zs.length ≤ 2 * xs.length + ys.length := by
 suffices hloop : ∀ (cs ds : List Bool) (r : Reg) (T : zr K),
   T rA = cs.map some → T b = ys.map some → T dst = ds.map some →
   T rB = [] → T tmp = [] →
   ∃ r' zs, EB (.while (fun r : Reg => zh r.a)
    (.seq (seqs [zu rA, .push dst (fun _ => some false),
     .ite (fun r => aBit r) (.seq (xf b rB tmp) (v6 dst rB tmp)) .nop]) (z6 rA)))
    ({ r with a := (cs.map some).head? }, T) (25 * cs.length * (2 * cs.length + max ds.length ys.length + ys.length + 1) + 1)
    (r', update (update T rA []) dst (zs.map some)) ∧
   bitsVal zs = bitsVal ds * 2 ^ cs.length + bitsVal cs.reverse * bitsVal ys ∧
   zs.length ≤ max ds.length ys.length + 2 * cs.length by
  obtain ⟨rc1, hrc1⟩ := z1 dst r S
  let S1 := update S dst []
  obtain ⟨rc2, hrc2⟩ := z1 rA rc1 S1
  let S2 := update S1 rA []
  obtain ⟨rc3, hrc3⟩ := z1 rB rc2 S2
  let S3 := update S2 rB []
  obtain ⟨rc4, hrc4⟩ := z1 tmp rc3 S3
  let S4 := update S3 tmp []
  have hS4_eq : S4 = S := by
   funext j
   by_cases j1 : j = tmp; · subst j1; simp [S4, hT]
   by_cases j2 : j = rB; · subst j2; simp [S4, S3, j1, hRB]
   by_cases j3 : j = rA; · subst j3; simp [S4, S3, S2, j1, j2, hRA]
   by_cases j4 : j = dst; · subst j4; simp [S4, S3, S2, S1, j1, j2, j3, hD]
   simp [S4, S3, S2, S1, j1, j2, j3, j4]
  change EB (z0 tmp) (rc3, S3) _ (rc4, S4) at hrc4; rw [hS4_eq] at hrc4
  obtain ⟨rm, hrm⟩ := jh h3 xs [] [] (by simp [zh]) rc4 S (by simpa using hA) hRA
  let S5 := update (update S a []) rA (xs.reverse.map some)
  have hrm' : EB (jg a rA) (rc4, S) (4 * xs.length + 2) (rm, S5) := by simpa [S5] using hrm
  have hpk := ePk rA (fun r x => { r with a := x }) rm S5
  have hS5_ra : S5 rA = xs.reverse.map some := by simp [S5]
  have hpk' : EB (z6 rA) (rm, S5) 1 ({ rm with a := (xs.reverse.map some).head? }, S5) := by
   simpa [hS5_ra] using hpk
  obtain ⟨rf, zs, hrf, hzv, hzl⟩ := hloop xs.reverse [] rm S5 hS5_ra
   (by simp only [S5, update_of_ne h7, update_of_ne h1.symm, hB])
   (by simp [S5, h2.symm, h10, hD])
   (by simp [S5, h4.symm, h13.symm, hRB])
   (by simp [S5, h5.symm, h14.symm, hT])
  have hu : update (update S5 rA []) dst (zs.map some) =
    update (update S a []) dst (zs.map some) := by
   funext j
   by_cases j1 : j = dst; · subst j1; simp
   by_cases j2 : j = rA; · subst j2; simp only [update_of_ne j1, update_self, update_of_ne h3.symm, hRA]
   simp [j1, j2, S5]
  rw [hu] at hrf
  have hbound : 2 + 2 + 2 + 2 + (4 * xs.length + 2) + (1 + (25 * xs.length * (2 * xs.length + max 0 ys.length + ys.length + 1) + 1)) ≤
    50 * (xs.length + 1) * (xs.length + ys.length + 1) := by
   simp only [Nat.zero_max]
   have h1 : 25 * xs.length * (2 * xs.length + ys.length + 1) ≤ 50 * xs.length * (xs.length + ys.length + 1) := by
    have := Nat.mul_le_mul_left (25 * xs.length) (show 2 * xs.length + ys.length + 1 ≤ 2 * (xs.length + ys.length + 1) by omega)
    linarith
   nlinarith
  have hclear_b : 3 * (S dst).length + 2 + (3 * (S1 rA).length + 2) +
    (3 * (S2 rB).length + 2) + (3 * (S3 tmp).length + 2) = 8 := by
   simp [S3, S2, S1, hD, hRA, hRB, hT, h10.symm, h11.symm, h12.symm, h13.symm, h14.symm, h15.symm]
  refine ⟨rf, zs, eM (eS hrc1 (eS hrc2 (eS hrc3 (eS hrc4 (eS hrm' (eS hpk' hrf)))))) ?_,
   by simpa [bitsVal] using hzv, by simpa [add_comm] using hzl⟩
  simp only [List.length_reverse, List.length_nil, Nat.zero_max] at hbound hrf ⊢
  have : 3 * (S dst).length + 2 + (3 * (S1 rA).length + 2 + (3 * (S2 rB).length + 2 + (3 * (S3 tmp).length + 2))) = 8 := by linarith
  linarith
 intro cs
 induction cs with
 | nil =>
  intro ds r T hra hb hd hrb ht
  have hu : update (update T rA []) dst (ds.map some) = T := by
   funext j
   by_cases j1 : j = dst; · subst j1; simp [hd]
   by_cases j2 : j = rA; · subst j2; simp [j1, hra]
   simp [j1, j2]
  refine ⟨{ r with a := none }, ds, ?_, by simp [bitsVal], by simp [le_max_left]⟩
  rw [hu]
  exact eM (z5 (by simp [zh])) (by omega)
 | cons c cs' ih =>
  intro ds r T hra hb hd hrb ht
  let r1 : Reg := { r with a := some (some c) }
  let T1 := update T rA (cs'.map some)
  let T2 := update T1 dst ((false :: ds).map some)
  have hpo : EB (zu rA) (r1, T) 1 (r1, T1) := by
   simpa [hra, r1, T1] using ePo rA (fun r x => { r with a := x }) r1 T
  have hpu : EB (.push dst (fun _ => some false)) (r1, T1) 1 (r1, T2) := by
   have : T1 dst = ds.map some := by simp [T1, h10, hd]
   simpa [T2, this] using ePu dst (fun _ : Reg => some false) r1 T1
  cases c with
  | false =>
   have hite' : EB (.ite (fun r => aBit r) (.seq (xf b rB tmp) (v6 dst rB tmp)) .nop)
     (r1, T2) (1 + 0) (r1, T2) := eIF (by simp [r1, aBit]) (eNp r1 T2)
   have hpk : EB (z6 rA) (r1, T2) 1 ({ r1 with a := (cs'.map some).head? }, T2) := by
    have : T2 rA = cs'.map some := by simp [T2, T1, h10.symm]
    simpa [this] using ePk rA (fun r x => { r with a := x }) r1 T2
   obtain ⟨r', zs, hr', hzv, hzl⟩ := ih (false :: ds) r1 T2
    (by simp [T2, T1, h10.symm])
    (by simp [T2, T1, h6, h7, hb])
    (by simp [T2])
    (by simp [T2, T1, h11.symm, h13.symm, hrb])
    (by simp [T2, T1, h12.symm, h14.symm, ht])
   have hu : update (update T2 rA []) dst (zs.map some) =
     update (update T rA []) dst (zs.map some) := by
    funext j
    by_cases j1 : j = dst; · subst j1; simp
    by_cases j2 : j = rA; · subst j2; simp [j1]
    simp [j1, j2, T2, T1]
   rw [hu] at hr'
   have hval : bitsVal zs = bitsVal ds * 2 ^ (false :: cs').length + bitsVal (false :: cs').reverse * bitsVal ys := by
    rw [hzv, bitsVal, List.reverse_cons, xi, bitsVal, bitsVal]
    simp only [List.length_cons, List.length_reverse, Bool.toNat_false, pow_succ]
    ring
   refine ⟨r', zs, eM (z3 (by simp [r1, zh]) (eS (eS hpo (eS hpu hite')) hpk) hr') ?_,
    hval, by simp only [List.length_cons] at hzl ⊢; omega⟩
   simp only [List.length_cons] at hzl ⊢
   have hm : max (ds.length + 1) ys.length ≤ max ds.length ys.length + 1 := by omega
   nlinarith
  | true =>
   obtain ⟨r2, hr2⟩ := xd h8 h9 h15 ys r1 T2
    (by simp [T2, T1, h6, h7, hb])
    (by simp [T2, T1, h11.symm, h13.symm, hrb])
    (by simp [T2, T1, h12.symm, h14.symm, ht])
   let T3 := update T2 rB (ys.map some)
   obtain ⟨r3, hr3⟩ := wb h11 h12 h15 (false :: ds) ys r2 T3
    (by simp [T3, T2, h11])
    (by simp [T3])
    (by simp [T3, T2, T1, h15.symm, h12.symm, h14.symm, ht])
   let T4 := update (update T3 rB []) dst ((zn (false :: ds) ys false).map some)
   have hT4_eq : T4 = update T2 dst ((zn (false :: ds) ys false).map some) := by
    funext j
    by_cases j1 : j = dst; · subst j1; simp [T4]
    by_cases j2 : j = rB; · subst j2; simp [T4, j1, h11.symm, h13.symm, T2, T1, hrb]
    simp [T4, T3, j1, j2]
   change EB (v6 dst rB tmp) (r2, T3) _ (r3, T4) at hr3; rw [hT4_eq] at hr3
   let T4' := update T2 dst ((zn (false :: ds) ys false).map some)
   have hite : EB (.ite (fun r => aBit r) (.seq (xf b rB tmp) (v6 dst rB tmp)) .nop)
     (r1, T2) (1 + ((9 * ys.length + 4) + (9 * (max (false :: ds).length ys.length + 1) + 4 * (max (false :: ds).length ys.length + 1) + 8)))
     (r3, T4') := eIT (by simp [r1, aBit]) (eS hr2 hr3)
   have hpk : EB (z6 rA) (r3, T4') 1 ({ r3 with a := (cs'.map some).head? }, T4') := by
    have : T4' rA = cs'.map some := by simp [T4', T2, T1, h10.symm]
    simpa [this] using ePk rA (fun r x => { r with a := x }) r3 T4'
   obtain ⟨r', zs, hr', hzv, hzl⟩ := ih (zn (false :: ds) ys false) r3 T4'
    (by simp [T4', T2, T1, h10.symm])
    (by simp [T4', T2, T1, h6, h7, hb])
    (by simp [T4'])
    (by simp [T4', T2, T1, h11.symm, h13.symm, hrb])
    (by simp [T4', T2, T1, h12.symm, h14.symm, ht])
   have hu : update (update T4' rA []) dst (zs.map some) =
     update (update T rA []) dst (zs.map some) := by
    funext j
    by_cases j1 : j = dst; · subst j1; simp
    by_cases j2 : j = rA; · subst j2; simp [j1]
    simp [j1, j2, T4', T2, T1]
   rw [hu] at hr'
   have hval : bitsVal zs = bitsVal ds * 2 ^ (true :: cs').length + bitsVal (true :: cs').reverse * bitsVal ys := by
    rw [hzv, vz, bitsVal, List.reverse_cons, xi, bitsVal, bitsVal]
    simp only [List.length_cons, List.length_reverse, Bool.toNat_false, Bool.toNat_true, pow_succ]
    ring
   have hlen_add := xr (false :: ds) ys false
   simp only [List.length_cons] at hlen_add
   have hzl' : zs.length ≤ max ds.length ys.length + 2 * (true :: cs').length := by
    simp only [List.length_cons]; omega
   refine ⟨r', zs, eM (z3 (by simp [r1, zh]) (eS (eS hpo (eS hpu hite)) hpk) hr') ?_,
    hval, hzl'⟩
   simp only [List.length_cons] at hzl ⊢
   have hmx : max (ds.length + 1) ys.length ≤ ds.length + 1 + ys.length := by omega
   have hmx_a : max (zn (false :: ds) ys false).length ys.length ≤ max ds.length ys.length + 2 := by omega
   have hiter : 1 + (1 + (1 + (1 + (9 * ys.length + 4 + (9 * (max (ds.length + 1) ys.length + 1) + 4 * (max (ds.length + 1) ys.length + 1) + 8)))) + 1) ≤ 25 * (2 * (cs'.length + 1) + max ds.length ys.length + ys.length + 1) := by omega
   have hrem_b : 25 * cs'.length * (2 * cs'.length + max (zn (false :: ds) ys false).length ys.length + ys.length + 1) ≤ 25 * cs'.length * (2 * (cs'.length + 1) + max ds.length ys.length + ys.length + 1) := by nlinarith
   nlinarith
def pDivMod {K : Type} (a b q rm rA rB rC tmp : K) : jt K :=
 seqs [
  z0 q, z0 rm, z0 rA, z0 rB, z0 rC, z0 tmp,
  jg a rA,
  xu rA (seqs [
   zu rA,
   .push rm (fun r => some (aBit r)),
   xf b rB tmp,
   xf rm rC tmp,
   pCmp rC rB,
   .ite (fun r => r.cmp != 0)
    (seqs [xf b rB tmp, v5 rm rB tmp, .push q (fun _ => some true)])
    (.push q (fun _ => some false))
  ])
 ]
lemma eb_divMod {K : Type} [DecidableEq K] {a b q rm rA rB rC tmp : K}
  (hab : a ≠ b) (haq : a ≠ q) (harm : a ≠ rm) (hara : a ≠ rA) (harb : a ≠ rB) (harc : a ≠ rC) (hat : a ≠ tmp)
  (hbq : b ≠ q) (hbrm : b ≠ rm) (hbra : b ≠ rA) (hbrb : b ≠ rB) (hbrc : b ≠ rC) (hbt : b ≠ tmp)
  (hqrm : q ≠ rm) (hqra : q ≠ rA) (hqrb : q ≠ rB) (hqrc : q ≠ rC) (hqt : q ≠ tmp)
  (hrmra : rm ≠ rA) (hrmrb : rm ≠ rB) (hrmrc : rm ≠ rC) (hrmt : rm ≠ tmp)
  (hrarb : rA ≠ rB) (hrarc : rA ≠ rC) (hrat : rA ≠ tmp)
  (hrbrc : rB ≠ rC) (hrbt : rB ≠ tmp) (hrct : rC ≠ tmp)
  (xs ys : List Bool) (hbpos : 0 < bitsVal ys) (r : Reg) (S : zr K)
  (hA : S a = xs.map some) (hB : S b = ys.map some)
  (hQ : S q = []) (hRM : S rm = []) (hRA : S rA = []) (hRB : S rB = []) (hRC : S rC = []) (hT : S tmp = []) :
  ∃ r' qs rms,
    EB (pDivMod a b q rm rA rB rC tmp) (r, S) (60 * (xs.length + 1) * (xs.length + ys.length + 1))
      (r', update (update (update S a []) q (qs.map some)) rm (rms.map some)) ∧
    bitsVal qs = bitsVal xs / bitsVal ys ∧
    bitsVal rms = bitsVal xs % bitsVal ys ∧
    qs.length ≤ xs.length ∧ rms.length ≤ xs.length := by
 suffices hloop : ∀ (cs qs rms : List Bool) (r : Reg) (T : zr K),
    T rA = cs.map some → T b = ys.map some → T q = qs.map some → T rm = rms.map some →
    T rB = [] → T rC = [] → T tmp = [] →
    bitsVal rms < bitsVal ys →
    ∃ r' qs' rms',
      EB (.while (fun r : Reg => zh r.a)
       (.seq (seqs [zu rA, .push rm (fun r => some (aBit r)),
        xf b rB tmp, xf rm rC tmp, pCmp rC rB,
        .ite (fun r => r.cmp != 0)
         (seqs [xf b rB tmp, v5 rm rB tmp, .push q (fun _ => some true)])
         (.push q (fun _ => some false))]) (z6 rA)))
       ({ r with a := (cs.map some).head? }, T)
       (40 * cs.length * (cs.length + qs.length + rms.length + ys.length + 1) + 1)
       (r', update (update (update T rA []) q (qs'.map some)) rm (rms'.map some)) ∧
      bitsVal qs' * bitsVal ys + bitsVal rms' =
       bitsVal cs.reverse + 2 ^ cs.length * (bitsVal qs * bitsVal ys + bitsVal rms) ∧
      bitsVal rms' < bitsVal ys ∧
      qs'.length = qs.length + cs.length ∧
      rms'.length ≤ rms.length + cs.length by
  obtain ⟨rc1, hrc1⟩ := z1 q r S
  let S1 := update S q []
  obtain ⟨rc2, hrc2⟩ := z1 rm rc1 S1
  let S2 := update S1 rm []
  obtain ⟨rc3, hrc3⟩ := z1 rA rc2 S2
  let S3 := update S2 rA []
  obtain ⟨rc4, hrc4⟩ := z1 rB rc3 S3
  let S4 := update S3 rB []
  obtain ⟨rc5, hrc5⟩ := z1 rC rc4 S4
  let S5 := update S4 rC []
  obtain ⟨rc6, hrc6⟩ := z1 tmp rc5 S5
  let S6 := update S5 tmp []
  have hS6 : S6 = S := by
    funext j
    by_cases j1 : j = tmp; · subst j1; simp [S6, hT]
    by_cases j2 : j = rC; · subst j2; simp [S6, S5, j1, hRC]
    by_cases j3 : j = rB; · subst j3; simp [S6, S5, S4, j1, j2, hRB]
    by_cases j4 : j = rA; · subst j4; simp [S6, S5, S4, S3, j1, j2, j3, hRA]
    by_cases j5 : j = rm; · subst j5; simp [S6, S5, S4, S3, S2, j1, j2, j3, j4, hRM]
    by_cases j6 : j = q; · subst j6; simp [S6, S5, S4, S3, S2, S1, j1, j2, j3, j4, j5, hQ]
    simp [S6, S5, S4, S3, S2, S1, j1, j2, j3, j4, j5, j6]
  change EB (z0 tmp) (rc5, S5) _ (rc6, S6) at hrc6; rw [hS6] at hrc6
  obtain ⟨rm0, hrm0⟩ := jh hara xs [] [] (by simp [zh]) rc6 S (by simpa using hA) hRA
  let S7 := update (update S a []) rA (xs.reverse.map some)
  have hrm0' : EB (jg a rA) (rc6, S) (4 * xs.length + 2) (rm0, S7) := by simpa [S7] using hrm0
  have hpk := ePk rA (fun r x => { r with a := x }) rm0 S7
  have hS7_ra : S7 rA = xs.reverse.map some := by simp [S7]
  have hpk' : EB (z6 rA) (rm0, S7) 1 ({ rm0 with a := (xs.reverse.map some).head? }, S7) := by
    simpa [hS7_ra] using hpk
  obtain ⟨rf, qs, rms, hrf, hdiv, hlt, hql, hrml⟩ := hloop xs.reverse [] [] rm0 S7 hS7_ra
    (by simp only [S7, update_of_ne hbra, update_of_ne hab.symm, hB])
    (by simp [S7, haq.symm, hqra, hQ])
    (by simp [S7, harm.symm, hrmra, hRM])
    (by simp [S7, harb.symm, hrarb.symm, hRB])
    (by simp [S7, harc.symm, hrarc.symm, hRC])
    (by simp [S7, hat.symm, hrat.symm, hT])
    (by simpa [bitsVal] using hbpos)
  have hu : update (update (update S7 rA []) q (qs.map some)) rm (rms.map some) =
      update (update (update S a []) q (qs.map some)) rm (rms.map some) := by
    funext j
    by_cases j1 : j = rm; · subst j1; simp
    by_cases j2 : j = q; · subst j2; simp only [update_of_ne j1, update_self]
    by_cases j3 : j = rA; · subst j3; simp [S7, j1, j2, hara.symm, hRA]
    simp [j1, j2, j3, S7]
  rw [hu] at hrf
  have heq_xs : bitsVal xs = bitsVal ys * bitsVal qs + bitsVal rms := by
    simp only [List.reverse_reverse, bitsVal, zero_mul, zero_add, mul_zero, add_zero] at hdiv
    linarith
  have hqeq : bitsVal qs = bitsVal xs / bitsVal ys := by
    rw [heq_xs, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hlt, add_zero]
  have hreq : bitsVal rms = bitsVal xs % bitsVal ys := by
    rw [heq_xs, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hclear_b : 3 * (S q).length + 2 + (3 * (S1 rm).length + 2) + (3 * (S2 rA).length + 2) +
      (3 * (S3 rB).length + 2) + (3 * (S4 rC).length + 2) + (3 * (S5 tmp).length + 2) = 12 := by
    simp [S5, S4, S3, S2, S1, hQ, hRM, hRA, hRB, hRC, hT,
      hqrm.symm, hqra.symm, hqrb.symm, hqrc.symm, hqt.symm,
      hrmra.symm, hrmrb.symm, hrmrc.symm, hrmt.symm,
      hrarb.symm, hrarc.symm, hrat.symm, hrbrc.symm, hrbt.symm, hrct.symm]
  refine ⟨rf, qs, rms, eM (eS hrc1 (eS hrc2 (eS hrc3 (eS hrc4 (eS hrc5 (eS hrc6 (eS hrm0' (eS hpk' hrf)))))))) ?_,
    hqeq, hreq, by simpa using hql.le, by simpa using hrml⟩
  simp only [List.length_reverse, List.length_nil] at hrf ⊢
  have hcb' : 3 * (S q).length + 2 + (3 * (S1 rm).length + 2 + (3 * (S2 rA).length + 2 + (3 * (S3 rB).length + 2 + (3 * (S4 rC).length + 2 + (3 * (S5 tmp).length + 2))))) = 12 := by linarith
  have h1 : 40 * xs.length * (xs.length + ys.length + 1) ≤ 40 * (xs.length + 1) * (xs.length + ys.length + 1) := by nlinarith
  have h2 : 4 * xs.length + 16 ≤ 20 * (xs.length + 1) * (xs.length + ys.length + 1) := by nlinarith
  linarith
 intro cs
 induction cs with
 | nil =>
  intro qs rms r T hra hb hq hrm hrb hrc ht hlt
  have hu : update (update (update T rA []) q (qs.map some)) rm (rms.map some) = T := by
    funext j
    by_cases j1 : j = rm; · subst j1; simp [hrm]
    by_cases j2 : j = q; · subst j2; simp [j1, hq]
    by_cases j3 : j = rA; · subst j3; simp [j1, j2, hra]
    simp [j1, j2, j3]
  refine ⟨{ r with a := none }, qs, rms, ?_, by simp [bitsVal], hlt, by simp, by simp⟩
  rw [hu]
  exact eM (z5 (by simp [zh])) (by omega)
 | cons c cs' ih =>
  intro qs rms r T hra hb hq hrm hrb hrc ht hlt
  let r1 : Reg := { r with a := some (some c) }
  let T1 := update T rA (cs'.map some)
  let T2 := update T1 rm ((c :: rms).map some)
  have hpo : EB (zu rA) (r1, T) 1 (r1, T1) := by
    simpa [hra, r1, T1] using ePo rA (fun r x => { r with a := x }) r1 T
  have hpu : EB (.push rm (fun r => some (aBit r))) (r1, T1) 1 (r1, T2) := by
    have : T1 rm = rms.map some := by simp [T1, hrmra, hrm]
    simpa [r1, aBit, T2, this] using ePu rm (fun r : Reg => some (aBit r)) r1 T1
  obtain ⟨r2, hr2⟩ := xd hbrb hbt hrbt ys r1 T2
    (by simp [T2, T1, hbrm, hbra, hb])
    (by simp [T2, T1, hrmrb.symm, hrarb.symm, hrb])
    (by simp [T2, T1, hrmt.symm, hrat.symm, ht])
  let T3 := update T2 rB (ys.map some)
  obtain ⟨r3, hr3⟩ := xd hrmrc hrmt hrct (c :: rms) r2 T3
    (by simp [T3, T2, hrmrb])
    (by simp [T3, T2, T1, hrbrc.symm, hrmrc.symm, hrarc.symm, hrc])
    (by simp [T3, T2, T1, hrbt.symm, hrmt.symm, hrat.symm, ht])
  let T4 := update T3 rC ((c :: rms).map some)
  obtain ⟨r4, hr4, hcmp⟩ := eb_cmp hrbrc.symm (c :: rms) ys r3 T4
    (by simp [T4])
    (by simp [T4, T3, hrbrc])
  let T5 := update (update T4 rC []) rB []
  have hT5_eq : T5 = T2 := by
    funext j
    by_cases j1 : j = rB; · subst j1; simp [T5, T2, T1, hrmrb.symm, hrarb.symm, hrb]
    by_cases j2 : j = rC; · subst j2; simp [T5, j1, T2, T1, hrmrc.symm, hrarc.symm, hrc]
    simp [T5, T4, T3, j1, j2]
  change EB (pCmp rC rB) (r3, T4) _ (r4, T5) at hr4; rw [hT5_eq] at hr4
  by_cases hge : bitsVal ys ≤ bitsVal (c :: rms)
  · have hcond : (r4.cmp != 0) = true := by
      rw [hcmp, z7]; split_ifs <;> simp at * <;> omega
    obtain ⟨r5, hr5⟩ := xd hbrb hbt hrbt ys r4 T2
      (by simp [T2, T1, hbrm, hbra, hb])
      (by simp [T2, T1, hrmrb.symm, hrarb.symm, hrb])
      (by simp [T2, T1, hrmt.symm, hrat.symm, ht])
    let T6 := update T2 rB (ys.map some)
    obtain ⟨r6, hr6⟩ := wa hrmrb hrmt hrbt (c :: rms) ys hge r5 T6
      (by simp [T6, T2, hrmrb])
      (by simp [T6])
      (by simp [T6, T2, T1, hrbt.symm, hrmt.symm, hrat.symm, ht])
    let T7 := update (update T6 rB []) rm ((zv (c :: rms) ys false).map some)
    have hT7_eq : T7 = update T2 rm ((zv (c :: rms) ys false).map some) := by
      funext j
      by_cases j1 : j = rm; · subst j1; simp [T7]
      by_cases j2 : j = rB; · subst j2; simp [T7, j1, T2, T1, hrmrb.symm, hrarb.symm, hrb]
      simp [T7, T6, j1, j2]
    change EB (v5 rm rB tmp) (r5, T6) _ (r6, T7) at hr6; rw [hT7_eq] at hr6
    let T7' := update T2 rm ((zv (c :: rms) ys false).map some)
    let T8 := update T7' q ((true :: qs).map some)
    have hpuq : EB (.push q (fun _ => some true)) (r6, T7') 1 (r6, T8) := by
      have : T7' q = qs.map some := by simp [T7', T2, T1, hqrm, hqra, hq]
      simpa [T8, this] using ePu q (fun _ : Reg => some true) r6 T7'
    have hpk : EB (z6 rA) (r6, T8) 1 ({ r6 with a := (cs'.map some).head? }, T8) := by
      have : T8 rA = cs'.map some := by simp [T8, T7', T2, T1, hqra.symm, hrmra.symm]
      simpa [this] using ePk rA (fun r x => { r with a := x }) r6 T8
    have hsub_val : bitsVal (zv (c :: rms) ys false) = bitsVal (c :: rms) - bitsVal ys := by
      simpa using vy (c :: rms) ys false (by simpa using hge)
    have hrm_lt : bitsVal (zv (c :: rms) ys false) < bitsVal ys := by
      rw [hsub_val, bitsVal]; cases c <;> simp <;> omega
    obtain ⟨r', qs', rms', hr', hdiv, hlt', hql, hrml⟩ := ih (true :: qs) (zv (c :: rms) ys false) r6 T8
      (by simp [T8, T7', T2, T1, hqra.symm, hrmra.symm])
      (by simp [T8, T7', T2, T1, hbq, hbrm, hbra, hb])
      (by simp [T8])
      (by simp [T8, T7', hqrm.symm])
      (by simp [T8, T7', T2, T1, hqrb.symm, hrmrb.symm, hrarb.symm, hrb])
      (by simp [T8, T7', T2, T1, hqrc.symm, hrmrc.symm, hrarc.symm, hrc])
      (by simp [T8, T7', T2, T1, hqt.symm, hrmt.symm, hrat.symm, ht])
      hrm_lt
    have hu : update (update (update T8 rA []) q (qs'.map some)) rm (rms'.map some) =
       update (update (update T rA []) q (qs'.map some)) rm (rms'.map some) := by
      funext j
      by_cases j1 : j = rm; · subst j1; simp
      by_cases j2 : j = q; · subst j2; simp only [update_of_ne j1, update_self]
      by_cases j3 : j = rA; · subst j3; simp [j1, j2]
      simp [j1, j2, j3, T8, T7', T2, T1]
    rw [hu] at hr'
    have hite : EB (.ite (fun r => r.cmp != 0) (seqs [xf b rB tmp, v5 rm rB tmp, .push q (fun _ => some true)]) (.push q (fun _ => some false))) (r4, T2) _ (r6, T8) := eIT hcond (eS hr5 (eS hr6 hpuq))
    have hsub_len := xq (c :: rms) ys false
    refine ⟨r', qs', rms', eM (z3 (by simp [r1, zh])
      (eS (eS hpo (eS hpu (eS hr2 (eS hr3 (eS hr4 hite))))) hpk) hr') ?_, ?_, hlt',
      by simp [hql]; omega, by simp only [hsub_len, List.length_cons] at hrml ⊢; omega⟩
    · simp only [hsub_len, List.length_cons] at hr' ⊢; nlinarith
    · rw [hdiv, hsub_val, bitsVal, bitsVal, List.reverse_cons, xi, bitsVal, bitsVal]
      simp only [List.length_cons, List.length_reverse, Bool.toNat_true, pow_succ]
      have : bitsVal ys ≤ c.toNat + 2 * bitsVal rms := by simpa [bitsVal] using hge
      have hstep : (1 + 2 * bitsVal qs) * bitsVal ys + (c.toNat + 2 * bitsVal rms - bitsVal ys) =
        c.toNat + 2 * (bitsVal qs * bitsVal ys + bitsVal rms) := by
       calc (1 + 2 * bitsVal qs) * bitsVal ys + (c.toNat + 2 * bitsVal rms - bitsVal ys)
         = 2 * bitsVal qs * bitsVal ys + (bitsVal ys + (c.toNat + 2 * bitsVal rms - bitsVal ys)) := by ring
        _ = 2 * bitsVal qs * bitsVal ys + (c.toNat + 2 * bitsVal rms) := by rw [Nat.add_sub_cancel' this]
        _ = c.toNat + 2 * (bitsVal qs * bitsVal ys + bitsVal rms) := by ring
      linarith [congrArg (2 ^ cs'.length * ·) hstep]
  · have hcond : (r4.cmp != 0) = false := by
      rw [hcmp, z7]; split_ifs <;> simp at * <;> omega
    let T8 := update T2 q ((false :: qs).map some)
    have hpuq : EB (.push q (fun _ => some false)) (r4, T2) 1 (r4, T8) := by
      have : T2 q = qs.map some := by simp [T2, T1, hqrm, hqra, hq]
      simpa [T8, this] using ePu q (fun _ : Reg => some false) r4 T2
    have hpk : EB (z6 rA) (r4, T8) 1 ({ r4 with a := (cs'.map some).head? }, T8) := by
      have : T8 rA = cs'.map some := by simp [T8, T2, T1, hqra.symm, hrmra.symm]
      simpa [this] using ePk rA (fun r x => { r with a := x }) r4 T8
    obtain ⟨r', qs', rms', hr', hdiv, hlt', hql, hrml⟩ := ih (false :: qs) (c :: rms) r4 T8
      (by simp [T8, T2, T1, hqra.symm, hrmra.symm])
      (by simp [T8, T2, T1, hbq, hbrm, hbra, hb])
      (by simp [T8])
      (by simp [T8, T2, hqrm.symm])
      (by simp [T8, T2, T1, hqrb.symm, hrmrb.symm, hrarb.symm, hrb])
      (by simp [T8, T2, T1, hqrc.symm, hrmrc.symm, hrarc.symm, hrc])
      (by simp [T8, T2, T1, hqt.symm, hrmt.symm, hrat.symm, ht])
      (by omega)
    have hu : update (update (update T8 rA []) q (qs'.map some)) rm (rms'.map some) =
       update (update (update T rA []) q (qs'.map some)) rm (rms'.map some) := by
      funext j
      by_cases j1 : j = rm; · subst j1; simp
      by_cases j2 : j = q; · subst j2; simp only [update_of_ne j1, update_self]
      by_cases j3 : j = rA; · subst j3; simp [j1, j2]
      simp [j1, j2, j3, T8, T2, T1]
    rw [hu] at hr'
    have hite : EB (.ite (fun r => r.cmp != 0) (seqs [xf b rB tmp, v5 rm rB tmp, .push q (fun _ => some true)]) (.push q (fun _ => some false))) (r4, T2) _ (r4, T8) := eIF hcond (by simpa [T8] using hpuq)
    refine ⟨r', qs', rms', eM (z3 (by simp [r1, zh])
      (eS (eS hpo (eS hpu (eS hr2 (eS hr3 (eS hr4 hite))))) hpk) hr') ?_, ?_, hlt',
      by simp [hql]; omega, by simp only [List.length_cons] at hrml ⊢; omega⟩
    · simp only [List.length_cons] at hr' ⊢; nlinarith
    · rw [hdiv, bitsVal, bitsVal, List.reverse_cons, xi, bitsVal, bitsVal]
      simp only [List.length_cons, List.length_reverse, Bool.toNat_false, pow_succ]
      ring
def wl {K : Type} (src lst tmp : K) : jt K :=
 seqs [
  jg src tmp,
  xu tmp (seqs [
   zu tmp,
   .push src (fun r => some (aBit r)),
   .push lst (fun r => some (aBit r))
  ]),
  .push lst (fun _ => none)
 ]
lemma eb_pushList {K : Type} [DecidableEq K] {src lst tmp : K}
  (hsl : src ≠ lst) (hst : src ≠ tmp) (hlt : lst ≠ tmp)
  (bs : List Bool) (ls : List (Option Bool)) (r : Reg) (S : zr K)
  (hS : S src = bs.map some) (hL : S lst = ls) (hT : S tmp = []) :
  ∃ r', EB (wl src lst tmp) (r, S) (9 * bs.length + 5)
   (r', update S lst (none :: bs.map some ++ ls)) := by
 obtain ⟨r1, hr1⟩ := jh hst bs [] [] (by simp [zh]) r S (by simpa using hS) hT
 let S1 := update (update S src []) tmp (bs.reverse.map some)
 have hr1' : EB (jg src tmp) (r, S) (4 * bs.length + 2) (r1, S1) := by simpa [S1] using hr1
 suffices h2 : ∀ (cs : List Bool) (sa la : List (Option Bool)) (r : Reg) (T : zr K),
   T tmp = cs.map some → T src = sa → T lst = la →
   ∃ r', EB (.while (fun r : Reg => zh r.a)
     (.seq (.seq (zu tmp) (.seq (.push src (fun r => some (aBit r)))
      (.push lst (fun r => some (aBit r))))) (z6 tmp)))
    ({ r with a := (cs.map some).head? }, T) (5 * cs.length + 1)
    (r', update (update (update T tmp []) src (cs.reverse.map some ++ sa))
     lst (cs.reverse.map some ++ la)) by
  have hpk := ePk tmp (fun r x => { r with a := x }) r1 S1
  have hT1 : S1 tmp = bs.reverse.map some := by simp [S1]
  obtain ⟨r2, hr2⟩ := h2 bs.reverse [] ls r1 S1 hT1
   (by simp [S1, hst]) (by simp [S1, hsl.symm, hlt, hL])
  let S2 := update (update (update S1 tmp []) src (bs.reverse.reverse.map some ++ []))
   lst (bs.reverse.reverse.map some ++ ls)
  have hS2 : S2 = update S lst (bs.map some ++ ls) := by
   funext j
   by_cases j1 : j = lst; · subst j1; simp [S2]
   by_cases j2 : j = src; · subst j2; simp [S2, j1, hS]
   by_cases j3 : j = tmp; · subst j3; simp [S2, j1, j2, hT]
   simp [S2, j1, j2, j3, S1]
  change EB _ _ _ (r2, S2) at hr2; rw [hS2] at hr2
  have hpu := ePu lst (fun _ : Reg => none) r2 (update S lst (bs.map some ++ ls))
  have hpk' : EB (z6 tmp) (r1, S1) 1 ({ r1 with a := (bs.reverse.map some).head? }, S1) := by
   simpa [hT1] using hpk
  have hu : update (update S lst (bs.map some ++ ls)) lst
    (none :: (bs.map some ++ ls)) = update S lst (none :: bs.map some ++ ls) := by
   funext j; by_cases j1 : j = lst <;> simp [j1]
  have hpu' : EB (.push lst (fun _ : Reg => none)) (r2, update S lst (bs.map some ++ ls)) 1 (r2, update S lst (none :: bs.map some ++ ls)) := by
   simpa [hu] using hpu
  exact ⟨r2, eM (eS hr1' (eS (eS hpk' hr2) hpu')) (by simp [List.length_reverse]; omega)⟩
 intro cs
 induction cs with
 | nil =>
  intro sa la r T ht hs hl
  have hu : update (update (update T tmp []) src ([] ++ sa)) lst ([] ++ la) = T := by
   funext j
   by_cases j1 : j = lst; · subst j1; simp [hl]
   by_cases j2 : j = src; · subst j2; simp [j1, hs]
   by_cases j3 : j = tmp; · subst j3; simp [j1, j2, ht]
   simp [j1, j2, j3]
  have h0 := z5 (c := fun r : Reg => zh r.a)
   (body := (.seq (.seq (zu tmp) (.seq (.push src (fun r => some (aBit r)))
    (.push lst (fun r => some (aBit r))))) (z6 tmp)))
   (v := { r with a := none }) (S := T) (by rfl)
  have hu' : update (update (update T tmp []) src (([] : List Bool).reverse.map some ++ sa))
    lst (([] : List Bool).reverse.map some ++ la) = T := by simpa using hu
  exact ⟨{ r with a := none }, by simpa only [List.map_nil, List.head?_nil, List.length_nil, mul_zero, zero_add, hu'] using h0⟩
 | cons c cs' ih =>
  intro sa la r T ht hs hl
  let r1 : Reg := { r with a := some (some c) }
  let T1 := update T tmp (cs'.map some)
  let T2 := update T1 src (some c :: sa)
  let T3 := update T2 lst (some c :: la)
  have hpo : EB (zu tmp) (r1, T) 1 (r1, T1) := by
   simpa [ht, r1, T1] using ePo tmp (fun r x => { r with a := x }) r1 T
  have hp1 : EB (.push src (fun r => some (aBit r))) (r1, T1) 1 (r1, T2) := by
   simpa [r1, aBit, T2, T1, hst, hs] using ePu src (fun r : Reg => some (aBit r)) r1 T1
  have hp2 : EB (.push lst (fun r => some (aBit r))) (r1, T2) 1 (r1, T3) := by
   simpa [r1, aBit, T3, T2, T1, hsl.symm, hlt, hl] using ePu lst (fun r : Reg => some (aBit r)) r1 T2
  have hpk : EB (z6 tmp) (r1, T3) 1 ({ r1 with a := (cs'.map some).head? }, T3) := by
   have : T3 tmp = cs'.map some := by simp [T3, T2, T1, hlt.symm, hst.symm]
   simpa [this] using ePk tmp (fun r x => { r with a := x }) r1 T3
  obtain ⟨r', hr'⟩ := ih (some c :: sa) (some c :: la) r1 T3
   (by simp [T3, T2, T1, hlt.symm, hst.symm])
   (by simp [T3, T2, hsl])
   (by simp [T3])
  have hu : update (update (update T3 tmp []) src (cs'.reverse.map some ++ some c :: sa))
    lst (cs'.reverse.map some ++ some c :: la) =
    update (update (update T tmp []) src ((c :: cs').reverse.map some ++ sa))
    lst ((c :: cs').reverse.map some ++ la) := by
   funext j
   by_cases j1 : j = lst; · subst j1; simp [List.reverse_cons]
   by_cases j2 : j = src; · subst j2; simp [j1, List.reverse_cons]
   by_cases j3 : j = tmp; · subst j3; simp [j1, j2]
   simp [j1, j2, j3, T3, T2, T1]
  rw [hu] at hr'
  exact ⟨r', eM (z3 (by simp [zh]) (eS (eS hpo (eS hp1 hp2)) hpk) hr') (by simp; omega)⟩
def pPopList {K : Type} (lst dst tmp : K) : jt K :=
 seqs [
  z0 dst,
  zu lst,
  xu lst (.seq (zu lst) (.push tmp (fun r => some (aBit r)))),
  jg tmp dst
 ]
lemma eb_popList {K : Type} [DecidableEq K] {lst dst tmp : K}
  (hld : lst ≠ dst) (hlt : lst ≠ tmp) (hdt : dst ≠ tmp)
  (bs : List Bool) (rest : List (Option Bool))
  (hrest : zh rest.head? = false)
  (r : Reg) (S : zr K)
  (hL : S lst = none :: bs.map some ++ rest) (hD : S dst = []) (hT : S tmp = []) :
  ∃ r', EB (pPopList lst dst tmp) (r, S) (8 * bs.length + 7)
   (r', update (update S lst rest) dst (bs.map some)) := by
 obtain ⟨r0, hr0⟩ := z1 dst r S
 have hS0 : update S dst [] = S := by funext j; by_cases j1 : j = dst <;> simp [j1, hD]
 rw [hS0] at hr0
 let r1 : Reg := { r0 with a := some none }
 let S1 := update S lst (bs.map some ++ rest)
 have hpo : EB (zu lst) (r0, S) 1 (r1, S1) := by
  simpa [r1, S1, hL] using ePo lst (fun r x => { r with a := x }) r0 S
 obtain ⟨r2, hr2⟩ := jh hlt bs rest [] hrest r1 S1
  (by simp [S1]) (by simp [S1, hlt.symm, hT])
 let S2 := update (update S1 lst rest) tmp (bs.reverse.map some ++ [])
 obtain ⟨r3, hr3⟩ := jh hdt.symm bs.reverse [] [] (by simp [zh]) r2 S2
  (by simp only [S2, update_self]) (by simp only [S2, S1, update_of_ne hdt, update_of_ne hld.symm, hD])
 have hu : update (update S2 tmp []) dst (bs.reverse.reverse.map some ++ []) =
   update (update S lst rest) dst (bs.map some) := by
  funext j
  by_cases j1 : j = dst; · subst j1; simp
  by_cases j2 : j = lst; · subst j2; simp [S2, j1, hlt]
  by_cases j3 : j = tmp; · subst j3; simp [j1, j2, hT]
  simp [j1, j2, j3, S2, S1]
 rw [hu] at hr3
 exact ⟨r3, eM (eS hr0 (eS hpo (eS hr2 hr3))) (by simp [hD, List.length_reverse]; omega)⟩
inductive CK (W : Type) where
 | inp
 | out
 | wk (w : W)
 deriving DecidableEq
instance {W : Type} [Fintype W] : Fintype (CK W) :=
 Fintype.ofEquiv (Unit ⊕ Unit ⊕ W)
  { toFun := fun | .inl () => .inp | .inr (.inl ()) => .out | .inr (.inr w) => .wk w
    invFun := fun | .inp => .inl () | .out => .inr (.inl ()) | .wk w => .inr (.inr w)
    left_inv := by rintro (_ | _ | w) <;> rfl
    right_inv := by rintro (_ | _ | w) <;> rfl }
abbrev CΓ {W : Type} : CK W → Type
 | .inp => Bool
 | .out => Bool
 | .wk _ => Option Bool
abbrev CProg (W : Type) := Prog (CK W) CΓ Reg
abbrev CState (W : Type) := ∀ k : CK W, List (CΓ k)
def z2 {W : Type} (inp out : List Bool) (S : zr W) : CState W
 | .inp => inp
 | .out => out
 | .wk w => S w
@[simp] lemma combineState_inp {W : Type} (inp out : List Bool) (S : zr W) :
 z2 inp out S .inp = inp := rfl
@[simp] lemma combineState_out {W : Type} (inp out : List Bool) (S : zr W) :
 z2 inp out S .out = out := rfl
@[simp] lemma combineState_wk {W : Type} (inp out : List Bool) (S : zr W) (w : W) :
 z2 inp out S (.wk w) = S w := rfl
lemma x8 {W : Type} [DecidableEq W]
  (inp out : List Bool) (S : zr W) (w : W) (v : List (Option Bool)) :
  update (z2 inp out S) (.wk w) v =
    z2 inp out (update S w v) := by
 funext k; cases k with
 | inp => rfl
 | out => rfl
 | wk w' =>
  by_cases h : w' = w
  · subst h; simp
  · simp [update_of_ne h, update_of_ne (show CK.wk w' ≠ CK.wk w from fun he => h (CK.wk.inj he))]
def zf {W : Type} : jt W → CProg W
 | .nop => .nop
 | .seq p q => .seq (zf p) (zf q)
 | .push w f => .push (.wk w) f
 | .pop w f => .pop (.wk w) f
 | .peek w f => .peek (.wk w) f
 | .load f => .load f
 | .ite c p q => .ite c (zf p) (zf q)
 | .while c b => .while c (zf b)
lemma lift_exec {W : Type} [DecidableEq W] {p : jt W} {s₁ s₂ : Reg × zr W} {t : ℕ}
  (hex : Exec p s₁ t s₂) :
  ∀ (inp out : List Bool),
   Exec (zf p) (s₁.1, z2 inp out s₁.2) t (s₂.1, z2 inp out s₂.2) := by
 induction hex with
 | nop v S => intro inp out; exact .nop v _
 | push w f v S =>
  intro inp out
  simpa [zf, x8] using Exec.push (.wk w) f v (z2 inp out S)
 | pop w f v S =>
  intro inp out
  simpa [zf, x8] using Exec.pop (.wk w) f v (z2 inp out S)
 | peek w f v S =>
  intro inp out
  simpa [zf] using Exec.peek (.wk w) f v (z2 inp out S)
 | load f v S =>
  intro inp out
  exact .load f v _
 | seq _ _ ih1 ih2 =>
  intro inp out
  exact .seq (ih1 inp out) (ih2 inp out)
 | ite_true hc _ ih =>
  intro inp out
  exact .ite_true hc (ih inp out)
 | ite_false hc _ ih =>
  intro inp out
  exact .ite_false hc (ih inp out)
 | while_false hc =>
  intro inp out
  exact .while_false hc
 | while_true hc _ _ ih1 ih2 =>
  intro inp out
  exact .while_true hc (ih1 inp out) (ih2 inp out)
lemma jd {W : Type} [DecidableEq W] {p : jt W} {s₁ s₂ : Reg × zr W} {B : ℕ}
  (h : EB p s₁ B s₂) (inp out : List Bool) :
  EB (zf p) (s₁.1, z2 inp out s₁.2) B (s₂.1, z2 inp out s₂.2) :=
 let ⟨t, ht, hex⟩ := h; ⟨t, ht, lift_exec hex inp out⟩
end OMA.TM2Build
namespace OMA.P_mo_415994_R1_H2_R1_H2
open OMA.R_mo_415994_R1_H2_R1 OMA.TM2Build
section Cover
theorem cover_residues (p L : ℕ) (hp : p.Prime) (hp₁₂ : p % 12 = 5)
   (hL : p = 3 * L + 2) (r : ZMod p) :
   (∃ j : ℕ, 2 * j ≤ p ∧ ((j * (p - j) : ℕ) : ZMod p) = r) ∨
   (∃ j : ℕ, j ≤ L ∧ ((j * (p - 3 * j) : ℕ) : ZMod p) = r) ∨
   (∃ j : ℕ, j ≤ L ∧ ((3 * j * (L - j) + 2 * L + 1 : ℕ) : ZMod p) = r) := by
 let : Fact p.Prime := ⟨hp⟩
 have hp₄ : p % 4 = 1 := by omega
 have hp₃ : p % 3 = 2 := by omega
 have pcast : (p : ZMod 3) = 2 := by
   rw [← ZMod.natCast_mod p 3, hp₃]; norm_num
 have h3 : ¬ IsSquare (3 : ZMod p) := by
   intro H
   have K : IsSquare (p : ZMod 3) :=
     (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hp₄ (by decide)).mp
       (by simpa using H)
   rw [pcast] at K
   obtain ⟨v, hv⟩ := K
   fin_cases v <;> revert hv <;> decide
 have nz3 : (3 : ZMod p) ≠ 0 := fun H => h3 (H ▸ IsSquare.zero)
 have Lcast : 3 * (L : ZMod p) + 2 = 0 := by
   calc
     _ = ((3 * L + 2 : ℕ) : ZMod p) := by push_cast; ring
     _ = (p : ZMod p) := congrArg (fun a : ℕ => (a : ZMod p)) hL.symm
     _ = 0 := ZMod.natCast_self _
 by_cases sq : IsSquare (-r)
 · obtain ⟨v, hv⟩ := sq
   have vt := ZMod.natCast_zmod_val v
   have vp := ZMod.val_lt v
   left
   by_cases small : 2 * v.val ≤ p
   · refine ⟨v.val, small, ?_⟩
     have sub : v.val ≤ p := vp.le
     rw [Nat.cast_mul, Nat.cast_sub sub, ZMod.natCast_self, vt]
     linear_combination hv
   · let j := p - v.val
     have js : 2 * j ≤ p := by dsimp only [j]; omega
     have jp : j ≤ p := by omega
     have jz : (j : ZMod p) = -v := by
       dsimp only [j]; rw [Nat.cast_sub vp.le, ZMod.natCast_self, vt]; ring
     refine ⟨j, js, ?_⟩
     rw [Nat.cast_mul, Nat.cast_sub jp, ZMod.natCast_self, jz]
     linear_combination hv
 · have rn : -r ≠ 0 := fun h => sq (h ▸ IsSquare.zero)
   have char3 := quadraticChar_neg_one_iff_not_isSquare.mpr h3
   have charr := quadraticChar_neg_one_iff_not_isSquare.mpr sq
   have both : IsSquare ((3 : ZMod p) * (-r)) := by
     apply (quadraticChar_one_iff_isSquare (mul_ne_zero nz3 rn)).mp
     rw [map_mul, char3, charr]; norm_num
   obtain ⟨t, ht⟩ := both
   have rep : ∃ j : ℕ, j ≤ L ∧
       (t ^ 2 = (3 * (j : ZMod p)) ^ 2 ∨ t ^ 2 = (3 * (j : ZMod p) + 1) ^ 2) := by
     have zt := ZMod.natCast_zmod_val t
     have tp := ZMod.val_lt t
     rcases (show t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 by omega) with h₀ | h₁ | h₂
     · let j := t.val / 3
       have ha : 3 * j = t.val := by dsimp only [j]; omega
       have hz : 3 * (j : ZMod p) = t := by
        exact_mod_cast (congrArg (fun k : ℕ => (k : ZMod p)) ha).trans zt
       exact ⟨j, by omega, Or.inl (by rw [hz])⟩
     · let j := t.val / 3
       have ha : 3 * j + 1 = t.val := by dsimp only [j]; omega
       have hz : 3 * (j : ZMod p) + 1 = t := by
        exact_mod_cast (congrArg (fun k : ℕ => (k : ZMod p)) ha).trans zt
       exact ⟨j, by omega, Or.inr (by rw [hz])⟩
     · let j := (p - t.val) / 3
       have ha : 3 * j + t.val = p := by dsimp only [j]; omega
       have hz : 3 * (j : ZMod p) + t = 0 := by
        have := congrArg (fun k : ℕ => (k : ZMod p)) ha
        simpa [zt] using this
       refine ⟨j, by omega, Or.inl ?_⟩
       have hneg : 3 * (j : ZMod p) = -t := eq_neg_of_add_eq_zero_left hz
       rw [hneg]; ring
   obtain ⟨j, hj, he | he⟩ := rep
   · right; left
     refine ⟨j, hj, ?_⟩
     rw [Nat.cast_mul, Nat.cast_sub (show 3 * j ≤ p by omega)]
     push_cast
     rw [ZMod.natCast_self]
     apply mul_left_cancel₀ nz3
     linear_combination ht + he
   · right; right
     refine ⟨j, hj, ?_⟩
     rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj]
     push_cast
     apply mul_left_cancel₀ nz3
     linear_combination ht + he + (3 * (j : ZMod p) + 2) * Lcast
def fVal (p m j : ℕ) : ℕ :=
 if m = 0 then j * (p - j)
 else if m = 1 then j * (p - 3 * j)
 else 3 * j * (p / 3 - j) + 2 * (p / 3) + 1
theorem yb {p m j : ℕ} (hp : p % 12 = 5)
   (hbound : if m = 0 then 2 * j ≤ p else j ≤ p / 3) : fVal p m j ≤ p ^ 2 := by
 have hL : p = 3 * (p / 3) + 2 := by omega
 unfold fVal
 split_ifs with h0 h1
 · rw [if_pos h0] at hbound
   rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
 · rw [if_neg h0] at hbound
   rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
 · rw [if_neg h0] at hbound
   calc
    3 * j * (p / 3 - j) + 2 * (p / 3) + 1
     ≤ 3 * (p / 3) * (p / 3) + 2 * (p / 3) + 1 := by gcongr; exact Nat.sub_le _ _
    _ ≤ (3 * (p / 3) + 2) ^ 2 := by nlinarith [Nat.zero_le (p / 3)]
    _ = p ^ 2 := congrArg (fun k : ℕ => k ^ 2) hL.symm
def zg (a b x : ℕ) : ℕ :=
 if x = a then b else if x = b then a else x
lemma yn (a b x : ℕ) : zg a b x = Equiv.swap a b x := by
 unfold zg
 by_cases h1 : x = a
 · subst h1; simp
 · by_cases h2 : x = b
   · subst h2; simp [h1]
   · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
def zk (o p m j : ℕ) : List (ℕ × ℕ) :=
 let n := if m = 0 then p else p / 3 + 2
 let u := if m = 2 then n - 1 else 0
 let t := fun x => zg 0 u x
 let g := fun x => o + zg (t j) (n - 1) (t x)
 let cyc := (List.range n).map fun i => (g i, g ((i + 1) % n))
 if m = 0 then cyc else (g 0, g (n - 2)) :: cyc
def zj (o p m : ℕ) : ℕ :=
 o + (if m = 0 then p else p / 3 + 2) - 1
def jb (p d : ℕ) : Bool :=
 if d * d > p then true
 else if p % d = 0 then false
 else jb p (d + 1)
termination_by p + 1 - d
decreasing_by
 have h1 : d ≤ d * d := Nat.le_mul_self d
 have h2 : d ≤ p := by omega
 omega
def zy (p : ℕ) : Bool :=
 if p < 2 then false else jb p 2
lemma vw (p d : ℕ) (hd : 2 ≤ d) :
   jb p d = true ↔ ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
 unfold jb
 by_cases h1 : d * d > p
 · simp only [h1, ite_true, true_iff]
   intro k hk hkk
   have : d * d ≤ k * k := Nat.mul_le_mul hk hk
   omega
 · simp only [h1, ite_false]
   by_cases h2 : p % d = 0
   · simp only [h2, ite_true, Bool.false_eq_true, false_iff, not_forall, not_not]
     exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
   · simp only [h2, ite_false, vw p (d + 1) (by omega)]
     constructor
     · intro h k hk hkk
       by_cases hkd : k = d
       · subst hkd; exact fun hdvd => h2 (Nat.mod_eq_zero_of_dvd hdvd)
       · exact h k (by omega) hkk
     · intro h k hk hkk
       exact h k (by omega) hkk
termination_by p + 1 - d
decreasing_by
 have h1' : d ≤ d * d := Nat.le_mul_self d
 have h2' : d ≤ p := by omega
 omega
lemma y0 (p : ℕ) : zy p = decide p.Prime := by
 unfold zy
 by_cases hp2 : p < 2
 · rw [if_pos hp2]
   symm
   exact decide_eq_false (fun hp => absurd hp.two_le (by omega))
 · rw [if_neg hp2]
   have hspec := vw p 2 le_rfl
   have hiff : p.Prime ↔ ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p := by
    constructor
    · intro hp k hk hkk hkdv
      rcases hp.eq_one_or_self_of_dvd k hkdv with h1 | hs
      · omega
      · subst hs; nlinarith
    · intro h
      rw [Nat.prime_def_lt]
      refine ⟨by omega, fun k hlt hk => ?_⟩
      by_cases hk2 : k < 2
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · simp at hk; omega
        · rfl
      · by_cases hkk : k * k ≤ p
        · exact absurd hk (h k (by omega) hkk)
        · obtain ⟨q, hq⟩ := hk
          have hq2 : 2 ≤ q := by nlinarith
          have hqq : q * q ≤ p := by nlinarith
          exact absurd ⟨k, by rw [hq, mul_comm]⟩ (h q hq2 hqq)
   exact Bool.eq_iff_iff.mpr (hspec.trans (hiff.symm.trans (decide_eq_true_iff).symm))
lemma xw (p : ℕ) : zy p = true ↔ p.Prime := by
 rw [y0, decide_eq_true_iff]
def jc (N B p P S : ℕ) (acc : List ℕ) : List ℕ :=
 if p > B then acc
 else if zy p then
  if (P * p) * (3 + S + p) ≤ N then
   jc N B (p + 12) (P * p) (S + p) (p :: acc)
  else acc
 else jc N B (p + 12) P S acc
termination_by B + 12 - p
def xh (C d N : ℕ) (b : ℕ) : List ℕ :=
 (jc N (C * (b + 1) ^ d) 17 1 0 []).reverse
lemma xp (N B p P S : ℕ) (acc : List ℕ) {q : ℕ} (hq : q ∈ acc) :
   q ∈ jc N B p P S acc := by
 unfold jc
 split_ifs
 · exact hq
 · exact xp N B (p + 12) (P * p) (S + p) (p :: acc) (List.mem_cons_of_mem _ hq)
 · exact hq
 · exact xp N B (p + 12) P S acc hq
termination_by B + 12 - p
lemma xy (N B p P S : ℕ) (acc : List ℕ)
   (hp17 : 17 ≤ p) (hp12 : p % 12 = 5)
   (hacc_p : ∀ q ∈ acc, 17 ≤ q ∧ q.Prime ∧ q % 12 = 5 ∧ q < p ∧ q ≤ B)
   (hacc_nd : acc.Nodup)
   (hP : acc.prod = P) (hS : acc.sum = S)
   (hsz : P * (3 + S) ≤ N) :
   let res := jc N B p P S acc
   (∀ q ∈ res, 17 ≤ q ∧ q.Prime ∧ q % 12 = 5 ∧ q ≤ B) ∧
   res.Nodup ∧
   res.prod * (3 + res.sum) ≤ N ∧
   ((∃ q, p ≤ q ∧ q ≤ B ∧ q.Prime ∧ q % 12 = 5 ∧
       N < (res.prod * q) * (3 + res.sum + q)) ∨
     ∀ q, p ≤ q → q ≤ B → q.Prime → q % 12 = 5 → q ∈ res) := by
 unfold jc
 by_cases hgt : p > B
 · simp only [hgt, ite_true]
   refine ⟨?_, hacc_nd, by rw [hP, hS]; exact hsz, Or.inr ?_⟩
   · intro q hq
     obtain ⟨h1, h2, h3, _, h5⟩ := hacc_p q hq
     exact ⟨h1, h2, h3, h5⟩
   · intro q h1 h2; omega
 · simp only [hgt, ite_false]
   by_cases hpr : zy p = true
   · simp only [hpr, ite_true]
     have hprime : p.Prime := (xw p).mp hpr
     by_cases hfit : (P * p) * (3 + S + p) ≤ N
     · simp only [hfit, ite_true]
       have hnotmem : p ∉ acc := fun hm => by have := (hacc_p p hm).2.2.2; omega
       have ih := xy N B (p + 12) (P * p) (S + p) (p :: acc)
         (by omega) (by omega)
         (by
           intro q hq
           rcases List.mem_cons.mp hq with rfl | hm
           · exact ⟨hp17, hprime, hp12, by omega, by omega⟩
           · obtain ⟨h1, h2, h3, h4, h5⟩ := hacc_p q hm
             exact ⟨h1, h2, h3, by omega, h5⟩)
         (List.nodup_cons.mpr ⟨hnotmem, hacc_nd⟩)
         (by simp [hP, mul_comm])
         (by simp [hS, add_comm])
         (by simpa [add_assoc] using hfit)
       obtain ⟨hp', hnd', hsz', hstop'⟩ := ih
       refine ⟨hp', hnd', hsz', ?_⟩
       rcases hstop' with ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | hall
       · exact Or.inl ⟨q, by omega, hq2, hq3, hq4, hq5⟩
       · refine Or.inr fun q hq1 hq2 hq3 hq4 => ?_
         by_cases hqp : q = p
         · subst hqp
           exact xp N B (q + 12) (P * q) (S + q) (q :: acc) (List.mem_cons_self ..)
         · exact hall q (by omega) hq2 hq3 hq4
     · simp only [hfit, ite_false]
       refine ⟨?_, hacc_nd, by rw [hP, hS]; exact hsz, Or.inl ?_⟩
       · intro q hq
         obtain ⟨h1, h2, h3, _, h5⟩ := hacc_p q hq
         exact ⟨h1, h2, h3, h5⟩
       · exact ⟨p, le_rfl, by omega, hprime, hp12, by rw [hP, hS]; omega⟩
   · simp only [hpr]
     have hnp : ¬ p.Prime := fun hp => hpr ((xw p).mpr hp)
     have ih := xy N B (p + 12) P S acc
       (by omega) (by omega)
       (fun q hq => let ⟨h1, h2, h3, h4, h5⟩ := hacc_p q hq; ⟨h1, h2, h3, by omega, h5⟩)
       hacc_nd hP hS hsz
     obtain ⟨hp', hnd', hsz', hstop'⟩ := ih
     refine ⟨hp', hnd', hsz', ?_⟩
     rcases hstop' with ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | hall
     · exact Or.inl ⟨q, by omega, hq2, hq3, hq4, hq5⟩
     · refine Or.inr fun q hq1 hq2 hq3 hq4 => ?_
       have hne : q ≠ p := fun h => hnp (h ▸ hq3)
       exact hall q (by omega) hq2 hq3 hq4
termination_by B + 12 - p
lemma vv (C d N b : ℕ)
   (hprod : 2 ^ b ≤ ∏ p ∈ (Finset.range (C * (b + 1) ^ d + 1)).filter
     (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5), p)
   (hN_lt : N < 2 ^ b) (hN3 : 3 ≤ N) :
   let s := xh C d N b
   let B := C * (b + 1) ^ d
   (∀ p ∈ s, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ≤ B) ∧
   s.Nodup ∧
   s.prod * (3 + s.sum) ≤ N ∧
   N < s.prod * (B * (3 + (B + 1) ^ 2 + B)) := by
 intro s B
 have h0 := xy N B 17 1 0 [] le_rfl (by decide) (by simp) List.nodup_nil
   rfl rfl (by omega)
 dsimp only at h0
 obtain ⟨hp, hnd, hsz, hstop⟩ := h0
 have hrev_mem : ∀ q, q ∈ s ↔ q ∈ jc N B 17 1 0 [] := fun q => List.mem_reverse
 have hrev_prod : s.prod = (jc N B 17 1 0 []).prod := List.prod_reverse _
 have hrev_sum : s.sum = (jc N B 17 1 0 []).sum := List.sum_reverse _
 have hrev_nd : s.Nodup := List.nodup_reverse.mpr hnd
 refine ⟨fun q hq => hp q ((hrev_mem q).mp hq), hrev_nd, ?_, ?_⟩
 · rw [hrev_prod, hrev_sum]; exact hsz
 · rcases hstop with ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | hall
   · have hlen : s.length ≤ B + 1 := by
      have hsub : s.toFinset ⊆ Finset.range (B + 1) := by
       intro x hx
       exact Finset.mem_range.mpr (by have := (hp x ((hrev_mem x).mp (List.mem_toFinset.mp hx))).2.2.2; omega)
      rw [← List.toFinset_card_of_nodup hrev_nd]
      exact (Finset.card_le_card hsub).trans (by simp)
     have hsum_le : s.sum ≤ (B + 1) * B := by
      calc
       s.sum ≤ s.length * B := by
        have := List.sum_le_card_nsmul s B (fun x hx => (hp x ((hrev_mem x).mp hx)).2.2.2)
        simpa [nsmul_eq_mul] using this
       _ ≤ (B + 1) * B := Nat.mul_le_mul_right B hlen
     have hBsq : (B + 1) * B ≤ (B + 1) ^ 2 := by nlinarith
     calc
      N < (s.prod * q) * (3 + s.sum + q) := by rw [hrev_prod, hrev_sum]; exact hq5
      _ = s.prod * (q * (3 + s.sum + q)) := by ring
      _ ≤ s.prod * (B * (3 + (B + 1) ^ 2 + B)) := by
       apply Nat.mul_le_mul_left
       exact Nat.mul_le_mul hq2 (by omega)
   · exfalso
     let F := (Finset.range (B + 1)).filter (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5)
     have hsub : F ⊆ s.toFinset := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      exact List.mem_toFinset.mpr ((hrev_mem q).mpr (hall q hq.2.1 (by omega) hq.2.2.1 hq.2.2.2))
     have hple : (∏ p ∈ F, p) ≤ s.prod := by
      have h1 : (∏ p ∈ F, p) ≤ ∏ p ∈ s.toFinset, p :=
       Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp' _ => by
        have := (hp p ((hrev_mem p).mp (List.mem_toFinset.mp hp'))).1; omega)
      have hprod_eq : (∏ p ∈ s.toFinset, p) = s.prod := by simpa using List.prod_toFinset id hrev_nd
      rw [hprod_eq] at h1
      exact h1
     have hNge : s.prod ≤ N := by
      calc s.prod = s.prod * 1 := (mul_one _).symm
       _ ≤ s.prod * (3 + s.sum) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ N := by rw [hrev_prod, hrev_sum]; exact hsz
     have h2le : 2 ^ b ≤ N := hprod.trans (hple.trans hNge)
     omega
def zz (p remP target j : ℕ) : Option (ℕ × ℕ) :=
 if 2 * j > p then none
 else if (remP * (j * (p - j))) % p = target then some (0, j)
 else zz p remP target (j + 1)
termination_by p + 1 - j
def j7 (p remP target j : ℕ) : Option (ℕ × ℕ) :=
 if j > p / 3 then none
 else if (remP * (j * (p - 3 * j))) % p = target then some (1, j)
 else j7 p remP target (j + 1)
termination_by p / 3 + 1 - j
def jf (p remP target j : ℕ) : Option (ℕ × ℕ) :=
 if j > p / 3 then none
 else if (remP * (3 * j * (p / 3 - j) + 2 * (p / 3) + 1)) % p = target then some (2, j)
 else jf p remP target (j + 1)
termination_by p / 3 + 1 - j
def xc (p remP target : ℕ) : ℕ × ℕ :=
 match zz p remP target 1 with
 | some r => r
 | none =>
  match j7 p remP target 1 with
  | some r => r
  | none =>
   match jf p remP target 0 with
   | some r => r
   | none => (2, 0)
lemma vh {p remP target j m j' : ℕ} (hj : 1 ≤ j)
   (h : zz p remP target j = some (m, j')) :
   m = 0 ∧ 1 ≤ j' ∧ 2 * j' ≤ p ∧ (remP * fVal p 0 j') % p = target := by
 unfold zz at h
 by_cases h1 : 2 * j > p
 · rw [if_pos h1] at h; cases h
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (j * (p - j))) % p = target
   · rw [if_pos h2] at h; cases h
     exact ⟨rfl, hj, by omega, by simpa [fVal] using h2⟩
   · rw [if_neg h2] at h
     exact vh (by omega) h
termination_by p + 1 - j
lemma y8 {p remP target j j₀ : ℕ}
   (h : zz p remP target j = none) (hlo : j ≤ j₀) (hhi : 2 * j₀ ≤ p) :
   (remP * (j₀ * (p - j₀))) % p ≠ target := by
 unfold zz at h
 by_cases h1 : 2 * j > p
 · omega
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (j * (p - j))) % p = target
   · rw [if_pos h2] at h; cases h
   · rw [if_neg h2] at h
     by_cases he : j₀ = j
     · subst he; exact h2
     · exact y8 h (by omega) hhi
termination_by p + 1 - j
lemma vg {p remP target j m j' : ℕ} (hj : 1 ≤ j)
   (h : j7 p remP target j = some (m, j')) :
   m = 1 ∧ 1 ≤ j' ∧ j' ≤ p / 3 ∧ (remP * fVal p 1 j') % p = target := by
 unfold j7 at h
 by_cases h1 : j > p / 3
 · rw [if_pos h1] at h; cases h
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (j * (p - 3 * j))) % p = target
   · rw [if_pos h2] at h; cases h
     exact ⟨rfl, hj, by omega, by simpa [fVal] using h2⟩
   · rw [if_neg h2] at h
     exact vg (by omega) h
termination_by p / 3 + 1 - j
lemma y7 {p remP target j j₀ : ℕ}
   (h : j7 p remP target j = none) (hlo : j ≤ j₀) (hhi : j₀ ≤ p / 3) :
   (remP * (j₀ * (p - 3 * j₀))) % p ≠ target := by
 unfold j7 at h
 by_cases h1 : j > p / 3
 · omega
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (j * (p - 3 * j))) % p = target
   · rw [if_pos h2] at h; cases h
   · rw [if_neg h2] at h
     by_cases he : j₀ = j
     · subst he; exact h2
     · exact y7 h (by omega) hhi
termination_by p / 3 + 1 - j
lemma vf {p remP target j m j' : ℕ}
   (h : jf p remP target j = some (m, j')) :
   m = 2 ∧ j' ≤ p / 3 ∧ (remP * fVal p 2 j') % p = target := by
 unfold jf at h
 by_cases h1 : j > p / 3
 · rw [if_pos h1] at h; cases h
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (3 * j * (p / 3 - j) + 2 * (p / 3) + 1)) % p = target
   · rw [if_pos h2] at h; cases h
     exact ⟨rfl, by omega, by simpa [fVal] using h2⟩
   · rw [if_neg h2] at h
     exact vf h
termination_by p / 3 + 1 - j
lemma y6 {p remP target j j₀ : ℕ}
   (h : jf p remP target j = none) (hlo : j ≤ j₀) (hhi : j₀ ≤ p / 3) :
   (remP * (3 * j₀ * (p / 3 - j₀) + 2 * (p / 3) + 1)) % p ≠ target := by
 unfold jf at h
 by_cases h1 : j > p / 3
 · omega
 · rw [if_neg h1] at h
   by_cases h2 : (remP * (3 * j * (p / 3 - j) + 2 * (p / 3) + 1)) % p = target
   · rw [if_pos h2] at h; cases h
   · rw [if_neg h2] at h
     by_cases he : j₀ = j
     · subst he; exact h2
     · exact y6 h (by omega) hhi
termination_by p / 3 + 1 - j
theorem findMJ_spec {p remP target : ℕ}
  (hp : p.Prime) (hp12 : p % 12 = 5)
  (hrem : remP % p ≠ 0) (htgt_pos : 0 < target) (htgt_lt : target < p) :
  let (m, j) := xc p remP target
  m ≤ 2 ∧ (m = 2 ∨ 1 ≤ j) ∧
  (if m = 0 then 2 * j ≤ p else j ≤ p / 3) ∧
  (remP * fVal p m j) % p = target := by
 unfold xc
 cases h0 : zz p remP target 1 with
 | some r =>
  obtain ⟨m, j⟩ := r
  obtain ⟨rfl, hj1, hj2, heq⟩ := vh le_rfl h0
  exact ⟨by omega, Or.inr hj1, hj2, heq⟩
 | none =>
  cases h1 : j7 p remP target 1 with
  | some r =>
   obtain ⟨m, j⟩ := r
   obtain ⟨rfl, hj1, hj2, heq⟩ := vg le_rfl h1
   exact ⟨by omega, Or.inr hj1, hj2, heq⟩
  | none =>
   cases h2 : jf p remP target 0 with
   | some r =>
    obtain ⟨m, j⟩ := r
    obtain ⟨rfl, hj2, heq⟩ := vf h2
    exact ⟨by omega, Or.inl rfl, hj2, heq⟩
   | none =>
    exfalso
    let : Fact p.Prime := ⟨hp⟩
    have hnz : (remP : ZMod p) ≠ 0 := fun h => hrem (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have hL : p = 3 * (p / 3) + 2 := by omega
    have hmod_eq : ∀ x, (remP * x) % p = target ↔ (remP : ZMod p) * (x : ZMod p) = (target : ZMod p) := by
      intro x
      constructor
      · intro hx
        have := congrArg (fun a : ℕ => (a : ZMod p)) hx
        simpa [ZMod.natCast_mod] using this
      · intro hx
        have := congrArg ZMod.val hx
        rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt htgt_lt] at this
        exact this
    have hcov := cover_residues p (p / 3) hp hp12 hL ((target : ZMod p) / (remP : ZMod p))
    rcases hcov with ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩
    · have he' : (remP * (j * (p - j))) % p = target := (hmod_eq _).mpr (by rw [he]; field_simp)
      by_cases hj0 : j = 0
      · subst hj0; simp at he'; omega
      · exact y8 h0 (by omega) hj he'
    · have he' : (remP * (j * (p - 3 * j))) % p = target := (hmod_eq _).mpr (by rw [he]; field_simp)
      by_cases hj0 : j = 0
      · subst hj0; simp at he'; omega
      · exact y7 h1 (by omega) hj he'
    · have he' : (remP * (3 * j * (p / 3 - j) + 2 * (p / 3) + 1)) % p = target :=
        (hmod_eq _).mpr (by rw [he]; field_simp)
      exact y6 h2 (Nat.zero_le j) hj he'
lemma wu (l : List (ℕ × ℕ × ℕ)) (k : ℕ) :
  l.foldr (fun (p, m, j) (P, B) => (p * P, p * B + P * fVal p m j)) (1, k) =
   ((l.map Prod.fst).prod,
    k * (l.map Prod.fst).prod +
    ∑ i : Fin l.length, ((l.map Prod.fst).eraseIdx i.val).prod *
     fVal (l[i.val]).1 (l[i.val]).2.1 (l[i.val]).2.2) := by
 induction l with
 | nil => simp
 | cons x xs ih =>
  obtain ⟨p, m, j⟩ := x
  simp only [List.foldr_cons, ih, List.map_cons, List.prod_cons, List.length_cons]
  refine Prod.ext rfl ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
   List.eraseIdx_zero, List.eraseIdx_cons_succ, List.prod_cons]
  rw [mul_add, Finset.mul_sum]
  have hsum_eq :
    ∑ i : Fin xs.length, p * (((xs.map Prod.fst).eraseIdx i.val).prod *
     fVal (xs[i.val]).1 (xs[i.val]).2.1 (xs[i.val]).2.2) =
    ∑ i : Fin xs.length, (p * ((xs.map Prod.fst).eraseIdx i.val).prod) *
     fVal (xs[i.val]).1 (xs[i.val]).2.1 (xs[i.val]).2.2 :=
   Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq]
  simp only [List.tail_cons]
  ring
lemma xj {xs : List ℕ} (i : Fin xs.length)
  (hpos : ∀ q ∈ xs, 0 < q) :
  (xs.eraseIdx i.val).prod = xs.prod / xs[i.val] := by
 have hmul : xs[i.val] * (xs.eraseIdx i.val).prod = xs.prod := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
   refine Fin.cases ?_ ?_ i
   · simp
   · intro j
     simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.prod_cons]
     have := ih j (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
     rw [← mul_assoc, mul_comm _ a, mul_assoc, this]
 have hq : 0 < xs[i.val] := hpos _ (List.getElem_mem _)
 rw [← hmul, Nat.mul_div_cancel_left _ hq]
def zd (lPs : List ℕ) (Pl N1 : ℕ) : List (ℕ × ℕ × ℕ) :=
 lPs.map fun p =>
  let qP := Pl / p
  let mj := xc p (qP % p) (N1 % p)
  (p, mj.1, mj.2)
def x0 (l : List (ℕ × ℕ × ℕ)) (Pl : ℕ) : ℕ :=
 l.foldl (fun a (p, m, j) => a + (Pl / p) * fVal p m j) 0
lemma xv (l : List (ℕ × ℕ × ℕ)) (Pl : ℕ) (a0 : ℕ) :
  l.foldl (fun a (p, m, j) => a + (Pl / p) * fVal p m j) a0 =
   a0 + ∑ i : Fin l.length, (Pl / (l[i.val]).1) *
    fVal (l[i.val]).1 (l[i.val]).2.1 (l[i.val]).2.2 := by
 induction l generalizing a0 with
 | nil => simp
 | cons x xs ih =>
  obtain ⟨p, m, j⟩ := x
  simp only [List.foldl_cons, ih, List.length_cons, Fin.sum_univ_succ,
   Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  omega
lemma vc (s : List ℕ) (N : ℕ)
   (hp : ∀ p ∈ s, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5)
   (hnd : s.Nodup)
   (hsz : s.prod * (3 + s.sum) ≤ N) :
   let z := s.filter (fun p => p ∣ N)
   let lPs := s.filter (fun p => !decide (p ∣ N))
   let N1 := N / z.prod
   let Pl := lPs.prod
   let l := zd lPs Pl N1
   let acc := x0 l Pl
   let k := (N1 - acc) / Pl
   3 ≤ k ∧
   k ≤ N / s.prod ∧
   (∀ p ∈ z, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5) ∧
   (∀ x ∈ l, let (p, m, j) := x; 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ m ≤ 2 ∧ (m = 2 ∨ 1 ≤ j) ∧
    (if m = 0 then 2 * j ≤ p else j ≤ p / 3)) ∧
   N = z.prod * (l.foldr (fun (p, m, j) (P, B) => (p * P, p * B + P * fVal p m j)) (1, k)).2 := by
 intro z lPs N1 Pl l acc k
 have hz_mem : ∀ p ∈ z, p ∈ s ∧ p ∣ N := fun p h => by simpa [z] using h
 have hl_mem : ∀ p ∈ lPs, p ∈ s ∧ ¬ p ∣ N := fun p h => by simpa [lPs] using h
 have hz_nd : z.Nodup := hnd.filter _
 have hl_nd : lPs.Nodup := hnd.filter _
 have hPz_pos : 0 < z.prod := List.prod_pos fun p h => (hp p (hz_mem p h).1).2.1.pos
 have hPl_pos : 0 < Pl := List.prod_pos fun p h => (hp p (hl_mem p h).1).2.1.pos
 have hprod_split : z.prod * Pl = s.prod := by
   have hsplit : ∀ (t : List ℕ), (t.filter (fun p => decide (p ∣ N))).prod *
     (t.filter (fun p => !decide (p ∣ N))).prod = t.prod := by
    intro t
    induction t with
    | nil => simp
    | cons p ps ih =>
     by_cases hd : p ∣ N
     · simp [hd, mul_assoc, ih]
     · simp [hd]; rw [← mul_assoc, mul_comm _ p, mul_assoc, ih]
   exact hsplit s
 have hsum_split : z.sum + lPs.sum = s.sum := by
   have hsplit : ∀ (t : List ℕ), (t.filter (fun p => decide (p ∣ N))).sum +
     (t.filter (fun p => !decide (p ∣ N))).sum = t.sum := by
    intro t
    induction t with
    | nil => simp
    | cons p ps ih =>
     by_cases hd : p ∣ N
     · simp [hd]; omega
     · simp [hd]; omega
   exact hsplit s
 have hPz_dvd : z.prod ∣ N := by
   have : (∏ p ∈ z.toFinset, p) ∣ N :=
    Finset.prod_dvd_of_isRelPrime
     (fun a ha b hb hne => Nat.coprime_iff_isRelPrime.mp
       ((Nat.coprime_primes (hp a (hz_mem a (List.mem_toFinset.mp ha)).1).2.1
        (hp b (hz_mem b (List.mem_toFinset.mp hb)).1).2.1).mpr hne))
     (fun p hp' => (hz_mem p (List.mem_toFinset.mp hp')).2)
   have hpe : (∏ p ∈ z.toFinset, p) = z.prod := by simpa using List.prod_toFinset id hz_nd
   rwa [hpe] at this
 have hN_eq_Pz : z.prod * N1 = N := Nat.mul_div_cancel' hPz_dvd
 have hl_valid : ∀ x ∈ l, let (p, m, j) := x; 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ m ≤ 2 ∧
    (m = 2 ∨ 1 ≤ j) ∧ (if m = 0 then 2 * j ≤ p else j ≤ p / 3) ∧
    ((Pl / p) * fVal p m j) % p = N1 % p := by
   intro x hx
   obtain ⟨p, hps, rfl⟩ := List.mem_map.mp hx
   obtain ⟨hpm, hndv⟩ := hl_mem p hps
   obtain ⟨hp17, hprime, hp12⟩ := hp p hpm
   have hqP_ndv : ¬ p ∣ Pl / p := by
    have : Pl / p = (lPs.erase p).prod := by
     obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hps
     have h1 := xj (xs := lPs) ⟨i, hi.1⟩ (fun q hq => (hp q (hl_mem q hq).1).2.1.pos)
     simp only [hi.2] at h1
     rw [← h1]
     have : lPs.eraseIdx i = lPs.erase p := by
       have haux : ∀ (xs : List ℕ) (j : ℕ) (hj : j < xs.length), xs.Nodup → xs.eraseIdx j = xs.erase xs[j] := by
        intro xs; induction xs with
        | nil => intro j hj; simp at hj
        | cons a as ih =>
          intro j hj hnd
          cases j with
          | zero => simp
          | succ j' =>
           obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
           have hj' : j' < as.length := by simpa using hj
           have hne : as[j'] ≠ a := fun h => ha (h ▸ List.getElem_mem hj')
           simp [List.erase_cons_tail (show ¬ (a == as[j']) from by simpa using hne.symm), ih j' hj' has]
       rw [← hi.2]; exact haux lPs i hi.1 hl_nd
     rw [this]
    rw [this]
    intro hdvd
    have hmem : ∃ q ∈ lPs.erase p, p ∣ q := by
     have haux : ∀ (xs : List ℕ), p ∣ xs.prod → ∃ q ∈ xs, p ∣ q := by
       intro xs; induction xs with
       | nil => intro h; have := Nat.le_of_dvd (by decide) h; have := hprime.two_le; simp at h; omega
       | cons a as ih =>
        intro h; rcases hprime.dvd_mul.mp h with ha | has
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨q, hq, hd⟩ := ih has; exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩
     exact haux _ hdvd
    obtain ⟨q, hq, hpdq⟩ := hmem
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hprime (hp q (hl_mem q (List.mem_of_mem_erase hq)).1).2.1).mp hpdq
    subst hqp
    have hne_er : p ∉ lPs.erase p := by
     have haux : ∀ xs : List ℕ, xs.Nodup → p ∉ xs.erase p := by
       intro xs; induction xs with
       | nil => intro _; simp
       | cons a as ih =>
        intro hnd'
        obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd'
        by_cases h : a = p
        · subst h; simp [ha]
        · simp [List.erase_cons_tail (show ¬ (a == p) by simpa using h), Ne.symm h, ih has]
     exact haux lPs hl_nd
    exact hne_er hq
   have hN1_ndv : ¬ p ∣ N1 := fun hd => hndv (hd.trans (Nat.div_dvd_of_dvd hPz_dvd))
   have htgt_pos : 0 < N1 % p := Nat.pos_of_ne_zero fun h => hN1_ndv (Nat.dvd_of_mod_eq_zero h)
   have htgt_lt : N1 % p < p := Nat.mod_lt _ hprime.pos
   have hrem : (Pl / p) % p % p ≠ 0 := by
    rw [Nat.mod_mod]
    exact fun h => hqP_ndv (Nat.dvd_of_mod_eq_zero h)
   have hm := findMJ_spec hprime hp12 hrem htgt_pos htgt_lt
   dsimp only at hm
   refine ⟨hp17, hprime, hp12, hm.1, hm.2.1, hm.2.2.1, ?_⟩
   have hmod_eq : ((Pl / p) * fVal p (xc p ((Pl / p) % p) (N1 % p)).1 (xc p ((Pl / p) % p) (N1 % p)).2) % p =
     ((Pl / p) % p * fVal p (xc p ((Pl / p) % p) (N1 % p)).1 (xc p ((Pl / p) % p) (N1 % p)).2) % p := by
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
   rw [hmod_eq, hm.2.2.2]
 have hacc_eq : acc = ∑ i : Fin l.length, ((l.map Prod.fst).eraseIdx i.val).prod *
    fVal (l[i.val]).1 (l[i.val]).2.1 (l[i.val]).2.2 := by
   have hmap_fst : l.map Prod.fst = lPs := by
    simp [l, zd, List.map_map, Function.comp_def]
   dsimp only [acc]; unfold x0; rw [xv, zero_add]
   refine Finset.sum_congr rfl fun i _ => ?_
   have hi : i.val < lPs.length := by simpa [l, zd] using i.isLt
   have hget : (l[i.val]).1 = lPs[i.val] := by simp [l, zd]
   rw [hmap_fst, hget]
   congr 1
   exact (xj ⟨i.val, hi⟩ (fun q hq => (hp q (hl_mem q hq).1).2.1.pos)).symm
 have hacc_bound : acc ≤ Pl * lPs.sum := by
   dsimp only [acc]; unfold x0; rw [xv, zero_add]
   have hlen : l.length = lPs.length := by simp [l, zd]
   have hsum_eq : Pl * lPs.sum = ∑ i : Fin l.length, Pl * (l[i.val]).1 := by
    have hmap_fst : l.map Prod.fst = lPs := by simp [l, zd, List.map_map, Function.comp_def]
    have hsum_ge : ∀ t : List (ℕ × ℕ × ℕ), (t.map Prod.fst).sum = ∑ i : Fin t.length, (t[i.val]).1 := by
     intro t; induction t with
     | nil => simp
     | cons a as ih =>
       simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
    rw [← hmap_fst, hsum_ge, Finset.mul_sum]
   rw [hsum_eq]
   refine Finset.sum_le_sum fun i _ => ?_
   have hmem_l : l[i.val] ∈ l := List.getElem_mem _
   have hvalid := hl_valid _ hmem_l
   dsimp only at hvalid
   have hfsq : fVal (l[i.val]).1 (l[i.val]).2.1 (l[i.val]).2.2 ≤ (l[i.val]).1 ^ 2 :=
    yb hvalid.2.2.1 hvalid.2.2.2.2.2.1
   have hdvd : (l[i.val]).1 ∣ Pl := by
    have hmap_fst : l.map Prod.fst = lPs := by simp [l, zd, List.map_map, Function.comp_def]
    dsimp only [Pl]; rw [← hmap_fst]
    exact List.dvd_prod (by simpa using List.mem_map_of_mem (f := Prod.fst) hmem_l)
   calc
    (Pl / (l[i.val]).1) * fVal (l[i.val]).1 (l[i.val]).2.1 (l[i.val]).2.2
       ≤ (Pl / (l[i.val]).1) * (l[i.val]).1 ^ 2 := Nat.mul_le_mul_left _ hfsq
    _ = ((Pl / (l[i.val]).1) * (l[i.val]).1) * (l[i.val]).1 := by ring
    _ = Pl * (l[i.val]).1 := by rw [Nat.div_mul_cancel hdvd]
 have hglobal : 3 * Pl + acc ≤ N1 := by
   apply Nat.le_of_mul_le_mul_left _ hPz_pos
   calc
    z.prod * (3 * Pl + acc) ≤ z.prod * (3 * Pl + Pl * lPs.sum) :=
     Nat.mul_le_mul_left _ (Nat.add_le_add_left hacc_bound _)
    _ = s.prod * (3 + lPs.sum) := by rw [← hprod_split]; ring
    _ ≤ s.prod * (3 + s.sum) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ N := hsz
    _ = z.prod * N1 := hN_eq_Pz.symm
 have hacc_le : acc ≤ N1 := by omega
 have hPl_dvd : Pl ∣ N1 - acc := by
   have : (∏ p ∈ lPs.toFinset, p) ∣ N1 - acc :=
    Finset.prod_dvd_of_isRelPrime
     (fun a ha b hb hne => Nat.coprime_iff_isRelPrime.mp
       ((Nat.coprime_primes (hp a (hl_mem a (List.mem_toFinset.mp ha)).1).2.1
        (hp b (hl_mem b (List.mem_toFinset.mp hb)).1).2.1).mpr hne))
     (fun p hp' => by
       have hp_in := List.mem_toFinset.mp hp'
       let : Fact p.Prime := ⟨(hp p (hl_mem p hp_in).1).2.1⟩
       apply (ZMod.natCast_eq_zero_iff _ _).mp
       rw [Nat.cast_sub hacc_le]
       obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hp_in
       have hi_l : i < l.length := by simpa [l, zd] using hi_lt
       have hget_l : (l[i]'hi_l).1 = p := by simp [l, zd, hi_eq]
       have hterm_zero : ∀ j : Fin l.length, j.val ≠ i →
          (((Pl / (l[j.val]).1) * fVal (l[j.val]).1 (l[j.val]).2.1 (l[j.val]).2.2 : ℕ) : ZMod p) = 0 := by
        intro j hjne
        have hne_p : (l[j.val]).1 ≠ p := by
          have hget_j : (l[j.val]).1 = lPs[j.val]'(by simpa [l, zd] using j.isLt) := by
           simp [l, zd]
          rw [hget_j, ← hi_eq]
          intro he
          exact hjne ((List.Nodup.getElem_inj_iff hl_nd).mp he)
        have hpd : p ∣ Pl / (l[j.val]).1 := by
          have hj_lps : j.val < lPs.length := by simpa [l, zd] using j.isLt
          have hget_j : (l[j.val]).1 = lPs[j.val]'hj_lps := by simp [l, zd]
          rw [hget_j, ← xj ⟨j.val, hj_lps⟩ (fun q hq => (hp q (hl_mem q hq).1).2.1.pos)]
          refine List.dvd_prod ?_
          have hmem_er : lPs[i]'hi_lt ∈ lPs.eraseIdx j.val := by
           have haux : ∀ (xs : List ℕ) (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length), a ≠ b → xs[a] ∈ xs.eraseIdx b := by
            intro xs; induction xs with
            | nil => intro a _ ha; simp at ha
            | cons x xs' ih =>
             intro a b ha hb hne
             cases b with
             | zero =>
              cases a with
              | zero => exact absurd rfl hne
              | succ a' => simp [List.getElem_mem]
             | succ b' =>
              cases a with
              | zero => simp
              | succ a' => exact List.mem_cons_of_mem _ (ih a' b' (by simpa using ha) (by simpa using hb) (by omega))
           exact haux lPs i j.val hi_lt hj_lps (fun h => hjne h.symm)
          rwa [hi_eq] at hmem_er
        rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hpd, zero_mul]
       have hacc_cast : (acc : ZMod p) = (N1 : ZMod p) := by
        dsimp only [acc]; unfold x0; rw [xv, zero_add, Nat.cast_sum, Finset.sum_eq_single ⟨i, hi_l⟩]
        · have hv := (hl_valid _ (List.getElem_mem hi_l)).2.2.2.2.2.2
          have hmod := congrArg (fun a : ℕ => (a : ZMod p)) hv
          simpa [hget_l, ZMod.natCast_mod] using hmod
        · intro j _ hjne
          exact hterm_zero j (fun h => hjne (Fin.ext h))
        · simp
       rw [hacc_cast, sub_self])
   have hpe : (∏ p ∈ lPs.toFinset, p) = Pl := by simpa using List.prod_toFinset id hl_nd
   rwa [hpe] at this
 have hk_mul : k * Pl = N1 - acc := Nat.div_mul_cancel hPl_dvd
 have hk3 : 3 ≤ k := by
   apply Nat.le_of_mul_le_mul_right _ hPl_pos
   omega
 have hk_le : k ≤ N / s.prod := by
   have : k * s.prod ≤ N := by
    calc k * s.prod = z.prod * (k * Pl) := by rw [← hprod_split]; ring
     _ = z.prod * (N1 - acc) := by rw [hk_mul]
     _ ≤ z.prod * N1 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
     _ = N := hN_eq_Pz
   exact Nat.le_div_iff_mul_le (by rw [← hprod_split]; exact Nat.mul_pos hPz_pos hPl_pos) |>.mpr this
 refine ⟨hk3, hk_le, fun p h => hp p (hz_mem p h).1, fun x hx => ?_, ?_⟩
 · obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hl_valid x hx
   exact ⟨h1, h2, h3, h4, h5, h6⟩
 · rw [wu]
   have hmap_fst : l.map Prod.fst = lPs := by simp [l, zd, List.map_map, Function.comp_def]
   rw [hmap_fst] at hacc_eq ⊢; rw [← hacc_eq]
   have hadd : k * Pl + acc = N1 := by omega
   rw [hadd, hN_eq_Pz]
end Cover
section Bits
def holdsNat (s : List (Option Bool)) (n L : ℕ) : Prop :=
 ∃ bs : List Bool, s = bs.map some ∧ bitsVal bs = n ∧ bs.length ≤ L
def holdsList (s : List (Option Bool)) (xs : List ℕ) (L : ℕ) : Prop :=
 ∃ bss : List (List Bool),
  s = bss.flatMap (fun bs => none :: bs.map some) ∧
  bss.map bitsVal = xs ∧
  (∀ bs ∈ bss, bs.length ≤ L)
lemma holdsNat_nil (L : ℕ) : holdsNat [] 0 L := ⟨[], rfl, rfl, Nat.zero_le L⟩
lemma holdsNat_mono {s : List (Option Bool)} {n L₁ L₂ : ℕ}
  (h : holdsNat s n L₁) (hle : L₁ ≤ L₂) : holdsNat s n L₂ :=
 let ⟨bs, h1, h2, h3⟩ := h; ⟨bs, h1, h2, h3.trans hle⟩
lemma holdsList_nil (L : ℕ) : holdsList [] [] L := ⟨[], rfl, rfl, by simp⟩
lemma holdsList_mono {s : List (Option Bool)} {xs : List ℕ} {L₁ L₂ : ℕ}
  (h : holdsList s xs L₁) (hle : L₁ ≤ L₂) : holdsList s xs L₂ :=
 let ⟨bss, h1, h2, h3⟩ := h; ⟨bss, h1, h2, fun bs hb => (h3 bs hb).trans hle⟩
lemma holdsNat_len_le {s : List (Option Bool)} {n L : ℕ}
  (h : holdsNat s n L) : s.length ≤ L := by
 obtain ⟨bs, rfl, _, hl⟩ := h; simpa using hl
lemma holdsNat_val_lt {s : List (Option Bool)} {n L : ℕ}
  (h : holdsNat s n L) : n < 2 ^ L := by
 obtain ⟨bs, _, rfl, hl⟩ := h
 exact (bitsVal_lt bs).trans_le (Nat.pow_le_pow_right (by decide) hl)
end Bits
lemma v9 {v m : ℕ} (hm : m < v) :
  (List.range v).drop m = m :: (List.range v).drop (m + 1) := by
 have h1 : m < (List.range v).length := by simpa using hm
 rw [List.drop_eq_getElem_cons h1]
 simp
lemma ve {α : Type} (v : ℕ) (f : ℕ → α) :
   (List.ofFn fun i : Fin v => f i.val) = (List.range v).map f := by
 apply List.ext_getElem
 · simp
 · intro i h1 h2; simp
lemma vn (v : ℕ) (f : ℕ → ℕ → Bool) :
  (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v => f i.val j.val).flatten =
  (List.range v).flatMap (fun i => (List.range v).map (fun j => f i j)) := by
 change _ = ((List.range v).map (fun i => (List.range v).map (fun j => f i j))).flatten
 congr 1
 rw [ve v (fun i => List.ofFn fun j : Fin v => f i j)]
 refine List.map_congr_left fun i _ => ?_
 exact ve v (f i)
lemma wg (o : ℕ) (E : List (ℕ × ℕ)) (p m j : ℕ) :
  let r1 := (let n := if m = 0 then p else p / 3 + 2
   let t := Equiv.swap 0 (if m = 2 then n - 1 else 0)
   let g := fun i => o + Equiv.swap (t j) (n - 1) (t i)
   (o + n - 1, ((List.range n).map fun i => (g i, g ((i + 1) % n))) ++
    (if m = 0 then E else (g 0, g (n - 2)) :: E)))
  r1.1 = zj o p m ∧ ∀ e : ℕ × ℕ, e ∈ r1.2 ↔ e ∈ zk o p m j ++ E := by
 simp only [zj, zk, yn]
 refine ⟨trivial, fun e => ?_⟩
 split_ifs <;> simp [or_assoc, or_left_comm, or_comm]
lemma wq (bs : List (ℕ × ℕ × ℕ)) (o0 : ℕ) (E0 : List (ℕ × ℕ)) :
  let r1 := bs.foldl (fun (o, E) (p, m, j) =>
   let n := if m = 0 then p else p / 3 + 2
   let t := Equiv.swap 0 (if m = 2 then n - 1 else 0)
   let g := fun i => o + Equiv.swap (t j) (n - 1) (t i)
   (o + n - 1, ((List.range n).map fun i => (g i, g ((i + 1) % n))) ++
    (if m = 0 then E else (g 0, g (n - 2)) :: E))) (o0, E0)
  let r2 := bs.foldl (fun (o, E) (p, m, j) =>
   (zj o p m, zk o p m j ++ E)) (o0, E0)
  r1.1 = r2.1 ∧ ∀ e : ℕ × ℕ, e ∈ r1.2 ↔ e ∈ r2.2 := by
 induction bs generalizing o0 E0 with
 | nil => simp
 | cons x xs ih =>
  obtain ⟨p, m, j⟩ := x
  simp only [List.foldl_cons]
  obtain ⟨h1, hmem_step⟩ := wg o0 E0 p m j
  have hfold_cong : ∀ (ys : List (ℕ × ℕ × ℕ)) (o : ℕ) (A B : List (ℕ × ℕ)),
    (∀ e, e ∈ A ↔ e ∈ B) →
    let ra := ys.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o, A)
    let rb := ys.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o, B)
    ra.1 = rb.1 ∧ ∀ e, e ∈ ra.2 ↔ e ∈ rb.2 := by
   intro ys; induction ys with
   | nil => intro o A B h; exact ⟨rfl, h⟩
   | cons y ys' ihy =>
    obtain ⟨py, my, jy⟩ := y
    intro o A B h
    simp only [List.foldl_cons]
    exact ihy (zj o py my) (zk o py my jy ++ A) (zk o py my jy ++ B)
     (fun e => by simp [h e])
  let step := (let n := if m = 0 then p else p / 3 + 2
   let t := Equiv.swap 0 (if m = 2 then n - 1 else 0)
   let g := fun i => o0 + Equiv.swap (t j) (n - 1) (t i)
   (o0 + n - 1, ((List.range n).map fun i => (g i, g ((i + 1) % n))) ++
    (if m = 0 then E0 else (g 0, g (n - 2)) :: E0)))
  have ih1 := ih step.1 step.2
  have hcg := hfold_cong xs (zj o0 p m) step.2 (zk o0 p m j ++ E0) hmem_step
  dsimp only [step] at ih1 hcg h1 ⊢
  rw [h1] at ih1
  exact ⟨ih1.1.trans hcg.1, fun e => (ih1.2 e).trans (hcg.2 e)⟩
lemma vo {α : Type} [BEq α] [LawfulBEq α] {l1 l2 : List α}
  (h : ∀ x, x ∈ l1 ↔ x ∈ l2) (x : α) : l1.contains x = l2.contains x := by
 apply Bool.eq_iff_iff.mpr
 simp only [List.contains_iff_mem, h x]
end OMA.P_mo_415994_R1_H2_R1_H2
namespace OMA.TM2Build
open OMA.P_mo_415994_R1_H2_R1_H2
lemma bits_length_le_of_lt {n L : ℕ} (h : n < 2 ^ L) : n.bits.length ≤ L := by
 rw [Nat.size_eq_bits_len]
 exact Nat.size_le.mpr h
lemma vu (n : ℕ) : n < 2 ^ n.bits.length :=
 lt_of_eq_of_lt (bitsVal_bits n).symm (bitsVal_lt n.bits)
lemma jj {K : Type} [DecidableEq K] (k : K) (r : Reg) (S : zr K) (h : S k = []) :
  ∃ r', EB (z0 k) (r, S) 2 (r', S) := by
 obtain ⟨r', hr'⟩ := z1 k r S
 have hu : update S k [] = S := by ext j; by_cases hj : j = k <;> simp [hj, h]
 rw [hu] at hr'
 exact ⟨r', eM hr' (by simp [h])⟩
def yt {K : Type} (dst b tmp : K) : jt K :=
 .seq (v6 dst b tmp) (yr dst tmp)
lemma yy {K : Type} [DecidableEq K] {dst b tmp : K}
  (hdb : dst ≠ b) (hdt : dst ≠ tmp) (hbt : b ≠ tmp)
  (m n : ℕ) (r : Reg) (S : zr K)
  (hD : S dst = m.bits.map some) (hB : S b = n.bits.map some) (hT : S tmp = []) :
  ∃ r', EB (yt dst b tmp) (r, S) (38 * (m.bits.length + n.bits.length + 1))
   (r', update (update S b []) dst ((m + n).bits.map some)) := by
 obtain ⟨r1, hr1⟩ := wb hdb hdt hbt m.bits n.bits r S hD hB hT
 let S1 := update (update S b []) dst ((zn m.bits n.bits false).map some)
 obtain ⟨r2, hr2⟩ := vq hdt (zn m.bits n.bits false) r1 S1
  (by simp [S1]) (by simp [S1, hdt.symm, hbt.symm, hT])
 have hv : bitsVal (zn m.bits n.bits false) = m + n := by
  simp [vz, bitsVal_bits]
 rw [hv] at hr2
 have hu : update S1 dst ((m + n).bits.map some) =
   update (update S b []) dst ((m + n).bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S1]
 rw [hu] at hr2
 have hlen := xr m.bits n.bits false
 refine ⟨r2, eM (eS hr1 hr2) ?_⟩
 have hmx : max m.bits.length n.bits.length ≤ m.bits.length + n.bits.length := by omega
 omega
def xz {K : Type} (dst b tmp : K) : jt K :=
 .seq (v5 dst b tmp) (yr dst tmp)
lemma v0 {K : Type} [DecidableEq K] {dst b tmp : K}
  (hdb : dst ≠ b) (hdt : dst ≠ tmp) (hbt : b ≠ tmp)
  (m n : ℕ) (hle : n ≤ m) (r : Reg) (S : zr K)
  (hD : S dst = m.bits.map some) (hB : S b = n.bits.map some) (hT : S tmp = []) :
  ∃ r', EB (xz dst b tmp) (r, S) (25 * (m.bits.length + n.bits.length + 1))
   (r', update (update S b []) dst ((m - n).bits.map some)) := by
 have hble : bitsVal n.bits ≤ bitsVal m.bits := by simpa [bitsVal_bits] using hle
 obtain ⟨r1, hr1⟩ := wa hdb hdt hbt m.bits n.bits hble r S hD hB hT
 let S1 := update (update S b []) dst ((zv m.bits n.bits false).map some)
 obtain ⟨r2, hr2⟩ := vq hdt (zv m.bits n.bits false) r1 S1
  (by simp [S1]) (by simp [S1, hdt.symm, hbt.symm, hT])
 have hv : bitsVal (zv m.bits n.bits false) = m - n := by
  rw [vy _ _ _ (by simpa using hble), bitsVal_bits, bitsVal_bits]; simp
 rw [hv] at hr2
 have hu : update S1 dst ((m - n).bits.map some) =
   update (update S b []) dst ((m - n).bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S1]
 rw [hu] at hr2
 have hlen := xq m.bits n.bits false
 exact ⟨r2, eM (eS hr1 hr2) (by omega)⟩
def jo {K : Type} (dst tmp : K) : jt K :=
 .seq (pInc dst tmp) (yr dst tmp)
lemma xm {K : Type} [DecidableEq K] {dst tmp : K} (hne : dst ≠ tmp)
  (m : ℕ) (r : Reg) (S : zr K)
  (hD : S dst = m.bits.map some) (hT : S tmp = []) :
  ∃ r', EB (jo dst tmp) (r, S) (33 * (m.bits.length + 1))
   (r', update S dst ((m + 1).bits.map some)) := by
 obtain ⟨r1, ys, hr1, hyv, hyl⟩ := eb_inc hne m.bits r S hD hT
 let S1 := update S dst (ys.map some)
 obtain ⟨r2, hr2⟩ := vq hne ys r1 S1 (by simp [S1]) (by simp [S1, hne.symm, hT])
 rw [hyv, bitsVal_bits] at hr2
 have hu : update S1 dst ((m + 1).bits.map some) =
   update S dst ((m + 1).bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S1]
 rw [hu] at hr2
 exact ⟨r2, eM (eS hr1 hr2) (by omega)⟩
def pMulC {K : Type} (a b dst rA rB tmp : K) : jt K :=
 .seq (pMul a b dst rA rB tmp) (yr dst tmp)
lemma eb_mulC {K : Type} [DecidableEq K] {a b dst rA rB tmp : K}
  (h1 : a ≠ b) (h2 : a ≠ dst) (h3 : a ≠ rA) (h4 : a ≠ rB) (h5 : a ≠ tmp)
  (h6 : b ≠ dst) (h7 : b ≠ rA) (h8 : b ≠ rB) (h9 : b ≠ tmp)
  (h10 : dst ≠ rA) (h11 : dst ≠ rB) (h12 : dst ≠ tmp)
  (h13 : rA ≠ rB) (h14 : rA ≠ tmp) (h15 : rB ≠ tmp)
  (m n : ℕ) (r : Reg) (S : zr K)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some)
  (hD : S dst = []) (hRA : S rA = []) (hRB : S rB = []) (hT : S tmp = []) :
  ∃ r', EB (pMulC a b dst rA rB tmp) (r, S)
   (80 * (m.bits.length + 1) * (m.bits.length + n.bits.length + 1))
   (r', update (update S a []) dst ((m * n).bits.map some)) := by
 obtain ⟨r1, zs, hr1, hzv, hzl⟩ := eb_mul h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  m.bits n.bits r S hA hB hD hRA hRB hT
 let S1 := update (update S a []) dst (zs.map some)
 obtain ⟨r2, hr2⟩ := vq h12 zs r1 S1
  (by simp [S1]) (by simp [S1, h12.symm, h5.symm, hT])
 rw [hzv, bitsVal_bits, bitsVal_bits] at hr2
 have hu : update S1 dst ((m * n).bits.map some) =
   update (update S a []) dst ((m * n).bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S1]
 rw [hu] at hr2
 refine ⟨r2, eM (eS hr1 hr2) ?_⟩
 nlinarith
def pDivModC {K : Type} (a b q rm rA rB rC tmp : K) : jt K :=
 seqs [pDivMod a b q rm rA rB rC tmp, yr q tmp, yr rm tmp]
lemma eb_divModC {K : Type} [DecidableEq K] {a b q rm rA rB rC tmp : K}
  (hab : a ≠ b) (haq : a ≠ q) (harm : a ≠ rm) (hara : a ≠ rA) (harb : a ≠ rB) (harc : a ≠ rC) (hat : a ≠ tmp)
  (hbq : b ≠ q) (hbrm : b ≠ rm) (hbra : b ≠ rA) (hbrb : b ≠ rB) (hbrc : b ≠ rC) (hbt : b ≠ tmp)
  (hqrm : q ≠ rm) (hqra : q ≠ rA) (hqrb : q ≠ rB) (hqrc : q ≠ rC) (hqt : q ≠ tmp)
  (hrmra : rm ≠ rA) (hrmrb : rm ≠ rB) (hrmrc : rm ≠ rC) (hrmt : rm ≠ tmp)
  (hrarb : rA ≠ rB) (hrarc : rA ≠ rC) (hrat : rA ≠ tmp)
  (hrbrc : rB ≠ rC) (hrbt : rB ≠ tmp) (hrct : rC ≠ tmp)
  (m n : ℕ) (hn : 0 < n) (r : Reg) (S : zr K)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some)
  (hQ : S q = []) (hRM : S rm = []) (hRA : S rA = []) (hRB : S rB = []) (hRC : S rC = []) (hT : S tmp = []) :
  ∃ r', EB (pDivModC a b q rm rA rB rC tmp) (r, S)
   (80 * (m.bits.length + 1) * (m.bits.length + n.bits.length + 1))
   (r', update (update (update S a []) q ((m / n).bits.map some)) rm ((m % n).bits.map some)) := by
 have hbpos : 0 < bitsVal n.bits := by simpa [bitsVal_bits] using hn
 obtain ⟨r1, qs, rms, hr1, hqv, hrv, hql, hrml⟩ := eb_divMod
  hab haq harm hara harb harc hat hbq hbrm hbra hbrb hbrc hbt hqrm hqra hqrb hqrc hqt
  hrmra hrmrb hrmrc hrmt hrarb hrarc hrat hrbrc hrbt hrct
  m.bits n.bits hbpos r S hA hB hQ hRM hRA hRB hRC hT
 let S1 := update (update (update S a []) q (qs.map some)) rm (rms.map some)
 obtain ⟨r2, hr2⟩ := vq hqt qs r1 S1
  (by simp [S1, hqrm]) (by simp [S1, hrmt.symm, hqt.symm, hat.symm, hT])
 rw [hqv, bitsVal_bits, bitsVal_bits] at hr2
 let S2 := update S1 q ((m / n).bits.map some)
 obtain ⟨r3, hr3⟩ := vq hrmt rms r2 S2
  (by simp [S2, hqrm.symm, S1]) (by simp [S2, hqt.symm, S1, hrmt.symm, hat.symm, hT])
 rw [hrv, bitsVal_bits, bitsVal_bits] at hr3
 have hu : update S2 rm ((m % n).bits.map some) =
   update (update (update S a []) q ((m / n).bits.map some)) rm ((m % n).bits.map some) := by
  ext j
  by_cases j1 : j = rm; · subst j1; simp
  by_cases j2 : j = q; · subst j2; simp [j1, S2]
  simp [j1, j2, S2, S1]
 rw [hu] at hr3
 refine ⟨r3, eM (eS hr1 (eS hr2 hr3)) ?_⟩
 nlinarith
def yg {K : Type} (a b t1 t2 t3 : K) : jt K :=
 seqs [xf a t1 t3, xf b t2 t3, pCmp t1 t2]
lemma yc {K : Type} [DecidableEq K] {a b t1 t2 t3 : K}
  (ha1 : a ≠ t1) (ha2 : a ≠ t2) (ha3 : a ≠ t3)
  (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hb3 : b ≠ t3)
  (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
  (m n : ℕ) (r : Reg) (S : zr K)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some)
  (hT1 : S t1 = []) (hT2 : S t2 = []) (hT3 : S t3 = []) :
  ∃ r', EB (yg a b t1 t2 t3) (r, S) (13 * (m.bits.length + n.bits.length) + 12) (r', S) ∧
   r'.cmp = z7 m n := by
 obtain ⟨r1, hr1⟩ := xd ha1 ha3 h13 m.bits r S hA hT1 hT3
 let S1 := update S t1 (m.bits.map some)
 obtain ⟨r2, hr2⟩ := xd hb2 hb3 h23 n.bits r1 S1
  (by simp [S1, hb1, hB]) (by simp [S1, h12.symm, hT2]) (by simp [S1, h13.symm, hT3])
 let S2 := update S1 t2 (n.bits.map some)
 obtain ⟨r3, hr3, hcmp⟩ := eb_cmp h12 m.bits n.bits r2 S2
  (by simp [S2, h12, S1]) (by simp [S2])
 have hu : update (update S2 t1 []) t2 [] = S := by
  ext j
  by_cases j1 : j = t2; · subst j1; simp [hT2]
  by_cases j2 : j = t1; · subst j2; simp [j1, hT1]
  simp [j1, j2, S2, S1]
 rw [hu] at hr3
 rw [bitsVal_bits, bitsVal_bits] at hcmp
 exact ⟨r3, eM (eS hr1 (eS hr2 hr3)) (by omega), hcmp⟩
def pSwapNat {K : Type} (x a b dst t1 t2 t3 : K) : jt K :=
 seqs [
  yg x a t1 t2 t3,
  .ite (fun r => r.cmp == 1)
   (seqs [z0 dst, xf b dst t1])
   (seqs [
    yg x b t1 t2 t3,
    .ite (fun r => r.cmp == 1)
     (seqs [z0 dst, xf a dst t1])
     (seqs [z0 dst, xf x dst t1])
   ])
 ]
lemma eb_swapNat {K : Type} [DecidableEq K] {x a b dst t1 t2 t3 : K}
   (hx1 : x ≠ t1) (hx2 : x ≠ t2) (hx3 : x ≠ t3)
   (ha1 : a ≠ t1) (ha2 : a ≠ t2) (ha3 : a ≠ t3)
   (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hb3 : b ≠ t3)
   (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
   (hxd : x ≠ dst) (had : a ≠ dst) (hbd : b ≠ dst)
   (hd1 : dst ≠ t1) (hd2 : dst ≠ t2) (hd3 : dst ≠ t3)
   (vx va vb : ℕ) (r : Reg) (S : zr K)
   (hX : S x = vx.bits.map some) (hA : S a = va.bits.map some) (hB : S b = vb.bits.map some)
   (hD : S dst = []) (hT1 : S t1 = []) (hT2 : S t2 = []) (hT3 : S t3 = []) :
   let res := if vx = va then vb else if vx = vb then va else vx
   ∃ r', EB (pSwapNat x a b dst t1 t2 t3) (r, S)
     (40 * (vx.bits.length + va.bits.length + vb.bits.length + 1))
     (r', update S dst (res.bits.map some)) := by
 intro res
 obtain ⟨r1, hr1, hc1⟩ := yc hx1 hx2 hx3 ha1 ha2 ha3 h12 h13 h23 vx va r S hX hA hT1 hT2 hT3
 by_cases hxa : vx = va
 · have hcond : (r1.cmp == 1) = true := by simp [hc1, z7, hxa]
   obtain ⟨r2, hr2⟩ := jj dst r1 S hD
   obtain ⟨r3, hr3⟩ := xd hbd hb1 hd1 vb.bits r2 S hB hD hT1
   have hres : res = vb := by simp [res, hxa]
   rw [hres]
   exact ⟨r3, eM (eS hr1 (eIT hcond (eS hr2 hr3))) (by omega)⟩
 · have hcond1 : (r1.cmp == 1) = false := by
     simp [hc1, z7, hxa]; split_ifs <;> decide
   obtain ⟨r2, hr2, hc2⟩ := yc hx1 hx2 hx3 hb1 hb2 hb3 h12 h13 h23 vx vb r1 S hX hB hT1 hT2 hT3
   by_cases hxb : vx = vb
   · have hcond2 : (r2.cmp == 1) = true := by simp [hc2, z7, hxb]
     obtain ⟨r3, hr3⟩ := jj dst r2 S hD
     obtain ⟨r4, hr4⟩ := xd had ha1 hd1 va.bits r3 S hA hD hT1
     have hres : res = va := by simp [res, hxa, hxb]
     rw [hres]
     exact ⟨r4, eM (eS hr1 (eIF hcond1 (eS hr2 (eIT hcond2 (eS hr3 hr4))))) (by omega)⟩
   · have hcond2 : (r2.cmp == 1) = false := by
      simp [hc2, z7, hxb]; split_ifs <;> decide
     obtain ⟨r3, hr3⟩ := jj dst r2 S hD
     obtain ⟨r4, hr4⟩ := xd hxd hx1 hd1 vx.bits r3 S hX hD hT1
     have hres : res = vx := by simp [res, hxa, hxb]
     rw [hres]
     exact ⟨r4, eM (eS hr1 (eIF hcond1 (eS hr2 (eIF hcond2 (eS hr3 hr4))))) (by omega)⟩
inductive W where
 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | qa | qb
 | qc | qd | qe | qf | qg | qh | qi
 | qj | qk | ql | qm
 | qn | qo | qp
 | qq | qr | qt | qu | qv | qw | qx | qy | qz | k0 | ka
 | kb | kc | kd
 | ke | kf | kg | kh | ki | kj | kk | kl | km
 | kn | ko | kp | kq | kr | ks | kt | ku | kv
 deriving DecidableEq
def allW : List W := [
 .q3, .q4, .q5, .q6, .q7, .q8, .q9, .qa, .qb,
 .qc, .qd, .qe, .qf, .qg, .qh, .qi,
 .qj, .qk, .ql, .qm,
 .qn, .qo, .qp,
 .qq, .qr, .qt, .qu, .qv, .qw, .qx, .qy, .qz, .k0, .ka,
 .kb, .kc, .kd,
 .ke, .kf, .kg, .kh, .ki, .kj, .kk, .kl, .km,
 .kn, .ko, .kp, .kq, .kr, .ks, .kt, .ku, .kv
]
private lemma y9 (w : W) : w ∈ allW := by
 cases w <;> decide
instance : Fintype W :=
 ⟨allW.toFinset, fun w => List.mem_toFinset.mpr (y9 w)⟩
abbrev ju := jt W
abbrev zl := zr W
def jl (w : W) : Bool :=
 match w with
 | .kn | .ko | .kp | .kq | .kr | .ks | .kt | .ku | .kv => true
 | _ => false
def tempsEmpty (S : zl) : Prop :=
 S .kn = [] ∧ S .ko = [] ∧ S .kp = [] ∧ S .kq = [] ∧
 S .kr = [] ∧ S .ks = [] ∧ S .kt = [] ∧ S .ku = [] ∧ S .kv = []
lemma tempsEmpty_update {S : zl} {w : W} {v : List (Option Bool)}
  (hT : tempsEmpty S) (hw : jl w = false) :
  tempsEmpty (update S w v) := by
 obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hT
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (rw [update_of_ne (by intro h; rw [← h] at hw; simp [jl] at hw)]; assumption)
def holdsLC (s : List (Option Bool)) (xs : List ℕ) : Prop :=
 s = xs.flatMap (fun n => none :: n.bits.map some)
lemma wp?_isSome_false (xs : List ℕ) :
  zh (xs.flatMap (fun x => none :: x.bits.map some)).head? = false := by
 cases xs <;> simp [zh]
lemma jn (n : ℕ) :
  (n.bits.map some).head?.isSome = decide (n ≠ 0) := by
 cases n with
 | zero => simp
 | succ k =>
  have hne : (k + 1).bits ≠ [] := by
   intro h0
   have := bitsVal_bits (k + 1)
   rw [h0, bitsVal] at this
   omega
  cases hb : (k + 1).bits with
  | nil => exact absurd hb hne
  | cons b bs => simp
def v4 (src dst : W) : ju :=
 seqs [z0 dst, jg src .kv, jg .kv dst]
lemma y1 {src dst : W} (h1 : src ≠ dst) (hs : src ≠ .kv) (hd : dst ≠ .kv)
  (n : ℕ) (old : List (Option Bool)) (r : Reg) (S : zl)
  (hS : S src = n.bits.map some) (hD : S dst = old) (hT : S .kv = []) :
  ∃ r', EB (v4 src dst) (r, S) (3 * old.length + 8 * n.bits.length + 6)
   (r', update (update S src []) dst (n.bits.map some)) := by
 obtain ⟨r1, hr1⟩ := z1 dst r S
 rw [hD] at hr1
 let S1 := update S dst []
 obtain ⟨r2, hr2⟩ := jh hs n.bits [] [] (by simp [zh]) r1 S1
  (by simp [S1, h1, hS]) (by simp [S1, hd.symm, hT])
 let S2 := update (update S1 src []) .kv (n.bits.reverse.map some ++ [])
 obtain ⟨r3, hr3⟩ := jh hd.symm n.bits.reverse [] [] (by simp [zh]) r2 S2
  (by simp [S2]) (by simp [S2, hd, h1.symm, S1])
 have hu : update (update S2 .kv []) dst (n.bits.reverse.reverse.map some ++ []) =
   update (update S src []) dst (n.bits.map some) := by
  funext j
  by_cases j1 : j = dst; · subst j1; simp
  by_cases j2 : j = src; · subst j2; simp [S2, j1, hs]
  by_cases j3 : j = .kv; · subst j3; simp [j1, j2, hT]
  simp [j1, j2, j3, S2, S1]
 rw [hu] at hr3
 exact ⟨r3, eM (eS hr1 (eS hr2 hr3)) (by simp [List.length_reverse]; omega)⟩
def zc (src dst : W) : ju :=
 .seq (z0 dst) (xf src dst .kv)
lemma zm {src dst : W} (h1 : src ≠ dst) (hs : src ≠ .kv) (hd : dst ≠ .kv)
  (n : ℕ) (old : List (Option Bool)) (r : Reg) (S : zl)
  (hS : S src = n.bits.map some) (hD : S dst = old) (hT : S .kv = []) :
  ∃ r', EB (zc src dst) (r, S) (3 * old.length + 9 * n.bits.length + 6)
   (r', update S dst (n.bits.map some)) := by
 obtain ⟨r1, hr1⟩ := z1 dst r S
 rw [hD] at hr1
 let S1 := update S dst []
 obtain ⟨r2, hr2⟩ := xd h1 hs hd n.bits r1 S1
  (by simp [S1, h1, hS]) (by simp [S1]) (by simp [S1, hd.symm, hT])
 have hu : update S1 dst (n.bits.map some) = update S dst (n.bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S1]
 rw [hu] at hr2
 exact ⟨r2, eM (eS hr1 hr2) (by omega)⟩
def zw (a b : W) : ju := yg a b .kt .ku .kv
lemma j0 {a b : W} (ha : jl a = false) (hb : jl b = false)
  (m n : ℕ) (r : Reg) (S : zl)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some) (hT : tempsEmpty S) :
  ∃ r', EB (zw a b) (r, S) (13 * (m.bits.length + n.bits.length) + 12) (r', S) ∧
   r'.cmp = z7 m n := by
 obtain ⟨_, _, _, _, _, _, h6, h7, h8⟩ := hT
 exact yc
  (by intro h; subst h; cases ha) (by intro h; subst h; cases ha) (by intro h; subst h; cases ha)
  (by intro h; subst h; cases hb) (by intro h; subst h; cases hb) (by intro h; subst h; cases hb)
  (by decide) (by decide) (by decide) m n r S hA hB h6 h7 h8
def zp (dst src : W) : ju :=
 seqs [xf src .ku .kv, yt dst .ku .kv]
lemma ji {dst src : W} (hne : dst ≠ src)
  (hd : jl dst = false) (hs : jl src = false)
  (m n : ℕ) (r : Reg) (S : zl)
  (hD : S dst = m.bits.map some) (hS : S src = n.bits.map some) (hT : tempsEmpty S) :
  ∃ r', EB (zp dst src) (r, S) (50 * (m.bits.length + n.bits.length + 1))
   (r', update S dst ((m + n).bits.map some)) := by
 obtain ⟨_, _, _, _, _, _, _, h7, h8⟩ := hT
 have hd7 : dst ≠ .ku := by intro h; subst h; cases hd
 have hd8 : dst ≠ .kv := by intro h; subst h; cases hd
 have hs7 : src ≠ .ku := by intro h; subst h; cases hs
 have hs8 : src ≠ .kv := by intro h; subst h; cases hs
 obtain ⟨r1, hr1⟩ := xd hs7 hs8 (by decide) n.bits r S hS h7 h8
 let S1 := update S .ku (n.bits.map some)
 obtain ⟨r2, hr2⟩ := yy hd7 hd8 (by decide) m n r1 S1
  (by simp [S1, hd7, hD]) (by simp [S1]) (by simp [S1, h8])
 have hu : update (update S1 .ku []) dst ((m + n).bits.map some) =
   update S dst ((m + n).bits.map some) := by
  ext j
  by_cases j1 : j = dst; · subst j1; simp
  by_cases j2 : j = .ku; · subst j2; simp [j1, h7]
  simp [j1, j2, S1]
 rw [hu] at hr2
 exact ⟨r2, eM (eS hr1 hr2) (by omega)⟩
def ja (dst src : W) : ju :=
 seqs [xf src .ku .kv, xz dst .ku .kv]
lemma xo {dst src : W} (hne : dst ≠ src)
  (hd : jl dst = false) (hs : jl src = false)
  (m n : ℕ) (hle : n ≤ m) (r : Reg) (S : zl)
  (hD : S dst = m.bits.map some) (hS : S src = n.bits.map some) (hT : tempsEmpty S) :
  ∃ r', EB (ja dst src) (r, S) (35 * (m.bits.length + n.bits.length + 1))
   (r', update S dst ((m - n).bits.map some)) := by
 obtain ⟨_, _, _, _, _, _, _, h7, h8⟩ := hT
 have hd7 : dst ≠ .ku := by intro h; subst h; cases hd
 have hd8 : dst ≠ .kv := by intro h; subst h; cases hd
 have hs7 : src ≠ .ku := by intro h; subst h; cases hs
 have hs8 : src ≠ .kv := by intro h; subst h; cases hs
 obtain ⟨r1, hr1⟩ := xd hs7 hs8 (by decide) n.bits r S hS h7 h8
 let S1 := update S .ku (n.bits.map some)
 obtain ⟨r2, hr2⟩ := v0 hd7 hd8 (by decide) m n hle r1 S1
  (by simp [S1, hd7, hD]) (by simp [S1]) (by simp [S1, h8])
 have hu : update (update S1 .ku []) dst ((m - n).bits.map some) =
   update S dst ((m - n).bits.map some) := by
  ext j
  by_cases j1 : j = dst; · subst j1; simp
  by_cases j2 : j = .ku; · subst j2; simp [j1, h7]
  simp [j1, j2, S1]
 rw [hu] at hr2
 exact ⟨r2, eM (eS hr1 hr2) (by omega)⟩
def z9 (a b dst : W) : ju :=
 seqs [z0 dst, xf a .kr .kv, pMulC .kr b dst .ks .kt .kv]
lemma zq {a b dst : W} (hab : a ≠ b) (had : a ≠ dst) (hbd : b ≠ dst)
  (ha : jl a = false) (hb : jl b = false) (hd : jl dst = false)
  (m n : ℕ) (old : List (Option Bool)) (r : Reg) (S : zl)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some) (hD : S dst = old) (hT : tempsEmpty S) :
  ∃ r', EB (z9 a b dst) (r, S)
   (3 * old.length + 100 * (m.bits.length + 1) * (m.bits.length + n.bits.length + 1))
   (r', update S dst ((m * n).bits.map some)) := by
 obtain ⟨_, _, _, _, h4, h5, h6, _, h8⟩ := hT
 have ha4 : a ≠ .kr := by intro h; subst h; cases ha
 have ha8 : a ≠ .kv := by intro h; subst h; cases ha
 have hb4 : b ≠ .kr := by intro h; subst h; cases hb
 have hb5 : b ≠ .ks := by intro h; subst h; cases hb
 have hb6 : b ≠ .kt := by intro h; subst h; cases hb
 have hb8 : b ≠ .kv := by intro h; subst h; cases hb
 have hd4 : dst ≠ .kr := by intro h; subst h; cases hd
 have hd5 : dst ≠ .ks := by intro h; subst h; cases hd
 have hd6 : dst ≠ .kt := by intro h; subst h; cases hd
 have hd8 : dst ≠ .kv := by intro h; subst h; cases hd
 obtain ⟨r0, hr0⟩ := z1 dst r S
 rw [hD] at hr0
 let S0 := update S dst []
 obtain ⟨r1, hr1⟩ := xd ha4 ha8 (by decide) m.bits r0 S0
  (by simp [S0, had, hA]) (by simp [S0, hd4.symm, h4]) (by simp [S0, hd8.symm, h8])
 let S1 := update S0 .kr (m.bits.map some)
 obtain ⟨r2, hr2⟩ := eb_mulC hb4.symm hd4.symm (by decide) (by decide) (by decide)
  hbd hb5 hb6 hb8 hd5 hd6 hd8 (by decide) (by decide) (by decide)
  m n r1 S1
  (by simp [S1]) (by simp [S1, hb4, S0, hbd, hB]) (by simp [S1, hd4, S0])
  (by simp [S1, S0, hd5.symm, h5]) (by simp [S1, S0, hd6.symm, h6]) (by simp [S1, S0, hd8.symm, h8])
 have hu : update (update S1 .kr []) dst ((m * n).bits.map some) =
   update S dst ((m * n).bits.map some) := by
  ext j
  by_cases j1 : j = dst; · subst j1; simp
  by_cases j2 : j = .kr; · subst j2; simp [j1, h4]
  simp [j1, j2, S1, S0]
 rw [hu] at hr2
 exact ⟨r2, eM (eS hr0 (eS hr1 hr2)) (by nlinarith)⟩
def ze (a b q rm : W) : ju :=
 seqs [z0 q, z0 rm, xf a .kq .kv, pDivModC .kq b q rm .kr .ks .kt .kv]
lemma zx {a b q rm : W}
  (haq : a ≠ q) (harm : a ≠ rm) (hbq : b ≠ q) (hbrm : b ≠ rm) (hqrm : q ≠ rm)
  (ha : jl a = false) (hb : jl b = false) (hq : jl q = false) (hrm : jl rm = false)
  (m n : ℕ) (hn : 0 < n) (oq orm : List (Option Bool)) (r : Reg) (S : zl)
  (hA : S a = m.bits.map some) (hB : S b = n.bits.map some)
  (hQ : S q = oq) (hRM : S rm = orm) (hT : tempsEmpty S) :
  ∃ r', EB (ze a b q rm) (r, S)
   (3 * (oq.length + orm.length) + 100 * (m.bits.length + 1) * (m.bits.length + n.bits.length + 1))
   (r', update (update S q ((m / n).bits.map some)) rm ((m % n).bits.map some)) := by
 obtain ⟨_, _, _, h3, h4, h5, h6, _, h8⟩ := hT
 have ha3 : a ≠ .kq := by intro h; subst h; cases ha
 have ha8 : a ≠ .kv := by intro h; subst h; cases ha
 have hb3 : b ≠ .kq := by intro h; subst h; cases hb
 have hb4 : b ≠ .kr := by intro h; subst h; cases hb
 have hb5 : b ≠ .ks := by intro h; subst h; cases hb
 have hb6 : b ≠ .kt := by intro h; subst h; cases hb
 have hb8 : b ≠ .kv := by intro h; subst h; cases hb
 have hq3 : q ≠ .kq := by intro h; subst h; cases hq
 have hq4 : q ≠ .kr := by intro h; subst h; cases hq
 have hq5 : q ≠ .ks := by intro h; subst h; cases hq
 have hq6 : q ≠ .kt := by intro h; subst h; cases hq
 have hq8 : q ≠ .kv := by intro h; subst h; cases hq
 have hm3 : rm ≠ .kq := by intro h; subst h; cases hrm
 have hm4 : rm ≠ .kr := by intro h; subst h; cases hrm
 have hm5 : rm ≠ .ks := by intro h; subst h; cases hrm
 have hm6 : rm ≠ .kt := by intro h; subst h; cases hrm
 have hm8 : rm ≠ .kv := by intro h; subst h; cases hrm
 obtain ⟨r0, hr0⟩ := z1 q r S
 rw [hQ] at hr0
 let S0 := update S q []
 obtain ⟨r1, hr1⟩ := z1 rm r0 S0
 have hS0rm : S0 rm = orm := by simp [S0, hqrm.symm, hRM]
 rw [hS0rm] at hr1
 let S1 := update S0 rm []
 obtain ⟨r2, hr2⟩ := xd ha3 ha8 (by decide) m.bits r1 S1
  (by simp [S1, S0, harm, haq, hA])
  (by simp [S1, S0, hm3.symm, hq3.symm, h3])
  (by simp [S1, S0, hm8.symm, hq8.symm, h8])
 let S2 := update S1 .kq (m.bits.map some)
 obtain ⟨r3, hr3⟩ := eb_divModC hb3.symm hq3.symm hm3.symm
  (by decide) (by decide) (by decide) (by decide)
  hbq hbrm hb4 hb5 hb6 hb8 hqrm hq4 hq5 hq6 hq8 hm4 hm5 hm6 hm8
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  m n hn r2 S2
  (by simp [S2]) (by simp [S2, S1, S0, hb3, hbrm, hbq, hB])
  (by simp [S2, S1, S0, hq3, hqrm]) (by simp [S2, S1, hm3])
  (by simp [S2, S1, S0, hm4.symm, hq4.symm, h4])
  (by simp [S2, S1, S0, hm5.symm, hq5.symm, h5])
  (by simp [S2, S1, S0, hm6.symm, hq6.symm, h6])
  (by simp [S2, S1, S0, hm8.symm, hq8.symm, h8])
 have hu : update (update (update S2 .kq []) q ((m / n).bits.map some)) rm ((m % n).bits.map some) =
   update (update S q ((m / n).bits.map some)) rm ((m % n).bits.map some) := by
  ext j
  by_cases j1 : j = rm; · subst j1; simp
  by_cases j2 : j = q; · subst j2; simp [j1]
  by_cases j3 : j = .kq; · subst j3; simp [j1, j2, h3]
  simp [j1, j2, j3, S2, S1, S0]
 rw [hu] at hr3
 exact ⟨r3, eM (eS hr0 (eS hr1 (eS hr2 hr3))) (by nlinarith)⟩
def je (src lst : W) : ju := wl src lst .kv
def vl (lst dst : W) : ju := pPopList lst dst .kv
def yk (x a b dst : W) : ju :=
 .seq (z0 dst) (pSwapNat x a b dst .kt .ku .kv)
def ym : ju := seqs (allW.map z0)
lemma jv {src lst : W} (hne : src ≠ lst)
  (hs : jl src = false) (hl : jl lst = false)
  (n : ℕ) (xs : List ℕ) (r : Reg) (S : zl)
  (hS : S src = n.bits.map some) (hL : S lst = xs.flatMap (fun x => none :: x.bits.map some))
  (hT : tempsEmpty S) :
  ∃ r', EB (je src lst) (r, S) (9 * n.bits.length + 5)
   (r', update S lst ((n :: xs).flatMap (fun x => none :: x.bits.map some))) := by
 have hs8 : src ≠ .kv := by intro h; subst h; cases hs
 have hl8 : lst ≠ .kv := by intro h; subst h; cases hl
 obtain ⟨r', hr'⟩ := eb_pushList hne hs8 hl8 n.bits
  (xs.flatMap (fun x => none :: x.bits.map some)) r S hS hL hT.2.2.2.2.2.2.2.2
 exact ⟨r', by simpa [je, List.flatMap_cons] using hr'⟩
lemma y4 {lst dst : W} (hne : lst ≠ dst)
  (hl : jl lst = false) (hd : jl dst = false)
  (n : ℕ) (xs : List ℕ) (r : Reg) (S : zl)
  (hL : S lst = (n :: xs).flatMap (fun x => none :: x.bits.map some))
  (hD : S dst = []) (hT : tempsEmpty S) :
  ∃ r', EB (vl lst dst) (r, S) (8 * n.bits.length + 7)
   (r', update (update S lst (xs.flatMap (fun x => none :: x.bits.map some)))
    dst (n.bits.map some)) := by
 have hl8 : lst ≠ .kv := by intro h; subst h; cases hl
 have hd8 : dst ≠ .kv := by intro h; subst h; cases hd
 exact eb_popList hne hl8 hd8 n.bits
  (xs.flatMap (fun x => none :: x.bits.map some))
  (wp?_isSome_false xs) r S (by simpa [List.flatMap_cons] using hL) hD
  hT.2.2.2.2.2.2.2.2
lemma kz {x a b dst : W}
  (hxd : x ≠ dst) (had : a ≠ dst) (hbd : b ≠ dst)
  (hx : jl x = false) (ha : jl a = false) (hb : jl b = false) (hd : jl dst = false)
  (vx va vb : ℕ) (old : List (Option Bool)) (r : Reg) (S : zl)
  (hX : S x = vx.bits.map some) (hA : S a = va.bits.map some) (hB : S b = vb.bits.map some)
  (hD : S dst = old) (hT : tempsEmpty S) :
  let res := if vx = va then vb else if vx = vb then va else vx
  ∃ r', EB (yk x a b dst) (r, S)
   (3 * old.length + 40 * (vx.bits.length + va.bits.length + vb.bits.length + 1) + 2)
   (r', update S dst (res.bits.map some)) := by
 intro res
 obtain ⟨r0, hr0⟩ := z1 dst r S
 rw [hD] at hr0
 let S0 := update S dst []
 have hT0 : tempsEmpty S0 := tempsEmpty_update hT hd
 obtain ⟨_, _, _, _, _, _, h6, h7, h8⟩ := hT0
 obtain ⟨r1, hr1⟩ := eb_swapNat
  (by intro h; subst h; cases hx) (by intro h; subst h; cases hx) (by intro h; subst h; cases hx)
  (by intro h; subst h; cases ha) (by intro h; subst h; cases ha) (by intro h; subst h; cases ha)
  (by intro h; subst h; cases hb) (by intro h; subst h; cases hb) (by intro h; subst h; cases hb)
  (by decide) (by decide) (by decide) hxd had hbd
  (by intro h; subst h; cases hd) (by intro h; subst h; cases hd) (by intro h; subst h; cases hd)
  vx va vb r0 S0
  (by simp [S0, hxd, hX]) (by simp [S0, had, hA]) (by simp [S0, hbd, hB])
  (by simp [S0]) h6 h7 h8
 have hu : update S0 dst (res.bits.map some) = update S dst (res.bits.map some) := by
  ext j; by_cases hj : j = dst <;> simp [hj, S0]
 rw [hu] at hr1
 exact ⟨r1, eM (eS hr0 hr1) (by omega)⟩
private lemma wx (ws : List W) (r : Reg) (S : zl) :
  ∃ r', EB (seqs (ws.map z0)) (r, S)
   (ws.foldr (fun w acc => 3 * (S w).length + 2 + acc) 0)
   (r', fun w => if w ∈ ws then [] else S w) := by
 induction ws generalizing r S with
 | nil =>
  exact ⟨r, by simpa [seqs] using eNp r S⟩
 | cons w ws' ih =>
  cases ws' with
  | nil =>
   obtain ⟨r', hr'⟩ := z1 w r S
   have hu : update S w [] = fun x => if x ∈ [w] then [] else S x := by
    ext x; by_cases hx : x = w <;> simp [hx]
   rw [hu] at hr'
   exact ⟨r', by simpa [seqs] using hr'⟩
  | cons w2 ws'' =>
   obtain ⟨r1, hr1⟩ := z1 w r S
   let S1 := update S w []
   obtain ⟨r2, hr2⟩ := ih r1 S1
   have hbd : (w2 :: ws'').foldr (fun u acc => 3 * (S1 u).length + 2 + acc) 0 ≤
     (w2 :: ws'').foldr (fun u acc => 3 * (S u).length + 2 + acc) 0 := by
    clear ih hr1 hr2
    induction (w2 :: ws'') with
    | nil => simp
    | cons u us ihu =>
     have hle : (S1 u).length ≤ (S u).length := by
      by_cases h : u = w <;> simp [S1, h]
     simp only [List.foldr_cons]; omega
   have hu : (fun x => if x ∈ w2 :: ws'' then [] else S1 x) =
     (fun x => if x ∈ w :: w2 :: ws'' then [] else S x) := by
    ext x
    by_cases h1 : x = w; · subst h1; simp [S1]
    by_cases h2 : x ∈ w2 :: ws'' <;> simp [h1, h2, S1]
   rw [hu] at hr2
   exact ⟨r2, eM (eS hr1 hr2) (by dsimp only [List.foldr_cons] at hbd ⊢; omega)⟩
lemma yv (L : ℕ) (r : Reg) (S : zl) (hbd : ∀ w : W, (S w).length ≤ L) :
  ∃ r', EB ym (r, S) (allW.length * (3 * L + 2)) (r', fun _ => []) := by
 obtain ⟨r', hr'⟩ := wx allW r S
 have hu : (fun w => if w ∈ allW then [] else S w) = fun _ => [] := by
  ext w; simp [y9 w]
 rw [hu] at hr'
 have hle : allW.foldr (fun w acc => 3 * (S w).length + 2 + acc) 0 ≤ allW.length * (3 * L + 2) := by
  have : ∀ (ws : List W), ws.foldr (fun w acc => 3 * (S w).length + 2 + acc) 0 ≤ ws.length * (3 * L + 2) := by
   intro ws; induction ws with
   | nil => simp
   | cons w ws' ih =>
    have hw := hbd w
    simp only [List.foldr_cons, List.length_cons, add_mul, one_mul]; omega
  exact this allW
 exact ⟨r', eM hr' hle⟩
private abbrev wn {a b : W} : a = b → W.noConfusionType False a b := W.noConfusion
private abbrev tU := @tempsEmpty_update
private abbrev bL := @bits_length_le_of_lt
lemma za : ((1 : ℕ).bits.map some).head?.isSome = true := by
 decide
lemma z4 {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
 rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
 exact Nat.size_le_size h
def jk (flag : W) (body : ju) : ju :=
 .seq (z6 flag) (.while (fun r => r.a.isSome) (.seq body (z6 flag)))
def xt (w : W) (p q : ju) : ju :=
 .seq (z6 w) (.ite (fun r => r.a.isSome) p q)
lemma jw {w : W} {p q : ju} {r : Reg} {S : zl} {B : ℕ} {s' : Reg × zl}
  (h0 : S w = (0 : ℕ).bits.map some) (hq : EB q ({ r with a := none }, S) B s') :
  EB (xt w p q) (r, S) (2 + B) s' := by
 have hpk : EB (z6 w) (r, S) 1 ({ r with a := none }, S) := by
  simpa [h0] using ePk w (fun r x => { r with a := x }) r S
 exact eM (eS hpk (eIF (by simp) hq)) (by omega)
lemma jq {w : W} {p q : ju} {n : ℕ} {r : Reg} {S : zl} {B : ℕ} {s' : Reg × zl}
  (hn : 0 < n) (hw : S w = n.bits.map some) (hp : EB p ({ r with a := (n.bits.map some).head? }, S) B s') :
  EB (xt w p q) (r, S) (2 + B) s' := by
 have his : (n.bits.map some).head?.isSome = true := by
  rw [jn]; exact decide_eq_true (by omega)
 have hpk : EB (z6 w) (r, S) 1 ({ r with a := (n.bits.map some).head? }, S) := by
  simpa [hw] using ePk w (fun r x => { r with a := x }) r S
 exact eM (eS hpk (eIT his hp)) (by omega)
def kw : ju :=
 seqs [
  z8 .qn 1,
  z8 .ke 2,
  z8 .kf 2,
  zw .q9 .kf,
  .ite (fun r => r.cmp == 0)
   (z0 .qn)
   (seqs [
    z8 .ki 1,
    jk .ki (seqs [
     zc .ke .kj,
     z9 .ke .kj .kf,
     zw .q9 .kf,
     .ite (fun r => r.cmp == 0)
      (z0 .ki)
      (seqs [
       ze .q9 .ke .kg .kh,
       xt .kh
        (jo .ke .kv)
        (seqs [z0 .qn, z0 .ki])
      ])
    ])
   ]),
  z0 .ke, z0 .kf, z0 .kg, z0 .kh, z0 .ki, z0 .kj
 ]
lemma eb_isPrime (p L : ℕ) (hp_lt : p + 2 < 2 ^ L) (hL : 2 ≤ L)
   (r : Reg) (S : zl)
   (hP : S .q9 = p.bits.map some)
   (hF : S .qn = [])
   (h0 : S .ke = []) (h1 : S .kf = []) (h2 : S .kg = [])
   (h3 : S .kh = []) (h4 : S .ki = []) (h5 : S .kj = [])
   (hT : tempsEmpty S) :
   ∃ r', EB kw (r, S) (700 * (p + 2) * (L + 1) ^ 2)
    (r', update S .qn ((if zy p then 1 else 0 : ℕ).bits.map some)) := by
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have h2_len : (2 : ℕ).bits.length ≤ L := by rw [show (2 : ℕ).bits.length = 2 by decide]; omega
 have h1_len : (1 : ℕ).bits.length = 1 := by decide
 have hloop : ∀ (k d : ℕ) (r : Reg) (T : zl),
    p + 1 - d = k → 2 ≤ d → d ≤ p + 1 →
    T .q9 = p.bits.map some →
    T .qn = (1 : ℕ).bits.map some →
    T .ke = d.bits.map some →
    T .ki = (1 : ℕ).bits.map some →
    (T .kf).length ≤ 2 * L → (T .kg).length ≤ L → (T .kh).length ≤ L → (T .kj).length ≤ L →
    tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome)
      (.seq (seqs [
        zc .ke .kj,
        z9 .ke .kj .kf,
        zw .q9 .kf,
        .ite (fun r => r.cmp == 0)
          (z0 .ki)
          (seqs [
           ze .q9 .ke .kg .kh,
           xt .kh
            (jo .ke .kv)
            (seqs [z0 .qn, z0 .ki])
          ])
      ]) (z6 .ki)))
      ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
      (600 * (k + 1) * (L + 1) ^ 2)
      (r', T') ∧
    T' .qn = (if jb p d then 1 else 0 : ℕ).bits.map some ∧
    T' .ki = [] ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ 2 * L ∧
    (T' .kg).length ≤ L ∧ (T' .kh).length ≤ L ∧ (T' .kj).length ≤ L ∧
    tempsEmpty T' ∧
    ∀ w, w ≠ .qn → w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → T' w = T w := by
   intro k
   induction k with
   | zero =>
    intro d r T hk hd hdp hTp hTf hTd hT4 hT1 hT2 hT3 hT5 hTT
    have hdeq : d = p + 1 := by omega
    have hdd : d * d > p := by nlinarith
    have hd_len : d.bits.length ≤ L := bL (by omega)
    have hdd_len : (d * d).bits.length ≤ 2 * L :=
      bL (by rw [Nat.mul_comm 2 L, pow_mul, pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
    obtain ⟨r1, hr1⟩ := zm wn wn wn d (T .kj) { r with a := ((1 : ℕ).bits.map some).head? } T hTd rfl hTT.2.2.2.2.2.2.2.2
    let T1 := update T .kj (d.bits.map some)
    obtain ⟨r2, hr2⟩ := zq (a := .ke) (b := .kj) (dst := .kf) wn wn wn rfl rfl rfl d d (T1 .kf) r1 T1
      (by simp [T1, hTd]) (by simp [T1]) rfl (tU hTT rfl)
    let T2 := update T1 .kf ((d * d).bits.map some)
    obtain ⟨r3, hr3, hcmp⟩ := j0 (a := .q9) (b := .kf) rfl rfl p (d * d) r2 T2
      (by simp [T2, T1, hTp]) (by simp [T2]) (tU (tU hTT rfl) rfl)
    have hcond : (r3.cmp == 0) = true := by simp [hcmp, z7, hdd]
    obtain ⟨r4, hr4⟩ := z1 .ki r3 T2
    let T3 := update T2 .ki []
    have hpk : EB (z6 .ki) (r4, T3) 1 ({ r4 with a := none }, T3) := by
      simpa [T3] using ePk .ki (fun r x => { r with a := x }) r4 T3
    have haux : jb p d = true := by unfold jb; rw [if_pos hdd]
    refine ⟨{ r4 with a := none }, T3,
      eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIT hcond hr4)))) hpk) (z5 (by simp))) ?_,
      ?_, by simp [T3], ?_, ?_, ?_, ?_, ?_,
      tU (tU (tU hTT rfl) rfl) rfl, ?_⟩
    · have hT4l : (T2 .ki).length = 1 := by simp [T2, T1, hT4, h1_len]
      have hT1l : (T1 .kf).length ≤ 2 * L := by simpa [T1] using hT1
      rw [hT4l]; nlinarith only [hT5, hT1l, hd_len, hdd_len, hp_len, hL]
    · simp [T3, T2, T1, hTf, haux]
    · simp [T3, T2, T1, hTd, hd_len]
    · simp [T3, T2, hdd_len]
    · simp [T3, T2, T1, hT2]
    · simp [T3, T2, T1, hT3]
    · simp [T3, T2, T1, hd_len]
    · intro w w1 w2 w3 w4 w5 w6 w7; simp [T3, T2, T1, w2, w3, w6, w7]
   | succ k ih =>
    intro d r T hk hd hdp hTp hTf hTd hT4 hT1 hT2 hT3 hT5 hTT
    have hd_len : d.bits.length ≤ L := bL (by omega)
    have hdd_len : (d * d).bits.length ≤ 2 * L :=
      bL (by rw [Nat.mul_comm 2 L, pow_mul, pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))
    obtain ⟨r1, hr1⟩ := zm wn wn wn d (T .kj) { r with a := ((1 : ℕ).bits.map some).head? } T hTd rfl hTT.2.2.2.2.2.2.2.2
    let T1 := update T .kj (d.bits.map some)
    obtain ⟨r2, hr2⟩ := zq (a := .ke) (b := .kj) (dst := .kf) wn wn wn rfl rfl rfl d d (T1 .kf) r1 T1
      (by simp [T1, hTd]) (by simp [T1]) rfl (tU hTT rfl)
    let T2 := update T1 .kf ((d * d).bits.map some)
    obtain ⟨r3, hr3, hcmp⟩ := j0 (a := .q9) (b := .kf) rfl rfl p (d * d) r2 T2
      (by simp [T2, T1, hTp]) (by simp [T2]) (tU (tU hTT rfl) rfl)
    by_cases hdd : d * d > p
    · have hcond : (r3.cmp == 0) = true := by simp [hcmp, z7, hdd]
      obtain ⟨r4, hr4⟩ := z1 .ki r3 T2
      let T3 := update T2 .ki []
      have hpk : EB (z6 .ki) (r4, T3) 1 ({ r4 with a := none }, T3) := by
        simpa [T3] using ePk .ki (fun r x => { r with a := x }) r4 T3
      have haux : jb p d = true := by unfold jb; rw [if_pos hdd]
      refine ⟨{ r4 with a := none }, T3,
        eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIT hcond hr4)))) hpk) (z5 (by simp))) ?_,
        by simp [T3, T2, T1, hTf, haux], by simp [T3],
        by simp [T3, T2, T1, hTd, hd_len], by simp [T3, T2, hdd_len],
        by simp [T3, T2, T1, hT2], by simp [T3, T2, T1, hT3], by simp [T3, T2, T1, hd_len],
        tU (tU (tU hTT rfl) rfl) rfl,
        fun w _ w2 w3 _ _ w6 w7 => by simp [T3, T2, T1, w2, w3, w6, w7]⟩
      · have hT4l : (T2 .ki).length = 1 := by simp [T2, T1, hT4, h1_len]
        have hT1l : (T1 .kf).length ≤ 2 * L := by simpa [T1] using hT1
        rw [hT4l]; nlinarith only [hT5, hT1l, hd_len, hdd_len, hp_len, hL]
    · have hcond : (r3.cmp == 0) = false := by
        simp [hcmp, z7, hdd]; split_ifs <;> decide
      obtain ⟨r4, hr4⟩ := zx (a := .q9) (b := .ke) (q := .kg) (rm := .kh)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        rfl rfl rfl rfl p d (by omega) (T2 .kg) (T2 .kh) r3 T2
        (by simp [T2, T1, hTp]) (by simp [T2, T1, hTd]) rfl rfl
        (tU (tU hTT rfl) rfl)
      let T3 := update (update T2 .kg ((p / d).bits.map some)) .kh ((p % d).bits.map some)
      have hT3_te : tempsEmpty T3 :=
        tU (tU (tU (tU hTT rfl) rfl) rfl) rfl
      have hq_len : (p / d).bits.length ≤ L := (z4 (Nat.div_le_self p d)).trans hp_len
      have hr_len : (p % d).bits.length ≤ L := (z4 (Nat.mod_le p d)).trans hp_len
      by_cases hdv : p % d = 0
      · obtain ⟨r5, hr5⟩ := z1 .qn { r4 with a := none } T3
        let T4 := update T3 .qn []
        obtain ⟨r6, hr6⟩ := z1 .ki r5 T4
        let T5 := update T4 .ki []
        have hif := jw (w := .kh) (p := jo .ke .kv) (q := .seq (z0 .qn) (z0 .ki))
          (by simp [T3, hdv]) (eS hr5 hr6)
        have hpk : EB (z6 .ki) (r6, T5) 1 ({ r6 with a := none }, T5) := by
          simpa [T5] using ePk .ki (fun r x => { r with a := x }) r6 T5
        have haux : jb p d = false := by unfold jb; rw [if_neg hdd, if_pos hdv]
        refine ⟨{ r6 with a := none }, T5,
          eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIF hcond (eS hr4 hif))))) hpk) (z5 (by simp))) ?_,
          by simp [T5, T4, haux], by simp [T5],
          by simp [T5, T4, T3, T2, T1, hTd, hd_len], by simp [T5, T4, T3, T2, hdd_len],
          by simp [T5, T4, T3, hq_len], by simp [T5, T4, T3, hr_len], by simp [T5, T4, T3, T2, T1, hd_len],
          tU (tU hT3_te rfl) rfl,
          fun w w1 w2 w3 w4 w5 w6 w7 => by simp [T5, T4, T3, T2, T1, w1, w3, w4, w5, w6, w7]⟩
        · have h1l : (T1 .kf).length ≤ 2 * L := by simpa [T1] using hT1
          have h2l : (T2 .kg).length ≤ L := by simpa [T2, T1] using hT2
          have h3l : (T2 .kh).length ≤ L := by simpa [T2, T1] using hT3
          have hfl : (T3 .qn).length = 1 := by simp [T3, T2, T1, hTf, h1_len]
          have h4l : (T4 .ki).length = 1 := by simp [T4, T3, T2, T1, hT4, h1_len]
          rw [hfl, h4l]; nlinarith only [hT5, h1l, h2l, h3l, hd_len, hdd_len, hp_len, hL]
      · obtain ⟨r5, hr5⟩ := xm (dst := .ke) (tmp := .kv) wn d { r4 with a := ((p % d).bits.map some).head? } T3
          (by simp [T3, T2, T1, hTd]) hT3_te.2.2.2.2.2.2.2.2
        let T4 := update T3 .ke ((d + 1).bits.map some)
        have hif := jq (w := .kh) (p := jo .ke .kv) (q := .seq (z0 .qn) (z0 .ki))
          (by omega) (by simp [T3]) hr5
        have hpk : EB (z6 .ki) (r5, T4) 1 ({ r5 with a := ((1 : ℕ).bits.map some).head? }, T4) := by
          simpa [T4, T3, T2, T1, hT4] using ePk .ki (fun r x => { r with a := x }) r5 T4
        have hdle : d ≤ d * d := Nat.le_mul_self d
        obtain ⟨r', T', hrest, hrf, hr4e, hr0l, hr1l, hr2l, hr3l, hr5l, hrte, hframe⟩ :=
          ih (d + 1) r5 T4 (by omega) (by omega) (by omega)
           (by simp [T4, T3, T2, T1, hTp])
           (by simp [T4, T3, T2, T1, hTf])
           (by simp [T4])
           (by simp [T4, T3, T2, T1, hT4])
           (by simp [T4, T3, T2, hdd_len])
           (by simp [T4, T3, hq_len])
           (by simp [T4, T3, hr_len])
           (by simp [T4, T3, T2, T1, hd_len])
           (tU hT3_te rfl)
        have haux : jb p d = jb p (d + 1) := by
          conv_lhs => unfold jb
          rw [if_neg hdd, if_neg (by simpa using hdv)]
        refine ⟨r', T',
          eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIF hcond (eS hr4 hif))))) hpk) hrest) ?_,
          by rw [haux]; exact hrf, hr4e, hr0l, hr1l, hr2l, hr3l, hr5l, hrte,
          fun w w1 w2 w3 w4 w5 w6 w7 => by
           rw [hframe w w1 w2 w3 w4 w5 w6 w7]
           simp [T4, T3, T2, T1, w2, w3, w4, w5, w7]⟩
        · have h1l : (T1 .kf).length ≤ 2 * L := by simpa [T1] using hT1
          have h2l : (T2 .kg).length ≤ L := by simpa [T2, T1] using hT2
          have h3l : (T2 .kh).length ≤ L := by simpa [T2, T1] using hT3
          nlinarith only [hT5, h1l, h2l, h3l, hd_len, hdd_len, hp_len, hL]
 obtain ⟨s1, hs1⟩ := zb .qn 1 r S
 let S1 := update S .qn ((1 : ℕ).bits.map some)
 obtain ⟨s2, hs2⟩ := zb .ke 2 s1 S1
 let S2 := update S1 .ke ((2 : ℕ).bits.map some)
 obtain ⟨s3, hs3⟩ := zb .kf 2 s2 S2
 let S3 := update S2 .kf ((2 : ℕ).bits.map some)
 obtain ⟨s4, hs4, hcmp⟩ := j0 (a := .q9) (b := .kf) rfl rfl p 2 s3 S3
   (by simp [S3, S2, S1, hP]) (by simp [S3])
   (tU (tU (tU hT rfl) rfl) rfl)
 by_cases hp2 : p < 2
 · have hcond : (s4.cmp == 0) = true := by simp [hcmp, z7, hp2]
   obtain ⟨s5, hs5⟩ := z1 .qn s4 S3
   let S4 := update S3 .qn []
   obtain ⟨c0, hc0⟩ := z1 .ke s5 S4
   obtain ⟨c1, hc1⟩ := z1 .kf c0 (update S4 .ke [])
   obtain ⟨c2, hc2⟩ := z1 .kg c1 (update (update S4 .ke []) .kf [])
   obtain ⟨c3, hc3⟩ := z1 .kh c2 (update (update (update S4 .ke []) .kf []) .kg [])
   obtain ⟨c4, hc4⟩ := z1 .ki c3 (update (update (update (update S4 .ke []) .kf []) .kg []) .kh [])
   obtain ⟨c5, hc5⟩ := z1 .kj c4 (update (update (update (update (update S4 .ke []) .kf []) .kg []) .kh []) .ki [])
   have hu : update (update (update (update (update (update S4 .ke []) .kf []) .kg []) .kh []) .ki []) .kj [] =
      update S .qn ((if zy p then 1 else 0 : ℕ).bits.map some) := by
    have hpb : zy p = false := by unfold zy; rw [if_pos hp2]
    rw [hpb]; funext w
    by_cases w5 : w = .kj; · subst w5; simp [h5]
    by_cases w4 : w = .ki; · subst w4; simp [w5, h4]
    by_cases w3 : w = .kh; · subst w3; simp [w5, w4, h3]
    by_cases w2 : w = .kg; · subst w2; simp [w5, w4, w3, h2]
    by_cases w1 : w = .kf; · subst w1; simp [w5, w4, w3, w2, h1]
    by_cases w0 : w = .ke; · subst w0; simp [w5, w4, w3, w2, w1, h0]
    by_cases wf : w = .qn; · subst wf; simp [w5, w4, w3, w2, w1, w0, S4]
    simp [w5, w4, w3, w2, w1, w0, wf, S4, S3, S2, S1]
   rw [hu] at hc5
   refine ⟨c5, eM (eS hs1 (eS hs2 (eS hs3 (eS hs4 (eS (eIT hcond hs5)
    (eS hc0 (eS hc1 (eS hc2 (eS hc3 (eS hc4 hc5)))))))))) ?_⟩
   have hS10 : (S1 .ke).length = 0 := by simp [S1, h0]
   have hS21 : (S2 .kf).length = 0 := by simp [S2, S1, h1]
   have hS3fl : (S3 .qn).length = 1 := by simp [S3, S2, S1, h1_len]
   have hS40 : (S4 .ke).length ≤ L := by simp [S4, S3, S2, h2_len]
   have hS41 : (update S4 .ke [] .kf).length ≤ L := by simp [S4, S3, h2_len]
   have hS42 : (update (update S4 .ke []) .kf [] .kg).length = 0 := by simp [S4, S3, S2, S1, h2]
   have hS43 : (update (update (update S4 .ke []) .kf []) .kg [] .kh).length = 0 := by simp [S4, S3, S2, S1, h3]
   have hS44 : (update (update (update (update S4 .ke []) .kf []) .kg []) .kh [] .ki).length = 0 := by simp [S4, S3, S2, S1, h4]
   have hS45 : (update (update (update (update (update S4 .ke []) .kf []) .kg []) .kh []) .ki [] .kj).length = 0 := by simp [S4, S3, S2, S1, h5]
   rw [hF, hS10, hS21, hS3fl]
   simp only [hS42, hS43, hS44, hS45, h1_len, List.length_nil]
   nlinarith only [h2_len, hp_len, hL, hS40, hS41]
 · have hcond : (s4.cmp == 0) = false := by
    simp [hcmp, z7, hp2]; split_ifs <;> decide
   obtain ⟨s5, hs5⟩ := zb .ki 1 s4 S3
   let S4 := update S3 .ki ((1 : ℕ).bits.map some)
   have hpk : EB (z6 .ki) (s5, S4) 1 ({ s5 with a := ((1 : ℕ).bits.map some).head? }, S4) := by
    simpa [S4] using ePk .ki (fun r x => { r with a := x }) s5 S4
   obtain ⟨s6, S5, hlp, hrf, h4e, h0l, h1l, h2l, h3l, h5l, _, hframe⟩ :=
    hloop (p + 1 - 2) 2 s5 S4 rfl le_rfl (by omega)
      (by simp [S4, S3, S2, S1, hP])
      (by simp [S4, S3, S2, S1])
      (by simp [S4, S3, S2])
      (by simp [S4])
      (by simp [S4, S3]; omega)
      (by simp [S4, S3, S2, S1, h2])
      (by simp [S4, S3, S2, S1, h3])
      (by simp [S4, S3, S2, S1, h5])
      (tU (tU (tU (tU hT rfl) rfl) rfl) rfl)
   obtain ⟨c0, hc0⟩ := z1 .ke s6 S5
   obtain ⟨c1, hc1⟩ := z1 .kf c0 (update S5 .ke [])
   obtain ⟨c2, hc2⟩ := z1 .kg c1 (update (update S5 .ke []) .kf [])
   obtain ⟨c3, hc3⟩ := z1 .kh c2 (update (update (update S5 .ke []) .kf []) .kg [])
   obtain ⟨c4, hc4⟩ := z1 .ki c3 (update (update (update (update S5 .ke []) .kf []) .kg []) .kh [])
   obtain ⟨c5, hc5⟩ := z1 .kj c4 (update (update (update (update (update S5 .ke []) .kf []) .kg []) .kh []) .ki [])
   have hu : update (update (update (update (update (update S5 .ke []) .kf []) .kg []) .kh []) .ki []) .kj [] =
      update S .qn ((if zy p then 1 else 0 : ℕ).bits.map some) := by
    have hpb : zy p = jb p 2 := by unfold zy; rw [if_neg hp2]
    rw [hpb]; funext w
    by_cases w5 : w = .kj; · subst w5; simp [h5]
    by_cases w4 : w = .ki; · subst w4; simp [w5, h4]
    by_cases w3 : w = .kh; · subst w3; simp [w5, w4, h3]
    by_cases w2 : w = .kg; · subst w2; simp [w5, w4, w3, h2]
    by_cases w1 : w = .kf; · subst w1; simp [w5, w4, w3, w2, h1]
    by_cases w0 : w = .ke; · subst w0; simp [w5, w4, w3, w2, w1, h0]
    by_cases wf : w = .qn; · subst wf; simp [w5, w4, w3, w2, w1, w0, hrf]
    simp [w5, w4, w3, w2, w1, w0, wf, hframe w wf w0 w1 w2 w3 w4 w5, S4, S3, S2, S1]
   rw [hu] at hc5
   refine ⟨c5, eM (eS hs1 (eS hs2 (eS hs3 (eS hs4 (eS (eIF hcond (eS hs5 (eS hpk hlp)))
    (eS hc0 (eS hc1 (eS hc2 (eS hc3 (eS hc4 hc5)))))))))) ?_⟩
   have hS10 : (S1 .ke).length = 0 := by simp [S1, h0]
   have hS21 : (S2 .kf).length = 0 := by simp [S2, S1, h1]
   have hS34 : (S3 .ki).length = 0 := by simp [S3, S2, S1, h4]
   have hU1 : (update S5 .ke [] .kf).length ≤ 2 * L := by simpa using h1l
   have hU2 : (update (update S5 .ke []) .kf [] .kg).length ≤ L := by simpa using h2l
   have hU3 : (update (update (update S5 .ke []) .kf []) .kg [] .kh).length ≤ L := by simpa using h3l
   have hU4 : (update (update (update (update S5 .ke []) .kf []) .kg []) .kh [] .ki).length = 0 := by simp [h4e]
   have hU5 : (update (update (update (update (update S5 .ke []) .kf []) .kg []) .kh []) .ki [] .kj).length ≤ L := by simpa using h5l
   have hsub : p + 1 - 2 + 1 = p := by omega
   rw [hF, hS10, hS21, hS34, hU4, hsub]
   simp only [h1_len, List.length_nil]
   nlinarith only [h2_len, hp_len, hL, h0l, hU1, hU2, hU3, hU5]
def ya : ju :=
 seqs [
  z8 .q5 1, z8 .q6 1, z8 .q7 1, z0 .q8, z8 .q9 17,
  z0 .qa, z0 .qb, z8 .qo 1,
  jk .qo (seqs [
   zw .q4 .q9,
   .ite (fun r => r.cmp == 0)
    (z0 .qo)
    (seqs [
     kw,
     xt .qn
      (seqs [
       z9 .q5 .q9 .kj,
       z8 .kk 3,
       zp .kk .q8,
       zp .kk .q9,
       z9 .kj .kk .kl,
       zw .q3 .kl,
       .ite (fun r => r.cmp == 0)
        (z0 .qo)
        (seqs [
         v4 .kj .q5,
         zp .q8 .q9,
         z0 .kk, z0 .kl,
         ze .q3 .q9 .kk .kl,
         xt .kl
          (seqs [je .q9 .qb, z9 .q7 .q9 .km, v4 .km .q7])
          (seqs [je .q9 .qa, z9 .q6 .q9 .km, v4 .km .q6]),
         z0 .kk, z0 .kl,
         z8 .kj 12,
         yt .q9 .kj .kv
        ])
      ])
      (seqs [
       z8 .kj 12,
       yt .q9 .kj .kv
      ]),
     z0 .qn
    ])
  ]),
  z0 .qn, z0 .qo, z0 .kj, z0 .kk, z0 .kl, z0 .km
 ]
def xk (x dst : W) : ju :=
 seqs [
  yk x .kj .qw .kk,
  yk .kk .qx .qv .kl,
  zc .qe dst,
  zp dst .kl,
  z0 .kk, z0 .kl
 ]
def v8 : ju :=
 seqs [
  xt .qr
   (seqs [z8 .ke 3, ze .qq .ke .qu .kf, z8 .ke 2, yt .qu .ke .kv, z0 .kf])
   (zc .qq .qu),
  zc .qu .qv,
  z8 .ke 1, xz .qv .ke .kv,
  z8 .ke 2, zw .qr .ke,
  .ite (fun r => r.cmp == 1)
   (zc .qv .qw)
   (z0 .qw),
  z0 .ke,
  z0 .kj,
  yk .qt .kj .qw .qx,
  xt .qr
   (seqs [
    xk .kj .qz,
    zc .qu .qy,
    z8 .ke 2, xz .qy .ke .kv,
    xk .qy .k0,
    je .qz .qj,
    je .k0 .qk
   ])
   .nop,
  z0 .qy,
  z8 .qn 1,
  jk .qn (seqs [
   zw .qy .qu,
   .ite (fun r => r.cmp == 0)
    (seqs [
     xk .qy .qz,
     zc .qy .ka,
     jo .ka .kv,
     zw .ka .qu,
     .ite (fun r => r.cmp == 1) (z0 .ka) .nop,
     xk .ka .k0,
     je .qz .qj,
     je .k0 .qk,
     jo .qy .kv
    ])
    (z0 .qn)
  ]),
  zp .qe .qv,
  z0 .qu, z0 .qv, z0 .qw, z0 .qx, z0 .qy,
  z0 .qz, z0 .k0, z0 .ka, z0 .ke, z0 .kj, z0 .qn
 ]
def kx : ju :=
 seqs [
  z8 .qo 1,
  z8 .qr 0, z8 .qt 1, z8 .qn 1,
  jk .qn (seqs [
   zc .qt .ke, zp .ke .qt,
   zw .qq .ke,
   .ite (fun r => r.cmp == 0)
    (z0 .qn)
    (seqs [
     zc .qq .kf, ja .kf .qt,
     z9 .qt .kf .kg,
     z9 .kc .kg .kh,
     ze .kh .qq .ki .kj,
     zw .kj .kd,
     z0 .kg, z0 .kh, z0 .ki, z0 .kj,
     .ite (fun r => r.cmp == 1)
      (seqs [z0 .qo, z0 .qn])
      (jo .qt .kv)
    ])
  ]),
  xt .qo (seqs [
   z0 .kf, z8 .ke 3, ze .qq .ke .kf .kg, z0 .kg,
   z8 .qr 1, z8 .qt 1, z8 .qn 1,
   jk .qn (seqs [
    zw .kf .qt,
    .ite (fun r => r.cmp == 0)
     (z0 .qn)
     (seqs [
      z8 .ke 3, z9 .ke .qt .kg,
      zc .qq .kh, ja .kh .kg,
      z0 .kg,
      z9 .qt .kh .kg,
      z0 .kh,
      z9 .kc .kg .kh,
      ze .kh .qq .ki .kj,
      zw .kj .kd,
      z0 .kg, z0 .kh, z0 .ki, z0 .kj,
      .ite (fun r => r.cmp == 1)
       (seqs [z0 .qo, z0 .qn])
       (jo .qt .kv)
     ])
   ])
  ]) .nop,
  xt .qo (seqs [
   z0 .kf, z8 .ke 3, ze .qq .ke .kf .kg, z0 .kg,
   z8 .qr 2, z0 .qt, z8 .qn 1,
   jk .qn (seqs [
    zw .kf .qt,
    .ite (fun r => r.cmp == 0)
     (seqs [z0 .qt, z0 .qn])
     (seqs [
      zc .kf .kg, ja .kg .qt,
      z8 .ke 3, z9 .ke .qt .kh,
      z9 .kh .kg .ki,
      zp .ki .kf, zp .ki .kf,
      jo .ki .kv,
      z0 .kh,
      z9 .kc .ki .kh,
      z0 .ki,
      ze .kh .qq .ki .kj,
      zw .kj .kd,
      z0 .kg, z0 .kh, z0 .ki, z0 .kj,
      .ite (fun r => r.cmp == 1)
       (seqs [z0 .qo, z0 .qn])
       (jo .qt .kv)
     ])
   ])
  ]) .nop,
  z0 .qn, z0 .qo,
  z0 .ke, z0 .kf, z0 .kg, z0 .kh, z0 .ki, z0 .kj
 ]
def pFVal : ju :=
 seqs [
  xt .qr
   (seqs [
    z8 .kf 1, zw .qr .kf,
    .ite (fun r => r.cmp == 1)
     (seqs [
      z8 .kf 3, z9 .kf .qt .kg,
      zc .qq .kh, ja .kh .kg,
      z9 .qt .kh .ke
     ])
     (seqs [
      z8 .kf 3, ze .qq .kf .kg .kh,
      zc .kg .kh, ja .kh .qt,
      z9 .kf .qt .ki,
      z9 .ki .kh .ke,
      zp .ke .kg, zp .ke .kg,
      jo .ke .kv
     ])
   ])
   (seqs [
    zc .qq .kf, ja .kf .qt,
    z9 .qt .kf .ke
   ]),
  z0 .kf, z0 .kg, z0 .kh, z0 .ki
 ]
def vs : ju :=
 seqs [
  z0 .qe, z0 .qj, z0 .qk,
  jk .qa (seqs [
   vl .qa .qq,
   z0 .qr,
   zc .qq .qt,
   z8 .ke 1, xz .qt .ke .kv,
   v8,
   z0 .qq, z0 .qr, z0 .qt
  ]),
  zc .qe .qf
 ]
def vi : ju :=
 seqs [
  z0 .qd,
  jk .qb (seqs [
   vl .qb .qq,
   ze .q7 .qq .kb .ke,
   ze .kb .qq .ke .kc,
   z0 .ke,
   ze .qc .qq .ke .kd,
   z0 .ke,
   kx,
   pFVal,
   z9 .kb .ke .kf,
   zp .qd .kf,
   z0 .ke, z0 .kf,
   v8,
   z0 .qq, z0 .qr, z0 .qt, z0 .kb, z0 .kc, z0 .kd
  ])
 ]
def ky : ju :=
 seqs [
  zc .qe .qg,
  zc .qc .ke,
  ja .ke .qd,
  ze .ke .q7 .qh .kf,
  z0 .ke, z0 .kf,
  zc .qg .qi,
  zp .qi .qh,
  zc .qi .qy,
  z8 .ke 1, xz .qy .ke .kv,
  je .qf .qj,
  je .qy .qk,
  zc .qh .qu,
  z8 .ke 1, xz .qu .ke .kv,
  z0 .qy,
  z8 .qn 1,
  jk .qn (seqs [
   zw .qy .qu,
   .ite (fun r => r.cmp == 0)
    (seqs [
     zc .qg .qz, zp .qz .qy,
     zc .qz .k0, jo .k0 .kv,
     je .qz .qj, je .k0 .qk,
     jo .qy .kv
    ])
    (z0 .qn)
  ]),
  z0 .qy, z0 .qu, z0 .qz, z0 .k0, z0 .ke, z0 .qn
 ]
def vm : ju :=
 seqs [
  z0 .qn, z0 .ql, z0 .qm, z0 .ke, z0 .kf,
  jk .qj (seqs [
   vl .qj .ke,
   vl .qk .kf,
   je .ke .ql,
   je .kf .qm,
   zw .ke .qy,
   .ite (fun r => r.cmp == 1)
    (seqs [zw .kf .qt, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
    .nop,
   zw .ke .qt,
   .ite (fun r => r.cmp == 1)
    (seqs [zw .kf .qy, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
    .nop,
   z0 .ke, z0 .kf
  ]),
  jk .ql (seqs [
   vl .ql .ke,
   vl .qm .kf,
   je .ke .qj,
   je .kf .qk,
   z0 .ke, z0 .kf
  ])
 ]
abbrev WCProg := CProg W
def yu : WCProg :=
 seqs [
  zf (zc .qi .qy),
  .seq (zf (z6 .qy)) (.while (fun r => r.a.isSome) (seqs [
   zf (seqs [z8 .ke 1, xz .qy .ke .kv, zc .qi .qt]),
   .seq (zf (z6 .qt)) (.while (fun r => r.a.isSome) (seqs [
    zf (seqs [z8 .ke 1, xz .qt .ke .kv, zw .qy .qt]),
    .ite (fun r => r.cmp == 1)
     (.push .out (fun _ => false))
     (seqs [
      zf vm,
      zf (z6 .qn),
      .push .out (fun r => r.a.isSome)
     ]),
    zf (z6 .qt)
   ])),
   zf (z6 .qy)
  ])),
  .push .out (fun _ => false),
  .seq (zf (z6 .qi)) (.while (fun r => r.a.isSome) (seqs [
   zf (seqs [z8 .ke 1, xz .qi .ke .kv]),
   .push .out (fun _ => true),
   zf (z6 .qi)
  ])),
  zf ym,
  .load (fun _ => {})
 ]
def pReadInp : WCProg :=
 seqs [
  .peek .inp (fun r x => { r with inb := x }),
  .while (fun r => r.inb.isSome) (seqs [
   .pop .inp (fun r x => { r with inb := x }),
   .push (.wk .kn) (fun r => some (r.inb.getD false)),
   zf (jo .qp .kv),
   .peek .inp (fun r x => { r with inb := x })
  ]),
  zf (jg .kn .q3),
  zf (yr .q3 .kv)
 ]
def yz : ℕ → ju
 | 0 => .nop
 | k + 1 => seqs [yz k, z9 .q4 .ke .kf, v4 .kf .q4]
def yl (C d : ℕ) : ju :=
 seqs [
  zc .qp .ke,
  jo .ke .kv,
  z8 .q4 1,
  yz d,
  z8 .ke C,
  z9 .q4 .ke .kf,
  v4 .kf .q4,
  z0 .ke
 ]
def v7 (C d : ℕ) : WCProg :=
 seqs [
  pReadInp,
  zf (z8 .ke 3),
  zf (zw .q3 .ke),
  zf (z0 .ke),
  .ite (fun r => r.cmp == 0)
   (seqs [zf ym, .load (fun _ => {})])
   (seqs [
    zf (seqs [
     yl C d,
     ya,
     ze .q3 .q6 .qc .ke,
     z0 .ke,
     vs,
     vi,
     ky
    ]),
    yu
   ])
 ]
lemma eb_readInp (inp : List Bool) (r : Reg) (S : zl)
  (hS : ∀ w : W, S w = []) :
  ∃ r', EB pReadInp (r, z2 inp [] S) (45 * (inp.length + 1) ^ 2)
   (r', z2 [] [] (update (update S .q3 ((bitsVal inp).bits.map some))
    .qp (inp.length.bits.map some))) := by
 have hloop : ∀ (xs acc : List Bool) (k : ℕ) (r : Reg) (T : zl),
   T .kn = acc.map some → T .qp = k.bits.map some → T .kv = [] →
   (∀ w, w ≠ .kn → w ≠ .qp → T w = []) →
   ∃ r', EB (.while (fun r : Reg => r.inb.isSome) (seqs [
    .pop .inp (fun r x => { r with inb := x }),
    .push (.wk .kn) (fun r => some (r.inb.getD false)),
    zf (jo .qp .kv),
    .peek .inp (fun r x => { r with inb := x })
   ]))
   ({ r with inb := xs.head? }, z2 xs [] T)
   (35 * (xs.length + 1) * (k + xs.length + 1))
   (r', z2 [] [] (update (update T .kn ((xs.reverse ++ acc).map some))
    .qp ((k + xs.length).bits.map some))) := by
  intro xs
  induction xs with
  | nil =>
   intro acc k r T ht0 hcnt h8 hrest
   have hu : update (update T .kn ((([] : List Bool).reverse ++ acc).map some))
     .qp ((k + ([] : List Bool).length).bits.map some) = T := by
    funext w
    by_cases w1 : w = .qp; · subst w1; simp [hcnt]
    by_cases w2 : w = .kn; · subst w2; simp [w1, ht0]
    simp [w1, w2]
   refine ⟨{ r with inb := none }, ?_⟩
   rw [hu]
   exact eM (z5 (by simp)) (by nlinarith)
  | cons b bs ih =>
   intro acc k r T ht0 hcnt h8 hrest
   let r1 : Reg := { r with inb := some b }
   let C1 := update (z2 (b :: bs) [] T) .inp bs
   have hC1 : C1 = z2 bs [] T := by
    funext k; cases k <;> simp [C1]
   have hpo : EB (.pop .inp (fun r x => { r with inb := x }))
     (r1, z2 (b :: bs) [] T) 1 (r1, z2 bs [] T) := by
    rw [← hC1]
    simpa [r1] using ePo (K := CK W) .inp (fun r x => { r with inb := x }) r1 (z2 (b :: bs) [] T)
   let T1 := update T .kn ((b :: acc).map some)
   have hpu : EB (.push (.wk .kn) (fun r => some (r.inb.getD false)))
     (r1, z2 bs [] T) 1 (r1, z2 bs [] T1) := by
    simpa [r1, T1, ht0, x8] using
     ePu (K := CK W) (.wk .kn) (fun r : Reg => some (r.inb.getD false)) r1 (z2 bs [] T)
   obtain ⟨r2, hr2⟩ := xm (dst := .qp) (tmp := .kv) wn k r1 T1
    (by simp [T1, hcnt]) (by simp [T1, h8])
   let T2 := update T1 .qp ((k + 1).bits.map some)
   have hinc := jd hr2 bs []
   have hpk : EB (.peek .inp (fun r x => { r with inb := x }))
     (r2, z2 bs [] T2) 1 ({ r2 with inb := bs.head? }, z2 bs [] T2) := by
    simpa using ePk (K := CK W) .inp (fun r x => { r with inb := x }) r2 (z2 bs [] T2)
   obtain ⟨r', hr'⟩ := ih (b :: acc) (k + 1) r2 T2
    (by simp [T2, T1]) (by simp [T2]) (by simp [T2, T1, h8])
    (fun w w1 w2 => by simp [T2, T1, w1, w2, hrest w w1 w2])
   have hu : update (update T2 .kn ((bs.reverse ++ b :: acc).map some))
     .qp ((k + 1 + bs.length).bits.map some) =
     update (update T .kn (((b :: bs).reverse ++ acc).map some))
     .qp ((k + (b :: bs).length).bits.map some) := by
    funext w
    by_cases w1 : w = .qp; · subst w1; simp [show k + 1 + bs.length = k + (bs.length + 1) by omega]
    by_cases w2 : w = .kn; · subst w2; simp [w1, List.reverse_cons]
    simp [w1, w2, T2, T1]
   rw [hu] at hr'
   have hkl : k.bits.length ≤ k := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    exact bL hlt
   exact ⟨r', eM (z3 (by simp [r1]) (eS hpo (eS hpu (eS hinc hpk))) hr')
    (by simp only [List.length_cons] at *; nlinarith)⟩
 have hpk0 : EB (.peek .inp (fun r x => { r with inb := x }))
   (r, z2 inp [] S) 1 ({ r with inb := inp.head? }, z2 inp [] S) := by
  simpa using ePk (K := CK W) .inp (fun r x => { r with inb := x }) r (z2 inp [] S)
 obtain ⟨r1, hr1⟩ := hloop inp [] 0 r S (by simp [hS]) (by simp [hS]) (hS .kv) (fun w _ _ => hS w)
 let S1 := update (update S .kn (inp.reverse.map some)) .qp (inp.length.bits.map some)
 have hr1' : EB (.while (fun r : Reg => r.inb.isSome) (seqs [
    .pop .inp (fun r x => { r with inb := x }),
    .push (.wk .kn) (fun r => some (r.inb.getD false)),
    zf (jo .qp .kv),
    .peek .inp (fun r x => { r with inb := x })
   ])) ({ r with inb := inp.head? }, z2 inp [] S)
   (35 * (inp.length + 1) * (inp.length + 1)) (r1, z2 [] [] S1) := by
  simpa [S1] using hr1
 obtain ⟨r2, hr2⟩ := jh (src := .kn) (dst := .q3) (by decide) inp.reverse [] [] (by simp [zh]) r1 S1
  (by simp [S1]) (by simp [S1, hS])
 let S2 := update (update S1 .kn []) .q3 (inp.reverse.reverse.map some ++ [])
 obtain ⟨r3, hr3⟩ := vq (dst := .q3) (tmp := .kv) (by decide) inp r2 S2
  (by simp [S2]) (by simp [S2, S1, hS])
 have hu : update S2 .q3 ((bitsVal inp).bits.map some) =
   update (update S .q3 ((bitsVal inp).bits.map some)) .qp (inp.length.bits.map some) := by
  ext w
  by_cases w1 : w = .qp; · subst w1; simp [S2, S1]
  by_cases w2 : w = .q3; · subst w2; simp [w1]
  by_cases w3 : w = .kn; · subst w3; simp [w1, w2, S2, hS]
  simp [w1, w2, w3, S2, S1]
 rw [hu] at hr3
 exact ⟨r3, eM (eS hpk0 (eS hr1' (eS (jd hr2 [] []) (jd hr3 [] []))))
  (by simp [List.length_reverse]; nlinarith)⟩
lemma eb_powStep (d b L : ℕ) (hbd : (b ^ d) < 2 ^ L) (hb : b < 2 ^ L) (hL : 1 ≤ L)
  (r : Reg) (S : zl)
  (hB : S .q4 = (1 : ℕ).bits.map some) (h0 : S .ke = b.bits.map some) (h1 : S .kf = [])
  (hT : tempsEmpty S) :
  ∃ r', EB (yz d) (r, S) (200 * (d + 1) * (L + 1) ^ 2)
   (r', update S .q4 ((b ^ d).bits.map some)) := by
 induction d with
 | zero =>
  have hu : update S .q4 ((b ^ 0).bits.map some) = S := by
   ext w; by_cases hw : w = .q4 <;> simp [hw, hB]
  exact ⟨r, by rw [hu]; exact eM (eNp r S) (by nlinarith)⟩
 | succ k ih =>
  have hbk_le : b ^ k ≤ b ^ (k + 1) ∨ b = 0 := by
   by_cases hz : b = 0
   · exact Or.inr hz
   · exact Or.inl (Nat.pow_le_pow_right (by omega) (by omega))
  have hbk_lt : b ^ k < 2 ^ L := by
   rcases hbk_le with hle | rfl
   · omega
   · cases k <;> simp at hbd ⊢ <;> omega
  obtain ⟨r1, hr1⟩ := ih hbk_lt
  let S1 := update S .q4 ((b ^ k).bits.map some)
  obtain ⟨r2, hr2⟩ := zq (a := .q4) (b := .ke) (dst := .kf) wn wn wn rfl rfl rfl
   (b ^ k) b [] r1 S1 (by simp [S1]) (by simp [S1, h0]) (by simp [S1, h1]) (tU hT rfl)
  let S2 := update S1 .kf ((b ^ k * b).bits.map some)
  obtain ⟨r3, hr3⟩ := y1 (src := .kf) (dst := .q4) wn wn wn
   (b ^ k * b) ((b ^ k).bits.map some) r2 S2 (by simp [S2]) (by simp [S2, S1]) (tU (tU hT rfl) rfl).2.2.2.2.2.2.2.2
  have hu : update (update S2 .kf []) .q4 ((b ^ k * b).bits.map some) =
     update S .q4 ((b ^ (k + 1)).bits.map some) := by
   ext w
   by_cases w1 : w = .q4; · subst w1; simp [pow_succ]
   by_cases w2 : w = .kf; · subst w2; simp [w1, h1]
   simp [w1, w2, S2, S1]
  rw [hu] at hr3
  have hkl : (b ^ k).bits.length ≤ L := bL hbk_lt
  have hbl : b.bits.length ≤ L := bL hb
  have hpl : (b ^ k * b).bits.length ≤ L := by simpa [pow_succ] using bL hbd
  exact ⟨r3, eM (eS hr1 (eS hr2 hr3)) (by simp at *; nlinarith)⟩
lemma eb_computeB (C d b L : ℕ)
  (h1 : b + 1 < 2 ^ L) (h2 : (b + 1) ^ d < 2 ^ L) (h3 : C < 2 ^ L) (h4 : C * (b + 1) ^ d < 2 ^ L)
  (hL : 1 ≤ L) (r : Reg) (S : zl)
  (hCnt : S .qp = b.bits.map some) (hB : S .q4 = []) (h0 : S .ke = []) (h01 : S .kf = [])
  (hT : tempsEmpty S) :
  ∃ r', EB (yl C d) (r, S) (400 * (d + 2) * (L + 1) ^ 2)
   (r', update S .q4 ((C * (b + 1) ^ d).bits.map some)) := by
 obtain ⟨r1, hr1⟩ := zm (src := .qp) (dst := .ke) wn wn wn b [] r S hCnt h0 hT.2.2.2.2.2.2.2.2
 let S1 := update S .ke (b.bits.map some)
 obtain ⟨r2, hr2⟩ := xm (dst := .ke) (tmp := .kv) wn b r1 S1 (by simp [S1]) (tU hT rfl).2.2.2.2.2.2.2.2
 let S2 := update S1 .ke ((b + 1).bits.map some)
 obtain ⟨r3, hr3⟩ := zb .q4 1 r2 S2
 let S3 := update S2 .q4 ((1 : ℕ).bits.map some)
 obtain ⟨r4, hr4⟩ := eb_powStep d (b + 1) L h2 h1 hL r3 S3
  (by simp [S3]) (by simp [S3, S2]) (by simp [S3, S2, S1, h01])
  (tU (tU (tU hT rfl) rfl) rfl)
 let S4 := update S3 .q4 (((b + 1) ^ d).bits.map some)
 obtain ⟨r5, hr5⟩ := zb .ke C r4 S4
 let S5 := update S4 .ke (C.bits.map some)
 obtain ⟨r6, hr6⟩ := zq (a := .q4) (b := .ke) (dst := .kf) wn wn wn rfl rfl rfl
  ((b + 1) ^ d) C [] r5 S5 (by simp [S5, S4]) (by simp [S5]) (by simp [S5, S4, S3, S2, S1, h01])
  (tU (tU (tU (tU hT rfl) rfl) rfl) rfl)
 let S6 := update S5 .kf (((b + 1) ^ d * C).bits.map some)
 obtain ⟨r7, hr7⟩ := y1 (src := .kf) (dst := .q4) wn wn wn
  ((b + 1) ^ d * C) (((b + 1) ^ d).bits.map some) r6 S6 (by simp [S6]) (by simp [S6, S5, S4])
  (tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl).2.2.2.2.2.2.2.2
 let S7 := update (update S6 .kf []) .q4 (((b + 1) ^ d * C).bits.map some)
 obtain ⟨r8, hr8⟩ := z1 .ke r7 S7
 have hu : update S7 .ke [] = update S .q4 ((C * (b + 1) ^ d).bits.map some) := by
  ext w
  by_cases w1 : w = .ke; · subst w1; simp [h0]
  by_cases w2 : w = .q4; · subst w2; simp [w1, S7, mul_comm]
  by_cases w3 : w = .kf; · subst w3; simp [w1, w2, S7, h01]
  simp [w1, w2, w3, S7, S6, S5, S4, S3, S2, S1]
 rw [hu] at hr8
 have hbl : b.bits.length ≤ L := bL (by omega)
 have hbp : (b + 1).bits.length ≤ L := bL h1
 have hbdl : ((b + 1) ^ d).bits.length ≤ L := bL h2
 have hcl : C.bits.length ≤ L := bL h3
 have hprod : ((b + 1) ^ d * C).bits.length ≤ L := bL (by rw [mul_comm]; exact h4)
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 refine ⟨r8, eM (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 hr8))))))) ?_⟩
 simp [S7, S6, S5, S4, S3, S2, S1, hB, h0, h01, h1l] at *; nlinarith
lemma eb_addPath (a r1 k L : ℕ) (us ws : List ℕ)
   (hk3 : 3 ≤ k) (hv_lt : r1 + k + 2 < 2 ^ L) (ha_lt : a < 2 ^ L) (hL : 2 ≤ L)
   (n1 acc pl : ℕ) (hpl : 0 < pl) (hacc : acc ≤ n1) (hk_eq : k = (n1 - acc) / pl)
   (hn1_lt : n1 < 2 ^ L) (hacc_lt : acc < 2 ^ L) (hpl_lt : pl < 2 ^ L)
   (r : Reg) (S : zl)
   (hO : S .qe = r1.bits.map some) (hA : S .qf = a.bits.map some)
   (hN1 : S .qc = n1.bits.map some) (hAcc : S .qd = acc.bits.map some) (hPl : S .q7 = pl.bits.map some)
   (hR1 : S .qg = []) (hK : S .qh = []) (hV : S .qi = [])
   (hEU : S .qj = us.flatMap (fun x => none :: x.bits.map some))
   (hEW : S .qk = ws.flatMap (fun x => none :: x.bits.map some))
   (hBI : S .qy = []) (hBN : S .qu = []) (hGI : S .qz = []) (hGI1 : S .k0 = [])
   (hL0 : S .ke = []) (hL1 : S .kf = []) (hF : S .qn = [])
   (hT : tempsEmpty S) :
   let v := r1 + k
   let pth := (List.range (k - 1)).map fun i => (r1 + i, r1 + i + 1)
   ∃ r' S', EB ky (r, S) (900 * (k + 2) * (L + 1) ^ 2) (r', S') ∧
    S' .qi = v.bits.map some ∧
    S' .qg = r1.bits.map some ∧
    S' .qh = k.bits.map some ∧
    S' .qf = a.bits.map some ∧
    S' .qj = ((pth.reverse.map Prod.fst) ++ a :: us).flatMap (fun x => none :: x.bits.map some) ∧
    S' .qk = ((pth.reverse.map Prod.snd) ++ (v - 1) :: ws).flatMap (fun x => none :: x.bits.map some) ∧
    S' .qy = [] ∧ S' .qu = [] ∧ S' .qz = [] ∧ S' .k0 = [] ∧
    S' .ke = [] ∧ S' .kf = [] ∧ S' .qn = [] ∧
    tempsEmpty S' ∧
    ∀ w, w ≠ .qg → w ≠ .qh → w ≠ .qi → w ≠ .qj → w ≠ .qk →
      w ≠ .qy → w ≠ .qu → w ≠ .qz → w ≠ .k0 → w ≠ .ke → w ≠ .kf → w ≠ .qn → S' w = S w := by
 intro v pth
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hr1_len : r1.bits.length ≤ L := bL (by omega)
 have hk_len : k.bits.length ≤ L := bL (by omega)
 have hv_len : v.bits.length ≤ L := bL (by omega)
 have ha_len : a.bits.length ≤ L := bL ha_lt
 have hloop : ∀ (cnt i : ℕ) (ue we : List ℕ) (r : Reg) (T : zl),
    k - 1 - i = cnt → i ≤ k - 1 →
    T .qg = r1.bits.map some → T .qy = i.bits.map some → T .qu = (k - 1).bits.map some →
    T .qn = (1 : ℕ).bits.map some →
    T .qj = ue.flatMap (fun x => none :: x.bits.map some) →
    T .qk = we.flatMap (fun x => none :: x.bits.map some) →
    (T .qz).length ≤ L → (T .k0).length ≤ L →
    tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome)
      (.seq (seqs [
       zw .qy .qu,
       .ite (fun r => r.cmp == 0)
        (seqs [
         zc .qg .qz, zp .qz .qy,
         zc .qz .k0, jo .k0 .kv,
         je .qz .qj, je .k0 .qk,
         jo .qy .kv
        ])
        (z0 .qn)
      ]) (z6 .qn)))
      ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
      (300 * (cnt + 1) * (L + 1) ^ 2)
      (r', T') ∧
    let rem := ((List.range (k - 1)).drop i).map fun t => (r1 + t, r1 + t + 1)
    T' .qj = (rem.reverse.map Prod.fst ++ ue).flatMap (fun x => none :: x.bits.map some) ∧
    T' .qk = (rem.reverse.map Prod.snd ++ we).flatMap (fun x => none :: x.bits.map some) ∧
    T' .qn = [] ∧
    (T' .qy).length ≤ L ∧ (T' .qu).length ≤ L ∧ (T' .qz).length ≤ L ∧ (T' .k0).length ≤ L ∧
    tempsEmpty T' ∧
    ∀ w, w ≠ .qj → w ≠ .qk → w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .qn → T' w = T w := by
   intro cnt
   induction cnt with
   | zero =>
    intro i ue we r T hcnt hle hTR1 hTI hTN hTF hTEU hTEW hGI hGI1 hTT
    have hieq : i = k - 1 := by omega
    have hil : i.bits.length ≤ L := bL (by omega)
    have hnl : (k - 1).bits.length ≤ L := bL (by omega)
    obtain ⟨r1', hr1', hcmp⟩ := j0 rfl rfl i (k - 1) { r with a := ((1 : ℕ).bits.map some).head? } T hTI hTN hTT
    have hcond : (r1'.cmp == 0) = false := by simp [hcmp, z7, hieq]
    obtain ⟨r2, hr2⟩ := z1 .qn r1' T
    let T1 := update T .qn []
    have hpk : EB (z6 .qn) (r2, T1) 1 ({ r2 with a := none }, T1) := by
      simpa [T1] using ePk .qn (fun r x => { r with a := x }) r2 T1
    refine ⟨{ r2 with a := none }, T1,
      eM (z3 za (eS (eS hr1' (eIF hcond hr2)) hpk) (z5 (by simp))) ?_,
      by simp [T1, hieq, hTEU, List.drop_eq_nil_of_le], by simp [T1, hieq, hTEW, List.drop_eq_nil_of_le], by simp [T1],
      by simp [T1, hieq, hTI]; exact hnl, by simp [T1, hTN]; exact hnl,
      by simp [T1]; exact hGI, by simp [T1]; exact hGI1,
      tU hTT rfl,
      fun w _ _ _ _ _ w6 => by simp [T1, w6]⟩
    simp only [hTF, List.length_map, h1l]; nlinarith only [hil, hnl, hL]
   | succ cnt ih =>
    intro i ue we r T hcnt hle hTR1 hTI hTN hTF hTEU hTEW hGI hGI1 hTT
    have hilt : i < k - 1 := by omega
    have hil : i.bits.length ≤ L := bL (by omega)
    have hnl : (k - 1).bits.length ≤ L := bL (by omega)
    have hgil : (r1 + i).bits.length ≤ L := bL (by omega)
    have hgi1l : (r1 + i + 1).bits.length ≤ L := bL (by omega)
    obtain ⟨r1', hr1', hcmp⟩ := j0 (a := .qy) (b := .qu) rfl rfl i (k - 1) { r with a := ((1 : ℕ).bits.map some).head? } T hTI hTN hTT
    have hcond : (r1'.cmp == 0) = true := by simp [hcmp, z7, hilt]
    obtain ⟨r2, hr2⟩ := zm (src := .qg) (dst := .qz) wn wn wn r1 (T .qz) r1' T hTR1 rfl hTT.2.2.2.2.2.2.2.2
    let T1 := update T .qz (r1.bits.map some)
    obtain ⟨r3, hr3⟩ := ji (dst := .qz) (src := .qy) wn rfl rfl r1 i r2 T1 (by simp [T1]) (by simp [T1, hTI]) (tU hTT rfl)
    let T2 := update T1 .qz ((r1 + i).bits.map some)
    obtain ⟨r4, hr4⟩ := zm (src := .qz) (dst := .k0) wn wn wn (r1 + i) (T2 .k0) r3 T2
      (by simp [T2]) rfl (tU (tU hTT rfl) rfl).2.2.2.2.2.2.2.2
    let T3 := update T2 .k0 ((r1 + i).bits.map some)
    obtain ⟨r5, hr5⟩ := xm (dst := .k0) (tmp := .kv) wn (r1 + i) r4 T3 (by simp [T3])
      (tU (tU (tU hTT rfl) rfl) rfl).2.2.2.2.2.2.2.2
    let T4 := update T3 .k0 ((r1 + i + 1).bits.map some)
    have hT4_te : tempsEmpty T4 :=
      tU (tU (tU (tU hTT rfl) rfl) rfl) rfl
    obtain ⟨r6, hr6⟩ := jv (src := .qz) (lst := .qj) wn rfl rfl (r1 + i) ue r5 T4
      (by simp [T4, T3, T2]) (by simp [T4, T3, T2, T1, hTEU]) hT4_te
    let T5 := update T4 .qj (((r1 + i) :: ue).flatMap (fun x => none :: x.bits.map some))
    obtain ⟨r7, hr7⟩ := jv (src := .k0) (lst := .qk) wn rfl rfl (r1 + i + 1) we r6 T5
      (by simp [T5, T4]) (by simp [T5, T4, T3, T2, T1, hTEW]) (tU hT4_te rfl)
    let T6 := update T5 .qk (((r1 + i + 1) :: we).flatMap (fun x => none :: x.bits.map some))
    obtain ⟨r8, hr8⟩ := xm (dst := .qy) (tmp := .kv) wn i r7 T6 (by simp [T6, T5, T4, T3, T2, T1, hTI])
      (tU (tU hT4_te rfl) rfl).2.2.2.2.2.2.2.2
    let T7 := update T6 .qy ((i + 1).bits.map some)
    have hpk : EB (z6 .qn) (r8, T7) 1 ({ r8 with a := ((1 : ℕ).bits.map some).head? }, T7) := by
      simpa [T7, T6, T5, T4, T3, T2, T1, hTF] using ePk .qn (fun r x => { r with a := x }) r8 T7
    obtain ⟨r', T', hrest, hreu, hrew, hrf, hbi', hbn', hgi_o, hgi1_o, hrte, hframe⟩ := ih (i + 1) ((r1 + i) :: ue) ((r1 + i + 1) :: we) r8 T7
      (by omega) (by omega)
      (by simp [T7, T6, T5, T4, T3, T2, T1, hTR1])
      (by simp [T7])
      (by simp [T7, T6, T5, T4, T3, T2, T1, hTN])
      (by simp [T7, T6, T5, T4, T3, T2, T1, hTF])
      (by simp [T7, T6, T5])
      (by simp [T7, T6])
      (by simp [T7, T6, T5, T4, T3, T2, hgil])
      (by simp [T7, T6, T5, T4, hgi1l])
      (tU (tU (tU hT4_te rfl) rfl) rfl)
    have hdrop : ((List.range (k - 1)).drop i).map (fun t => (r1 + t, r1 + t + 1)) =
       (r1 + i, r1 + i + 1) :: ((List.range (k - 1)).drop (i + 1)).map (fun t => (r1 + t, r1 + t + 1)) := by
      rw [v9 hilt, List.map_cons]
    refine ⟨r', T',
      eM (z3 za (eS (eS hr1' (eIT hcond (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 hr8)))))))) hpk) hrest) ?_,
      by simp [hdrop, List.reverse_cons, hreu],
      by simp [hdrop, List.reverse_cons, hrew],
      hrf, hbi', hbn', hgi_o, hgi1_o, hrte,
      fun w w1 w2 w3 w4 w5 w6 => by
       rw [hframe w w1 w2 w3 w4 w5 w6]
       simp [T7, T6, T5, T4, T3, T2, T1, w1, w2, w3, w4, w5]⟩
    · have hgi' : (T .qz).length ≤ L := hGI
      have hgi1' : (T2 .k0).length ≤ L := by simpa [T2, T1] using hGI1
      nlinarith only [hr1_len, hil, hnl, hgil, hgi1l, hgi', hgi1', hL]
 obtain ⟨s1, hs1⟩ := zm (src := .qe) (dst := .qg) wn wn wn r1 [] r S hO hR1 hT.2.2.2.2.2.2.2.2
 let S1 := update S .qg (r1.bits.map some)
 obtain ⟨s2, hs2⟩ := zm (src := .qc) (dst := .ke) wn wn wn n1 [] s1 S1
   (by simp [S1, hN1]) (by simp [S1, hL0]) (tU hT rfl).2.2.2.2.2.2.2.2
 let S2 := update S1 .ke (n1.bits.map some)
 obtain ⟨s3, hs3⟩ := xo (dst := .ke) (src := .qd) wn rfl rfl n1 acc hacc s2 S2
   (by simp [S2]) (by simp [S2, S1, hAcc]) (tU (tU hT rfl) rfl)
 let S3 := update S2 .ke ((n1 - acc).bits.map some)
 obtain ⟨s4, hs4⟩ := zx (a := .ke) (b := .q7) (q := .qh) (rm := .kf) wn wn wn wn wn
   rfl rfl rfl rfl (n1 - acc) pl hpl [] [] s3 S3
   (by simp [S3]) (by simp [S3, S2, S1, hPl]) (by simp [S3, S2, S1, hK]) (by simp [S3, S2, S1, hL1])
   (tU (tU (tU hT rfl) rfl) rfl)
 let S4 := update (update S3 .qh (k.bits.map some)) .kf (((n1 - acc) % pl).bits.map some)
 have hS4_eq : update (update S3 .qh (((n1 - acc) / pl).bits.map some)) .kf (((n1 - acc) % pl).bits.map some) = S4 := by
   simp [S4, hk_eq]
 rw [hS4_eq] at hs4
 obtain ⟨s5, hs5⟩ := z1 .ke s4 S4
 let S5 := update S4 .ke []
 obtain ⟨s6, hs6⟩ := z1 .kf s5 S5
 let S6 := update S5 .kf []
 obtain ⟨s7, hs7⟩ := zm (src := .qg) (dst := .qi) wn wn wn r1 [] s6 S6
   (by simp [S6, S5, S4, S3, S2, S1]) (by simp [S6, S5, S4, S3, S2, S1, hV])
   (by simp [S6, S5, S4, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
 let S7 := update S6 .qi (r1.bits.map some)
 obtain ⟨s8, hs8⟩ := ji (dst := .qi) (src := .qh) wn rfl rfl r1 k s7 S7
   (by simp [S7]) (by simp [S7, S6, S5, S4]) (by
    have ht4 : tempsEmpty S4 := tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl
    exact tU (tU (tU ht4 rfl) rfl) rfl)
 let S8 := update S7 .qi (v.bits.map some)
 obtain ⟨s9, hs9⟩ := zm (src := .qi) (dst := .qy) wn wn wn v [] s8 S8
   (by simp [S8]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hBI])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
 let S9 := update S8 .qy (v.bits.map some)
 obtain ⟨s10, hs10⟩ := zb .ke 1 s9 S9
 let S10 := update S9 .ke ((1 : ℕ).bits.map some)
 obtain ⟨s11, hs11⟩ := v0 (dst := .qy) (b := .ke) (tmp := .kv) wn wn wn v 1 (by omega) s10 S10
   (by simp [S10, S9]) (by simp [S10]) (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
 let S11 := update (update S10 .ke []) .qy ((v - 1).bits.map some)
 obtain ⟨s12, hs12⟩ := jv (src := .qf) (lst := .qj) wn rfl rfl a us s11 S11
   (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hA])
   (by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hEU])
   (by simp [tempsEmpty, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2])
 let S12 := update S11 .qj ((a :: us).flatMap (fun x => none :: x.bits.map some))
 obtain ⟨s13, hs13⟩ := jv (src := .qy) (lst := .qk) wn rfl rfl (v - 1) ws s12 S12
   (by simp [S12, S11])
   (by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hEW])
   (by simp [tempsEmpty, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2])
 let S13 := update S12 .qk (((v - 1) :: ws).flatMap (fun x => none :: x.bits.map some))
 obtain ⟨s14, hs14⟩ := zm (src := .qh) (dst := .qu) wn wn wn k [] s13 S13
   (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4])
   (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hBN])
   (by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
 let S14 := update S13 .qu (k.bits.map some)
 obtain ⟨s15, hs15⟩ := zb .ke 1 s14 S14
 let S15 := update S14 .ke ((1 : ℕ).bits.map some)
 obtain ⟨s16, hs16⟩ := v0 (dst := .qu) (b := .ke) (tmp := .kv) wn wn wn k 1 (by omega) s15 S15
   (by simp [S15, S14]) (by simp [S15])
   (by simp [S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
 let S16 := update (update S15 .ke []) .qu ((k - 1).bits.map some)
 obtain ⟨s17, hs17⟩ := z1 .qy s16 S16
 let S17 := update S16 .qy []
 obtain ⟨s18, hs18⟩ := zb .qn 1 s17 S17
 let S18 := update S17 .qn ((1 : ℕ).bits.map some)
 have hpk : EB (z6 .qn) (s18, S18) 1 ({ s18 with a := ((1 : ℕ).bits.map some).head? }, S18) := by
   simpa [S18] using ePk .qn (fun r x => { r with a := x }) s18 S18
 obtain ⟨s19, S19, hlp, hreu, hrew, hrf, h19bi, h19bn, h19gi, h19gi1, h19te, hframe⟩ := hloop (k - 1) 0 (a :: us) ((v - 1) :: ws) s18 S18
   (by omega) (by omega)
   (by simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
   (by simp [S18, S17])
   (by simp [S18, S17, S16])
   (by simp [S18])
   (by simp [S18, S17, S16, S15, S14, S13, S12])
   (by simp [S18, S17, S16, S15, S14, S13])
   (by simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hGI])
   (by simp [S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hGI1])
   (by simp [tempsEmpty, S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2])
 obtain ⟨c1, hc1⟩ := z1 .qy s19 S19
 obtain ⟨c2, hc2⟩ := z1 .qu c1 (update S19 .qy [])
 obtain ⟨c3, hc3⟩ := z1 .qz c2 (update (update S19 .qy []) .qu [])
 obtain ⟨c4, hc4⟩ := z1 .k0 c3 (update (update (update S19 .qy []) .qu []) .qz [])
 obtain ⟨c5, hc5⟩ := z1 .ke c4 (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 [])
 obtain ⟨c6, hc6⟩ := z1 .qn c5 (update (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 []) .ke [])
 let Sf := update (update (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 []) .ke []) .qn []
 refine ⟨c6, Sf, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
   by simp [Sf], by simp [Sf], by simp [Sf], by simp [Sf], by simp [Sf],
   by simp [Sf, hframe .kf wn wn wn wn wn wn, S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6],
   by simp [Sf],
   ?_, ?_⟩
 ·
   have hacc_len : acc.bits.length ≤ L := bL (by omega)
   have hn1_len : n1.bits.length ≤ L := bL (by omega)
   have hpl_len : pl.bits.length ≤ L := bL (by omega)
   have hsub_len : (n1 - acc).bits.length ≤ L := bL (by omega)
   have hmod_len : ((n1 - acc) % pl).bits.length ≤ L := bL (by have := Nat.mod_lt (n1 - acc) hpl; omega)
   have hvm1_len : (v - 1).bits.length ≤ L := bL (by omega)
   have hkm1_len : (k - 1).bits.length ≤ L := bL (by omega)
   have h0_len : (0 : ℕ).bits.length = 0 := by decide
   have h19l0 : (S19 .ke).length = 0 := by
    rw [hframe .ke wn wn wn wn wn wn]
    simp [S18, S17, S16]
   have h19l_bi : (S19 .qy).length ≤ L := h19bi
   have h19l_bn : (S19 .qu).length ≤ L := h19bn
   have h19l_gi : (S19 .qz).length ≤ L := h19gi
   have h19l_gi1 : (S19 .k0).length ≤ L := h19gi1
   have h19l_rf : (S19 .qn).length = 0 := by simp [hrf]
   have hdm : ((n1 - acc).bits.length + 1) * ((n1 - acc).bits.length + pl.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by
    nlinarith only [hsub_len, hpl_len, hL]
   have hc1l : (update S19 .qy [] .qu).length ≤ L := by simpa using h19l_bn
   have hc2l : (update (update S19 .qy []) .qu [] .qz).length ≤ L := by simpa using h19l_gi
   have hc3l : (update (update (update S19 .qy []) .qu []) .qz [] .k0).length ≤ L := by simpa using h19l_gi1
   have hc4l : (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 [] .ke).length = 0 := by simpa using h19l0
   have hc5l : (update (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 []) .ke [] .qn).length = 0 := by simpa using h19l_rf
   have h_s5 : (S4 .ke).length ≤ L := by simp [S4, S3]; exact hsub_len
   have h_s6 : (S5 .kf).length ≤ L := by simp [S5, S4]; exact hmod_len
   have h_s17 : (S16 .qy).length ≤ L := by simp [S16, S15, S14, S13, S12, S11]; exact hvm1_len
   have h_s18 : (S17 .qn).length = 0 := by simp [S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hF]
   have h_s3l : (S3 .ke).length ≤ L := by simp [S3]; exact hsub_len
   have h_s10l : (S9 .ke).length = 0 := by simp [S9, S8, S7, S6, S5]
   have h_s15l : (S14 .ke).length = 0 := by simp [S14, S13, S12, S11]
   have h_c1 : (S19 .qy).length ≤ L := h19bi
   have h_c2 : (update S19 .qy [] .qu).length ≤ L := by simpa using h19bn
   have h_c3 : (update (update S19 .qy []) .qu [] .qz).length ≤ L := by simpa using h19gi
   have h_c4 : (update (update (update S19 .qy []) .qu []) .qz [] .k0).length ≤ L := by simpa using h19gi1
   have h_c5 : (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 [] .ke).length = 0 := by simpa using h19l0
   have h_c6 : (update (update (update (update (update S19 .qy []) .qu []) .qz []) .k0 []) .ke [] .qn).length = 0 := by simpa using h19l_rf
   have h_hlp : 300 * (k - 1 + 1) * (L + 1) ^ 2 ≤ 300 * (k + 2) * (L + 1) ^ 2 := by
    apply Nat.mul_le_mul_right; omega
   have h_s4 : 100 * ((n1 - acc).bits.length + 1) * ((n1 - acc).bits.length + pl.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by
    nlinarith only [hdm]
   have h_L1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
   have h_k2 : 1 ≤ k + 2 := by omega
   have h_L2k : (L + 1) ^ 2 ≤ (k + 2) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ h_k2
   have h_L1k : L + 1 ≤ (k + 2) * (L + 1) ^ 2 := h_L1.trans h_L2k
   refine eM (eS hs1 (eS hs2 (eS hs3 (eS hs4 (eS hs5 (eS hs6 (eS hs7 (eS hs8 (eS hs9 (eS hs10 (eS hs11 (eS hs12 (eS hs13 (eS hs14 (eS hs15 (eS hs16 (eS hs17 (eS hs18 (eS (eS hpk hlp) (eS hc1 (eS hc2 (eS hc3 (eS hc4 (eS hc5 hc6)))))))))))))))))))))))) ?_
   simp only [List.length_nil, h1l]
   linarith only [hacc_len, hn1_len, hpl_len, hsub_len, hmod_len, hvm1_len, hkm1_len,
    hr1_len, hk_len, hv_len, ha_len, h_s5, h_s6, h_s17, h_s18, h_s3l, h_s10l, h_s15l,
    h_c1, h_c2, h_c3, h_c4, h_c5, h_c6, h_hlp, h_s4, h_L2k, h_L1k, hL]
 · simp [Sf, hframe .qi wn wn wn wn wn wn,
    S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8]
 · simp [Sf, hframe .qg wn wn wn wn wn wn,
    S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
 · simp [Sf, hframe .qh wn wn wn wn wn wn,
    S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4]
 · simp [Sf, hframe .qf wn wn wn wn wn wn,
    S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hA]
 · simpa [Sf, pth] using hreu
 · simpa [Sf, pth] using hrew
 · exact tU (tU (tU (tU (tU (tU
    h19te rfl) rfl) rfl) rfl) rfl) rfl
 · intro w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
   simp [Sf, w6, w7, w8, w9, w10, w12,
    hframe w w4 w5 w6 w8 w9 w12,
    S18, S17, S16, S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
    w1, w2, w3, w4, w5, w6, w7, w10, w11, w12]
lemma eb_scanEdge (i j L : ℕ) (us ws : List ℕ)
  (hlen : us.length = ws.length)
  (hi_lt : i < 2 ^ L) (hj_lt : j < 2 ^ L)
  (hu_lt : ∀ u ∈ us, u < 2 ^ L) (hw_lt : ∀ w ∈ ws, w < 2 ^ L)
  (r : Reg) (S : zl)
  (hI : S .qy = i.bits.map some) (hJ : S .qt = j.bits.map some)
  (hEU : S .qj = us.flatMap (fun x => none :: x.bits.map some))
  (hEW : S .qk = ws.flatMap (fun x => none :: x.bits.map some))
  (hTU : S .ql = []) (hTW : S .qm = [])
  (hF : (S .qn).length ≤ 1) (h0 : (S .ke).length ≤ L) (h1 : (S .kf).length ≤ L)
  (hT : tempsEmpty S) :
  let found := (List.zip us ws).contains (i, j) || (List.zip us ws).contains (j, i)
  ∃ r' S', EB vm (r, S) (400 * (us.length + 1) * (L + 1)) (r', S') ∧
   S' .qn = (if found then (1 : ℕ).bits else []).map some ∧
   S' .qj = us.flatMap (fun x => none :: x.bits.map some) ∧
   S' .qk = ws.flatMap (fun x => none :: x.bits.map some) ∧
   S' .ql = [] ∧ S' .qm = [] ∧ S' .ke = [] ∧ S' .kf = [] ∧
   tempsEmpty S' ∧
   ∀ w, w ≠ .qn → w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → w ≠ .ke → w ≠ .kf → S' w = S w := by
 intro found
 have hil : i.bits.length ≤ L := bL hi_lt
 have hjl : j.bits.length ≤ L := bL hj_lt
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hloop1 : ∀ (ur wr ud wd : List ℕ) (f : Bool) (r : Reg) (T : zl),
   ur.length = wr.length →
   (∀ u ∈ ur, u < 2 ^ L) → (∀ w ∈ wr, w < 2 ^ L) →
   T .qy = i.bits.map some → T .qt = j.bits.map some →
   T .qj = ur.flatMap (fun x => none :: x.bits.map some) →
   T .qk = wr.flatMap (fun x => none :: x.bits.map some) →
   T .ql = ud.flatMap (fun x => none :: x.bits.map some) →
   T .qm = wd.flatMap (fun x => none :: x.bits.map some) →
   T .qn = (if f then (1 : ℕ).bits else []).map some →
   T .ke = [] → T .kf = [] → tempsEmpty T →
   ∃ r' T', EB (.while (fun r : Reg => r.a.isSome)
    (.seq (seqs [
      vl .qj .ke, vl .qk .kf, je .ke .ql, je .kf .qm,
      zw .ke .qy,
      .ite (fun r => r.cmp == 1)
        (seqs [zw .kf .qt, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
        .nop,
      zw .ke .qt,
      .ite (fun r => r.cmp == 1)
        (seqs [zw .kf .qy, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
        .nop,
      z0 .ke, z0 .kf
    ]) (z6 .qj)))
    ({ r with a := (ur.flatMap (fun x => none :: x.bits.map some)).head? }, T)
    (280 * (ur.length + 1) * (L + 1)) (r', T') ∧
   T' .qn = (if (f || (List.zip ur wr).contains (i, j) || (List.zip ur wr).contains (j, i))
    then (1 : ℕ).bits else []).map some ∧
   T' .qj = [] ∧ T' .qk = [] ∧
   T' .ql = (ur.reverse ++ ud).flatMap (fun x => none :: x.bits.map some) ∧
   T' .qm = (wr.reverse ++ wd).flatMap (fun x => none :: x.bits.map some) ∧
   T' .ke = [] ∧ T' .kf = [] ∧ tempsEmpty T' ∧
   ∀ w, w ≠ .qn → w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → w ≠ .ke → w ≠ .kf → T' w = T w := by
  intro ur
  induction ur with
  | nil =>
   intro wr ud wd f r T hln _ _ _ _ heu hew htu htw htf hl0 hl1 hte
   cases wr with
   | nil =>
    exact ⟨{ r with a := none }, T, eM (z5 (by simp)) (by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))),
      by simpa using htf, heu, hew, by simpa using htu, by simpa using htw, hl0, hl1, hte,
      fun _ _ _ _ _ _ _ _ => rfl⟩
   | cons _ _ => simp at hln
  | cons u ur' ih =>
   intro wr ud wd f r T hln hur hwr hTI hTJ heu hew htu htw htf hl0 hl1 hte
   cases wr with
   | nil => simp at hln
   | cons w wr' =>
    have hln' : ur'.length = wr'.length := by simpa using hln
    have hu_l : u.bits.length ≤ L := bL (hur u (List.mem_cons_self ..))
    have hw_l : w.bits.length ≤ L := bL (hwr w (List.mem_cons_self ..))
    obtain ⟨r1, hr1⟩ := y4 (lst := .qj) (dst := .ke) wn rfl rfl u ur' { r with a := ((u :: ur').flatMap (fun x => none :: x.bits.map some)).head? } T heu hl0 hte
    let T1 := update (update T .qj (ur'.flatMap (fun x => none :: x.bits.map some))) .ke (u.bits.map some)
    obtain ⟨r2, hr2⟩ := y4 (lst := .qk) (dst := .kf) wn rfl rfl w wr' r1 T1
      (by simp [T1, hew]) (by simp [T1, hl1]) (tU (tU hte rfl) rfl)
    let T2 := update (update T1 .qk (wr'.flatMap (fun x => none :: x.bits.map some))) .kf (w.bits.map some)
    have hT2_te : tempsEmpty T2 := tU (tU (tU (tU hte rfl) rfl) rfl) rfl
    obtain ⟨r3, hr3⟩ := jv (src := .ke) (lst := .ql) wn rfl rfl u ud r2 T2 (by simp [T2, T1]) (by simp [T2, T1, htu]) hT2_te
    let T3 := update T2 .ql ((u :: ud).flatMap (fun x => none :: x.bits.map some))
    obtain ⟨r4, hr4⟩ := jv (src := .kf) (lst := .qm) wn rfl rfl w wd r3 T3 (by simp [T3, T2]) (by simp [T3, T2, T1, htw]) (tU hT2_te rfl)
    let T4 := update T3 .qm ((w :: wd).flatMap (fun x => none :: x.bits.map some))
    have hT4_te : tempsEmpty T4 := tU (tU hT2_te rfl) rfl
    have hT4_l0 : T4 .ke = u.bits.map some := by simp [T4, T3, T2, T1]
    have hT4_l1 : T4 .kf = w.bits.map some := by simp [T4, T3, T2]
    have hT4_i : T4 .qy = i.bits.map some := by simp [T4, T3, T2, T1, hTI]
    have hT4_j : T4 .qt = j.bits.map some := by simp [T4, T3, T2, T1, hTJ]
    have hT4_f : T4 .qn = (if f then (1 : ℕ).bits else []).map some := by simp [T4, T3, T2, T1, htf]
    let m1 : Bool := decide (u = i ∧ w = j)
    let f1 : Bool := f || m1
    have htst1 : ∃ r5, EB (seqs [zw .ke .qy,
        .ite (fun r => r.cmp == 1)
          (seqs [zw .kf .qt, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
          .nop])
        (r4, T4) (60 * (L + 1)) (r5, update T4 .qn ((if f1 then (1 : ℕ).bits else []).map some)) := by
      obtain ⟨rc1, hrc1, hc1⟩ := j0 (a := .ke) (b := .qy) rfl rfl u i r4 T4 hT4_l0 hT4_i hT4_te
      by_cases hui : u = i
      · have hc1t : (rc1.cmp == 1) = true := by simp [hc1, z7, hui]
        obtain ⟨rc2, hrc2, hc2⟩ := j0 (a := .kf) (b := .qt) rfl rfl w j rc1 T4 hT4_l1 hT4_j hT4_te
        by_cases hwj : w = j
        · have hc2t : (rc2.cmp == 1) = true := by simp [hc2, z7, hwj]
          obtain ⟨rs, hrs⟩ := zb .qn 1 rc2 T4
          have hf1 : f1 = true := by simp [f1, m1, hui, hwj]
          refine ⟨rs, eM (eS hrc1 (eIT hc1t (eS hrc2 (eIT hc2t (by simpa [hf1] using hrs))))) ?_⟩
          rw [hT4_f] at hrs ⊢; cases f <;> simp [h1l] at hrs ⊢ <;> nlinarith only [hu_l, hw_l, hil, hjl]
        · have hc2f : (rc2.cmp == 1) = false := by simp [hc2, z7, hwj]; split_ifs <;> decide
          have hf1 : f1 = f := by simp [f1, m1, hwj]
          have hu : update T4 .qn ((if f1 then (1 : ℕ).bits else []).map some) = T4 := by
           funext x; by_cases hx : x = .qn <;> simp [hx, hf1, hT4_f]
          exact ⟨rc2, by rw [hu]; exact eM (eS hrc1 (eIT hc1t (eS hrc2 (eIF hc2f (eNp rc2 T4))))) (by nlinarith only [hu_l, hw_l, hil, hjl])⟩
      · have hc1f : (rc1.cmp == 1) = false := by simp [hc1, z7, hui]; split_ifs <;> decide
        have hf1 : f1 = f := by simp [f1, m1, hui]
        have hu : update T4 .qn ((if f1 then (1 : ℕ).bits else []).map some) = T4 := by
          funext x; by_cases hx : x = .qn <;> simp [hx, hf1, hT4_f]
        exact ⟨rc1, by rw [hu]; exact eM (eS hrc1 (eIF hc1f (eNp rc1 T4))) (by nlinarith only [hu_l, hw_l, hil, hjl])⟩
    obtain ⟨r5, h5⟩ := htst1
    let T5 := update T4 .qn ((if f1 then (1 : ℕ).bits else []).map some)
    let m2 : Bool := decide (u = j ∧ w = i)
    let f2 : Bool := f1 || m2
    have hT5_te : tempsEmpty T5 := tU hT4_te rfl
    have htst2 : ∃ r6, EB (seqs [zw .ke .qt,
        .ite (fun r => r.cmp == 1)
          (seqs [zw .kf .qy, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop])
          .nop])
        (r5, T5) (60 * (L + 1)) (r6, update T5 .qn ((if f2 then (1 : ℕ).bits else []).map some)) := by
      obtain ⟨rc1, hrc1, hc1⟩ := j0 (a := .ke) (b := .qt) rfl rfl u j r5 T5 (by simp [T5, hT4_l0]) (by simp [T5, hT4_j]) hT5_te
      by_cases huj : u = j
      · have hc1t : (rc1.cmp == 1) = true := by simp [hc1, z7, huj]
        obtain ⟨rc2, hrc2, hc2⟩ := j0 (a := .kf) (b := .qy) rfl rfl w i rc1 T5 (by simp [T5, hT4_l1]) (by simp [T5, hT4_i]) hT5_te
        by_cases hwi : w = i
        · have hc2t : (rc2.cmp == 1) = true := by simp [hc2, z7, hwi]
          obtain ⟨rs, hrs⟩ := zb .qn 1 rc2 T5
          have hf2 : f2 = true := by simp [f2, m2, huj, hwi]
          have hT5f : (T5 .qn).length ≤ 1 := by simp [T5]; cases f1 <;> simp [h1l]
          refine ⟨rs, eM (eS hrc1 (eIT hc1t (eS hrc2 (eIT hc2t (by simpa [hf2] using hrs))))) ?_⟩
          nlinarith only [hu_l, hw_l, hil, hjl, hT5f]
        · have hc2f : (rc2.cmp == 1) = false := by simp [hc2, z7, hwi]; split_ifs <;> decide
          have hf2 : f2 = f1 := by simp [f2, m2, hwi]
          have hu : update T5 .qn ((if f2 then (1 : ℕ).bits else []).map some) = T5 := by
           funext x; by_cases hx : x = .qn <;> simp [hx, hf2, T5]
          exact ⟨rc2, by rw [hu]; exact eM (eS hrc1 (eIT hc1t (eS hrc2 (eIF hc2f (eNp rc2 T5))))) (by nlinarith only [hu_l, hw_l, hil, hjl])⟩
      · have hc1f : (rc1.cmp == 1) = false := by simp [hc1, z7, huj]; split_ifs <;> decide
        have hf2 : f2 = f1 := by simp [f2, m2, huj]
        have hu : update T5 .qn ((if f2 then (1 : ℕ).bits else []).map some) = T5 := by
          funext x; by_cases hx : x = .qn <;> simp [hx, hf2, T5]
        exact ⟨rc1, by rw [hu]; exact eM (eS hrc1 (eIF hc1f (eNp rc1 T5))) (by nlinarith only [hu_l, hw_l, hil, hjl])⟩
    obtain ⟨r6, h6⟩ := htst2
    let T6 := update T5 .qn ((if f2 then (1 : ℕ).bits else []).map some)
    obtain ⟨r7, hr7⟩ := z1 .ke r6 T6
    let T7 := update T6 .ke []
    obtain ⟨r8, hr8⟩ := z1 .kf r7 T7
    let T8 := update T7 .kf []
    have hpk : EB (z6 .qj) (r8, T8) 1 ({ r8 with a := (ur'.flatMap (fun x => none :: x.bits.map some)).head? }, T8) := by
      simpa [T8, T7, T6, T5, T4, T3, T2, T1] using ePk .qj (fun r x => { r with a := x }) r8 T8
    obtain ⟨r', T', hrest, hrf, hreu, hrew, hrtu, hrtw, hrl0, hrl1, hrte, hframe⟩ :=
      ih wr' (u :: ud) (w :: wd) f2 r8 T8 hln'
        (fun x hx => hur x (List.mem_cons_of_mem _ hx))
        (fun x hx => hwr x (List.mem_cons_of_mem _ hx))
        (by simp [T8, T7, T6, T5, hT4_i])
        (by simp [T8, T7, T6, T5, hT4_j])
        (by simp [T8, T7, T6, T5, T4, T3, T2, T1])
        (by simp [T8, T7, T6, T5, T4, T3, T2])
        (by simp [T8, T7, T6, T5, T4, T3])
        (by simp [T8, T7, T6, T5, T4])
        (by simp [T8, T7, T6])
        (by simp [T8, T7]) (by simp [T8])
        (tU (tU (tU hT5_te rfl) rfl) rfl)
    have hfeq : (f2 || (List.zip ur' wr').contains (i, j) || (List.zip ur' wr').contains (j, i)) =
        (f || (List.zip (u :: ur') (w :: wr')).contains (i, j) || (List.zip (u :: ur') (w :: wr')).contains (j, i)) := by
      dsimp only [f2, f1, m1, m2]
      rw [Bool.eq_iff_iff]
      simp only [List.zip_cons_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, Prod.mk.injEq, List.contains_iff_mem]
      constructor
      · rintro ((((hf | ⟨hu, hw⟩) | ⟨hu, hw⟩) | hm) | hm)
        · left; left; exact hf
        · left; right; left; exact ⟨hu.symm, hw.symm⟩
        · right; left; exact ⟨hu.symm, hw.symm⟩
        · left; right; right; exact hm
        · right; right; exact hm
      · rintro ((hf | ⟨hi, hj⟩ | hm) | ⟨hj, hi⟩ | hm)
        · left; left; left; left; exact hf
        · left; left; left; right; exact ⟨hi.symm, hj.symm⟩
        · left; right; exact hm
        · left; left; right; exact ⟨hj.symm, hi.symm⟩
        · right; exact hm
    have h56 : EB (seqs [zw .ke .qy,
        .ite (fun r => r.cmp == 1) (seqs [zw .kf .qt, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop]) .nop,
        zw .ke .qt,
        .ite (fun r => r.cmp == 1) (seqs [zw .kf .qy, .ite (fun r => r.cmp == 1) (z8 .qn 1) .nop]) .nop,
        z0 .ke, z0 .kf]) (r4, T4)
        (60 * (L + 1) + (60 * (L + 1) + (3 * (T6 .ke).length + 2 + (3 * (T7 .kf).length + 2)))) (r8, T8) := by
      obtain ⟨t5, ht5, x5⟩ := h5
      obtain ⟨t6, ht6, x6⟩ := h6
      obtain ⟨t78, ht78, x78⟩ := eS hr7 hr8
      cases x5 with
      | seq x5a x5b =>
        cases x6 with
        | seq x6a x6b =>
          exact ⟨_, by omega, .seq x5a (.seq x5b (.seq x6a (.seq x6b x78)))⟩
    refine ⟨r', T',
      eM (z3 (by simp [List.flatMap_cons])
        (eS (eS hr1 (eS hr2 (eS hr3 (eS hr4 h56)))) hpk) hrest) ?_,
      by rw [hfeq] at hrf; exact hrf, hreu, hrew,
      by simpa [List.reverse_cons] using hrtu,
      by simpa [List.reverse_cons] using hrtw,
      hrl0, hrl1, hrte,
      fun x x1 x2 x3 x4 x5 x6 x7 => by
        rw [hframe x x1 x2 x3 x4 x5 x6 x7]
        simp [T8, T7, T6, T5, T4, T3, T2, T1, x1, x2, x3, x4, x5, x6, x7]⟩
    · have hl0' : (T6 .ke).length ≤ L := by simpa [T6, T5, hT4_l0] using hu_l
      have hl1' : (T7 .kf).length ≤ L := by simpa [T7, T6, T5, hT4_l1] using hw_l
      have h1_len : (1 : ℕ).bits.length = 1 := h1l
      have heu_l : (T .qj).length = ((u :: ur').flatMap (fun x => none :: x.bits.map some)).length := by rw [heu]
      simp only [List.length_cons, List.flatMap_cons] at hrest ⊢
      nlinarith only [hu_l, hw_l, hil, hjl, hl0', hl1', h1_len]
 have hloop2 : ∀ (ut wt ue we : List ℕ) (r : Reg) (T : zl),
   ut.length = wt.length →
   (∀ u ∈ ut, u < 2 ^ L) → (∀ w ∈ wt, w < 2 ^ L) →
   T .ql = ut.flatMap (fun x => none :: x.bits.map some) →
   T .qm = wt.flatMap (fun x => none :: x.bits.map some) →
   T .qj = ue.flatMap (fun x => none :: x.bits.map some) →
   T .qk = we.flatMap (fun x => none :: x.bits.map some) →
   T .ke = [] → T .kf = [] → tempsEmpty T →
   ∃ r' T', EB (.while (fun r : Reg => r.a.isSome)
    (.seq (seqs [vl .ql .ke, vl .qm .kf, je .ke .qj, je .kf .qk, z0 .ke, z0 .kf])
      (z6 .ql)))
    ({ r with a := (ut.flatMap (fun x => none :: x.bits.map some)).head? }, T)
    (60 * (ut.length + 1) * (L + 1)) (r', T') ∧
   T' .ql = [] ∧ T' .qm = [] ∧
   T' .qj = (ut.reverse ++ ue).flatMap (fun x => none :: x.bits.map some) ∧
   T' .qk = (wt.reverse ++ we).flatMap (fun x => none :: x.bits.map some) ∧
   T' .ke = [] ∧ T' .kf = [] ∧ tempsEmpty T' ∧
   ∀ w, w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → w ≠ .ke → w ≠ .kf → T' w = T w := by
  intro ut
  induction ut with
  | nil =>
   intro wt ue we r T hln _ _ htu htw heu hew hl0 hl1 hte
   cases wt with
   | nil =>
    exact ⟨{ r with a := none }, T, eM (z5 (by simp)) (by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))),
      htu, htw, by simpa using heu, by simpa using hew, hl0, hl1, hte, fun _ _ _ _ _ _ _ => rfl⟩
   | cons _ _ => simp at hln
  | cons u ut' ih =>
   intro wt ue we r T hln hut hwt htu htw heu hew hl0 hl1 hte
   cases wt with
   | nil => simp at hln
   | cons w wt' =>
    have hln' : ut'.length = wt'.length := by simpa using hln
    have hu_l : u.bits.length ≤ L := bL (hut u (List.mem_cons_self ..))
    have hw_l : w.bits.length ≤ L := bL (hwt w (List.mem_cons_self ..))
    obtain ⟨r1, hr1⟩ := y4 (lst := .ql) (dst := .ke) wn rfl rfl u ut' { r with a := ((u :: ut').flatMap (fun x => none :: x.bits.map some)).head? } T htu hl0 hte
    let T1 := update (update T .ql (ut'.flatMap (fun x => none :: x.bits.map some))) .ke (u.bits.map some)
    obtain ⟨r2, hr2⟩ := y4 (lst := .qm) (dst := .kf) wn rfl rfl w wt' r1 T1
      (by simp [T1, htw]) (by simp [T1, hl1]) (tU (tU hte rfl) rfl)
    let T2 := update (update T1 .qm (wt'.flatMap (fun x => none :: x.bits.map some))) .kf (w.bits.map some)
    have hT2_te : tempsEmpty T2 := tU (tU (tU (tU hte rfl) rfl) rfl) rfl
    obtain ⟨r3, hr3⟩ := jv (src := .ke) (lst := .qj) wn rfl rfl u ue r2 T2 (by simp [T2, T1]) (by simp [T2, T1, heu]) hT2_te
    let T3 := update T2 .qj ((u :: ue).flatMap (fun x => none :: x.bits.map some))
    obtain ⟨r4, hr4⟩ := jv (src := .kf) (lst := .qk) wn rfl rfl w we r3 T3 (by simp [T3, T2]) (by simp [T3, T2, T1, hew]) (tU hT2_te rfl)
    let T4 := update T3 .qk ((w :: we).flatMap (fun x => none :: x.bits.map some))
    obtain ⟨r5, hr5⟩ := z1 .ke r4 T4
    let T5 := update T4 .ke []
    obtain ⟨r6, hr6⟩ := z1 .kf r5 T5
    let T6 := update T5 .kf []
    have hpk : EB (z6 .ql) (r6, T6) 1 ({ r6 with a := (ut'.flatMap (fun x => none :: x.bits.map some)).head? }, T6) := by
      simpa [T6, T5, T4, T3, T2, T1] using ePk .ql (fun r x => { r with a := x }) r6 T6
    obtain ⟨r', T', hrest, hrtu, hrtw, hreu, hrew, hrl0, hrl1, hrte, hframe⟩ :=
      ih wt' (u :: ue) (w :: we) r6 T6 hln'
        (fun x hx => hut x (List.mem_cons_of_mem _ hx))
        (fun x hx => hwt x (List.mem_cons_of_mem _ hx))
        (by simp [T6, T5, T4, T3, T2, T1])
        (by simp [T6, T5, T4, T3, T2])
        (by simp [T6, T5, T4, T3])
        (by simp [T6, T5, T4])
        (by simp [T6, T5]) (by simp [T6])
        (tU (tU (tU (tU hT2_te rfl) rfl) rfl) rfl)
    refine ⟨r', T',
      eM (z3 (by simp [List.flatMap_cons])
        (eS (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 hr6))))) hpk) hrest) ?_,
      hrtu, hrtw,
      by simpa [List.reverse_cons] using hreu,
      by simpa [List.reverse_cons] using hrew,
      hrl0, hrl1, hrte,
      fun x x1 x2 x3 x4 x5 x6 => by
        rw [hframe x x1 x2 x3 x4 x5 x6]
        simp [T6, T5, T4, T3, T2, T1, x1, x2, x3, x4, x5, x6]⟩
    · have hl0' : (T4 .ke).length ≤ L := by simpa [T4, T3, T2, T1] using hu_l
      have hl1' : (T5 .kf).length ≤ L := by simpa [T5, T4, T3, T2] using hw_l
      simp only [List.length_cons] at hrest ⊢; nlinarith
 obtain ⟨c1, hc1⟩ := z1 .qn r S
 let S1 := update S .qn []
 obtain ⟨c2, hc2⟩ := z1 .ql c1 S1
 let S2 := update S1 .ql []
 obtain ⟨c3, hc3⟩ := z1 .qm c2 S2
 let S3 := update S2 .qm []
 obtain ⟨c4, hc4⟩ := z1 .ke c3 S3
 let S4 := update S3 .ke []
 obtain ⟨c5, hc5⟩ := z1 .kf c4 S4
 let S5 := update S4 .kf []
 have hpk1 : EB (z6 .qj) (c5, S5) 1 ({ c5 with a := (us.flatMap (fun x => none :: x.bits.map some)).head? }, S5) := by
  simpa [S5, S4, S3, S2, S1, hEU] using ePk .qj (fun r x => { r with a := x }) c5 S5
 have hS5_te : tempsEmpty S5 :=
  tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl
 obtain ⟨m1, M1, hm1, hf1, heu1, hew1, htu1, htw1, hl01, hl11, hte1, hfr1⟩ :=
  hloop1 us ws [] [] false c5 S5 hlen hu_lt hw_lt
   (by simp [S5, S4, S3, S2, S1, hI]) (by simp [S5, S4, S3, S2, S1, hJ])
   (by simp [S5, S4, S3, S2, S1, hEU]) (by simp [S5, S4, S3, S2, S1, hEW])
   (by simp [S5, S4, S3, S2]) (by simp [S5, S4, S3]) (by simp [S5, S4, S3, S2, S1])
   (by simp [S5, S4]) (by simp [S5]) hS5_te
 have hpk2 : EB (z6 .ql) (m1, M1) 1 ({ m1 with a := (us.reverse.flatMap (fun x => none :: x.bits.map some)).head? }, M1) := by
  simpa [htu1] using ePk .ql (fun r x => { r with a := x }) m1 M1
 obtain ⟨m2, M2, hm2, htu2, htw2, heu2, hew2, hl02, hl12, hte2, hfr2⟩ :=
  hloop2 us.reverse ws.reverse [] [] m1 M1 (by simpa using hlen)
   (fun x hx => hu_lt x (by simpa using hx)) (fun x hx => hw_lt x (by simpa using hx))
   (by simpa using htu1) (by simpa using htw1) (by simpa using heu1) (by simpa using hew1)
   hl01 hl11 hte1
 refine ⟨m2, M2, eM (eS hc1 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eS (eS hpk1 hm1) (eS hpk2 hm2))))))) ?_,
  by rw [hfr2 .qn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simpa [found] using hf1,
  by simpa using heu2, by simpa using hew2, htu2, htw2, hl02, hl12, hte2,
  fun x x1 x2 x3 x4 x5 x6 x7 => by
   rw [hfr2 x x2 x3 x4 x5 x6 x7, hfr1 x x1 x2 x3 x4 x5 x6 x7]
   simp [S5, S4, S3, S2, S1, x1, x4, x5, x6, x7]⟩
 simp only [List.length_reverse] at hm2
 simp [S4, S3, S2, S1, hTU, hTW] at hc1 hc2 hc3 hc4 hc5 ⊢
 have hmul : L + 1 ≤ (us.length + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
 nlinarith only [hF, h0, h1, hlen, hil, hjl, hmul]
lemma wh (v L : ℕ) (us ws : List ℕ)
  (hlen : us.length = ws.length)
  (hv_lt : v < 2 ^ L) (hu_lt : ∀ u ∈ us, u < 2 ^ L) (hw_lt : ∀ w ∈ ws, w < 2 ^ L)
  (hL : 1 ≤ L) (r : Reg) (S : zl)
  (hV : S .qi = v.bits.map some)
  (hEU : S .qj = us.flatMap (fun x => none :: x.bits.map some))
  (hEW : S .qk = ws.flatMap (fun x => none :: x.bits.map some))
  (hTU : S .ql = []) (hTW : S .qm = [])
  (hBI : S .qy = []) (hBJ : S .qt = [])
  (hF : S .qn = []) (hL0 : S .ke = []) (hL1 : S .kf = [])
  (hT : tempsEmpty S)
  (hbd : ∀ w : W, (S w).length ≤ (us.length + 1) * (L + 1)) :
  let e := List.zip us ws
  let out := List.replicate v true ++ [false] ++
    (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
      i != j && (e.contains (i.val, j.val) || e.contains (j.val, i.val))).flatten
  EB yu (r, z2 [] [] S)
    (1000 * (v + 1) ^ 2 * (us.length + 1) * (L + 1) + allW.length * (3 * ((us.length + 1) * (L + 1) + L + 1) + 2) + 50)
    ({}, z2 [] out (fun _ => [])) := by
 intro e out
 let cell (a b : ℕ) : Bool := decide (a ≠ b) && (e.contains (a, b) || e.contains (b, a))
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hvl : v.bits.length ≤ L := bL hv_lt
 have hinner : ∀ (k : ℕ) (acc : List Bool) (r : Reg) (T : zl),
    k ≤ v → ∀ (i : ℕ), i < v →
    T .qy = i.bits.map some → T .qt = k.bits.map some →
    T .qj = us.flatMap (fun x => none :: x.bits.map some) →
    T .qk = ws.flatMap (fun x => none :: x.bits.map some) →
    T .ql = [] → T .qm = [] →
    (T .qn).length ≤ 1 → (T .ke).length ≤ L → (T .kf).length ≤ L → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (seqs [
      zf (seqs [z8 .ke 1, xz .qt .ke .kv, zw .qy .qt]),
      .ite (fun r => r.cmp == 1)
        (.push .out (fun _ => false))
        (seqs [
         zf vm,
         zf (z6 .qn),
         .push .out (fun r => r.a.isSome)
        ]),
      zf (z6 .qt)
    ]))
    ({ r with a := (k.bits.map some).head? }, z2 [] acc T)
    (560 * (k + 1) * (us.length + 1) * (L + 1))
    (r', z2 [] (((List.range k).map (fun j => cell i j)) ++ acc) T') ∧
    T' .qt = [] ∧ T' .qj = us.flatMap (fun x => none :: x.bits.map some) ∧
    T' .qk = ws.flatMap (fun x => none :: x.bits.map some) ∧
    T' .ql = [] ∧ T' .qm = [] ∧ (T' .qn).length ≤ 1 ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ L ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qt → w ≠ .ke → w ≠ .kf → w ≠ .qn → w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → T' w = T w := by
  intro k
  induction k with
  | zero =>
    intro acc r T _ i _ _ hTJ heu hew htu htw htf hl0 hl1 hte
    exact ⟨{ r with a := none }, T, eM (z5 (by simp)) (by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))),
      by simpa using hTJ, heu, hew, htu, htw, htf, hl0, hl1, hte,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro acc r T hk i hi hTI hTJ heu hew htu htw htf hl0 hl1 hte
    have his : ((k + 1).bits.map some).head?.isSome = true := by
      rw [jn]; exact decide_eq_true (by omega)
    have hkl : k.bits.length ≤ L := bL (by omega)
    have hk1l : (k + 1).bits.length ≤ L := bL (by omega)
    have hil : i.bits.length ≤ L := bL (by omega)
    obtain ⟨r1, hr1⟩ := zb .ke 1 { r with a := ((k + 1).bits.map some).head? } T
    let T1 := update T .ke ((1 : ℕ).bits.map some)
    obtain ⟨r2, hr2⟩ := v0 (dst := .qt) (b := .ke) (tmp := .kv) wn wn wn (k + 1) 1 (by omega) r1 T1
      (by simp [T1, hTJ]) (by simp [T1]) (tU hte rfl).2.2.2.2.2.2.2.2
    let T2 := update (update T1 .ke []) .qt (k.bits.map some)
    have hT2_te : tempsEmpty T2 := tU (tU (tU hte rfl) rfl) rfl
    obtain ⟨r3, hr3, hcmp⟩ := j0 (a := .qy) (b := .qt) rfl rfl i k r2 T2 (by simp [T2, T1, hTI]) (by simp [T2]) hT2_te
    have hstep_out : ∃ r4 T4, EB (.ite (fun r => r.cmp == 1)
        (.push .out (fun _ => false))
        (seqs [zf vm, zf (z6 .qn), .push .out (fun r => r.a.isSome)]))
        (r3, z2 [] acc T2)
        (460 * (us.length + 1) * (L + 1))
        (r4, z2 [] (cell i k :: acc) T4) ∧
        T4 .qy = i.bits.map some ∧ T4 .qt = k.bits.map some ∧
        T4 .qj = us.flatMap (fun x => none :: x.bits.map some) ∧
        T4 .qk = ws.flatMap (fun x => none :: x.bits.map some) ∧
        T4 .ql = [] ∧ T4 .qm = [] ∧
        (T4 .qn).length ≤ 1 ∧ (T4 .ke).length ≤ L ∧ (T4 .kf).length ≤ L ∧ tempsEmpty T4 ∧
        ∀ w, w ≠ .qt → w ≠ .ke → w ≠ .kf → w ≠ .qn → w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → T4 w = T w := by
      by_cases hik : i = k
      · have hc : (r3.cmp == 1) = true := by simp [hcmp, z7, hik]
        have hpu := ePu (K := CK W) .out (fun _ : Reg => false) r3 (z2 [] acc T2)
        have hC : update (z2 [] acc T2) .out (false :: acc) = z2 [] (cell i k :: acc) T2 := by
         funext x; cases x <;> simp [cell, hik]
        have h1_len : (1 : ℕ).bits.length = 1 := h1l
        refine ⟨r3, T2, eM (eIT hc (by simpa [hC] using hpu)) (by nlinarith only [hk1l, hkl, h1_len, hL]),
         by simp [T2, T1, hTI], by simp [T2], by simp [T2, T1, heu], by simp [T2, T1, hew],
         by simp [T2, T1, htu], by simp [T2, T1, htw], by simp [T2, T1, htf],
         by simp [T2], by simp [T2, T1, hl1], hT2_te,
         fun w w1 w2 _ _ _ _ _ _ => by simp [T2, T1, w1, w2]⟩
      · have hc : (r3.cmp == 1) = false := by simp [hcmp, z7, hik]; split_ifs <;> decide
        obtain ⟨rs, Ts, hrs, hrf, hreu, hrew, hrtu, hrtw, hrl0, hrl1, hte_s, hfr_s⟩ :=
         eb_scanEdge i k L us ws hlen (by omega) (by omega) hu_lt hw_lt r3 T2
           (by simp [T2, T1, hTI]) (by simp [T2]) (by simp [T2, T1, heu]) (by simp [T2, T1, hew])
           (by simp [T2, T1, htu]) (by simp [T2, T1, htw]) (by simp [T2, T1, htf])
           (by simp [T2]) (by simp [T2, T1, hl1]) hT2_te
        let found := e.contains (i, k) || e.contains (k, i)
        have hpkf : EB (z6 .qn) (rs, Ts) 1 ({ rs with a := (Ts .qn).head? }, Ts) := ePk .qn _ rs Ts
        have hpu := ePu (K := CK W) .out (fun r : Reg => r.a.isSome)
         { rs with a := (Ts .qn).head? } (z2 [] acc Ts)
        have hbit : (Ts .qn).head?.isSome = cell i k := by
         rw [hrf]; simp only [cell, hik, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
         cases hf : (e.contains (i, k) || e.contains (k, i)) <;> simp [e] at hf ⊢ <;> simp [hf]
        have hC : update (z2 [] acc Ts) .out ((Ts .qn).head?.isSome :: acc) =
           z2 [] (cell i k :: acc) Ts := by
         funext x; cases x <;> simp [hbit]
        refine ⟨{ rs with a := (Ts .qn).head? }, Ts,
         eM (eIF hc (eS (jd hrs [] acc) (eS (jd hpkf [] acc) (by simpa [hC, seqs] using hpu)))) (by nlinarith only [hk1l, hkl, hil, h1l, hL]),
         by rw [hfr_s .qy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [T2, T1, hTI],
         by rw [hfr_s .qt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [T2],
         hreu, hrew, hrtu, hrtw,
         by rw [hrf]; cases (e.contains (i, k) || e.contains (k, i)) <;> simp [h1l],
         by simp [hrl0], by simp [hrl1], hte_s,
         fun w w1 w2 w3 w4 w5 w6 w7 w8 => by
           rw [hfr_s w w4 w5 w6 w7 w8 w2 w3]; simp [T2, T1, w1, w2]⟩
    obtain ⟨r4, T4, h4, h4i, h4j, h4eu, h4ew, h4tu, h4tw, h4f, h40, h41, h4te, h4fr⟩ := hstep_out
    have hpkj : EB (z6 .qt) (r4, T4) 1 ({ r4 with a := (k.bits.map some).head? }, T4) := by
      simpa [h4j] using ePk .qt (fun r x => { r with a := x }) r4 T4
    obtain ⟨r', T', hrest, hrj, hreu, hrew, hrtu, hrtw, hrf, hr0, hr1', hrte, hfr⟩ :=
      ih (cell i k :: acc) r4 T4 (by omega) i hi h4i h4j h4eu h4ew h4tu h4tw h4f h40 h41 h4te
    have hrange : (List.range (k + 1)).map (fun j => cell i j) ++ acc =
        (List.range k).map (fun j => cell i j) ++ (cell i k :: acc) := by
      rw [List.range_succ, List.map_append, List.append_assoc]; rfl
    rw [← hrange] at hrest
    refine ⟨r', T',
      eM (z3 his (eS (jd (eS hr1 (eS hr2 hr3)) [] acc) (eS h4 (jd hpkj [] (cell i k :: acc)))) hrest) ?_,
      hrj, hreu, hrew, hrtu, hrtw, hrf, hr0, hr1', hrte,
      fun w w1 w2 w3 w4 w5 w6 w7 w8 => by
        rw [hfr w w1 w2 w3 w4 w5 w6 w7 w8, h4fr w w1 w2 w3 w4 w5 w6 w7 w8]⟩
    · simp only [T1, update_self, h1l, List.length_map] at hr1 hr2 hr3
      have hmul : L + 1 ≤ (us.length + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith only [hk1l, hkl, hil, h1l, hL, hl0, hmul]
 have houter : ∀ (m : ℕ) (acc : List Bool) (r : Reg) (T : zl),
    m ≤ v → T .qi = v.bits.map some → T .qy = m.bits.map some →
    T .qj = us.flatMap (fun x => none :: x.bits.map some) →
    T .qk = ws.flatMap (fun x => none :: x.bits.map some) →
    T .ql = [] → T .qm = [] →
    (T .qt).length ≤ L → (T .qn).length ≤ 1 → (T .ke).length ≤ L → (T .kf).length ≤ L → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (seqs [
      zf (seqs [z8 .ke 1, xz .qy .ke .kv, zc .qi .qt]),
      .seq (zf (z6 .qt)) (.while (fun r => r.a.isSome) (seqs [
        zf (seqs [z8 .ke 1, xz .qt .ke .kv, zw .qy .qt]),
        .ite (fun r => r.cmp == 1)
         (.push .out (fun _ => false))
         (seqs [
           zf vm,
           zf (z6 .qn),
           .push .out (fun r => r.a.isSome)
         ]),
        zf (z6 .qt)
      ])),
      zf (z6 .qy)
    ]))
    ({ r with a := (m.bits.map some).head? }, z2 [] acc T)
    (640 * (m + 1) * (v + 1) * (us.length + 1) * (L + 1))
    (r', z2 [] (((List.range m).flatMap (fun i => (List.range v).map (fun j => cell i j))) ++ acc) T') ∧
    T' .qi = v.bits.map some ∧ T' .qy = [] ∧ (T' .qt).length ≤ L ∧
    T' .qj = us.flatMap (fun x => none :: x.bits.map some) ∧
    T' .qk = ws.flatMap (fun x => none :: x.bits.map some) ∧
    T' .ql = [] ∧ T' .qm = [] ∧ (T' .qn).length ≤ 1 ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ L ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qy → w ≠ .qt → w ≠ .ke → w ≠ .kf → w ≠ .qn → w ≠ .qj → w ≠ .qk → w ≠ .ql → w ≠ .qm → T' w = T w := by
  intro m
  induction m with
  | zero =>
    intro acc r T _ hTV hTI heu hew htu htw hbj htf hl0 hl1 hte
    exact ⟨{ r with a := none }, T, eM (z5 (by simp)) (by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))),
      hTV, hTI, hbj, heu, hew, htu, htw, htf, hl0, hl1, hte,
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ m ih =>
    intro acc r T hm hTV hTI heu hew htu htw hbj htf hl0 hl1 hte
    have his : ((m + 1).bits.map some).head?.isSome = true := by
      rw [jn]; exact decide_eq_true (by omega)
    have hml : m.bits.length ≤ L := bL (by omega)
    have hm1l : (m + 1).bits.length ≤ L := bL (by omega)
    obtain ⟨r1, hr1⟩ := zb .ke 1 { r with a := ((m + 1).bits.map some).head? } T
    let T1 := update T .ke ((1 : ℕ).bits.map some)
    obtain ⟨r2, hr2⟩ := v0 (dst := .qy) (b := .ke) (tmp := .kv) wn wn wn (m + 1) 1 (by omega) r1 T1
      (by simp [T1, hTI]) (by simp [T1]) (tU hte rfl).2.2.2.2.2.2.2.2
    let T2 := update (update T1 .ke []) .qy (m.bits.map some)
    obtain ⟨r3, hr3⟩ := zm (src := .qi) (dst := .qt) wn wn wn v (T2 .qt) r2 T2
      (by simp [T2, T1, hTV]) rfl (tU (tU (tU hte rfl) rfl) rfl).2.2.2.2.2.2.2.2
    let T3 := update T2 .qt (v.bits.map some)
    have hpkj : EB (z6 .qt) (r3, T3) 1 ({ r3 with a := (v.bits.map some).head? }, T3) := by
      simpa [T3] using ePk .qt (fun r x => { r with a := x }) r3 T3
    obtain ⟨r4, T4, hin, h4j, h4eu, h4ew, h4tu, h4tw, h4f, h40, h41, h4te, h4fr⟩ :=
      hinner v acc r3 T3 le_rfl m (by omega)
        (by simp [T3, T2]) (by simp [T3]) (by simp [T3, T2, T1, heu]) (by simp [T3, T2, T1, hew])
        (by simp [T3, T2, T1, htu]) (by simp [T3, T2, T1, htw]) (by simp [T3, T2, T1, htf])
        (by simp [T3, T2]) (by simp [T3, T2, T1, hl1])
        (tU (tU (tU (tU hte rfl) rfl) rfl) rfl)
    have h4i : T4 .qy = m.bits.map some := by
      rw [h4fr .qy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [T3, T2]
    have h4v : T4 .qi = v.bits.map some := by
      rw [h4fr .qi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [T3, T2, T1, hTV]
    have hpki : EB (z6 .qy) (r4, T4) 1 ({ r4 with a := (m.bits.map some).head? }, T4) := by
      simpa [h4i] using ePk .qy (fun r x => { r with a := x }) r4 T4
    let acc' := (List.range v).map (fun j => cell m j) ++ acc
    obtain ⟨r', T', hrest, hrv, hri, hrj, hreu, hrew, hrtu, hrtw, hrf, hr0, hr1', hrte, hfr⟩ :=
      ih acc' r4 T4 (by omega) h4v h4i h4eu h4ew h4tu h4tw (by rw [h4j]; simp) h4f h40 h41 h4te
    have hfm : (List.range (m + 1)).flatMap (fun i => (List.range v).map (fun j => cell i j)) ++ acc =
        (List.range m).flatMap (fun i => (List.range v).map (fun j => cell i j)) ++ acc' := by
      rw [List.range_succ, List.flatMap_append, List.append_assoc]; simp [acc']
    rw [← hfm] at hrest
    refine ⟨r', T',
      eM (z3 his (eS (jd (eS hr1 (eS hr2 hr3)) [] acc) (eS (eS (jd hpkj [] acc) hin) (jd hpki [] acc'))) hrest) ?_,
      hrv, hri, hrj, hreu, hrew, hrtu, hrtw, hrf, hr0, hr1', hrte,
      fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 => by
        rw [hfr w w1 w2 w3 w4 w5 w6 w7 w8 w9, h4fr w w2 w3 w4 w5 w6 w7 w8 w9]
        simp [T3, T2, T1, w1, w2, w3]⟩
    · have hbj' : (T2 .qt).length ≤ L := by simpa [T2, T1] using hbj
      have h1v : L + 1 ≤ (v + 1) * (us.length + 1) * (L + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      simp only [T1, update_self, h1l, List.length_map] at hr1 hr2 hr3
      nlinarith only [hm1l, hml, hvl, h1l, hL, hl0, hbj', h1v]
 obtain ⟨c1, hc1⟩ := zm (src := .qi) (dst := .qy) wn wn wn v [] r S hV hBI hT.2.2.2.2.2.2.2.2
 let S1 := update S .qy (v.bits.map some)
 have hpkI : EB (z6 .qy) (c1, S1) 1 ({ c1 with a := (v.bits.map some).head? }, S1) := by
  simpa [S1] using ePk .qy (fun r x => { r with a := x }) c1 S1
 obtain ⟨m1, M1, hm1, hM1v, hM1i, hM1j, hM1eu, hM1ew, hM1tu, hM1tw, hM1f, hM10, hM11, hM1te, hM1fr⟩ :=
  houter v [] c1 S1 le_rfl (by simp [S1, hV]) (by simp [S1])
    (by simp [S1, hEU]) (by simp [S1, hEW]) (by simp [S1, hTU]) (by simp [S1, hTW])
    (by simp [S1, hBJ]) (by simp [S1, hF]) (by simp [S1, hL0]) (by simp [S1, hL1])
    (tU hT rfl)
 let mat : List Bool := (List.range v).flatMap (fun i => (List.range v).map (fun j => cell i j))
 have hmat_eq : mat = (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
    i != j && (e.contains (i.val, j.val) || e.contains (j.val, i.val))).flatten := by
  have hfun : ∀ i j : Fin v, (i != j && (e.contains (i.val, j.val) || e.contains (j.val, i.val))) =
      (decide (i.val ≠ j.val) && (e.contains (i.val, j.val) || e.contains (j.val, i.val))) :=
    fun i j => by by_cases h : i.val = j.val <;> simp [h, Fin.ext_iff]
  simp_rw [hfun]
  exact (vn (f := fun i j => decide (i ≠ j) && (e.contains (i, j) || e.contains (j, i))) v).symm
 have hpf := ePu (K := CK W) .out (fun _ : Reg => false) m1 (z2 [] mat M1)
 have hCf : update (z2 [] mat M1) .out (false :: mat) = z2 [] (false :: mat) M1 := by
  funext x; cases x <;> simp
 have hrep : ∀ (k : ℕ) (acc : List Bool) (r : Reg) (T : zl),
    k ≤ v → T .qi = k.bits.map some → (T .ke).length ≤ L → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (seqs [
      zf (seqs [z8 .ke 1, xz .qi .ke .kv]),
      .push .out (fun _ => true),
      zf (z6 .qi)
    ]))
    ({ r with a := (k.bits.map some).head? }, z2 [] acc T)
    (45 * (k + 1) * (L + 1)) (r', z2 [] (List.replicate k true ++ acc) T') ∧
    T' .qi = [] ∧ (T' .ke).length ≤ L ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qi → w ≠ .ke → T' w = T w := by
  intro k
  induction k with
  | zero =>
    intro acc r T _ hTV hl0 hte
    exact ⟨{ r with a := none }, T, eM (z5 (by simp)) (by exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))),
      hTV, hl0, hte, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro acc r T hk hTV hl0 hte
    have his : ((k + 1).bits.map some).head?.isSome = true := by
      rw [jn]; exact decide_eq_true (by omega)
    have hkl : k.bits.length ≤ L := bL (by omega)
    have hk1l : (k + 1).bits.length ≤ L := bL (by omega)
    obtain ⟨r1, hr1⟩ := zb .ke 1 { r with a := ((k + 1).bits.map some).head? } T
    let T1 := update T .ke ((1 : ℕ).bits.map some)
    obtain ⟨r2, hr2⟩ := v0 (dst := .qi) (b := .ke) (tmp := .kv) wn wn wn (k + 1) 1 (by omega) r1 T1
      (by simp [T1, hTV]) (by simp [T1]) (tU hte rfl).2.2.2.2.2.2.2.2
    let T2 := update (update T1 .ke []) .qi (k.bits.map some)
    have hpu := ePu (K := CK W) .out (fun _ : Reg => true) r2 (z2 [] acc T2)
    have hC : update (z2 [] acc T2) .out (true :: acc) = z2 [] (true :: acc) T2 := by
      funext x; cases x <;> simp
    have hpkv : EB (z6 .qi) (r2, T2) 1 ({ r2 with a := (k.bits.map some).head? }, T2) := by
      simpa [T2] using ePk .qi (fun r x => { r with a := x }) r2 T2
    obtain ⟨r', T', hrest, hrv, hr0, hrte, hfr⟩ := ih (true :: acc) r2 T2 (by omega) (by simp [T2])
      (by simp [T2]) (tU (tU (tU hte rfl) rfl) rfl)
    have hrepl : List.replicate (k + 1) true ++ acc = List.replicate k true ++ (true :: acc) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [← hrepl] at hrest
    refine ⟨r', T',
      eM (z3 his (eS (jd (eS hr1 hr2) [] acc) (eS (by simpa [hC] using hpu) (jd hpkv [] (true :: acc)))) hrest) ?_,
      hrv, hr0, hrte, fun w w1 w2 => by rw [hfr w w1 w2]; simp [T2, T1, w1, w2]⟩
    · simp only [h1l] at hr1 hr2 ⊢
      nlinarith only [hk1l, hkl, h1l, hL, hl0]
 have hpkV : EB (z6 .qi) (m1, M1) 1 ({ m1 with a := (v.bits.map some).head? }, M1) := by
  simpa [hM1v] using ePk .qi (fun r x => { r with a := x }) m1 M1
 obtain ⟨m2, M2, hmr, hM2v, hM20, hM2te, hM2fr⟩ := hrep v (false :: mat) m1 M1 le_rfl hM1v hM10 hM1te
 have hM2bd : ∀ w : W, (M2 w).length ≤ (us.length + 1) * (L + 1) + L + 1 := by
  intro w
  by_cases wv : w = .qi; · subst wv; simp [hM2v]
  by_cases w0 : w = .ke; · subst w0; omega
  rw [hM2fr w wv w0]
  by_cases wi : w = .qy; · subst wi; simp [hM1i]
  by_cases wj : w = .qt; · subst wj; omega
  by_cases w1 : w = .kf; · subst w1; omega
  by_cases wf : w = .qn; · subst wf; omega
  by_cases weu : w = .qj
  · subst weu; rw [hM1eu]
    have := hbd .qj; rw [hEU] at this; omega
  by_cases wew : w = .qk
  · subst wew; rw [hM1ew]
    have := hbd .qk; rw [hEW] at this; omega
  by_cases wtu : w = .ql; · subst wtu; simp [hM1tu]
  by_cases wtw : w = .qm; · subst wtw; simp [hM1tw]
  rw [hM1fr w wi wj w0 w1 wf weu wew wtu wtw]
  simp only [S1, update_of_ne wi]
  exact (hbd w).trans (by omega)
 obtain ⟨m3, hm3⟩ := yv ((us.length + 1) * (L + 1) + L + 1) m2 M2 hM2bd
 have hld := eLd (K := CK W) (fun _ : Reg => ({} : Reg)) m3 (z2 [] out (fun _ => []))
 have hout_eq : List.replicate v true ++ (false :: mat) = out := by
  simp [out, hmat_eq, List.append_assoc]
 rw [hout_eq] at hmr
 exact eM (eS (jd hc1 [] []) (eS (eS (jd hpkI [] []) (by simpa using hm1))
  (eS (by simpa [hCf] using hpf) (eS (eS (jd hpkV [] (false :: mat)) hmr)
    (eS (jd hm3 [] out) hld))))) (by
      simp only [List.length_nil]
      have hsq : (v + 1) * (v + 1) = (v + 1) ^ 2 := by ring
      have h1 : (v + 1) * (L + 1) ≤ (v + 1) ^ 2 * (us.length + 1) * (L + 1) := by
        have ha : v + 1 ≤ (v + 1) ^ 2 := by rw [← hsq]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hb : (v + 1) ^ 2 ≤ (v + 1) ^ 2 * (us.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.mul_le_mul_right _ (ha.trans hb)
      have h2 : L + 1 ≤ (v + 1) ^ 2 * (us.length + 1) * (L + 1) :=
        (Nat.le_mul_of_pos_left _ (by omega)).trans h1
      have h3 : 640 * (v + 1) * (v + 1) * (us.length + 1) * (L + 1) = 640 * ((v + 1) ^ 2 * (us.length + 1) * (L + 1)) := by ring
      nlinarith only [hvl, hL, h1, h2, h3])
lemma vd {x dst : W}
  (hx : jl x = false) (hd : jl dst = false)
  (hx6 : x ≠ .kk) (hx7 : x ≠ .kl) (hxd : x ≠ dst)
  (hd6 : dst ≠ .kk) (hd7 : dst ≠ .kl) (hd5 : dst ≠ .kj)
  (hdO : dst ≠ .qe) (hdU : dst ≠ .qw) (hdTJ : dst ≠ .qx) (hdNM1 : dst ≠ .qv)
  (o u tj nm1 vx L : ℕ) (old : List (Option Bool))
  (ho_lt : o + nm1 < 2 ^ L) (hu_lt : u < 2 ^ L) (htj_lt : tj < 2 ^ L)
  (hnm1_lt : nm1 < 2 ^ L) (hvx_lt : vx < 2 ^ L) (hvx_le : vx ≤ nm1) (htj_le : tj ≤ nm1) (hu_le : u ≤ nm1)
  (r : Reg) (S : zl)
  (hO : S .qe = o.bits.map some) (hU : S .qw = u.bits.map some)
  (hTJ : S .qx = tj.bits.map some) (hNM1 : S .qv = nm1.bits.map some)
  (hX : S x = vx.bits.map some) (h5 : S .kj = [])
  (h6 : S .kk = []) (h7 : S .kl = []) (hD : S dst = old) (hT : tempsEmpty S) :
  let val := o + zg tj nm1 (zg 0 u vx)
  ∃ r' S', EB (xk x dst) (r, S) (3 * old.length + 350 * (L + 1)) (r', S') ∧
   S' dst = val.bits.map some ∧ S' .kk = [] ∧ S' .kl = [] ∧
   tempsEmpty S' ∧
   ∀ w, w ≠ dst → w ≠ .kk → w ≠ .kl → S' w = S w := by
 intro val
 have h5_0 : S .kj = (0 : ℕ).bits.map some := by simpa using h5
 have hswap1_le : zg 0 u vx ≤ nm1 := by unfold zg; split_ifs <;> omega
 have hswap2_le : zg tj nm1 (zg 0 u vx) ≤ nm1 := by unfold zg; split_ifs <;> omega
 obtain ⟨r1, hr1⟩ := kz (x := x) (a := .kj) (b := .qw) (dst := .kk) (by intro h; subst h; exact hx6 rfl) wn wn
  hx rfl rfl rfl vx 0 u [] r S hX h5_0 hU h6 hT
 let s1 := zg 0 u vx
 let S1 := update S .kk (s1.bits.map some)
 change EB (yk x .kj .qw .kk) (r, S) _ (r1, S1) at hr1
 obtain ⟨r2, hr2⟩ := kz (x := .kk) (a := .qx) (b := .qv) (dst := .kl) wn wn wn rfl rfl rfl rfl
  s1 tj nm1 [] r1 S1 (by simp [S1]) (by simp [S1, hTJ]) (by simp [S1, hNM1]) (by simp [S1, h7])
  (tU hT rfl)
 let s2 := zg tj nm1 s1
 let S2 := update S1 .kl (s2.bits.map some)
 change EB (yk .kk .qx .qv .kl) (r1, S1) _ (r2, S2) at hr2
 obtain ⟨r3, hr3⟩ := zm (src := .qe) (dst := dst) hdO.symm wn (by intro h; subst h; cases hd) o old r2 S2
  (by simp [S2, S1, hO]) (by simp [S2, S1, hd6, hd7, hD])
  (tU (tU hT rfl) rfl).2.2.2.2.2.2.2.2
 let S3 := update S2 dst (o.bits.map some)
 obtain ⟨r4, hr4⟩ := ji (dst := dst) (src := .kl) hd7 hd rfl o s2 r3 S3
  (by simp [S3]) (by simp [S3, hd7.symm, S2])
  (tU (tU (tU hT rfl) rfl) hd)
 let S4 := update S3 dst ((o + s2).bits.map some)
 obtain ⟨r5, hr5⟩ := z1 .kk r4 S4
 let S5 := update S4 .kk []
 obtain ⟨r6, hr6⟩ := z1 .kl r5 S5
 let S6 := update S5 .kl []
 have hS6_te : tempsEmpty S6 :=
  tU (tU (tU (tU (tU (tU hT rfl) rfl) hd) hd) rfl) rfl
 have hs1l : s1.bits.length ≤ L := bL (by omega)
 have hs2l : s2.bits.length ≤ L := bL (by dsimp [s2, s1] at hswap2_le ⊢; omega)
 have hol : o.bits.length ≤ L := bL (by omega)
 have hul : u.bits.length ≤ L := bL hu_lt
 have htjl : tj.bits.length ≤ L := bL htj_lt
 have hnm1l : nm1.bits.length ≤ L := bL hnm1_lt
 have hvxl : vx.bits.length ≤ L := bL hvx_lt
 refine ⟨r6, S6, eM (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 hr6))))) ?_,
  by simp [S6, S5, S4, hd6, hd7, val, s2, s1],
  by simp [S6, S5], by simp [S6], hS6_te,
  fun w w1 w2 w3 => by simp [S6, S5, S4, S3, S2, S1, w1, w2, w3]⟩
 have hS4l6 : (S4 .kk).length ≤ L := by simp [S4, S3, S2, S1, hd6.symm]; exact hs1l
 have hS5l7 : (S5 .kl).length ≤ L := by simp [S5, S4, S3, S2, S1, hd7.symm]; exact hs2l
 have h0l : (0 : ℕ).bits.length = 0 := by decide
 simp only [List.length_nil, h0l]
 nlinarith only [hS4l6, hS5l7, hs1l, hs2l, hol, hul, htjl, hnm1l, hvxl]
lemma eb_fVal (p m j L : ℕ)
   (hm : m ≤ 2) (hbd : if m = 0 then 2 * j ≤ p else j ≤ p / 3)
   (hp_lt : p + 3 < 2 ^ L) (hsq_lt : p ^ 2 + 3 < 2 ^ L) (hL : 2 ≤ L)
   (r : Reg) (S : zl)
   (hP : S .qq = p.bits.map some) (hM : S .qr = m.bits.map some) (hJ : S .qt = j.bits.map some)
   (h0 : S .ke = []) (h1 : S .kf = []) (h2 : S .kg = []) (h3 : S .kh = []) (h4 : S .ki = [])
   (hT : tempsEmpty S) :
   ∃ r', EB pFVal (r, S) (800 * (L + 1) ^ 2)
     (r', update S .ke ((fVal p m j).bits.map some)) := by
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hj_len : j.bits.length ≤ L := bL (by split_ifs at hbd <;> omega)
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hfinish : ∀ (r' : Reg) (S' : zl),
     S' .ke = (fVal p m j).bits.map some →
     (S' .kf).length ≤ L → (S' .kg).length ≤ L → (S' .kh).length ≤ L → (S' .ki).length ≤ L →
     (∀ w, w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → S' w = S w) →
     ∃ rf, EB (seqs [z0 .kf, z0 .kg, z0 .kh, z0 .ki]) (r', S') (15 * (L + 1))
      (rf, update S .ke ((fVal p m j).bits.map some)) := by
   intro r' S' h0' h1' h2' h3' h4' hfr
   obtain ⟨c1, hc1⟩ := z1 .kf r' S'
   obtain ⟨c2, hc2⟩ := z1 .kg c1 (update S' .kf [])
   obtain ⟨c3, hc3⟩ := z1 .kh c2 (update (update S' .kf []) .kg [])
   obtain ⟨c4, hc4⟩ := z1 .ki c3 (update (update (update S' .kf []) .kg []) .kh [])
   have hu : update (update (update (update S' .kf []) .kg []) .kh []) .ki [] =
      update S .ke ((fVal p m j).bits.map some) := by
     funext w
     by_cases w4 : w = .ki; · subst w4; simp [h4]
     by_cases w3 : w = .kh; · subst w3; simp [w4, h3]
     by_cases w2 : w = .kg; · subst w2; simp [w4, w3, h2]
     by_cases w1 : w = .kf; · subst w1; simp [w4, w3, w2, h1]
     by_cases w0 : w = .ke; · subst w0; simp [w4, w3, w2, w1, h0']
     simp [w4, w3, w2, w1, w0, hfr w w0 w1 w2 w3 w4]
   rw [hu] at hc4
   exact ⟨c4, eM (eS hc1 (eS hc2 (eS hc3 hc4))) (by simp at *; omega)⟩
 by_cases hm0 : m = 0
 · subst hm0
   have hjp : j ≤ p := by simp at hbd; omega
   obtain ⟨r1, hr1⟩ := zm (src := .qq) (dst := .kf) wn wn wn p [] { r with a := none } S hP h1 hT.2.2.2.2.2.2.2.2
   let S1 := update S .kf (p.bits.map some)
   obtain ⟨r2, hr2⟩ := xo (dst := .kf) (src := .qt) wn rfl rfl p j hjp r1 S1
     (by simp [S1]) (by simp [S1, hJ]) (tU hT rfl)
   let S2 := update S1 .kf ((p - j).bits.map some)
   obtain ⟨r3, hr3⟩ := zq (a := .qt) (b := .kf) (dst := .ke) wn wn wn rfl rfl rfl j (p - j) [] r2 S2
     (by simp [S2, S1, hJ]) (by simp [S2]) (by simp [S2, S1, h0])
     (tU (tU hT rfl) rfl)
   let S3 := update S2 .ke ((j * (p - j)).bits.map some)
   obtain ⟨rf, hrf⟩ := hfinish r3 S3 (by simp [S3, fVal])
     (by simp [S3, S2]; exact (z4 (Nat.sub_le p j)).trans hp_len)
     (by simp [S3, S2, S1, h2]) (by simp [S3, S2, S1, h3]) (by simp [S3, S2, S1, h4])
     (fun w w0 w1 _ _ _ => by simp [S3, S2, S1, w0, w1])
   let pNZ := seqs [
     z8 .kf 1, zw .qr .kf,
     .ite (fun r => r.cmp == 1)
      (seqs [z8 .kf 3, z9 .kf .qt .kg, zc .qq .kh, ja .kh .kg, z9 .qt .kh .ke])
      (seqs [z8 .kf 3, ze .qq .kf .kg .kh, zc .kg .kh, ja .kh .qt,
        z9 .kf .qt .ki, z9 .ki .kh .ke, zp .ke .kg, zp .ke .kg, jo .ke .kv])
   ]
   have hif := jw (w := .qr) (p := pNZ) (q := seqs [zc .qq .kf, ja .kf .qt, z9 .qt .kf .ke])
     hM (eS hr1 (eS hr2 hr3))
   have hsubl : (p - j).bits.length ≤ L := (z4 (Nat.sub_le p j)).trans hp_len
   refine ⟨rf, eM (eS hif hrf) ?_⟩
   simp only [List.length_nil]
   have hmul : (j.bits.length + 1) * (j.bits.length + (p - j).bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by
     nlinarith only [hj_len, hsubl, hL]
   nlinarith only [hp_len, hj_len, hsubl, hmul, hL]
 · have hpos : 0 < m := by omega
   have hjp : j ≤ p / 3 := by simpa [hm0] using hbd
   obtain ⟨s1, hs1⟩ := zb .kf 1 { r with a := (m.bits.map some).head? } S
   let S1 := update S .kf ((1 : ℕ).bits.map some)
   obtain ⟨s2, hs2, hcmp⟩ := j0 (a := .qr) (b := .kf) rfl rfl m 1 s1 S1
     (by simp [S1, hM]) (by simp [S1]) (tU hT rfl)
   by_cases hm1 : m = 1
   · subst hm1
     have hc : (s2.cmp == 1) = true := by simp [hcmp, z7]
     obtain ⟨r1, hr1⟩ := zb .kf 3 s2 S1
     let S2 := update S1 .kf ((3 : ℕ).bits.map some)
     obtain ⟨r2, hr2⟩ := zq (a := .kf) (b := .qt) (dst := .kg) wn wn wn rfl rfl rfl 3 j [] r1 S2
      (by simp [S2]) (by simp [S2, S1, hJ]) (by simp [S2, S1, h2]) (tU (tU hT rfl) rfl)
     let S3 := update S2 .kg ((3 * j).bits.map some)
     obtain ⟨r3, hr3⟩ := zm (src := .qq) (dst := .kh) wn wn wn p [] r2 S3
      (by simp [S3, S2, S1, hP]) (by simp [S3, S2, S1, h3]) (tU (tU (tU hT rfl) rfl) rfl).2.2.2.2.2.2.2.2
     let S4 := update S3 .kh (p.bits.map some)
     obtain ⟨r4, hr4⟩ := xo (dst := .kh) (src := .kg) wn rfl rfl p (3 * j) (by omega) r3 S4
      (by simp [S4]) (by simp [S4, S3]) (tU (tU (tU (tU hT rfl) rfl) rfl) rfl)
     let S5 := update S4 .kh ((p - 3 * j).bits.map some)
     obtain ⟨r5, hr5⟩ := zq (a := .qt) (b := .kh) (dst := .ke) wn wn wn rfl rfl rfl j (p - 3 * j) [] r4 S5
      (by simp [S5, S4, S3, S2, S1, hJ]) (by simp [S5]) (by simp [S5, S4, S3, S2, S1, h0])
      (tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl)
     let S6 := update S5 .ke ((j * (p - 3 * j)).bits.map some)
     obtain ⟨rf, hrf⟩ := hfinish r5 S6 (by simp [S6, fVal])
      (by simp [S6, S5, S4, S3, S2, h3l]; omega)
      (by simp [S6, S5, S4, S3]; exact (z4 (show 3 * j ≤ p by omega)).trans hp_len)
      (by simp [S6, S5]; exact (z4 (Nat.sub_le p (3 * j))).trans hp_len)
      (by simp [S6, S5, S4, S3, S2, S1, h4])
      (fun w w0 w1 w2 w3 _ => by simp [S6, S5, S4, S3, S2, S1, w0, w1, w2, w3])
     have hif := jq (w := .qr)
      (p := seqs [
        z8 .kf 1, zw .qr .kf,
        .ite (fun r => r.cmp == 1)
         (seqs [z8 .kf 3, z9 .kf .qt .kg, zc .qq .kh, ja .kh .kg, z9 .qt .kh .ke])
         (seqs [z8 .kf 3, ze .qq .kf .kg .kh, zc .kg .kh, ja .kh .qt,
          z9 .kf .qt .ki, z9 .ki .kh .ke, zp .ke .kg, zp .ke .kg, jo .ke .kv])
      ])
      (q := seqs [zc .qq .kf, ja .kf .qt, z9 .qt .kf .ke])
      hpos hM (eS hs1 (eS hs2 (eIT hc (eS hr1 (eS hr2 (eS hr3 (eS hr4 hr5)))))))
     have h3jl : (3 * j).bits.length ≤ L := (z4 (show 3 * j ≤ p by omega)).trans hp_len
     have hsubl : (p - 3 * j).bits.length ≤ L := (z4 (Nat.sub_le p (3 * j))).trans hp_len
     exact ⟨rf, eM (eS hif hrf) (by simp [S1, h1, h1l, h3l] at *; nlinarith)⟩
   · have hm2 : m = 2 := by omega
     subst hm2
     have hc : (s2.cmp == 1) = false := by simp [hcmp, z7]
     obtain ⟨r1, hr1⟩ := zb .kf 3 s2 S1
     let S2 := update S1 .kf ((3 : ℕ).bits.map some)
     obtain ⟨r2, hr2⟩ := zx (a := .qq) (b := .kf) (q := .kg) (rm := .kh) wn wn wn wn wn
      rfl rfl rfl rfl p 3 (by decide) [] [] r1 S2
      (by simp [S2, S1, hP]) (by simp [S2]) (by simp [S2, S1, h2]) (by simp [S2, S1, h3])
      (tU (tU hT rfl) rfl)
     let S3 := update (update S2 .kg ((p / 3).bits.map some)) .kh ((p % 3).bits.map some)
     obtain ⟨r3, hr3⟩ := zm (src := .kg) (dst := .kh) wn wn wn (p / 3) ((p % 3).bits.map some) r2 S3
      (by simp [S3]) (by simp [S3]) (by simp [tU, S3, S2, S1, hT.2.2.2.2.2.2.2.2])
     let S4 := update S3 .kh ((p / 3).bits.map some)
     have hS4_te : tempsEmpty S4 := tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl
     obtain ⟨r4, hr4⟩ := xo (dst := .kh) (src := .qt) wn rfl rfl (p / 3) j hjp r3 S4
      (by simp [S4]) (by simp [S4, S3, S2, S1, hJ]) hS4_te
     let S5 := update S4 .kh ((p / 3 - j).bits.map some)
     obtain ⟨r5, hr5⟩ := zq (a := .kf) (b := .qt) (dst := .ki) wn wn wn rfl rfl rfl 3 j [] r4 S5
      (by simp [S5, S4, S3, S2]) (by simp [S5, S4, S3, S2, S1, hJ]) (by simp [S5, S4, S3, S2, S1, h4])
      (tU hS4_te rfl)
     let S6 := update S5 .ki ((3 * j).bits.map some)
     obtain ⟨r6, hr6⟩ := zq (a := .ki) (b := .kh) (dst := .ke) wn wn wn rfl rfl rfl (3 * j) (p / 3 - j) [] r5 S6
      (by simp [S6]) (by simp [S6, S5]) (by simp [S6, S5, S4, S3, S2, S1, h0])
      (tU (tU hS4_te rfl) rfl)
     let S7 := update S6 .ke ((3 * j * (p / 3 - j)).bits.map some)
     have hS7_te : tempsEmpty S7 := tU (tU (tU hS4_te rfl) rfl) rfl
     obtain ⟨r7, hr7⟩ := ji (dst := .ke) (src := .kg) wn rfl rfl (3 * j * (p / 3 - j)) (p / 3) r6 S7
      (by simp [S7]) (by simp [S7, S6, S5, S4, S3]) hS7_te
     let S8 := update S7 .ke ((3 * j * (p / 3 - j) + p / 3).bits.map some)
     obtain ⟨r8, hr8⟩ := ji (dst := .ke) (src := .kg) wn rfl rfl (3 * j * (p / 3 - j) + p / 3) (p / 3) r7 S8
      (by simp [S8]) (by simp [S8, S7, S6, S5, S4, S3]) (tU hS7_te rfl)
     let S9 := update S8 .ke ((3 * j * (p / 3 - j) + p / 3 + p / 3).bits.map some)
     obtain ⟨r9, hr9⟩ := xm (dst := .ke) (tmp := .kv) wn (3 * j * (p / 3 - j) + p / 3 + p / 3) r8 S9
      (by simp [S9]) (tU (tU hS7_te rfl) rfl).2.2.2.2.2.2.2.2
     let S10 := update S9 .ke ((3 * j * (p / 3 - j) + p / 3 + p / 3 + 1).bits.map some)
     have hfv : 3 * j * (p / 3 - j) + p / 3 + p / 3 + 1 = fVal p 2 j := by simp [fVal]; omega
     obtain ⟨rf, hrf⟩ := hfinish r9 S10 (by simp [S10, hfv])
      (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, h3l]; omega)
      (by simp [S10, S9, S8, S7, S6, S5, S4, S3]; exact (z4 (Nat.div_le_self p 3)).trans hp_len)
      (by simp [S10, S9, S8, S7, S6, S5]; exact (z4 (show p / 3 - j ≤ p by omega)).trans hp_len)
      (by simp [S10, S9, S8, S7, S6]; exact (z4 (show 3 * j ≤ p by omega)).trans hp_len)
      (fun w w0 w1 w2 w3 w4 => by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, w0, w1, w2, w3, w4])
     have hif := jq (w := .qr)
      (p := seqs [
        z8 .kf 1, zw .qr .kf,
        .ite (fun r => r.cmp == 1)
         (seqs [z8 .kf 3, z9 .kf .qt .kg, zc .qq .kh, ja .kh .kg, z9 .qt .kh .ke])
         (seqs [z8 .kf 3, ze .qq .kf .kg .kh, zc .kg .kh, ja .kh .qt,
          z9 .kf .qt .ki, z9 .ki .kh .ke, zp .ke .kg, zp .ke .kg, jo .ke .kv])
      ])
      (q := seqs [zc .qq .kf, ja .kf .qt, z9 .qt .kf .ke])
      hpos hM (eS hs1 (eS hs2 (eIF hc (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 hr9)))))))))))
     have hp3l : (p / 3).bits.length ≤ L := (z4 (Nat.div_le_self p 3)).trans hp_len
     have hsubl : (p / 3 - j).bits.length ≤ L := (z4 (show p / 3 - j ≤ p by omega)).trans hp_len
     have h3jl : (3 * j).bits.length ≤ L := (z4 (show 3 * j ≤ p by omega)).trans hp_len
     have hpm3l : (p % 3).bits.length ≤ L := (z4 (Nat.mod_le p 3)).trans hp_len
     have ht1_le : 3 * j * (p / 3 - j) ≤ p ^ 2 := by
      have h1 : 3 * j ≤ p := by omega
      have h2 : p / 3 - j ≤ p := by omega
      calc 3 * j * (p / 3 - j) ≤ p * p := Nat.mul_le_mul h1 h2
        _ = p ^ 2 := by ring
     have ht1l : (3 * j * (p / 3 - j)).bits.length ≤ L := by
      exact bL (by omega)
     have hq_bd : 3 * j * (p / 3 - j) + 2 * (p / 3) ≤ p ^ 2 := by
      have hq : 3 * (p / 3) ≤ p := Nat.mul_div_le p 3
      have hj3 : 3 * j ≤ 3 * (p / 3) := Nat.mul_le_mul_left 3 hjp
      have hs : p / 3 - j ≤ p / 3 := Nat.sub_le _ _
      have hm1' : 3 * j * (p / 3 - j) ≤ 3 * (p / 3) * (p / 3) := Nat.mul_le_mul hj3 hs
      by_cases hq0 : p / 3 = 0
      · simp [hq0] at hm1' ⊢
      · have hq1 : 1 ≤ p / 3 := Nat.pos_of_ne_zero hq0
        nlinarith only [hq, hm1', hq1]
     have ht2l : (3 * j * (p / 3 - j) + p / 3).bits.length ≤ L := bL (by omega)
     have ht3l : (3 * j * (p / 3 - j) + p / 3 + p / 3).bits.length ≤ L := bL (by omega)
     refine ⟨rf, eM (eS hif hrf) ?_⟩
     have hS11 : (S1 .kf).length = 1 := by simp [S1, h1l]
     have h2l : (2 : ℕ).bits.length = 2 := by decide
     simp only [h1, hS11, h1l, h2l, h3l, List.length_nil, List.length_map]
     have hm2' : (p.bits.length + 1) * (p.bits.length + 2 + 1) ≤ (L + 1) * (L + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
     have hm5' : (2 + 1) * (2 + j.bits.length + 1) ≤ 3 * (L + 3) :=
      Nat.mul_le_mul le_rfl (by omega)
     have hm6' : ((3 * j).bits.length + 1) * ((3 * j).bits.length + (p / 3 - j).bits.length + 1) ≤ (L + 1) * (2 * L + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
     nlinarith only [hp_len, hj_len, hp3l, hsubl, h3jl, hpm3l, ht1l, ht2l, ht3l, hL, hm2', hm5', hm6']
lemma yj (o p m j L : ℕ)
  (hp17 : 17 ≤ p) (hm : m ≤ 2)
  (hbd : j < (if m = 0 then p else p / 3 + 2))
  (hL_bd : o + p + 3 < 2 ^ L) (hL : 2 ≤ L) :
  let n := if m = 0 then p else p / 3 + 2
  let u := if m = 2 then n - 1 else 0
  let tj := zg 0 u j
  let g := fun x => o + zg tj (n - 1) (zg 0 u x)
  ∀ (cnt i : ℕ) (ue we : List ℕ) (r : Reg) (T : zl),
   n - i = cnt → i ≤ n →
   T .qe = o.bits.map some → T .qu = n.bits.map some → T .qv = (n - 1).bits.map some →
   T .qw = u.bits.map some → T .qx = tj.bits.map some →
   T .qy = i.bits.map some → T .qn = (1 : ℕ).bits.map some →
   T .qj = ue.flatMap (fun x => none :: x.bits.map some) →
   T .qk = we.flatMap (fun x => none :: x.bits.map some) →
   T .kj = [] → T .kk = [] → T .kl = [] →
   (T .qz).length ≤ L → (T .k0).length ≤ L → (T .ka).length ≤ L →
   tempsEmpty T →
   ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
     zw .qy .qu,
     .ite (fun r => r.cmp == 0)
      (seqs [
       xk .qy .qz,
       zc .qy .ka,
       jo .ka .kv,
       zw .ka .qu,
       .ite (fun r => r.cmp == 1) (z0 .ka) .nop,
       xk .ka .k0,
       je .qz .qj,
       je .k0 .qk,
       jo .qy .kv
      ])
      (z0 .qn)
   ]) (z6 .qn)))
   ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
   (900 * (cnt + 1) * (L + 1)) (r', T') ∧
   let cyc := ((List.range n).drop i).map fun t => (g t, g ((t + 1) % n))
   T' .qj = (cyc.reverse.map Prod.fst ++ ue).flatMap (fun x => none :: x.bits.map some) ∧
   T' .qk = (cyc.reverse.map Prod.snd ++ we).flatMap (fun x => none :: x.bits.map some) ∧
   T' .qn = [] ∧ (T' .qy).length ≤ L ∧ (T' .qz).length ≤ L ∧ (T' .k0).length ≤ L ∧
   (T' .ka).length ≤ L ∧ T' .kk = [] ∧ T' .kl = [] ∧ tempsEmpty T' ∧
   ∀ w, w ≠ .qj → w ≠ .qk → w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka → w ≠ .kk → w ≠ .kl → w ≠ .qn → T' w = T w := by
 intro n u tj g
 have hn_ge : 7 ≤ n := by dsimp [n]; split_ifs <;> omega
 have hn_le : n ≤ p := by dsimp [n]; split_ifs <;> omega
 have hj_le : j ≤ n - 1 := by dsimp [n]; split_ifs at hbd ⊢ <;> omega
 have hu_le : u ≤ n - 1 := by dsimp [u]; split_ifs <;> omega
 have htj_le : tj ≤ n - 1 := by dsimp [tj]; unfold zg; split_ifs <;> omega
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hn_len : n.bits.length ≤ L := bL (by omega)
 intro cnt
 induction cnt with
 | zero =>
  intro i ue we r T hcnt hle hTO hTN hTNM1 hTU hTTJ hTI hTF hTEU hTEW hTL5 hTL6 hTL7 hTGI hTGI1 hTX hTT
  have hieq : i = n := by omega
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .qy) (b := .qu) rfl rfl i n { r with a := ((1 : ℕ).bits.map some).head? } T hTI hTN hTT
  have hc : (r1.cmp == 0) = false := by simp [hcmp, z7, hieq]
  obtain ⟨r2, hr2⟩ := z1 .qn r1 T
  let T1 := update T .qn []
  have hpk : EB (z6 .qn) (r2, T1) 1 ({ r2 with a := none }, T1) := by
   simpa [T1] using ePk .qn (fun r x => { r with a := x }) r2 T1
  refine ⟨{ r2 with a := none }, T1,
   eM (z3 za (eS (eS hr1 (eIF hc hr2)) hpk) (z5 (by simp))) ?_,
   by simp [T1, hieq, hTEU, List.drop_eq_nil_of_le], by simp [T1, hieq, hTEW, List.drop_eq_nil_of_le], by simp [T1],
   by simpa [T1, hieq, hTI] using hn_len, by simpa [T1] using hTGI, by simpa [T1] using hTGI1,
   by simpa [T1] using hTX, by simp [T1, hTL6], by simp [T1, hTL7],
   tU hTT rfl,
   fun w _ _ _ _ _ _ _ _ w9 => by simp [T1, w9]⟩
  have hil : i.bits.length ≤ L := by simpa [hieq] using hn_len
  simp only [hTF, List.length_map, h1l] at hr2 ⊢
  nlinarith only [hil, hn_len, hL]
 | succ cnt ih =>
  intro i ue we r T hcnt hle hTO hTN hTNM1 hTU hTTJ hTI hTF hTEU hTEW hTL5 hTL6 hTL7 hTGI hTGI1 hTX hTT
  have hilt : i < n := by omega
  have hil : i.bits.length ≤ L := bL (by omega)
  have hsw_lt : ∀ a b x, a < n → b < n → x < n → zg a b x < n := by
   intro a b x ha hb hx; unfold zg; split_ifs <;> omega
  have hgi_lt : g i < 2 ^ L := by
   have := hsw_lt tj (n - 1) (zg 0 u i) (by omega) (by omega) (hsw_lt 0 u i (by omega) (by omega) hilt)
   dsimp [g]; omega
  have hgi1_lt : g ((i + 1) % n) < 2 ^ L := by
   have hmod : (i + 1) % n < n := Nat.mod_lt (i + 1) (show 0 < n by omega)
   have := hsw_lt tj (n - 1) (zg 0 u ((i + 1) % n)) (by omega) (by omega) (hsw_lt 0 u ((i + 1) % n) (by omega) (by omega) hmod)
   dsimp [g]; omega
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .qy) (b := .qu) rfl rfl i n { r with a := ((1 : ℕ).bits.map some).head? } T hTI hTN hTT
  have hc : (r1.cmp == 0) = true := by simp [hcmp, z7, hilt]
  obtain ⟨r2, T2, hr2, hT2GI, hT2L6, hT2L7, hT2T, hT2F⟩ := vd
   (x := .qy) (dst := .qz) rfl rfl (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   o u tj (n - 1) i L (T .qz) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) htj_le hu_le
   r1 T hTO hTU hTTJ hTNM1 hTI hTL5 hTL6 hTL7 rfl hTT
  obtain ⟨r3, hr3⟩ := zm (src := .qy) (dst := .ka) wn wn wn i (T2 .ka) r2 T2
   (by rw [hT2F .qy wn wn wn]; exact hTI) rfl hT2T.2.2.2.2.2.2.2.2
  let T3 := update T2 .ka (i.bits.map some)
  obtain ⟨r4, hr4⟩ := xm (dst := .ka) (tmp := .kv) wn i r3 T3 (by simp [T3]) (tU hT2T rfl).2.2.2.2.2.2.2.2
  let T4 := update T3 .ka ((i + 1).bits.map some)
  have hT4T : tempsEmpty T4 := tU (tU hT2T rfl) rfl
  obtain ⟨r5, hr5, hcmpX⟩ := j0 (a := .ka) (b := .qu) rfl rfl (i + 1) n r4 T4
   (by simp [T4]) (by simp [T4, T3, hT2F .qu wn wn wn, hTN]) hT4T
  have hmod_step : ∃ r6 T6,
     EB (.ite (fun r => r.cmp == 1) (z0 .ka) .nop) (r5, T4) (3 * L + 5) (r6, T6) ∧
     T6 .ka = ((i + 1) % n).bits.map some ∧ tempsEmpty T6 ∧ ∀ w, w ≠ .ka → T6 w = T4 w := by
   by_cases heq : i + 1 = n
   · have hcX : (r5.cmp == 1) = true := by simp [hcmpX, z7, heq]
     obtain ⟨r6, hr6⟩ := z1 .ka r5 T4
     have hxl : (T4 .ka).length ≤ L := by simpa [T4, heq] using hn_len
     exact ⟨r6, update T4 .ka [], eM (eIT hcX hr6) (by omega),
      by simp [heq], tU hT4T rfl, fun w hw => by simp [hw]⟩
   · have hlt : i + 1 < n := by omega
     have hcX : (r5.cmp == 1) = false := by simp [hcmpX, z7, hlt]
     exact ⟨r5, T4, eM (eIF hcX (eNp _ _)) (by omega),
      by simp [T4, Nat.mod_eq_of_lt hlt], hT4T, fun _ _ => rfl⟩
  obtain ⟨r6, T6, hr6, hT6X, hT6T, hT6F⟩ := hmod_step
  have hmod_le : (i + 1) % n ≤ n - 1 := by have := Nat.mod_lt (i + 1) (show 0 < n by omega); omega
  obtain ⟨r7, T7, hr7, hT7GI1, hT7L6, hT7L7, hT7T, hT7F⟩ := vd
   (x := .ka) (dst := .k0) rfl rfl (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   o u tj (n - 1) ((i + 1) % n) L (T6 .k0) (by omega) (by omega) (by omega) (by omega) (by omega) hmod_le htj_le hu_le
   r6 T6
   (by rw [hT6F .qe wn]; simp [T4, T3, hT2F .qe wn wn wn, hTO])
   (by rw [hT6F .qw wn]; simp [T4, T3, hT2F .qw wn wn wn, hTU])
   (by rw [hT6F .qx wn]; simp [T4, T3, hT2F .qx wn wn wn, hTTJ])
   (by rw [hT6F .qv wn]; simp [T4, T3, hT2F .qv wn wn wn, hTNM1])
   hT6X
   (by rw [hT6F .kj wn]; simp [T4, T3, hT2F .kj wn wn wn, hTL5])
   (by rw [hT6F .kk wn]; simp [T4, T3, hT2L6])
   (by rw [hT6F .kl wn]; simp [T4, T3, hT2L7])
   rfl hT6T
  have hT7GI : T7 .qz = (g i).bits.map some := by
   rw [hT7F .qz wn wn wn, hT6F .qz wn]
   simp [T4, T3, hT2GI, g, tj]
  obtain ⟨r8, hr8⟩ := jv (src := .qz) (lst := .qj) wn rfl rfl (g i) ue r7 T7 hT7GI
   (by rw [hT7F .qj wn wn wn, hT6F .qj wn]; simp [T4, T3, hT2F .qj wn wn wn, hTEU])
   hT7T
  let T8 := update T7 .qj ((g i :: ue).flatMap (fun x => none :: x.bits.map some))
  obtain ⟨r9, hr9⟩ := jv (src := .k0) (lst := .qk) wn rfl rfl (g ((i + 1) % n)) we r8 T8
   (by simp [T8, hT7GI1, g, tj])
   (by simp [T8, hT7F .qk wn wn wn, hT6F .qk wn, T4, T3, hT2F .qk wn wn wn, hTEW])
   (tU hT7T rfl)
  let T9 := update T8 .qk ((g ((i + 1) % n) :: we).flatMap (fun x => none :: x.bits.map some))
  obtain ⟨r10, hr10⟩ := xm (dst := .qy) (tmp := .kv) wn i r9 T9
   (by simp [T9, T8, hT7F .qy wn wn wn, hT6F .qy wn, T4, T3, hT2F .qy wn wn wn, hTI])
   (tU (tU hT7T rfl) rfl).2.2.2.2.2.2.2.2
  let T10 := update T9 .qy ((i + 1).bits.map some)
  have hpk : EB (z6 .qn) (r10, T10) 1 ({ r10 with a := ((1 : ℕ).bits.map some).head? }, T10) := by
   simpa [T10, T9, T8, hT7F .qn wn wn wn, hT6F .qn wn, T4, T3, hT2F .qn wn wn wn, hTF] using
     ePk .qn (fun r x => { r with a := x }) r10 T10
  have hgil : (g i).bits.length ≤ L := bL hgi_lt
  have hgi1l : (g ((i + 1) % n)).bits.length ≤ L := bL hgi1_lt
  have hmodl : ((i + 1) % n).bits.length ≤ L := bL (by omega)
  have hi1l : (i + 1).bits.length ≤ L := bL (by omega)
  obtain ⟨r', T', hrest, hreu, hrew, hrf, hbi, hgi', hgi1', hbx', hl6', hl7', hte', hfr'⟩ :=
   ih (i + 1) (g i :: ue) (g ((i + 1) % n) :: we) r10 T10
     (by omega) (by omega)
     (by simp [T10, T9, T8, hT7F .qe wn wn wn, hT6F .qe wn, T4, T3, hT2F .qe wn wn wn, hTO])
     (by simp [T10, T9, T8, hT7F .qu wn wn wn, hT6F .qu wn, T4, T3, hT2F .qu wn wn wn, hTN])
     (by simp [T10, T9, T8, hT7F .qv wn wn wn, hT6F .qv wn, T4, T3, hT2F .qv wn wn wn, hTNM1])
     (by simp [T10, T9, T8, hT7F .qw wn wn wn, hT6F .qw wn, T4, T3, hT2F .qw wn wn wn, hTU])
     (by simp [T10, T9, T8, hT7F .qx wn wn wn, hT6F .qx wn, T4, T3, hT2F .qx wn wn wn, hTTJ])
     (by simp [T10])
     (by simp [T10, T9, T8, hT7F .qn wn wn wn, hT6F .qn wn, T4, T3, hT2F .qn wn wn wn, hTF])
     (by simp [T10, T9, T8]) (by simp [T10, T9])
     (by simp [T10, T9, T8, hT7F .kj wn wn wn, hT6F .kj wn, T4, T3, hT2F .kj wn wn wn, hTL5])
     (by simp [T10, T9, T8, hT7L6]) (by simp [T10, T9, T8, hT7L7])
     (by simp [T10, T9, T8, hT7GI]; exact hgil)
     (by simp [T10, T9, T8, hT7GI1, g, tj]; exact hgi1l)
     (by simp [T10, T9, T8, hT7F .ka wn wn wn, hT6X]; exact hmodl)
     (tU (tU (tU hT7T rfl) rfl) rfl)
  have hdrop : ((List.range n).drop i).map (fun t => (g t, g ((t + 1) % n))) =
     (g i, g ((i + 1) % n)) :: ((List.range n).drop (i + 1)).map (fun t => (g t, g ((t + 1) % n))) := by
   rw [v9 hilt, List.map_cons]
  refine ⟨r', T',
   eM (z3 za (eS (eS hr1 (eIT hc (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 hr10)))))))))) hpk) hrest) ?_,
   by simp [hdrop, List.reverse_cons, hreu],
   by simp [hdrop, List.reverse_cons, hrew],
   hrf, hbi, hgi', hgi1', hbx', hl6', hl7', hte',
   fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 => by
     rw [hfr' w w1 w2 w3 w4 w5 w6 w7 w8 w9]
     simp [T10, T9, T8, hT7F w w5 w7 w8, hT6F w w6, T4, T3, hT2F w w4 w7 w8, w1, w2, w3, w4, w5, w6]⟩
  have htx' : (T2 .ka).length ≤ L := by rw [hT2F .ka wn wn wn]; exact hTX
  have hgi1' : (T6 .k0).length ≤ L := by rw [hT6F .k0 wn]; simp [T4, T3, hT2F .k0 wn wn wn]; exact hTGI1
  nlinarith only [hil, hn_len, hTGI, htx', hi1l, hgi1', hgil, hgi1l, hL]
lemma yh (o p m j L : ℕ) (us ws : List ℕ)
   (hp17 : 17 ≤ p) (hm : m ≤ 2)
   (hbd : j < (if m = 0 then p else p / 3 + 2))
   (hL_bd : o + p + 3 < 2 ^ L) (hL : 2 ≤ L)
   (r : Reg) (S : zl)
   (hO : S .qe = o.bits.map some) (hP : S .qq = p.bits.map some)
   (hM : S .qr = m.bits.map some) (hJ : S .qt = j.bits.map some)
   (hEU : S .qj = us.flatMap (fun x => none :: x.bits.map some))
   (hEW : S .qk = ws.flatMap (fun x => none :: x.bits.map some))
   (hBN : S .qu = []) (hBNM1 : S .qv = []) (hBU : S .qw = []) (hBTJ : S .qx = [])
   (hBI : S .qy = []) (hBGI : S .qz = []) (hBGI1 : S .k0 = []) (hBX : S .ka = [])
   (hL0 : S .ke = []) (hL1 : S .kf = []) (hL5 : S .kj = []) (hL6 : S .kk = []) (hL7 : S .kl = [])
   (hF : S .qn = []) (hT : tempsEmpty S) :
   let n := if m = 0 then p else p / 3 + 2
   ∃ (es : List (ℕ × ℕ)) (r' : Reg) (S' : zl),
     EB v8 (r, S) (1200 * (p + 2) * (L + 1)) (r', S') ∧
     es.length = (zk o p m j).length ∧
     (∀ e, e ∈ es ↔ e ∈ zk o p m j) ∧
     S' .qe = (zj o p m).bits.map some ∧
     S' .qj = (es.map Prod.fst ++ us).flatMap (fun x => none :: x.bits.map some) ∧
     S' .qk = (es.map Prod.snd ++ ws).flatMap (fun x => none :: x.bits.map some) ∧
     S' .qu = [] ∧ S' .qv = [] ∧ S' .qw = [] ∧ S' .qx = [] ∧
     S' .qy = [] ∧ S' .qz = [] ∧ S' .k0 = [] ∧ S' .ka = [] ∧
     S' .ke = [] ∧ S' .kf = [] ∧ S' .kj = [] ∧ S' .kk = [] ∧ S' .kl = [] ∧
     S' .qn = [] ∧ tempsEmpty S' ∧
     ∀ w, w ≠ .qe → w ≠ .qj → w ≠ .qk →
       w ≠ .qu → w ≠ .qv → w ≠ .qw → w ≠ .qx →
       w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka →
       w ≠ .ke → w ≠ .kf → w ≠ .kj → w ≠ .kk → w ≠ .kl →
       w ≠ .qn → S' w = S w := by
 intro n
 let u := if m = 2 then n - 1 else 0
 let tj := zg 0 u j
 let g := fun x => o + zg tj (n - 1) (zg 0 u x)
 have hn_ge : 7 ≤ n := by dsimp [n]; split_ifs <;> omega
 have hn_le : n ≤ p := by dsimp [n]; split_ifs <;> omega
 have hj_le : j ≤ n - 1 := by
   dsimp [n]
   split_ifs at hbd ⊢ <;> omega
 have hu_le : u ≤ n - 1 := by dsimp [u]; split_ifs <;> omega
 have htj_le : tj ≤ n - 1 := by dsimp [tj]; unfold zg; split_ifs <;> omega
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h2l : (2 : ℕ).bits.length = 2 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hn_len : n.bits.length ≤ L := bL (by omega)
 have ho_len : o.bits.length ≤ L := bL (by omega)
 have hj_len : j.bits.length ≤ L := bL (by omega)
 have hu_len : u.bits.length ≤ L := bL (by omega)
 have htj_len : tj.bits.length ≤ L := bL (by omega)
 have hnm1_len : (n - 1).bits.length ≤ L := bL (by omega)
 have h0_len : (0 : ℕ).bits.length = 0 := by decide
 have hp_half : p.bits.length ≤ p / 2 := by
   have hpow : ∀ k, 3 ≤ k → 2 * k + 1 < 2 ^ k := by
     intro k hk
     induction k with
     | zero => omega
     | succ k ih =>
       by_cases h3 : k < 3
       · have hk2 : k = 2 := by omega
         subst hk2; decide
       · have h1 := ih (by omega)
         have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
         omega
   have := hpow (p / 2) (by omega)
   exact bL (by omega)
 have hA : ∃ r1 S1,
     EB (xt .qr
       (seqs [z8 .ke 3, ze .qq .ke .qu .kf, z8 .ke 2, yt .qu .ke .kv, z0 .kf])
       (zc .qq .qu))
       (r, S) (150 * (p + 2) * (L + 1)) (r1, S1) ∧
     S1 .qu = n.bits.map some ∧ S1 .kf = [] ∧ (S1 .ke).length ≤ 2 ∧
     tempsEmpty S1 ∧ ∀ w, w ≠ .qu → w ≠ .ke → w ≠ .kf → S1 w = S w := by
   by_cases hm0 : m = 0
   · subst hm0
     obtain ⟨r1, hr1⟩ := zm (src := .qq) (dst := .qu) wn wn wn p []
       { r with a := none } S hP hBN hT.2.2.2.2.2.2.2.2
     let S1 := update S .qu (p.bits.map some)
     refine ⟨r1, S1, eM (jw hM hr1) (by simp only [List.length_nil]; nlinarith only [hp_len, hp17, hL]),
       by simp [S1, n], by simp [S1, hL1], by simp [S1, hL0],
       tU hT rfl, fun w w1 w2 _ => by simp [S1, w1, w2]⟩
   · have hpos : 0 < m := by omega
     obtain ⟨r1, hr1⟩ := zb .ke 3 { r with a := (m.bits.map some).head? } S
     let T1 := update S .ke ((3 : ℕ).bits.map some)
     obtain ⟨r2, hr2⟩ := zx (a := .qq) (b := .ke) (q := .qu) (rm := .kf) wn wn wn wn wn
       rfl rfl rfl rfl p 3 (by decide) [] [] r1 T1
       (by simp [T1, hP]) (by simp [T1]) (by simp [T1, hBN]) (by simp [T1, hL1])
       (tU hT rfl)
     let T2 := update (update T1 .qu ((p / 3).bits.map some)) .kf ((p % 3).bits.map some)
     obtain ⟨r3, hr3⟩ := zb .ke 2 r2 T2
     let T3 := update T2 .ke ((2 : ℕ).bits.map some)
     obtain ⟨r4, hr4⟩ := yy (dst := .qu) (b := .ke) (tmp := .kv) wn wn wn (p / 3) 2 r3 T3
       (by simp [T3, T2]) (by simp [T3]) (by simp [T3, T2, T1, hT.2.2.2.2.2.2.2.2])
     let T4 := update (update T3 .ke []) .qu ((p / 3 + 2).bits.map some)
     obtain ⟨r5, hr5⟩ := z1 .kf r4 T4
     let T5 := update T4 .kf []
     have hp3l : (p / 3).bits.length ≤ L := (z4 (Nat.div_le_self p 3)).trans hp_len
     have hpm3l : (p % 3).bits.length ≤ 2 := by
       have : p % 3 < 2 ^ 2 := by omega
       exact bL this
     refine ⟨r5, T5,
       eM (jq hpos hM (eS hr1 (eS hr2 (eS hr3 (eS hr4 hr5))))) (by
         have hdm : (p.bits.length + 1) * (p.bits.length + 2 + 1) ≤ (p / 2 + 1) * (2 * (L + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
         have hdiv2 : 2 * (p / 2 + 1) ≤ p + 2 := by omega
         simp [T4, T3, T2, T1, hL0, h2l, h3l] at hr1 hr2 hr3 hr4 hr5 ⊢
         nlinarith only [hdm, hdiv2, hp_len, hp3l, hpm3l, hp17, hL]),
       by simp [T5, T4, n, hm0], by simp [T5], by simp [T5, T4],
       tU (tU (tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl) rfl) rfl,
       fun w w1 w2 w3 => by simp [T5, T4, T3, T2, T1, w1, w2, w3]⟩
 obtain ⟨r1, S1, hrA, hS1N, hS1L1, hS1L0, hS1T, hS1F⟩ := hA
 obtain ⟨r2, hr2⟩ := zm (src := .qu) (dst := .qv) wn wn wn n [] r1 S1
   hS1N (by rw [hS1F .qv wn wn wn]; exact hBNM1) hS1T.2.2.2.2.2.2.2.2
 let S2 := update S1 .qv (n.bits.map some)
 obtain ⟨r3, hr3⟩ := zb .ke 1 r2 S2
 let S3 := update S2 .ke ((1 : ℕ).bits.map some)
 obtain ⟨r4, hr4⟩ := v0 (dst := .qv) (b := .ke) (tmp := .kv) wn wn wn n 1 (by omega) r3 S3
   (by simp [S3, S2]) (by simp [S3]) (tU (tU hS1T rfl) rfl).2.2.2.2.2.2.2.2
 let S4 := update (update S3 .ke []) .qv ((n - 1).bits.map some)
 obtain ⟨r5, hr5⟩ := zb .ke 2 r4 S4
 let S5 := update S4 .ke ((2 : ℕ).bits.map some)
 have hS5T : tempsEmpty S5 :=
   tU (tU (tU (tU (tU hS1T rfl) rfl) rfl) rfl) rfl
 obtain ⟨r6, hr6, hcmpM⟩ := j0 (a := .qr) (b := .ke) rfl rfl m 2 r5 S5
   (by simp [S5, S4, S3, S2, hS1F .qr wn wn wn, hM]) (by simp [S5]) hS5T
 have hBU_step : ∃ r7 S7,
     EB (.ite (fun r => r.cmp == 1) (zc .qv .qw) (z0 .qw)) (r6, S5) (15 * (L + 1)) (r7, S7) ∧
     S7 .qw = u.bits.map some ∧ tempsEmpty S7 ∧ ∀ w, w ≠ .qw → S7 w = S5 w := by
   by_cases hm2 : m = 2
   · have hc : (r6.cmp == 1) = true := by simp [hcmpM, z7, hm2]
     obtain ⟨r7, hr7⟩ := zm (src := .qv) (dst := .qw) wn wn wn (n - 1) [] r6 S5
       (by simp [S5, S4]) (by simp [S5, S4, S3, S2, hS1F .qw wn wn wn, hBU]) hS5T.2.2.2.2.2.2.2.2
     exact ⟨r7, update S5 .qw ((n - 1).bits.map some), eM (eIT hc hr7) (by simp only [List.length_nil]; nlinarith only [hnm1_len, hL]),
       by simp [u, hm2], tU hS5T rfl, fun w hw => by simp [hw]⟩
   · have hc : (r6.cmp == 1) = false := by simp [hcmpM, z7, hm2]; split_ifs <;> decide
     obtain ⟨r7, hr7⟩ := z1 .qw r6 S5
     exact ⟨r7, update S5 .qw [], eM (eIF hc hr7) (by simp [S5, S4, S3, S2, hS1F .qw wn wn wn, hBU]; omega),
       by simp [u, hm2], tU hS5T rfl, fun w hw => by simp [hw]⟩
 obtain ⟨r7, S7, hr7, hS7U, hS7T, hS7F⟩ := hBU_step
 obtain ⟨r8, hr8⟩ := z1 .ke r7 S7
 let S8 := update S7 .ke []
 obtain ⟨r9, hr9⟩ := z1 .kj r8 S8
 let S9 := update S8 .kj []
 have hS9T : tempsEmpty S9 := tU (tU hS7T rfl) rfl
 obtain ⟨r10, hr10⟩ := kz (x := .qt) (a := .kj) (b := .qw) (dst := .qx) wn wn wn rfl rfl rfl rfl
   j 0 u [] r9 S9
   (by simp [S9, S8, hS7F .qt wn, S5, S4, S3, S2, hS1F .qt wn wn wn, hJ])
   (by simp [S9])
   (by simp [S9, S8, hS7U])
   (by simp [S9, S8, hS7F .qx wn, S5, S4, S3, S2, hS1F .qx wn wn wn, hBTJ])
   hS9T
 let S10 := update S9 .qx (tj.bits.map some)
 have hS10T : tempsEmpty S10 := tU hS9T rfl
 have hC : ∃ (e0 : List (ℕ × ℕ)) (r11 : Reg) (S11 : zl),
     EB (xt .qr (seqs [
       xk .kj .qz,
       zc .qu .qy,
       z8 .ke 2, xz .qy .ke .kv,
       xk .qy .k0,
       je .qz .qj,
       je .k0 .qk
     ]) .nop) (r10, S10) (800 * (L + 1)) (r11, S11) ∧
     (∀ e, e ∈ e0 ↔ (m ≠ 0 ∧ e = (g 0, g (n - 2)))) ∧
     e0.length = (if m = 0 then 0 else 1) ∧
     S11 .qj = (e0.map Prod.fst ++ us).flatMap (fun x => none :: x.bits.map some) ∧
     S11 .qk = (e0.map Prod.snd ++ ws).flatMap (fun x => none :: x.bits.map some) ∧
     (S11 .qz).length ≤ L ∧ (S11 .k0).length ≤ L ∧ (S11 .qy).length ≤ L ∧
     S11 .kk = [] ∧ S11 .kl = [] ∧ S11 .ke = [] ∧ S11 .kj = [] ∧ tempsEmpty S11 ∧
     ∀ w, w ≠ .qj → w ≠ .qk → w ≠ .qz → w ≠ .k0 → w ≠ .qy → w ≠ .ke → w ≠ .kk → w ≠ .kl → S11 w = S10 w := by
   by_cases hm0 : m = 0
   · subst hm0
     refine ⟨[], { r10 with a := none }, S10,
       eM (jw (by simp [S10, S9, S8, hS7F .qr wn, S5, S4, S3, S2, hS1F .qr wn wn wn, hM]) (eNp _ _)) (by omega),
       by simp, by simp,
       by simp [S10, S9, S8, hS7F .qj wn, S5, S4, S3, S2, hS1F .qj wn wn wn, hEU],
       by simp [S10, S9, S8, hS7F .qk wn, S5, S4, S3, S2, hS1F .qk wn wn wn, hEW],
       by simp [S10, S9, S8, hS7F .qz wn, S5, S4, S3, S2, hS1F .qz wn wn wn, hBGI],
       by simp [S10, S9, S8, hS7F .k0 wn, S5, S4, S3, S2, hS1F .k0 wn wn wn, hBGI1],
       by simp [S10, S9, S8, hS7F .qy wn, S5, S4, S3, S2, hS1F .qy wn wn wn, hBI],
       by simp [S10, S9, S8, hS7F .kk wn, S5, S4, S3, S2, hS1F .kk wn wn wn, hL6],
       by simp [S10, S9, S8, hS7F .kl wn, S5, S4, S3, S2, hS1F .kl wn wn wn, hL7],
       by simp [S10, S9, S8], by simp [S10, S9], hS10T,
       fun _ _ _ _ _ _ _ _ _ => rfl⟩
   · have hpos : 0 < m := by omega
     have hM10 : S10 .qr = m.bits.map some := by simp [S10, S9, S8, hS7F .qr wn, S5, S4, S3, S2, hS1F .qr wn wn wn, hM]
     obtain ⟨c1, C1, hc1, hC1GI, hC1L6, hC1L7, hC1T, hC1F⟩ := vd
       (x := .kj) (dst := .qz) rfl rfl (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       o u tj (n - 1) 0 L [] (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) htj_le hu_le
       { r10 with a := (m.bits.map some).head? } S10
       (by simp [S10, S9, S8, hS7F .qe wn, S5, S4, S3, S2, hS1F .qe wn wn wn, hO])
       (by simp [S10, S9, S8, hS7U]) (by simp [S10])
       (by simp [S10, S9, S8, hS7F .qv wn, S5, S4])
       (by simp [S10, S9]) (by simp [S10, S9])
       (by simp [S10, S9, S8, hS7F .kk wn, S5, S4, S3, S2, hS1F .kk wn wn wn, hL6])
       (by simp [S10, S9, S8, hS7F .kl wn, S5, S4, S3, S2, hS1F .kl wn wn wn, hL7])
       (by simp [S10, S9, S8, hS7F .qz wn, S5, S4, S3, S2, hS1F .qz wn wn wn, hBGI])
       hS10T
     obtain ⟨c2, hc2⟩ := zm (src := .qu) (dst := .qy) wn wn wn n [] c1 C1
       (by rw [hC1F .qu wn wn wn]; simp [S10, S9, S8, hS7F .qu wn, S5, S4, S3, S2, hS1N])
       (by rw [hC1F .qy wn wn wn]; simp [S10, S9, S8, hS7F .qy wn, S5, S4, S3, S2, hS1F .qy wn wn wn, hBI])
       hC1T.2.2.2.2.2.2.2.2
     let C2 := update C1 .qy (n.bits.map some)
     obtain ⟨c3, hc3⟩ := zb .ke 2 c2 C2
     let C3 := update C2 .ke ((2 : ℕ).bits.map some)
     obtain ⟨c4, hc4⟩ := v0 (dst := .qy) (b := .ke) (tmp := .kv) wn wn wn n 2 (by omega) c3 C3
       (by simp [C3, C2]) (by simp [C3]) (tU (tU hC1T rfl) rfl).2.2.2.2.2.2.2.2
     let C4 := update (update C3 .ke []) .qy ((n - 2).bits.map some)
     have hC4T : tempsEmpty C4 :=
       tU (tU (tU (tU hC1T rfl) rfl) rfl) rfl
     obtain ⟨c5, C5, hc5, hC5GI1, hC5L6, hC5L7, hC5T, hC5F⟩ := vd
       (x := .qy) (dst := .k0) rfl rfl (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       o u tj (n - 1) (n - 2) L [] (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) htj_le hu_le
       c4 C4
       (by simp [C4, C3, C2, hC1F .qe wn wn wn, S10, S9, S8, hS7F .qe wn, S5, S4, S3, S2, hS1F .qe wn wn wn, hO])
       (by simp [C4, C3, C2, hC1F .qw wn wn wn, S10, S9, S8, hS7U])
       (by simp [C4, C3, C2, hC1F .qx wn wn wn, S10])
       (by simp [C4, C3, C2, hC1F .qv wn wn wn, S10, S9, S8, hS7F .qv wn, S5, S4])
       (by simp [C4])
       (by simp [C4, C3, C2, hC1F .kj wn wn wn, S10, S9])
       (by simp [C4, C3, C2, hC1L6]) (by simp [C4, C3, C2, hC1L7])
       (by simp [C4, C3, C2, hC1F .k0 wn wn wn, S10, S9, S8, hS7F .k0 wn, S5, S4, S3, S2, hS1F .k0 wn wn wn, hBGI1])
       hC4T
     have hg0_lt : g 0 < 2 ^ L := by dsimp [g]; unfold zg; split_ifs <;> omega
     have hg2_lt : g (n - 2) < 2 ^ L := by dsimp [g]; unfold zg; split_ifs <;> omega
     have hC5GI : C5 .qz = (g 0).bits.map some := by
       rw [hC5F .qz wn wn wn]
       simp [C4, C3, C2, hC1GI, g, tj]
     obtain ⟨c6, hc6⟩ := jv (src := .qz) (lst := .qj) wn rfl rfl (g 0) us c5 C5 hC5GI
       (by rw [hC5F .qj wn wn wn]; simp [C4, C3, C2, hC1F .qj wn wn wn, S10, S9, S8, hS7F .qj wn, S5, S4, S3, S2, hS1F .qj wn wn wn, hEU])
       hC5T
     let C6 := update C5 .qj ((g 0 :: us).flatMap (fun x => none :: x.bits.map some))
     obtain ⟨c7, hc7⟩ := jv (src := .k0) (lst := .qk) wn rfl rfl (g (n - 2)) ws c6 C6
       (by simp [C6, hC5GI1, g, tj])
       (by simp [C6, hC5F .qk wn wn wn, C4, C3, C2, hC1F .qk wn wn wn, S10, S9, S8, hS7F .qk wn, S5, S4, S3, S2, hS1F .qk wn wn wn, hEW])
       (tU hC5T rfl)
     let C7 := update C6 .qk ((g (n - 2) :: ws).flatMap (fun x => none :: x.bits.map some))
     have hg0l : (g 0).bits.length ≤ L := bL hg0_lt
     have hg2l : (g (n - 2)).bits.length ≤ L := bL hg2_lt
     have hnm2l : (n - 2).bits.length ≤ L := bL (by omega)
     have hc2l0 : (C2 .ke).length = 0 := by simp [C2, hC1F .ke wn wn wn, S10, S9, S8]
     refine ⟨[(g 0, g (n - 2))], c7, C7,
       eM (jq hpos hM10 (eS hc1 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eS hc6 hc7))))))) (by
         simp only [List.length_nil, h2l] at hc1 hc2 hc3 hc4 hc5 ⊢
         nlinarith only [hn_len, hg0l, hg2l, hc2l0, hL]),
       by simp [hm0], by simp [hm0],
       by simp [C7, C6], by simp [C7],
       by simp [C7, C6, hC5F .qz wn wn wn, C4, C3, C2, hC1GI, g, tj]; exact hg0l,
       by simp [C7, C6, hC5GI1, g, tj]; exact hg2l,
       by simp [C7, C6, hC5F .qy wn wn wn, C4]; exact hnm2l,
       by simp [C7, C6, hC5L6], by simp [C7, C6, hC5L7],
       by simp [C7, C6, hC5F .ke wn wn wn, C4],
       by simp [C7, C6, hC5F .kj wn wn wn, C4, C3, C2, hC1F .kj wn wn wn, S10, S9],
       tU (tU hC5T rfl) rfl,
       fun w w1 w2 w3 w4 w5 w6 w7 w8 => by
         simp [C7, C6, hC5F w w4 w7 w8, C4, C3, C2, hC1F w w3 w7 w8, w1, w2, w3, w4, w5, w6]⟩
 obtain ⟨e0, r11, S11, hrC, he0_mem, he0_len, hS11EU, hS11EW, hS11GI, hS11GI1, hS11I, hS11L6, hS11L7, hS11L0, hS11L5, hS11T, hS11F⟩ := hC
 obtain ⟨r12, hr12⟩ := z1 .qy r11 S11
 let S12 := update S11 .qy []
 obtain ⟨r13, hr13⟩ := zb .qn 1 r12 S12
 let S13 := update S12 .qn ((1 : ℕ).bits.map some)
 have hpk13 : EB (z6 .qn) (r13, S13) 1 ({ r13 with a := ((1 : ℕ).bits.map some).head? }, S13) := by
   simpa [S13] using ePk .qn (fun r x => { r with a := x }) r13 S13
 obtain ⟨r14, S14, hlp, h14EU, h14EW, h14F, h14I, h14GI, h14GI1, h14X, h14L6, h14L7, h14T, h14Fr⟩ :=
   yj o p m j L hp17 hm hbd hL_bd hL n 0 (e0.map Prod.fst ++ us) (e0.map Prod.snd ++ ws) r13 S13
     (by omega) (by omega)
     (by simp [S13, S12, hS11F .qe wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qe wn, S5, S4, S3, S2, hS1F .qe wn wn wn, hO])
     (by simp [S13, S12, hS11F .qu wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qu wn, S5, S4, S3, S2, hS1N]; rfl)
     (by simp [S13, S12, hS11F .qv wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qv wn, S5, S4]; rfl)
     (by simp [S13, S12, hS11F .qw wn wn wn wn wn wn wn wn, S10, S9, S8, hS7U]; rfl)
     (by simp [S13, S12, hS11F .qx wn wn wn wn wn wn wn wn, S10]; rfl)
     (by simp [S13, S12]) (by simp [S13])
     (by simp [S13, S12, hS11EU]) (by simp [S13, S12, hS11EW])
     (by simp [S13, S12, hS11L5]) (by simp [S13, S12, hS11L6]) (by simp [S13, S12, hS11L7])
     (by simp [S13, S12]; exact hS11GI) (by simp [S13, S12]; exact hS11GI1)
     (by simp [S13, S12, hS11F .ka wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .ka wn, S5, S4, S3, S2, hS1F .ka wn wn wn, hBX])
     (tU (tU hS11T rfl) rfl)
 obtain ⟨r15, hr15⟩ := ji (dst := .qe) (src := .qv) wn rfl rfl o (n - 1) r14 S14
   (by rw [h14Fr .qe wn wn wn wn wn wn wn wn wn]; simp [S13, S12, hS11F .qe wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qe wn, S5, S4, S3, S2, hS1F .qe wn wn wn, hO])
   (by rw [h14Fr .qv wn wn wn wn wn wn wn wn wn]; simp [S13, S12, hS11F .qv wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qv wn, S5, S4])
   h14T
 let S15 := update S14 .qe ((o + (n - 1)).bits.map some)
 have ho_next : o + (n - 1) = zj o p m := by dsimp [zj, n]; omega
 obtain ⟨k1, hk1⟩ := z1 .qu r15 S15
 obtain ⟨k2, hk2⟩ := z1 W.qv k1 _
 obtain ⟨k3, hk3⟩ := z1 W.qw k2 _
 obtain ⟨k4, hk4⟩ := z1 W.qx k3 _
 obtain ⟨k5, hk5⟩ := z1 W.qy k4 _
 obtain ⟨k6, hk6⟩ := z1 W.qz k5 _
 obtain ⟨k7, hk7⟩ := z1 W.k0 k6 _
 obtain ⟨k8, hk8⟩ := z1 W.ka k7 _
 obtain ⟨k9, hk9⟩ := z1 W.ke k8 _
 obtain ⟨k10, hk10⟩ := z1 W.kj k9 _
 obtain ⟨k11, hk11⟩ := z1 W.qn k10 _
 let cyc := (List.range n).map fun t => (g t, g ((t + 1) % n))
 let es := cyc.reverse ++ e0
 refine ⟨es, k11, _, eM (eS hrA (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hrC (eS hr12 (eS hr13 (eS (eS hpk13 hlp) (eS hr15 (eS hk1 (eS hk2 (eS hk3 (eS hk4 (eS hk5 (eS hk6 (eS hk7 (eS hk8 (eS hk9 (eS hk10 hk11))))))))))))))))))))))))) ?_,
   ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·
   have hL1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
   have hs3l : (S2 .ke).length ≤ 2 := by simp [S2, hS1L0]
   have hs5l : (S4 .ke).length = 0 := by simp [S4]
   have hs8l : (S7 .ke).length ≤ 2 := by rw [hS7F .ke wn]; simp [S5, h2l]
   have hs9l : (S8 .kj).length = 0 := by simp [S8, hS7F .kj wn, S5, S4, S3, S2, hS1F .kj wn wn wn, hL5]
   have hs13l : (S12 .qn).length = 0 := by simp [S12, hS11F .qn wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qn wn, S5, S4, S3, S2, hS1F .qn wn wn wn, hF]
   have hk1l : (S15 .qu).length ≤ L := by simp [S15, h14Fr .qu wn wn wn wn wn wn wn wn wn, S13, S12, hS11F .qu wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qu wn, S5, S4, S3, S2, hS1N, hn_len]
   have hk2l : (update S15 .qu [] .qv).length ≤ L := by simp [S15, h14Fr .qv wn wn wn wn wn wn wn wn wn, S13, S12, hS11F .qv wn wn wn wn wn wn wn wn, S10, S9, S8, hS7F .qv wn, S5, S4, hnm1_len]
   have hk3l : (update (update S15 .qu []) .qv [] .qw).length ≤ L := by simp [S15, h14Fr .qw wn wn wn wn wn wn wn wn wn, S13, S12, hS11F .qw wn wn wn wn wn wn wn wn, S10, S9, S8, hS7U, hu_len]
   have hk4l : (update (update (update S15 .qu []) .qv []) .qw [] .qx).length ≤ L := by simp [S15, h14Fr .qx wn wn wn wn wn wn wn wn wn, S13, S12, hS11F .qx wn wn wn wn wn wn wn wn, S10, htj_len]
   have hk5l : (update (update (update (update S15 .qu []) .qv []) .qw []) .qx [] .qy).length ≤ L := by simp [S15, h14I]
   have hk6l : (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy [] .qz).length ≤ L := by simp [S15, h14GI]
   have hk7l : (update (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy []) .qz [] .k0).length ≤ L := by simp [S15, h14GI1]
   have hk8l : (update (update (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy []) .qz []) .k0 [] .ka).length ≤ L := by simp [S15, h14X]
   have hk9l : (update (update (update (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy []) .qz []) .k0 []) .ka [] .ke).length = 0 := by simp [S15, h14Fr .ke wn wn wn wn wn wn wn wn wn, S13, S12, hS11L0]
   have hk10l : (update (update (update (update (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy []) .qz []) .k0 []) .ka []) .ke [] .kj).length = 0 := by simp [S15, h14Fr .kj wn wn wn wn wn wn wn wn wn, S13, S12, hS11L5]
   have hk11l : (update (update (update (update (update (update (update (update (update (update S15 .qu []) .qv []) .qw []) .qx []) .qy []) .qz []) .k0 []) .ka []) .ke []) .kj [] .qn).length = 0 := by simp [S15, h14F]
   have hml : m.bits.length ≤ L := bL (by have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL; omega)
   have hnp : 900 * (n + 1) * (L + 1) ≤ 900 * (p + 1) * (L + 1) := by
     have : n + 1 ≤ p + 1 := by omega
     exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
   have htot : 150 * (p + 2) * (L + 1) + 900 * (p + 1) * (L + 1) + 1200 * (L + 1) ≤ 1200 * (p + 2) * (L + 1) := by
     have hlin : 150 * (p + 2) + 900 * (p + 1) + 1200 ≤ 1200 * (p + 2) := by linarith only [hp17]
     have hmul := Nat.mul_le_mul_right (L + 1) hlin
     linarith only [hmul]
   simp only [List.length_nil, h1l, h2l, h0_len]
   linarith only [hn_len, hnm1_len, ho_len, hj_len, hu_len, htj_len, hml, hS11I,
     hs3l, hs5l, hs8l, hs9l, hs13l, hk1l, hk2l, hk3l, hk4l, hk5l, hk6l, hk7l, hk8l, hk9l, hk10l, hk11l,
     hnp, htot, hL]
 · simp [es, zk, cyc, he0_len, n]; split_ifs <;> simp
 · intro e
   simp only [es, List.mem_append, List.mem_reverse, he0_mem, zk, cyc]
   by_cases hm0 : m = 0
   · simp only [hm0, ite_true, ne_eq, not_true_eq_false, false_and, or_false, g, tj, u, n]
   · by_cases hm2 : m = 2
     · simp only [hm2, show ¬ (2 : ℕ) = 0 by decide, ite_true, ite_false, ne_eq, not_false_eq_true, true_and, List.mem_cons, g, tj, u, n]
       exact or_comm
     · simp only [hm0, hm2, ite_false, ne_eq, not_false_eq_true, true_and, List.mem_cons, g, tj, u, n]
       exact or_comm
 · simp [S15, ho_next]
 · simpa [S15, es, List.map_append, List.append_assoc, cyc] using h14EU
 · simpa [S15, es, List.map_append, List.append_assoc, cyc] using h14EW
 · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
     by simp [S15, h14Fr .kf wn wn wn wn wn wn wn wn wn,
            S13, S12, hS11F .kf wn wn wn wn wn wn wn wn,
            S10, S9, S8, hS7F .kf wn, S5, S4, S3, S2, hS1L1],
     by simp,
     by simp [S15, h14L6],
     by simp [S15, h14L7],
     by simp,
     tU (tU (tU (tU (tU (tU (tU (tU (tU (tU (tU (tU h14T rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl,
     fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 => by
       simp [S15, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17,
           h14Fr w w2 w3 w8 w9 w10 w11 w15 w16 w17,
           S13, S12, hS11F w w2 w3 w9 w10 w8 w12 w15 w16,
           S10, S9, S8, hS7F w w6, S5, S4, S3, S2, hS1F w w4 w12 w13]⟩
lemma j8 {K : Type} [DecidableEq K] (k : K) (r : Reg) (S : zr K) :
  ∃ r', EB (z0 k) (r, S) (3 * (S k).length + 2) (r', update S k []) ∧ r'.cmp = r.cmp := by
 suffices h : ∀ (xs : List (Option Bool)) (r : Reg) (S : zr K), S k = xs →
   ∃ r', EB (.while (fun r : Reg => r.a.isSome) (.seq (zu k) (z6 k)))
    ({ r with a := xs.head? }, S) (3 * xs.length + 1) (r', update S k []) ∧ r'.cmp = r.cmp by
  obtain ⟨r', hr', hc⟩ := h (S k) r S rfl
  exact ⟨r', eM (eS (ePk k _ r S) hr') (by omega), hc⟩
 intro xs; induction xs with
 | nil =>
  intro r S hS
  refine ⟨{ r with a := none }, ?_, rfl⟩
  have hupd : update S k [] = S := by funext j; by_cases hj : j = k <;> simp [hj, hS]
  rw [hupd]; exact eM (z5 (by simp)) (by omega)
 | cons x rest ih =>
  intro r S hS
  let S1 := update S k rest
  let r1 : Reg := { r with a := some x }
  have hpop : EB (zu k) (r1, S) 1 (r1, S1) := by
   have := ePo k (fun r y => { r with a := y }) r1 S
   simpa [hS, r1, S1] using this
  have hpk : EB (z6 k) (r1, S1) 1 ({ r1 with a := rest.head? }, S1) := by
   have := ePk k (fun r y => { r with a := y }) r1 S1
   simpa [S1] using this
  obtain ⟨r', hr', hc⟩ := ih r1 S1 (by simp [S1])
  have hupd : update S1 k [] = update S k [] := by simp [S1]
  rw [hupd] at hr'
  exact ⟨r', eM (z3 (by simp) (eS hpop hpk) hr') (by simp; omega), hc⟩
lemma yq (p remP tgt L : ℕ)
  (hp17 : 17 ≤ p) (hrem : remP < p) (htgt : tgt < p)
  (hL_bd : p ^ 3 + 5 < 2 ^ L) (hL : 2 ≤ L) :
  ∀ (cnt j : ℕ) (r : Reg) (T : zl),
    p + 1 - j = cnt → 1 ≤ j → j ≤ p + 1 →
    T .qq = p.bits.map some → T .kc = remP.bits.map some → T .kd = tgt.bits.map some →
    T .qr = (0 : ℕ).bits.map some → T .qt = j.bits.map some →
    T .qn = (1 : ℕ).bits.map some → T .qo = (1 : ℕ).bits.map some →
    (T .ke).length ≤ L → (T .kf).length ≤ L →
    T .kg = [] → T .kh = [] → T .ki = [] → T .kj = [] → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
      zc .qt .ke, zp .ke .qt,
      zw .qq .ke,
      .ite (fun r => r.cmp == 0)
       (z0 .qn)
       (seqs [
        zc .qq .kf, ja .kf .qt,
        z9 .qt .kf .kg,
        z9 .kc .kg .kh,
        ze .kh .qq .ki .kj,
        zw .kj .kd,
        z0 .kg, z0 .kh, z0 .ki, z0 .kj,
        .ite (fun r => r.cmp == 1)
         (seqs [z0 .qo, z0 .qn])
         (jo .qt .kv)
       ])
    ]) (z6 .qn)))
    ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
    (900 * (cnt + 1) * (L + 1) ^ 2) (r', T') ∧
    (match zz p remP tgt j with
      | some (m', j') => T' .qr = m'.bits.map some ∧ T' .qt = j'.bits.map some ∧ T' .qo = []
      | none => T' .qo = (1 : ℕ).bits.map some) ∧
    T' .qn = [] ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ L ∧ (T' .qr).length ≤ 2 ∧ (T' .qt).length ≤ L ∧
    T' .kg = [] ∧ T' .kh = [] ∧ T' .ki = [] ∧ T' .kj = [] ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
      w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → T' w = T w := by
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hp_pos : 0 < p := by omega
 have hp2 : p ≤ p ^ 2 := by nlinarith only [hp17]
 have hp3 : p ^ 2 ≤ p ^ 3 := by nlinarith only [hp17, hp2]
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hrem_len : remP.bits.length ≤ L := bL (by omega)
 have htgt_len : tgt.bits.length ≤ L := bL (by omega)
 have hsq_lt : p ^ 2 + 5 < 2 ^ L := by omega
 have hcube_lt : p * p ^ 2 + 5 < 2 ^ L := by
  have : p * p ^ 2 = p ^ 3 := by ring
  omega
 have hLsq : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
 intro cnt
 induction cnt with
 | zero =>
  intro j r T hcnt hj1 hj2 hTP hTRem hTTgt hTM hTJ hTF hTF2 hTL0 hTL1 hTL2 hTL3 hTL4 hTL5 hTT
  have hgt : 2 * j > p := by omega
  have hjl : j.bits.length ≤ L := bL (by nlinarith only [hj2, hp17, hp2, hp3, hL_bd])
  have h2jl : (2 * j).bits.length ≤ L := bL (by nlinarith only [hj2, hp17, hp2, hp3, hL_bd])
  obtain ⟨r1, hr1⟩ := zm (src := .qt) (dst := .ke) wn wn wn j (T .ke)
    { r with a := ((1 : ℕ).bits.map some).head? } T hTJ rfl hTT.2.2.2.2.2.2.2.2
  let T1 := update T .ke (j.bits.map some)
  obtain ⟨r2, hr2⟩ := ji (dst := .ke) (src := .qt) wn rfl rfl j j r1 T1 (by simp [T1]) (by simp [T1, hTJ]) (tU hTT rfl)
  let T2 := update T1 .ke ((j + j).bits.map some)
  obtain ⟨r3, hr3, hcmp⟩ := j0 (a := .qq) (b := .ke) rfl rfl p (j + j) r2 T2 (by simp [T2, T1, hTP]) (by simp [T2]) (tU (tU hTT rfl) rfl)
  have hc : (r3.cmp == 0) = true := by simp [hcmp, z7]; omega
  obtain ⟨r4, hr4⟩ := z1 .qn r3 T2
  let T3 := update T2 .qn []
  have hpk : EB (z6 .qn) (r4, T3) 1 ({ r4 with a := none }, T3) := by
    simpa [T3] using ePk .qn (fun r x => { r with a := x }) r4 T3
  have hsrch : zz p remP tgt j = none := by unfold zz; simp [hgt]
  refine ⟨{ r4 with a := none }, T3,
    eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIT hc hr4)))) hpk) (z5 (by simp))) ?_,
    by simp [hsrch, T3, T2, T1, hTF2],
    by simp [T3],
    by simp [T3, T2]; simpa [two_mul] using h2jl,
    by simp [T3, T2, T1, hTL1],
    by simp [T3, T2, T1, hTM],
    by simp [T3, T2, T1, hTJ]; exact hjl,
    by simp [T3, T2, T1, hTL2], by simp [T3, T2, T1, hTL3],
    by simp [T3, T2, T1, hTL4], by simp [T3, T2, T1, hTL5],
    tU (tU (tU hTT rfl) rfl) rfl,
    fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by simp [T3, T2, T1, w3, w5]⟩
  have hr4l : (T2 .qn).length = 1 := by simp [T2, T1, hTF, h1l]
  have h2jeq : j + j = 2 * j := by omega
  rw [hr4l, h2jeq]
  nlinarith only [hjl, h2jl, hp_len, hTL0, hL, hLsq]
 | succ cnt ih =>
  intro j r T hcnt hj1 hj2 hTP hTRem hTTgt hTM hTJ hTF hTF2 hTL0 hTL1 hTL2 hTL3 hTL4 hTL5 hTT
  have hjl : j.bits.length ≤ L := bL (by nlinarith only [hj2, hp17, hp2, hp3, hL_bd])
  have h2jl : (2 * j).bits.length ≤ L := bL (by nlinarith only [hj2, hp17, hp2, hp3, hL_bd])
  obtain ⟨r1, hr1⟩ := zm (src := .qt) (dst := .ke) wn wn wn j (T .ke)
    { r with a := ((1 : ℕ).bits.map some).head? } T hTJ rfl hTT.2.2.2.2.2.2.2.2
  let T1 := update T .ke (j.bits.map some)
  obtain ⟨r2, hr2⟩ := ji (dst := .ke) (src := .qt) wn rfl rfl j j r1 T1 (by simp [T1]) (by simp [T1, hTJ]) (tU hTT rfl)
  let T2 := update T1 .ke ((j + j).bits.map some)
  obtain ⟨r3, hr3, hcmp⟩ := j0 (a := .qq) (b := .ke) rfl rfl p (j + j) r2 T2 (by simp [T2, T1, hTP]) (by simp [T2]) (tU (tU hTT rfl) rfl)
  by_cases hgt : 2 * j > p
  · have hc : (r3.cmp == 0) = true := by simp [hcmp, z7]; omega
    obtain ⟨r4, hr4⟩ := z1 .qn r3 T2
    let T3 := update T2 .qn []
    have hpk : EB (z6 .qn) (r4, T3) 1 ({ r4 with a := none }, T3) := by
      simpa [T3] using ePk .qn (fun r x => { r with a := x }) r4 T3
    have hsrch : zz p remP tgt j = none := by unfold zz; simp [hgt]
    refine ⟨{ r4 with a := none }, T3,
      eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIT hc hr4)))) hpk) (z5 (by simp))) ?_,
      by simp [hsrch, T3, T2, T1, hTF2],
      by simp [T3],
      by simp [T3, T2]; simpa [two_mul] using h2jl,
      by simp [T3, T2, T1, hTL1],
      by simp [T3, T2, T1, hTM],
      by simp [T3, T2, T1, hTJ]; exact hjl,
      by simp [T3, T2, T1, hTL2], by simp [T3, T2, T1, hTL3],
      by simp [T3, T2, T1, hTL4], by simp [T3, T2, T1, hTL5],
      tU (tU (tU hTT rfl) rfl) rfl,
      fun w _ _ w3 _ w5 _ _ _ _ _ => by simp [T3, T2, T1, w3, w5]⟩
    have hr4l : (T2 .qn).length = 1 := by simp [T2, T1, hTF, h1l]
    have h2jeq : j + j = 2 * j := by omega
    rw [hr4l, h2jeq]
    nlinarith only [hjl, h2jl, hp_len, hTL0, hL, hLsq]
  · have hle : 2 * j ≤ p := by omega
    have hc : (r3.cmp == 0) = false := by simp [hcmp, z7, show ¬ p < j + j by omega]; split_ifs <;> decide
    obtain ⟨r4, hr4⟩ := zm (src := .qq) (dst := .kf) wn wn wn p (T2 .kf) r3 T2
      (by simp [T2, T1, hTP]) rfl (tU (tU hTT rfl) rfl).2.2.2.2.2.2.2.2
    let T3 := update T2 .kf (p.bits.map some)
    obtain ⟨r5, hr5⟩ := xo (dst := .kf) (src := .qt) wn rfl rfl p j (by omega) r4 T3
      (by simp [T3]) (by simp [T3, T2, T1, hTJ]) (tU (tU (tU hTT rfl) rfl) rfl)
    let T4 := update T3 .kf ((p - j).bits.map some)
    let f := j * (p - j)
    have hf_le : f ≤ p ^ 2 := by dsimp [f]; rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    have hfl : f.bits.length ≤ L := bL (by omega)
    have hrf_le : remP * f ≤ p * p ^ 2 := Nat.mul_le_mul (by omega) hf_le
    have hrfl : (remP * f).bits.length ≤ L := bL (by omega)
    have hql : (remP * f / p).bits.length ≤ L := bL (by have := Nat.div_le_self (remP * f) p; omega)
    have hrml : (remP * f % p).bits.length ≤ L := bL (by have := Nat.mod_lt (remP * f) hp_pos; omega)
    have hT4T : tempsEmpty T4 := tU (tU (tU (tU hTT rfl) rfl) rfl) rfl
    obtain ⟨r6, hr6⟩ := zq (a := .qt) (b := .kf) (dst := .kg) wn wn wn rfl rfl rfl j (p - j) [] r5 T4
      (by simp [T4, T3, T2, T1, hTJ]) (by simp [T4]) (by simp [T4, T3, T2, T1, hTL2]) hT4T
    let T5 := update T4 .kg (f.bits.map some)
    obtain ⟨r7, hr7⟩ := zq (a := .kc) (b := .kg) (dst := .kh) wn wn wn rfl rfl rfl remP f [] r6 T5
      (by simp [T5, T4, T3, T2, T1, hTRem]) (by simp [T5]) (by simp [T5, T4, T3, T2, T1, hTL3]) (tU hT4T rfl)
    let T6 := update T5 .kh ((remP * f).bits.map some)
    obtain ⟨r8, hr8⟩ := zx (a := .kh) (b := .qq) (q := .ki) (rm := .kj) wn wn wn wn wn
      rfl rfl rfl rfl (remP * f) p hp_pos [] [] r7 T6
      (by simp [T6]) (by simp [T6, T5, T4, T3, T2, T1, hTP])
      (by simp [T6, T5, T4, T3, T2, T1, hTL4]) (by simp [T6, T5, T4, T3, T2, T1, hTL5])
      (tU (tU hT4T rfl) rfl)
    let T7 := update (update T6 .ki ((remP * f / p).bits.map some)) .kj ((remP * f % p).bits.map some)
    have hT7T : tempsEmpty T7 := tU (tU (tU (tU hT4T rfl) rfl) rfl) rfl
    obtain ⟨r9, hr9, hcmpT⟩ := j0 (a := .kj) (b := .kd) rfl rfl (remP * f % p) tgt r8 T7
      (by simp [T7]) (by simp [T7, T6, T5, T4, T3, T2, T1, hTTgt]) hT7T
    obtain ⟨c2, hc2, hc2c⟩ := j8 .kg r9 T7
    obtain ⟨c3, hc3, hc3c⟩ := j8 W.kh c2 _
    obtain ⟨c4, hc4, hc4c⟩ := j8 W.ki c3 _
    obtain ⟨c5, hc5, hc5c⟩ := j8 W.kj c4 _
    have hc5_cmp : c5.cmp = z7 (remP * f % p) tgt := by rw [hc5c, hc4c, hc3c, hc2c, hcmpT]
    let T8 := update (update (update (update T7 .kg []) .kh []) .ki []) .kj []
    have hT8T : tempsEmpty T8 := tU (tU (tU (tU hT7T rfl) rfl) rfl) rfl
    have hsubl : (p - j).bits.length ≤ L := (z4 (Nat.sub_le p j)).trans hp_len
    have ht2l1 : (T2 .kf).length ≤ L := by simp [T2, T1, hTL1]
    have hc2l : (T7 .kg).length ≤ L := by simp [T7, T6, T5, hfl]
    have hc3l : (update T7 .kg [] .kh).length ≤ L := by simp [T7, T6, hrfl]
    have hc4l : (update (update T7 .kg []) .kh [] .ki).length ≤ L := by simp [T7, hql]
    have hc5l : (update (update (update T7 .kg []) .kh []) .ki [] .kj).length ≤ L := by simp [T7, hrml]
    by_cases hhit : remP * f % p = tgt
    · have hcT : (c5.cmp == 1) = true := by simp [hc5_cmp, z7, hhit]
      have hsrch : zz p remP tgt j = some (0, j) := by unfold zz; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := z1 .qo c5 T8
      obtain ⟨d2, hd2⟩ := z1 .qn d1 (update T8 .qo [])
      let T9 := update (update T8 .qo []) .qn []
      have hpk : EB (z6 .qn) (d2, T9) 1 ({ d2 with a := none }, T9) := by
       simpa [T9] using ePk .qn (fun r x => { r with a := x }) d2 T9
      refine ⟨{ d2 with a := none }, T9,
       eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIF hc (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIT hcT (eS hd1 hd2)))))))))))))))) hpk) (z5 (by simp))) ?_,
       by simp [hsrch, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM, hTJ],
       by simp [T9],
       by simp [T9, T8, T7, T6, T5, T4, T3, T2]; simpa [two_mul] using h2jl,
       by simp [T9, T8, T7, T6, T5, T4]; exact hsubl,
       by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM],
       by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTJ]; exact hjl,
       by simp [T9, T8], by simp [T9, T8], by simp [T9, T8], by simp [T9, T8],
       tU (tU hT8T rfl) rfl,
       fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, w3, w4, w5, w6, w7, w8, w9, w10]⟩
      have hd1l : (T8 .qo).length = 1 := by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTF2, h1l]
      have hd2l : (update T8 .qo [] .qn).length = 1 := by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTF, h1l]
      have hq1 : (j.bits.length + 1) * (j.bits.length + (p - j).bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hjl, hsubl, hL]
      have hq2 : (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have hcnt_bd : (L + 1) ^ 2 ≤ (cnt + 1 + 1) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      have h2jeq : j + j = 2 * j := by omega
      rw [h2jeq]; simp only [List.length_nil]
      linarith only [hjl, h2jl, hp_len, hrem_len, htgt_len, hsubl, hfl, hrfl, hql, hrml,
       hTL0, ht2l1, hc2l, hc3l, hc4l, hc5l, hd1l, hd2l, hq1, hq2, hq3, hcnt_bd, hL, hLsq]
    · have hcT : (c5.cmp == 1) = false := by rw [hc5_cmp]; unfold z7; split_ifs <;> first | decide | exact absurd ‹_› hhit
      have hsrch : zz p remP tgt j = zz p remP tgt (j + 1) := by conv_lhs => unfold zz; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := xm (dst := .qt) (tmp := .kv) wn j c5 T8
       (by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTJ]) hT8T.2.2.2.2.2.2.2.2
      let T9 := update T8 .qt ((j + 1).bits.map some)
      have hpk : EB (z6 .qn) (d1, T9) 1 ({ d1 with a := ((1 : ℕ).bits.map some).head? }, T9) := by
       simpa [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF] using ePk .qn (fun r x => { r with a := x }) d1 T9
      obtain ⟨r', T', hrest, hres, hrf', hl0', hl1', hbm', hbj', hl2', hl3', hl4', hl5', hte', hfr'⟩ :=
       ih (j + 1) d1 T9 (by omega) (by omega) (by omega)
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTP])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTRem])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTTgt])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM])
        (by simp [T9])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF2])
        (by simp [T9, T8, T7, T6, T5, T4, T3, T2]; simpa [two_mul] using h2jl)
        (by simp [T9, T8, T7, T6, T5, T4]; exact hsubl)
        (by simp [T9, T8]) (by simp [T9, T8]) (by simp [T9, T8]) (by simp [T9, T8])
        (tU hT8T rfl)
      refine ⟨r', T',
       eM (z3 za (eS (eS hr1 (eS hr2 (eS hr3 (eIF hc (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIF hcT hd1))))))))))))))) hpk) hrest) ?_,
       by rw [hsrch]; exact hres, hrf', hl0', hl1', hbm', hbj', hl2', hl3', hl4', hl5', hte',
       fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
        rw [hfr' w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10]
        simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, w2, w5, w6, w7, w8, w9, w10]⟩
      have hq1 : (j.bits.length + 1) * (j.bits.length + (p - j).bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hjl, hsubl, hL]
      have hq2 : (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have h2jeq : j + j = 2 * j := by omega
      rw [h2jeq]; simp only [List.length_nil]
      linarith only [hjl, h2jl, hp_len, hrem_len, htgt_len, hsubl, hfl, hrfl, hql, hrml,
       hTL0, ht2l1, hc2l, hc3l, hc4l, hc5l, hq1, hq2, hq3, hL, hLsq]
lemma yp (p remP tgt L : ℕ)
  (hp17 : 17 ≤ p) (hrem : remP < p) (htgt : tgt < p)
  (hL_bd : p ^ 3 + 5 < 2 ^ L) (hL : 2 ≤ L) :
  ∀ (cnt j : ℕ) (r : Reg) (T : zl),
    p / 3 + 1 - j = cnt → 1 ≤ j → j ≤ p / 3 + 1 →
    T .qq = p.bits.map some → T .kc = remP.bits.map some → T .kd = tgt.bits.map some →
    T .kf = (p / 3).bits.map some → T .qr = (1 : ℕ).bits.map some → T .qt = j.bits.map some →
    T .qn = (1 : ℕ).bits.map some → T .qo = (1 : ℕ).bits.map some →
    (T .ke).length ≤ L → T .kg = [] → T .kh = [] → T .ki = [] → T .kj = [] → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
      zw .kf .qt,
      .ite (fun r => r.cmp == 0)
       (z0 .qn)
       (seqs [
        z8 .ke 3, z9 .ke .qt .kg,
        zc .qq .kh, ja .kh .kg,
        z0 .kg, z9 .qt .kh .kg, z0 .kh,
        z9 .kc .kg .kh,
        ze .kh .qq .ki .kj,
        zw .kj .kd,
        z0 .kg, z0 .kh, z0 .ki, z0 .kj,
        .ite (fun r => r.cmp == 1)
         (seqs [z0 .qo, z0 .qn])
         (jo .qt .kv)
       ])
    ]) (z6 .qn)))
    ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
    (1000 * (cnt + 1) * (L + 1) ^ 2) (r', T') ∧
    (match j7 p remP tgt j with
      | some (m', j') => T' .qr = m'.bits.map some ∧ T' .qt = j'.bits.map some ∧ T' .qo = []
      | none => T' .qo = (1 : ℕ).bits.map some) ∧
    T' .qn = [] ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ L ∧ (T' .qr).length ≤ 2 ∧ (T' .qt).length ≤ L ∧
    T' .kg = [] ∧ T' .kh = [] ∧ T' .ki = [] ∧ T' .kj = [] ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
      w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → T' w = T w := by
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hp_pos : 0 < p := by omega
 have hp2 : p ≤ p ^ 2 := by nlinarith only [hp17]
 have hp3 : p ^ 2 ≤ p ^ 3 := by nlinarith only [hp17, hp2]
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hrem_len : remP.bits.length ≤ L := bL (by omega)
 have htgt_len : tgt.bits.length ≤ L := bL (by omega)
 have hp3l : (p / 3).bits.length ≤ L := (z4 (Nat.div_le_self p 3)).trans hp_len
 have hsq_lt : p ^ 2 + 5 < 2 ^ L := by omega
 have hcube_lt : p * p ^ 2 + 5 < 2 ^ L := by
  have : p * p ^ 2 = p ^ 3 := by ring
  omega
 have hLsq : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
 intro cnt
 induction cnt with
 | zero =>
  intro j r T hcnt hj1 hj2 hTP hTRem hTTgt hTL1 hTM hTJ hTF hTF2 hTL0 hTL2 hTL3 hTL4 hTL5 hTT
  have hgt : j > p / 3 := by omega
  have hjl : j.bits.length ≤ L := bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .kf) (b := .qt) rfl rfl (p / 3) j { r with a := ((1 : ℕ).bits.map some).head? } T hTL1 hTJ hTT
  have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
  obtain ⟨r2, hr2⟩ := z1 .qn r1 T
  let T1 := update T .qn []
  have hpk : EB (z6 .qn) (r2, T1) 1 ({ r2 with a := none }, T1) := by
    simpa [T1] using ePk .qn (fun r x => { r with a := x }) r2 T1
  have hsrch : j7 p remP tgt j = none := by unfold j7; simp [hgt]
  refine ⟨{ r2 with a := none }, T1,
    eM (z3 za (eS (eS hr1 (eIT hc hr2)) hpk) (z5 (by simp))) ?_,
    by simp [hsrch, T1, hTF2], by simp [T1],
    by simp [T1, hTL0], by simp [T1, hTL1]; exact hp3l, by simp [T1, hTM, h1l],
    by simp [T1, hTJ]; exact hjl,
    by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4], by simp [T1, hTL5],
    tU hTT rfl,
    fun w _ _ w3 _ _ _ _ _ _ _ => by simp [T1, w3]⟩
  simp only [hTF, List.length_map, h1l] at hr2 ⊢
  nlinarith only [hp3l, hjl, hL, hLsq]
 | succ cnt ih =>
  intro j r T hcnt hj1 hj2 hTP hTRem hTTgt hTL1 hTM hTJ hTF hTF2 hTL0 hTL2 hTL3 hTL4 hTL5 hTT
  have hjl : j.bits.length ≤ L := bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .kf) (b := .qt) rfl rfl (p / 3) j { r with a := ((1 : ℕ).bits.map some).head? } T hTL1 hTJ hTT
  by_cases hgt : j > p / 3
  · have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
    obtain ⟨r2, hr2⟩ := z1 .qn r1 T
    let T1 := update T .qn []
    have hpk : EB (z6 .qn) (r2, T1) 1 ({ r2 with a := none }, T1) := by
      simpa [T1] using ePk .qn (fun r x => { r with a := x }) r2 T1
    have hsrch : j7 p remP tgt j = none := by unfold j7; simp [hgt]
    refine ⟨{ r2 with a := none }, T1,
      eM (z3 za (eS (eS hr1 (eIT hc hr2)) hpk) (z5 (by simp))) ?_,
      by simp [hsrch, T1, hTF2], by simp [T1],
      by simp [T1, hTL0], by simp [T1, hTL1]; exact hp3l, by simp [T1, hTM, h1l],
      by simp [T1, hTJ]; exact hjl,
      by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4], by simp [T1, hTL5],
      tU hTT rfl,
      fun w _ _ w3 _ _ _ _ _ _ _ => by simp [T1, w3]⟩
    simp only [hTF, List.length_map, h1l] at hr2 ⊢
    nlinarith only [hp3l, hjl, hL, hLsq]
  · have hle : j ≤ p / 3 := by omega
    have hc : (r1.cmp == 0) = false := by simp [hcmp, z7, show ¬ p / 3 < j by omega]; split_ifs <;> decide
    have h3jl : (3 * j).bits.length ≤ L := (z4 (show 3 * j ≤ p by omega)).trans hp_len
    have hsubl : (p - 3 * j).bits.length ≤ L := (z4 (Nat.sub_le p (3 * j))).trans hp_len
    let f := j * (p - 3 * j)
    have hf_le : f ≤ p ^ 2 := by dsimp [f]; rw [pow_two]; exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    have hfl : f.bits.length ≤ L := bL (by omega)
    have hrf_le : remP * f ≤ p * p ^ 2 := Nat.mul_le_mul (by omega) hf_le
    have hrfl : (remP * f).bits.length ≤ L := bL (by omega)
    have hql : (remP * f / p).bits.length ≤ L := bL (by have := Nat.div_le_self (remP * f) p; omega)
    have hrml : (remP * f % p).bits.length ≤ L := bL (by have := Nat.mod_lt (remP * f) hp_pos; omega)
    obtain ⟨r2, hr2⟩ := zb .ke 3 r1 T
    let T1 := update T .ke ((3 : ℕ).bits.map some)
    obtain ⟨r3, hr3⟩ := zq (a := .ke) (b := .qt) (dst := .kg) wn wn wn rfl rfl rfl 3 j [] r2 T1
      (by simp [T1]) (by simp [T1, hTJ]) (by simp [T1, hTL2]) (tU hTT rfl)
    let T2 := update T1 .kg ((3 * j).bits.map some)
    obtain ⟨r4, hr4⟩ := zm (src := .qq) (dst := .kh) wn wn wn p [] r3 T2
      (by simp [T2, T1, hTP]) (by simp [T2, T1, hTL3]) (tU (tU hTT rfl) rfl).2.2.2.2.2.2.2.2
    let T3 := update T2 .kh (p.bits.map some)
    obtain ⟨r5, hr5⟩ := xo (dst := .kh) (src := .kg) wn rfl rfl p (3 * j) (by omega) r4 T3
      (by simp [T3]) (by simp [T3, T2]) (tU (tU (tU hTT rfl) rfl) rfl)
    let T4 := update T3 .kh ((p - 3 * j).bits.map some)
    obtain ⟨r6, hr6⟩ := z1 .kg r5 T4
    let T5 := update T4 .kg []
    obtain ⟨r7, hr7⟩ := zq (a := .qt) (b := .kh) (dst := .kg) wn wn wn rfl rfl rfl j (p - 3 * j) [] r6 T5
      (by simp [T5, T4, T3, T2, T1, hTJ]) (by simp [T5, T4]) (by simp [T5])
      (tU (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl) rfl)
    let T6 := update T5 .kg (f.bits.map some)
    obtain ⟨r8, hr8⟩ := z1 .kh r7 T6
    let T7 := update T6 .kh []
    obtain ⟨r9, hr9⟩ := zq (a := .kc) (b := .kg) (dst := .kh) wn wn wn rfl rfl rfl remP f [] r8 T7
      (by simp [T7, T6, T5, T4, T3, T2, T1, hTRem]) (by simp [T7, T6]) (by simp [T7])
      (tU (tU (tU (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl) rfl) rfl) rfl)
    let T8 := update T7 .kh ((remP * f).bits.map some)
    have hT8T : tempsEmpty T8 := tU (tU (tU (tU (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
    obtain ⟨r10, hr10⟩ := zx (a := .kh) (b := .qq) (q := .ki) (rm := .kj) wn wn wn wn wn
      rfl rfl rfl rfl (remP * f) p hp_pos [] [] r9 T8
      (by simp [T8]) (by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTP])
      (by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTL4]) (by simp [T8, T7, T6, T5, T4, T3, T2, T1, hTL5]) hT8T
    let T9 := update (update T8 .ki ((remP * f / p).bits.map some)) .kj ((remP * f % p).bits.map some)
    have hT9T : tempsEmpty T9 := tU (tU hT8T rfl) rfl
    obtain ⟨r11, hr11, hcmpT⟩ := j0 (a := .kj) (b := .kd) rfl rfl (remP * f % p) tgt r10 T9
      (by simp [T9]) (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTTgt]) hT9T
    obtain ⟨c2, hc2, hc2c⟩ := j8 .kg r11 T9
    obtain ⟨c3, hc3, hc3c⟩ := j8 W.kh c2 _
    obtain ⟨c4, hc4, hc4c⟩ := j8 W.ki c3 _
    obtain ⟨c5, hc5, hc5c⟩ := j8 W.kj c4 _
    have hc5_cmp : c5.cmp = z7 (remP * f % p) tgt := by rw [hc5c, hc4c, hc3c, hc2c, hcmpT]
    let T10 := update (update (update (update T9 .kg []) .kh []) .ki []) .kj []
    have hT10T : tempsEmpty T10 := tU (tU (tU (tU hT9T rfl) rfl) rfl) rfl
    have hr6l : (T4 .kg).length ≤ L := by simp [T4, T3, T2, h3jl]
    have hr8l : (T6 .kh).length ≤ L := by simp [T6, T5, T4, hsubl]
    have hc2l : (T9 .kg).length ≤ L := by simp [T9, T8, T7, T6, hfl]
    have hc3l : (update T9 .kg [] .kh).length ≤ L := by simp [T9, T8, hrfl]
    have hc4l : (update (update T9 .kg []) .kh [] .ki).length ≤ L := by simp [T9, hql]
    have hc5l : (update (update (update T9 .kg []) .kh []) .ki [] .kj).length ≤ L := by simp [T9, hrml]
    by_cases hhit : remP * f % p = tgt
    · have hcT : (c5.cmp == 1) = true := by simp [hc5_cmp, z7, hhit]
      have hsrch : j7 p remP tgt j = some (1, j) := by unfold j7; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := z1 .qo c5 T10
      obtain ⟨d2, hd2⟩ := z1 .qn d1 (update T10 .qo [])
      let T11 := update (update T10 .qo []) .qn []
      have hpk : EB (z6 .qn) (d2, T11) 1 ({ d2 with a := none }, T11) := by
       simpa [T11] using ePk .qn (fun r x => { r with a := x }) d2 T11
      refine ⟨{ d2 with a := none }, T11,
       eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hr11 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIT hcT (eS hd1 hd2)))))))))))))))))) hpk) (z5 (by simp))) ?_,
       by simp [hsrch, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM, hTJ],
       by simp [T11],
       by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, h3l]; omega,
       by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTL1]; exact hp3l,
       by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM, h1l],
       by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTJ]; exact hjl,
       by simp [T11, T10], by simp [T11, T10], by simp [T11, T10], by simp [T11, T10],
       tU (tU hT10T rfl) rfl,
       fun w _ _ w3 w4 w5 _ w7 w8 w9 w10 => by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, w3, w4, w5, w7, w8, w9, w10]⟩
      have hd1l : (T10 .qo).length = 1 := by simp [T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF2, h1l]
      have hd2l : (update T10 .qo [] .qn).length = 1 := by simp [T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF, h1l]
      have hq0 : 100 * (2 + 1) * (2 + j.bits.length + 1) ≤ 600 * (L + 1) := by omega
      have hq1 : 100 * (j.bits.length + 1) * (j.bits.length + (p - 3 * j).bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hjl, hsubl, hL]
      have hq2 : 100 * (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : 100 * ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have hLsq3 : 3 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      have hcnt_bd : (L + 1) ^ 2 ≤ (cnt + 1 + 1) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      simp only [List.length_nil, h3l]
      linarith only [hp3l, hjl, hp_len, hrem_len, htgt_len, h3jl, hsubl, hfl, hrfl, hql, hrml,
       hTL0, hr6l, hr8l, hc2l, hc3l, hc4l, hc5l, hd1l, hd2l, hq0, hq1, hq2, hq3, hcnt_bd, hL, hLsq3]
    · have hcT : (c5.cmp == 1) = false := by rw [hc5_cmp]; unfold z7; split_ifs <;> first | decide | exact absurd ‹_› hhit
      have hsrch : j7 p remP tgt j = j7 p remP tgt (j + 1) := by conv_lhs => unfold j7; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := xm (dst := .qt) (tmp := .kv) wn j c5 T10
       (by simp [T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTJ]) hT10T.2.2.2.2.2.2.2.2
      let T11 := update T10 .qt ((j + 1).bits.map some)
      have hpk : EB (z6 .qn) (d1, T11) 1 ({ d1 with a := ((1 : ℕ).bits.map some).head? }, T11) := by
       simpa [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF] using ePk .qn (fun r x => { r with a := x }) d1 T11
      obtain ⟨r', T', hrest, hres, hrf', hl0', hl1', hbm', hbj', hl2', hl3', hl4', hl5', hte', hfr'⟩ :=
       ih (j + 1) d1 T11 (by omega) (by omega) (by omega)
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTP])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTRem])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTTgt])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTL1])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM])
        (by simp [T11])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF2])
        (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, h3l]; omega)
        (by simp [T11, T10]) (by simp [T11, T10]) (by simp [T11, T10]) (by simp [T11, T10])
        (tU hT10T rfl)
      refine ⟨r', T',
       eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hr11 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIF hcT hd1))))))))))))))))) hpk) hrest) ?_,
       by rw [hsrch]; exact hres, hrf', hl0', hl1', hbm', hbj', hl2', hl3', hl4', hl5', hte',
       fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
        rw [hfr' w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10]
        simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, w2, w5, w7, w8, w9, w10]⟩
      have hq0 : 100 * (2 + 1) * (2 + j.bits.length + 1) ≤ 600 * (L + 1) := by omega
      have hq1 : 100 * (j.bits.length + 1) * (j.bits.length + (p - 3 * j).bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hjl, hsubl, hL]
      have hq2 : 100 * (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : 100 * ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have hLsq3 : 3 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      have hcnt_step : (cnt + 1 + 1) * (L + 1) ^ 2 = (cnt + 1) * (L + 1) ^ 2 + (L + 1) ^ 2 := by ring
      simp only [List.length_nil, h3l]
      linarith only [hp3l, hjl, hp_len, hrem_len, htgt_len, h3jl, hsubl, hfl, hrfl, hql, hrml,
       hTL0, hr6l, hr8l, hc2l, hc3l, hc4l, hc5l, hq0, hq1, hq2, hq3, hL, hLsq3, hcnt_step]
lemma yo (p remP tgt L : ℕ)
  (hp17 : 17 ≤ p) (hrem : remP < p) (htgt : tgt < p)
  (hL_bd : p ^ 3 + 5 < 2 ^ L) (hL : 2 ≤ L) :
  ∀ (cnt j : ℕ) (r : Reg) (T : zl),
    p / 3 + 1 - j = cnt → j ≤ p / 3 + 1 →
    T .qq = p.bits.map some → T .kc = remP.bits.map some → T .kd = tgt.bits.map some →
    T .kf = (p / 3).bits.map some → T .qr = (2 : ℕ).bits.map some → T .qt = j.bits.map some →
    T .qn = (1 : ℕ).bits.map some → T .qo = (1 : ℕ).bits.map some →
    (T .ke).length ≤ L → T .kg = [] → T .kh = [] → T .ki = [] → T .kj = [] → tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
      zw .kf .qt,
      .ite (fun r => r.cmp == 0)
       (seqs [z0 .qt, z0 .qn])
       (seqs [
        zc .kf .kg, ja .kg .qt,
        z8 .ke 3, z9 .ke .qt .kh,
        z9 .kh .kg .ki,
        zp .ki .kf, zp .ki .kf,
        jo .ki .kv,
        z0 .kh,
        z9 .kc .ki .kh,
        z0 .ki,
        ze .kh .qq .ki .kj,
        zw .kj .kd,
        z0 .kg, z0 .kh, z0 .ki, z0 .kj,
        .ite (fun r => r.cmp == 1)
         (seqs [z0 .qo, z0 .qn])
         (jo .qt .kv)
       ])
    ]) (z6 .qn)))
    ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
    (1200 * (cnt + 1) * (L + 1) ^ 2) (r', T') ∧
    (let res := (jf p remP tgt j).getD (2, 0)
     T' .qr = res.1.bits.map some ∧ T' .qt = res.2.bits.map some) ∧
    T' .qn = [] ∧ (T' .qo).length ≤ 1 ∧
    (T' .ke).length ≤ L ∧ (T' .kf).length ≤ L ∧
    T' .kg = [] ∧ T' .kh = [] ∧ T' .ki = [] ∧ T' .kj = [] ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
      w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → T' w = T w := by
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hp_pos : 0 < p := by omega
 have hp2 : p ≤ p ^ 2 := by nlinarith only [hp17]
 have hp3 : p ^ 2 ≤ p ^ 3 := by nlinarith only [hp17, hp2]
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hrem_len : remP.bits.length ≤ L := bL (by omega)
 have htgt_len : tgt.bits.length ≤ L := bL (by omega)
 have hp3l : (p / 3).bits.length ≤ L := (z4 (Nat.div_le_self p 3)).trans hp_len
 have hsq_lt : p ^ 2 + 5 < 2 ^ L := by omega
 have hcube_lt : p * p ^ 2 + 5 < 2 ^ L := by
  have : p * p ^ 2 = p ^ 3 := by ring
  omega
 have hLsq : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
 intro cnt
 induction cnt with
 | zero =>
  intro j r T hcnt hj2 hTP hTRem hTTgt hTL1 hTM hTJ hTF hTF2 hTL0 hTL2 hTL3 hTL4 hTL5 hTT
  have hgt : j > p / 3 := by omega
  have hjl : j.bits.length ≤ L := bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .kf) (b := .qt) rfl rfl (p / 3) j { r with a := ((1 : ℕ).bits.map some).head? } T hTL1 hTJ hTT
  have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
  obtain ⟨r2, hr2⟩ := z1 .qt r1 T
  obtain ⟨r3, hr3⟩ := z1 .qn r2 (update T .qt [])
  let T1 := update (update T .qt []) .qn []
  have hpk : EB (z6 .qn) (r3, T1) 1 ({ r3 with a := none }, T1) := by
    simpa [T1] using ePk .qn (fun r x => { r with a := x }) r3 T1
  have hsrch : jf p remP tgt j = none := by unfold jf; simp [hgt]
  refine ⟨{ r3 with a := none }, T1,
    eM (z3 za (eS (eS hr1 (eIT hc (eS hr2 hr3))) hpk) (z5 (by simp))) ?_,
    by simp [hsrch, T1, hTM], by simp [T1], by simp [T1, hTF2, h1l],
    by simp [T1, hTL0], by simp [T1, hTL1]; exact hp3l,
    by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4], by simp [T1, hTL5],
    tU (tU hTT rfl) rfl,
    fun w _ w2 w3 _ _ _ _ _ _ _ => by simp [T1, w2, w3]⟩
  have hr2l : (T .qt).length = j.bits.length := by simp [hTJ]
  have hr3l : (update T .qt [] .qn).length = 1 := by simp [hTF, h1l]
  rw [hr2l, hr3l]
  nlinarith only [hp3l, hjl, hL, hLsq]
 | succ cnt ih =>
  intro j r T hcnt hj2 hTP hTRem hTTgt hTL1 hTM hTJ hTF hTF2 hTL0 hTL2 hTL3 hTL4 hTL5 hTT
  have hjl : j.bits.length ≤ L := bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .kf) (b := .qt) rfl rfl (p / 3) j { r with a := ((1 : ℕ).bits.map some).head? } T hTL1 hTJ hTT
  by_cases hgt : j > p / 3
  · have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
    obtain ⟨r2, hr2⟩ := z1 .qt r1 T
    obtain ⟨r3, hr3⟩ := z1 .qn r2 (update T .qt [])
    let T1 := update (update T .qt []) .qn []
    have hpk : EB (z6 .qn) (r3, T1) 1 ({ r3 with a := none }, T1) := by
      simpa [T1] using ePk .qn (fun r x => { r with a := x }) r3 T1
    have hsrch : jf p remP tgt j = none := by unfold jf; simp [hgt]
    refine ⟨{ r3 with a := none }, T1,
      eM (z3 za (eS (eS hr1 (eIT hc (eS hr2 hr3))) hpk) (z5 (by simp))) ?_,
      by simp [hsrch, T1, hTM], by simp [T1], by simp [T1, hTF2, h1l],
      by simp [T1, hTL0], by simp [T1, hTL1]; exact hp3l,
      by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4], by simp [T1, hTL5],
      tU (tU hTT rfl) rfl,
      fun w _ w2 w3 _ _ _ _ _ _ _ => by simp [T1, w2, w3]⟩
    have hr2l : (T .qt).length = j.bits.length := by simp [hTJ]
    have hr3l : (update T .qt [] .qn).length = 1 := by simp [hTF, h1l]
    rw [hr2l, hr3l]
    nlinarith only [hp3l, hjl, hL, hLsq]
  · have hle : j ≤ p / 3 := by omega
    have hc : (r1.cmp == 0) = false := by simp [hcmp, z7, show ¬ p / 3 < j by omega]; split_ifs <;> decide
    let f := 3 * j * (p / 3 - j) + 2 * (p / 3) + 1
    have hf_le : f ≤ p ^ 2 := by
      have h1 : 3 * j * (p / 3 - j) + 2 * (p / 3) + 1 ≤ 3 * (p / 3) * (p / 3) + 2 * (p / 3) + 1 := by
       gcongr; exact Nat.sub_le _ _
      have h3p : 3 * (p / 3) ≤ p := by omega
      have h3sq : 3 * (p / 3) * (p / 3) ≤ p * (p / 3) := Nat.mul_le_mul_right _ h3p
      have hpp3 : p * (p / 3) + 2 * (p / 3) + 1 ≤ p * p := by nlinarith only [h3p, hp17]
      dsimp only [f]; rw [pow_two]; linarith only [h1, h3sq, hpp3]
    have h3jl : (3 * j).bits.length ≤ L := (z4 (show 3 * j ≤ p by omega)).trans hp_len
    have hsubl : (p / 3 - j).bits.length ≤ L := (z4 (show p / 3 - j ≤ p by omega)).trans hp_len
    have ht1l : (3 * j * (p / 3 - j)).bits.length ≤ L := bL (by omega)
    have ht2l : (3 * j * (p / 3 - j) + p / 3).bits.length ≤ L := bL (by omega)
    have ht3l : (3 * j * (p / 3 - j) + p / 3 + p / 3).bits.length ≤ L := bL (by omega)
    have hfl : f.bits.length ≤ L := bL (by omega)
    have hrf_le : remP * f ≤ p * p ^ 2 := Nat.mul_le_mul (by omega) hf_le
    have hrfl : (remP * f).bits.length ≤ L := bL (by omega)
    have hql : (remP * f / p).bits.length ≤ L := bL (by have := Nat.div_le_self (remP * f) p; omega)
    have hrml : (remP * f % p).bits.length ≤ L := bL (by have := Nat.mod_lt (remP * f) hp_pos; omega)
    obtain ⟨r2, hr2⟩ := zm (src := .kf) (dst := .kg) wn wn wn (p / 3) [] r1 T hTL1 hTL2 hTT.2.2.2.2.2.2.2.2
    let T1 := update T .kg ((p / 3).bits.map some)
    obtain ⟨r3, hr3⟩ := xo (dst := .kg) (src := .qt) wn rfl rfl (p / 3) j hle r2 T1 (by simp [T1]) (by simp [T1, hTJ]) (tU hTT rfl)
    let T2 := update T1 .kg ((p / 3 - j).bits.map some)
    obtain ⟨r4, hr4⟩ := zb .ke 3 r3 T2
    let T3 := update T2 .ke ((3 : ℕ).bits.map some)
    obtain ⟨r5, hr5⟩ := zq (a := .ke) (b := .qt) (dst := .kh) wn wn wn rfl rfl rfl 3 j [] r4 T3
      (by simp [T3]) (by simp [T3, T2, T1, hTJ]) (by simp [T3, T2, T1, hTL3])
      (tU (tU (tU hTT rfl) rfl) rfl)
    let T4 := update T3 .kh ((3 * j).bits.map some)
    obtain ⟨r6, hr6⟩ := zq (a := .kh) (b := .kg) (dst := .ki) wn wn wn rfl rfl rfl (3 * j) (p / 3 - j) [] r5 T4
      (by simp [T4]) (by simp [T4, T3, T2]) (by simp [T4, T3, T2, T1, hTL4])
      (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl)
    let T5 := update T4 .ki ((3 * j * (p / 3 - j)).bits.map some)
    have hT5T : tempsEmpty T5 := tU (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl) rfl
    obtain ⟨r7, hr7⟩ := ji (dst := .ki) (src := .kf) wn rfl rfl (3 * j * (p / 3 - j)) (p / 3) r6 T5
      (by simp [T5]) (by simp [T5, T4, T3, T2, T1, hTL1]) hT5T
    let T6 := update T5 .ki ((3 * j * (p / 3 - j) + p / 3).bits.map some)
    obtain ⟨r8, hr8⟩ := ji (dst := .ki) (src := .kf) wn rfl rfl (3 * j * (p / 3 - j) + p / 3) (p / 3) r7 T6
      (by simp [T6]) (by simp [T6, T5, T4, T3, T2, T1, hTL1]) (tU hT5T rfl)
    let T7 := update T6 .ki ((3 * j * (p / 3 - j) + p / 3 + p / 3).bits.map some)
    obtain ⟨r9, hr9⟩ := xm (dst := .ki) (tmp := .kv) wn (3 * j * (p / 3 - j) + p / 3 + p / 3) r8 T7
      (by simp [T7]) (tU (tU hT5T rfl) rfl).2.2.2.2.2.2.2.2
    have hf_eq : 3 * j * (p / 3 - j) + p / 3 + p / 3 + 1 = f := by dsimp [f]; omega
    let T8 := update T7 .ki (f.bits.map some)
    rw [hf_eq] at hr9
    obtain ⟨r10, hr10⟩ := z1 .kh r9 T8
    let T9 := update T8 .kh []
    obtain ⟨r11, hr11⟩ := zq (a := .kc) (b := .ki) (dst := .kh) wn wn wn rfl rfl rfl remP f [] r10 T9
      (by simp [T9, T8, T7, T6, T5, T4, T3, T2, T1, hTRem])
      (by simp [T9, T8]) (by simp [T9])
      (tU (tU (tU (tU hT5T rfl) rfl) rfl) rfl)
    let T10 := update T9 .kh ((remP * f).bits.map some)
    obtain ⟨r12, hr12⟩ := z1 .ki r11 T10
    let T11 := update T10 .ki []
    have hT11T : tempsEmpty T11 := tU (tU (tU (tU (tU (tU hT5T rfl) rfl) rfl) rfl) rfl) rfl
    obtain ⟨r13, hr13⟩ := zx (a := .kh) (b := .qq) (q := .ki) (rm := .kj) wn wn wn wn wn
      rfl rfl rfl rfl (remP * f) p hp_pos [] [] r12 T11
      (by simp [T11, T10]) (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTP])
      (by simp [T11]) (by simp [T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTL5]) hT11T
    let T12 := update (update T11 .ki ((remP * f / p).bits.map some)) .kj ((remP * f % p).bits.map some)
    have hT12T : tempsEmpty T12 := tU (tU hT11T rfl) rfl
    obtain ⟨r14, hr14, hcmpT⟩ := j0 (a := .kj) (b := .kd) rfl rfl (remP * f % p) tgt r13 T12
      (by simp [T12]) (by simp [T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTTgt]) hT12T
    obtain ⟨c2, hc2, hc2c⟩ := j8 .kg r14 T12
    obtain ⟨c3, hc3, hc3c⟩ := j8 W.kh c2 _
    obtain ⟨c4, hc4, hc4c⟩ := j8 W.ki c3 _
    obtain ⟨c5, hc5, hc5c⟩ := j8 W.kj c4 _
    have hc5_cmp : c5.cmp = z7 (remP * f % p) tgt := by rw [hc5c, hc4c, hc3c, hc2c, hcmpT]
    let T13 := update (update (update (update T12 .kg []) .kh []) .ki []) .kj []
    have hT13T : tempsEmpty T13 := tU (tU (tU (tU hT12T rfl) rfl) rfl) rfl
    have hr4l : (T2 .ke).length ≤ L := by simp [T2, T1, hTL0]
    have hr10l : (T8 .kh).length ≤ L := by simp [T8, T7, T6, T5, T4, h3jl]
    have hr12l : (T10 .ki).length ≤ L := by simp [T10, T9, T8, hfl]
    have hc2l : (T12 .kg).length ≤ L := by simp [T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, hsubl]
    have hc3l : (update T12 .kg [] .kh).length ≤ L := by simp [T12, T11, T10, hrfl]
    have hc4l : (update (update T12 .kg []) .kh [] .ki).length ≤ L := by simp [T12, hql]
    have hc5l : (update (update (update T12 .kg []) .kh []) .ki [] .kj).length ≤ L := by simp [T12, hrml]
    by_cases hhit : remP * f % p = tgt
    · have hcT : (c5.cmp == 1) = true := by simp [hc5_cmp, z7, hhit]
      have hsrch : jf p remP tgt j = some (2, j) := by unfold jf; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := z1 .qo c5 T13
      obtain ⟨d2, hd2⟩ := z1 .qn d1 (update T13 .qo [])
      let T14 := update (update T13 .qo []) .qn []
      have hpk : EB (z6 .qn) (d2, T14) 1 ({ d2 with a := none }, T14) := by
       simpa [T14] using ePk .qn (fun r x => { r with a := x }) d2 T14
      refine ⟨{ d2 with a := none }, T14,
       eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hr11 (eS hr12 (eS hr13 (eS hr14 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIT hcT (eS hd1 hd2))))))))))))))))))))) hpk) (z5 (by simp))) ?_,
       by simp [hsrch, T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM, hTJ],
       by simp [T14], by simp [T14],
       by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, h3l]; omega,
       by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTL1]; exact hp3l,
       by simp [T14, T13], by simp [T14, T13], by simp [T14, T13], by simp [T14, T13],
       tU (tU hT13T rfl) rfl,
       fun w _ _ w3 w4 w5 _ w7 w8 w9 w10 => by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, w3, w4, w5, w7, w8, w9, w10]⟩
      have hd1l : (T13 .qo).length = 1 := by simp [T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF2, h1l]
      have hd2l : (update T13 .qo [] .qn).length = 1 := by simp [T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF, h1l]
      have hq0 : 100 * (2 + 1) * (2 + j.bits.length + 1) ≤ 600 * (L + 1) := by omega
      have hq1 : 100 * ((3 * j).bits.length + 1) * ((3 * j).bits.length + (p / 3 - j).bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [h3jl, hsubl, hL]
      have hq2 : 100 * (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : 100 * ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have hLsq3 : 3 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      have hcnt_bd : (L + 1) ^ 2 ≤ (cnt + 1 + 1) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      simp only [List.length_nil, h3l]
      linarith only [hp3l, hjl, hp_len, hrem_len, htgt_len, h3jl, hsubl, ht1l, ht2l, ht3l, hfl, hrfl, hql, hrml,
       hr4l, hr10l, hr12l, hc2l, hc3l, hc4l, hc5l, hd1l, hd2l, hq0, hq1, hq2, hq3, hcnt_bd, hL, hLsq3]
    · have hcT : (c5.cmp == 1) = false := by rw [hc5_cmp]; unfold z7; split_ifs <;> first | decide | exact absurd ‹_› hhit
      have hsrch : jf p remP tgt j = jf p remP tgt (j + 1) := by conv_lhs => unfold jf; simp [hgt, f, hhit]
      obtain ⟨d1, hd1⟩ := xm (dst := .qt) (tmp := .kv) wn j c5 T13
       (by simp [T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTJ]) hT13T.2.2.2.2.2.2.2.2
      let T14 := update T13 .qt ((j + 1).bits.map some)
      have hpk : EB (z6 .qn) (d1, T14) 1 ({ d1 with a := ((1 : ℕ).bits.map some).head? }, T14) := by
       simpa [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF] using ePk .qn (fun r x => { r with a := x }) d1 T14
      obtain ⟨r', T', hrest, hres, hrf', hrf2', hl0', hl1', hl2', hl3', hl4', hl5', hte', hfr'⟩ :=
       ih (j + 1) d1 T14 (by omega) (by omega)
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTP])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTRem])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTTgt])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTL1])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTM])
        (by simp [T14])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, hTF2])
        (by simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, h3l]; omega)
        (by simp [T14, T13]) (by simp [T14, T13]) (by simp [T14, T13]) (by simp [T14, T13])
        (tU hT13T rfl)
      refine ⟨r', T',
       eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hr11 (eS hr12 (eS hr13 (eS hr14 (eS hc2 (eS hc3 (eS hc4 (eS hc5 (eIF hcT hd1)))))))))))))))))))) hpk) hrest) ?_,
       by rw [hsrch]; exact hres, hrf', hrf2', hl0', hl1', hl2', hl3', hl4', hl5', hte',
       fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
        rw [hfr' w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10]
        simp [T14, T13, T12, T11, T10, T9, T8, T7, T6, T5, T4, T3, T2, T1, w2, w5, w7, w8, w9, w10]⟩
      have hq0 : 100 * (2 + 1) * (2 + j.bits.length + 1) ≤ 600 * (L + 1) := by omega
      have hq1 : 100 * ((3 * j).bits.length + 1) * ((3 * j).bits.length + (p / 3 - j).bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [h3jl, hsubl, hL]
      have hq2 : 100 * (remP.bits.length + 1) * (remP.bits.length + f.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrem_len, hfl, hL]
      have hq3 : 100 * ((remP * f).bits.length + 1) * ((remP * f).bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hrfl, hp_len, hL]
      have hLsq3 : 3 * (L + 1) ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      have hcnt_step : (cnt + 1 + 1) * (L + 1) ^ 2 = (cnt + 1) * (L + 1) ^ 2 + (L + 1) ^ 2 := by ring
      simp only [List.length_nil, h3l]
      linarith only [hp3l, hjl, hp_len, hrem_len, htgt_len, h3jl, hsubl, ht1l, ht2l, ht3l, hfl, hrfl, hql, hrml,
       hr4l, hr10l, hr12l, hc2l, hc3l, hc4l, hc5l, hq0, hq1, hq2, hq3, hL, hLsq3, hcnt_step]
lemma eb_findMJ2 (p remP tgt L : ℕ)
  (hp17 : 17 ≤ p) (hrem : remP < p) (htgt : tgt < p)
  (hL_bd : p ^ 3 + 5 < 2 ^ L) (hL : 2 ≤ L)
  (r : Reg) (S : zl)
  (hP : S .qq = p.bits.map some) (hRem : S .kc = remP.bits.map some)
  (hTgt : S .kd = tgt.bits.map some)
  (hM : S .qr = []) (hJ : S .qt = [])
  (hF : S .qn = []) (hF2 : S .qo = [])
  (hL0 : S .ke = []) (hL1 : S .kf = []) (hL2 : S .kg = [])
  (hL3 : S .kh = []) (hL4 : S .ki = []) (hL5 : S .kj = [])
  (hT : tempsEmpty S) :
  let mj := xc p remP tgt
  ∃ r' S', EB kx (r, S) (2500 * (p + 2) * (L + 1) ^ 2) (r', S') ∧
    S' .qr = mj.1.bits.map some ∧ S' .qt = mj.2.bits.map some ∧
    S' .qn = [] ∧ S' .qo = [] ∧
    S' .ke = [] ∧ S' .kf = [] ∧ S' .kg = [] ∧ S' .kh = [] ∧ S' .ki = [] ∧ S' .kj = [] ∧
    tempsEmpty S' ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
     w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → S' w = S w := by
 intro mj
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h2l : (2 : ℕ).bits.length = 2 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hp2 : p ≤ p ^ 2 := by nlinarith only [hp17]
 have hp3 : p ^ 2 ≤ p ^ 3 := by nlinarith only [hp17, hp2]
 have hp_len : p.bits.length ≤ L := bL (by omega)
 have hLsq : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
 obtain ⟨p0, hp0⟩ := zb .qo 1 r S
 let S1 := update S .qo ((1 : ℕ).bits.map some)
 obtain ⟨p1, hp1⟩ := zb .qr 0 p0 S1
 let S2 := update S1 .qr ((0 : ℕ).bits.map some)
 obtain ⟨p2, hp2'⟩ := zb .qt 1 p1 S2
 let S3 := update S2 .qt ((1 : ℕ).bits.map some)
 obtain ⟨p3, hp3'⟩ := zb .qn 1 p2 S3
 let S4 := update S3 .qn ((1 : ℕ).bits.map some)
 have hpk4 : EB (z6 .qn) (p3, S4) 1 ({ p3 with a := ((1 : ℕ).bits.map some).head? }, S4) := by
  simpa [S4] using ePk .qn (fun r x => { r with a := x }) p3 S4
 obtain ⟨q0, Q0, hq0, hQ0res, hQ0F, hQ0L0, hQ0L1, hQ0BM, hQ0BJ, hQ0L2, hQ0L3, hQ0L4, hQ0L5, hQ0T, hQ0Fr⟩ :=
  yq p remP tgt L hp17 hrem htgt hL_bd hL p 1 p3 S4 (by omega) (by omega) (by omega)
    (by simp [S4, S3, S2, S1, hP]) (by simp [S4, S3, S2, S1, hRem]) (by simp [S4, S3, S2, S1, hTgt])
    (by simp [S4, S3, S2]) (by simp [S4, S3]) (by simp [S4]) (by simp [S4, S3, S2, S1])
    (by simp [S4, S3, S2, S1, hL0]) (by simp [S4, S3, S2, S1, hL1])
    (by simp [S4, S3, S2, S1, hL2]) (by simp [S4, S3, S2, S1, hL3])
    (by simp [S4, S3, S2, S1, hL4]) (by simp [S4, S3, S2, S1, hL5])
    (tU (tU (tU (tU hT rfl) rfl) rfl) rfl)
 have hphase1 : ∃ q1 Q1,
    EB (xt .qo (seqs [
     z0 .kf, z8 .ke 3, ze .qq .ke .kf .kg, z0 .kg,
     z8 .qr 1, z8 .qt 1, z8 .qn 1,
     jk .qn (seqs [
      zw .kf .qt,
      .ite (fun r => r.cmp == 0)
       (z0 .qn)
       (seqs [
        z8 .ke 3, z9 .ke .qt .kg,
        zc .qq .kh, ja .kh .kg,
        z0 .kg, z9 .qt .kh .kg, z0 .kh,
        z9 .kc .kg .kh,
        ze .kh .qq .ki .kj,
        zw .kj .kd,
        z0 .kg, z0 .kh, z0 .ki, z0 .kj,
        .ite (fun r => r.cmp == 1)
         (seqs [z0 .qo, z0 .qn])
         (jo .qt .kv)
       ])
     ])
    ]) .nop) (q0, Q0) (1100 * (p / 3 + 2) * (L + 1) ^ 2) (q1, Q1) ∧
    (match zz p remP tgt 1 with
     | some (m', j') => Q1 .qr = m'.bits.map some ∧ Q1 .qt = j'.bits.map some ∧ Q1 .qo = []
     | none => match j7 p remP tgt 1 with
      | some (m', j') => Q1 .qr = m'.bits.map some ∧ Q1 .qt = j'.bits.map some ∧ Q1 .qo = []
      | none => Q1 .qo = (1 : ℕ).bits.map some) ∧
    Q1 .qn = [] ∧
    (Q1 .ke).length ≤ L ∧ (Q1 .kf).length ≤ L ∧ (Q1 .qr).length ≤ 2 ∧ (Q1 .qt).length ≤ L ∧
    Q1 .kg = [] ∧ Q1 .kh = [] ∧ Q1 .ki = [] ∧ Q1 .kj = [] ∧ tempsEmpty Q1 ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
     w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → Q1 w = Q0 w := by
  cases hs0 : zz p remP tgt 1 with
  | some mj0 =>
    rw [hs0] at hQ0res
    refine ⟨{ q0 with a := none }, Q0, eM (jw hQ0res.2.2 (eNp _ _)) (by
      have hp3_ge : 1 ≤ p / 3 + 2 := by omega
      have h1 : 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      nlinarith only [hp3_ge, h1]),
     hQ0res, hQ0F, hQ0L0, hQ0L1, hQ0BM, hQ0BJ, hQ0L2, hQ0L3, hQ0L4, hQ0L5, hQ0T,
     fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | none =>
    rw [hs0] at hQ0res
    have hQ0P : Q0 .qq = p.bits.map some := by rw [hQ0Fr .qq wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hP]
    have hQ0Rem : Q0 .kc = remP.bits.map some := by rw [hQ0Fr .kc wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hRem]
    have hQ0Tgt : Q0 .kd = tgt.bits.map some := by rw [hQ0Fr .kd wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hTgt]
    have hpm3l : (p % 3).bits.length ≤ 2 := bL (show p % 3 < 2 ^ 2 by omega)
    obtain ⟨a1, ha1⟩ := z1 .kf { q0 with a := ((1 : ℕ).bits.map some).head? } Q0
    let A1 := update Q0 .kf []
    obtain ⟨a2, ha2⟩ := zb .ke 3 a1 A1
    let A2 := update A1 .ke ((3 : ℕ).bits.map some)
    obtain ⟨a3, ha3⟩ := zx (a := .qq) (b := .ke) (q := .kf) (rm := .kg) wn wn wn wn wn
     rfl rfl rfl rfl p 3 (by decide) [] [] a2 A2
     (by simp [A2, A1, hQ0P]) (by simp [A2]) (by simp [A2, A1]) (by simp [A2, A1, hQ0L2])
     (tU (tU hQ0T rfl) rfl)
    let A3 := update (update A2 .kf ((p / 3).bits.map some)) .kg ((p % 3).bits.map some)
    obtain ⟨a4, ha4⟩ := z1 .kg a3 A3
    let A4 := update A3 .kg []
    obtain ⟨a5, ha5⟩ := zb .qr 1 a4 A4
    let A5 := update A4 .qr ((1 : ℕ).bits.map some)
    obtain ⟨a6, ha6⟩ := zb .qt 1 a5 A5
    let A6 := update A5 .qt ((1 : ℕ).bits.map some)
    obtain ⟨a7, ha7⟩ := zb .qn 1 a6 A6
    let A7 := update A6 .qn ((1 : ℕ).bits.map some)
    have hpkA7 : EB (z6 .qn) (a7, A7) 1 ({ a7 with a := ((1 : ℕ).bits.map some).head? }, A7) := by
     simpa [A7] using ePk .qn (fun r x => { r with a := x }) a7 A7
    obtain ⟨q1, Q1, hlp1, hres1, hrf1, hl01, hl11, hbm1, hbj1, hl21, hl31, hl41, hl51, hte1, hfr1⟩ :=
     yp p remP tgt L hp17 hrem htgt hL_bd hL (p / 3) 1 a7 A7 (by omega) (by omega) (by omega)
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0P])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0Rem])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0Tgt])
      (by simp [A7, A6, A5, A4, A3])
      (by simp [A7, A6, A5]) (by simp [A7, A6]) (by simp [A7])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0res])
      (by simp [A7, A6, A5, A4, A3, A2, h3l]; omega)
      (by simp [A7, A6, A5, A4])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0L3])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0L4])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ0L5])
      (tU (tU (tU (tU (tU (tU (tU (tU hQ0T rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
    have ha2l : (A1 .ke).length ≤ L := by simp [A1, hQ0L0]
    have ha4l : (A3 .kg).length ≤ 2 := by simp [A3, hpm3l]
    have ha5l : (A4 .qr).length ≤ 2 := by simp [A4, A3, A2, A1, hQ0BM]
    have ha6l : (A5 .qt).length ≤ L := by simp [A5, A4, A3, A2, A1, hQ0BJ]
    have ha7l : (A6 .qn).length = 0 := by simp [A6, A5, A4, A3, A2, A1, hQ0F]
    refine ⟨q1, Q1,
     eM (jq (by decide) hQ0res (eS ha1 (eS ha2 (eS ha3 (eS ha4 (eS ha5 (eS ha6 (eS ha7 (eS hpkA7 hlp1))))))))) ?_,
     hres1, hrf1, hl01, hl11, hbm1, hbj1, hl21, hl31, hl41, hl51, hte1,
     fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
      rw [hfr1 w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10]
      simp [A7, A6, A5, A4, A3, A2, A1, w1, w2, w3, w5, w6, w7]⟩
    simp only [List.length_nil, h3l, h1l] at ha2 ha3 ha5 ha6 ha7 ⊢
    have hp3_ge : 7 ≤ p / 3 + 2 := by omega
    nlinarith only [hQ0L1, ha2l, hp_len, ha4l, ha5l, ha6l, ha7l, hL, hLsq, hp3_ge]
 obtain ⟨q1, Q1, hrP1, hQ1res, hQ1F, hQ1L0, hQ1L1, hQ1BM, hQ1BJ, hQ1L2, hQ1L3, hQ1L4, hQ1L5, hQ1T, hQ1Fr⟩ := hphase1
 have hphase2 : ∃ q2 Q2,
    EB (xt .qo (seqs [
     z0 .kf, z8 .ke 3, ze .qq .ke .kf .kg, z0 .kg,
     z8 .qr 2, z0 .qt, z8 .qn 1,
     jk .qn (seqs [
      zw .kf .qt,
      .ite (fun r => r.cmp == 0)
       (seqs [z0 .qt, z0 .qn])
       (seqs [
        zc .kf .kg, ja .kg .qt,
        z8 .ke 3, z9 .ke .qt .kh,
        z9 .kh .kg .ki,
        zp .ki .kf, zp .ki .kf,
        jo .ki .kv,
        z0 .kh,
        z9 .kc .ki .kh,
        z0 .ki,
        ze .kh .qq .ki .kj,
        zw .kj .kd,
        z0 .kg, z0 .kh, z0 .ki, z0 .kj,
        .ite (fun r => r.cmp == 1)
         (seqs [z0 .qo, z0 .qn])
         (jo .qt .kv)
       ])
     ])
    ]) .nop) (q1, Q1) (1300 * (p / 3 + 2) * (L + 1) ^ 2) (q2, Q2) ∧
    Q2 .qr = mj.1.bits.map some ∧ Q2 .qt = mj.2.bits.map some ∧
    Q2 .qn = [] ∧ (Q2 .qo).length ≤ 1 ∧
    (Q2 .ke).length ≤ L ∧ (Q2 .kf).length ≤ L ∧
    Q2 .kg = [] ∧ Q2 .kh = [] ∧ Q2 .ki = [] ∧ Q2 .kj = [] ∧ tempsEmpty Q2 ∧
    ∀ w, w ≠ .qr → w ≠ .qt → w ≠ .qn → w ≠ .qo →
     w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → Q2 w = Q1 w := by
  have hcases : (zz p remP tgt 1 ≠ none ∨ j7 p remP tgt 1 ≠ none) ∨
     (zz p remP tgt 1 = none ∧ j7 p remP tgt 1 = none) := by
    cases zz p remP tgt 1 <;> cases j7 p remP tgt 1 <;> simp
  rcases hcases with hfound | ⟨hs0, hs1⟩
  · have hmj_eq : Q1 .qr = mj.1.bits.map some ∧ Q1 .qt = mj.2.bits.map some ∧ Q1 .qo = [] := by
     cases h0 : zz p remP tgt 1 with
     | some r0 => rw [h0] at hQ1res; simpa [mj, xc, h0] using hQ1res
     | none =>
      cases h1 : j7 p remP tgt 1 with
      | some r1 => rw [h0, h1] at hQ1res; simpa [mj, xc, h0, h1] using hQ1res
      | none => simp [h0, h1] at hfound
    refine ⟨{ q1 with a := none }, Q1, eM (jw hmj_eq.2.2 (eNp _ _)) (by
      have hp3_ge : 1 ≤ p / 3 + 2 := by omega
      have h1 : 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
      nlinarith only [hp3_ge, h1]),
     hmj_eq.1, hmj_eq.2.1, hQ1F, by simp [hmj_eq.2.2], hQ1L0, hQ1L1, hQ1L2, hQ1L3, hQ1L4, hQ1L5, hQ1T,
     fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · rw [hs0, hs1] at hQ1res
    have hQ1P : Q1 .qq = p.bits.map some := by rw [hQ1Fr .qq wn wn wn wn wn wn wn wn wn wn, hQ0Fr .qq wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hP]
    have hQ1Rem : Q1 .kc = remP.bits.map some := by rw [hQ1Fr .kc wn wn wn wn wn wn wn wn wn wn, hQ0Fr .kc wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hRem]
    have hQ1Tgt : Q1 .kd = tgt.bits.map some := by rw [hQ1Fr .kd wn wn wn wn wn wn wn wn wn wn, hQ0Fr .kd wn wn wn wn wn wn wn wn wn wn]; simp [S4, S3, S2, S1, hTgt]
    have hpm3l : (p % 3).bits.length ≤ 2 := bL (show p % 3 < 2 ^ 2 by omega)
    obtain ⟨a1, ha1⟩ := z1 .kf { q1 with a := ((1 : ℕ).bits.map some).head? } Q1
    let A1 := update Q1 .kf []
    obtain ⟨a2, ha2⟩ := zb .ke 3 a1 A1
    let A2 := update A1 .ke ((3 : ℕ).bits.map some)
    obtain ⟨a3, ha3⟩ := zx (a := .qq) (b := .ke) (q := .kf) (rm := .kg) wn wn wn wn wn
     rfl rfl rfl rfl p 3 (by decide) [] [] a2 A2
     (by simp [A2, A1, hQ1P]) (by simp [A2]) (by simp [A2, A1]) (by simp [A2, A1, hQ1L2])
     (tU (tU hQ1T rfl) rfl)
    let A3 := update (update A2 .kf ((p / 3).bits.map some)) .kg ((p % 3).bits.map some)
    obtain ⟨a4, ha4⟩ := z1 .kg a3 A3
    let A4 := update A3 .kg []
    obtain ⟨a5, ha5⟩ := zb .qr 2 a4 A4
    let A5 := update A4 .qr ((2 : ℕ).bits.map some)
    obtain ⟨a6, ha6⟩ := z1 .qt a5 A5
    let A6 := update A5 .qt []
    obtain ⟨a7, ha7⟩ := zb .qn 1 a6 A6
    let A7 := update A6 .qn ((1 : ℕ).bits.map some)
    have hpkA7 : EB (z6 .qn) (a7, A7) 1 ({ a7 with a := ((1 : ℕ).bits.map some).head? }, A7) := by
     simpa [A7] using ePk .qn (fun r x => { r with a := x }) a7 A7
    obtain ⟨q2, Q2, hlp2, hres2, hrf2, hrf22, hl02, hl12, hl22, hl32, hl42, hl52, hte2, hfr2⟩ :=
     yo p remP tgt L hp17 hrem htgt hL_bd hL (p / 3 + 1) 0 a7 A7 (by omega) (by omega)
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1P])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1Rem])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1Tgt])
      (by simp [A7, A6, A5, A4, A3])
      (by simp [A7, A6, A5]) (by simp [A7, A6]) (by simp [A7])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1res])
      (by simp [A7, A6, A5, A4, A3, A2, h3l]; omega)
      (by simp [A7, A6, A5, A4])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1L3])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1L4])
      (by simp [A7, A6, A5, A4, A3, A2, A1, hQ1L5])
      (tU (tU (tU (tU (tU (tU (tU (tU hQ1T rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
    have hmj_eq : Q2 .qr = mj.1.bits.map some ∧ Q2 .qt = mj.2.bits.map some := by
     dsimp [mj, xc]; rw [hs0, hs1]
     cases h2 : jf p remP tgt 0 <;> simp [h2] at hres2 ⊢ <;> exact hres2
    have ha2l : (A1 .ke).length ≤ L := by simp [A1, hQ1L0]
    have ha4l : (A3 .kg).length ≤ 2 := by simp [A3, hpm3l]
    have ha5l : (A4 .qr).length ≤ 2 := by simp [A4, A3, A2, A1, hQ1BM]
    have ha6l : (A5 .qt).length ≤ L := by simp [A5, A4, A3, A2, A1, hQ1BJ]
    have ha7l : (A6 .qn).length = 0 := by simp [A6, A5, A4, A3, A2, A1, hQ1F]
    refine ⟨q2, Q2,
     eM (jq (by decide) hQ1res (eS ha1 (eS ha2 (eS ha3 (eS ha4 (eS ha5 (eS ha6 (eS ha7 (eS hpkA7 hlp2))))))))) ?_,
     hmj_eq.1, hmj_eq.2, hrf2, hrf22, hl02, hl12, hl22, hl32, hl42, hl52, hte2,
     fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
      rw [hfr2 w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10]
      simp [A7, A6, A5, A4, A3, A2, A1, w1, w2, w3, w5, w6, w7]⟩
    simp only [List.length_nil, h3l, h2l, h1l] at ha2 ha3 ha5 ha7 ⊢
    have hp3_ge : 7 ≤ p / 3 + 2 := by omega
    nlinarith only [hQ1L1, ha2l, hp_len, ha4l, ha5l, ha6l, ha7l, hL, hLsq, hp3_ge]
 obtain ⟨q2, Q2, hrP2, hQ2M, hQ2J, hQ2F, hQ2F2, hQ2L0, hQ2L1, hQ2L2, hQ2L3, hQ2L4, hQ2L5, hQ2T, hQ2Fr⟩ := hphase2
 obtain ⟨k1, hk1⟩ := z1 .qn q2 Q2
 obtain ⟨k2, hk2⟩ := z1 W.qo k1 _
 obtain ⟨k3, hk3⟩ := z1 W.ke k2 _
 obtain ⟨k4, hk4⟩ := z1 W.kf k3 _
 obtain ⟨k5, hk5⟩ := z1 W.kg k4 _
 obtain ⟨k6, hk6⟩ := z1 W.kh k5 _
 obtain ⟨k7, hk7⟩ := z1 W.ki k6 _
 obtain ⟨k8, hk8⟩ := z1 W.kj k7 _
 refine ⟨k8, _, eM (eS hp0 (eS hp1 (eS hp2' (eS hp3' (eS (eS hpk4 hq0) (eS hrP1 (eS hrP2 (eS hk1 (eS hk2 (eS hk3 (eS hk4 (eS hk5 (eS hk6 (eS hk7 hk8)))))))))))))) ?_,
  by simp [hQ2M], by simp [hQ2J], by simp, by simp,
  by simp, by simp, by simp, by simp, by simp, by simp,
  tU (tU (tU (tU (tU (tU (tU (tU hQ2T rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl,
  fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 => by
    simp [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
     hQ2Fr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10,
     hQ1Fr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10,
     hQ0Fr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10,
     S4, S3, S2, S1]⟩
 have hp0l : (S .qo).length = 0 := by simp [hF2]
 have hp1l : (S1 .qr).length = 0 := by simp [S1, hM]
 have hp2l : (S2 .qt).length = 0 := by simp [S2, S1, hJ]
 have hp3l : (S3 .qn).length = 0 := by simp [S3, S2, S1, hF]
 have hk1l : (Q2 .qn).length = 0 := by simp [hQ2F]
 have hk2l : (update Q2 .qn [] .qo).length ≤ 1 := by simp [hQ2F2]
 have hk3l : (update (update Q2 .qn []) .qo [] .ke).length ≤ L := by simp [hQ2L0]
 have hk4l : (update (update (update Q2 .qn []) .qo []) .ke [] .kf).length ≤ L := by simp [hQ2L1]
 have hk5l : (update (update (update (update Q2 .qn []) .qo []) .ke []) .kf [] .kg).length = 0 := by simp [hQ2L2]
 have hk6l : (update (update (update (update (update Q2 .qn []) .qo []) .ke []) .kf []) .kg [] .kh).length = 0 := by simp [hQ2L3]
 have hk7l : (update (update (update (update (update (update Q2 .qn []) .qo []) .ke []) .kf []) .kg []) .kh [] .ki).length = 0 := by simp [hQ2L4]
 have hk8l : (update (update (update (update (update (update (update Q2 .qn []) .qo []) .ke []) .kf []) .kg []) .kh []) .ki [] .kj).length = 0 := by simp [hQ2L5]
 have hdiv : 900 * (p + 1) + 1100 * (p / 3 + 2) + 1300 * (p / 3 + 2) + 50 ≤ 2500 * (p + 2) := by omega
 have htot : (900 * (p + 1) + 1100 * (p / 3 + 2) + 1300 * (p / 3 + 2) + 50) * (L + 1) ^ 2 ≤ 2500 * (p + 2) * (L + 1) ^ 2 :=
  Nat.mul_le_mul_right _ hdiv
 have h0l : (0 : ℕ).bits.length = 0 := by decide
 simp only [h1l, h0l]
 linarith only [hp0l, hp1l, hp2l, hp3l, hk1l, hk2l, hk3l, hk4l, hk5l, hk6l, hk7l, hk8l, htot, hL, hLsq]
def zo (N B p P S : ℕ) (z lPs : List ℕ) : ℕ × ℕ × List ℕ × List ℕ :=
 if p > B then (P, S, z, lPs)
 else if zy p then
  if (P * p) * (3 + S + p) ≤ N then
   if N % p = 0 then zo N B (p + 12) (P * p) (S + p) (p :: z) lPs
   else zo N B (p + 12) (P * p) (S + p) z (p :: lPs)
  else (P, S, z, lPs)
 else zo N B (p + 12) P S z lPs
termination_by B + 12 - p
lemma xn (N B p P S : ℕ) (acc : List ℕ)
   (hP : acc.prod = P) (hS : acc.sum = S) :
   let res := jc N B p P S acc
   let r := zo N B p P S (acc.filter (fun q => decide (q ∣ N))) (acc.filter (fun q => !decide (q ∣ N)))
   r.1 = res.prod ∧ r.2.1 = res.sum ∧
   r.2.2.1 = res.filter (fun q => decide (q ∣ N)) ∧
   r.2.2.2 = res.filter (fun q => !decide (q ∣ N)) := by
 unfold jc zo
 by_cases hgt : p > B
 · simp [hgt, hP, hS]
 · simp only [hgt, ite_false]
   by_cases hpr : zy p = true
   · simp only [hpr, ite_true]
     by_cases hfit : (P * p) * (3 + S + p) ≤ N
     · simp only [hfit, ite_true]
       have hP' : (p :: acc).prod = P * p := by simp [hP, mul_comm]
       have hS' : (p :: acc).sum = S + p := by simp [hS, add_comm]
       by_cases hdiv : N % p = 0
       · have hd : p ∣ N := Nat.dvd_of_mod_eq_zero hdiv
         simpa [hdiv, hd] using xn N B (p + 12) (P * p) (S + p) (p :: acc) hP' hS'
       · have hnd : ¬ p ∣ N := fun h => hdiv (Nat.mod_eq_zero_of_dvd h)
         simpa [hdiv, hnd] using xn N B (p + 12) (P * p) (S + p) (p :: acc) hP' hS'
     · simp [hfit, hP, hS]
   · simp only [hpr]
     exact xn N B (p + 12) P S acc hP hS
termination_by B + 12 - p
lemma yi (N B L : ℕ) (hN3 : 3 ≤ N)
  (hL_bd : (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) + 16 < 2 ^ L) (hL : 2 ≤ L) :
  ∀ (cnt p P Sacc : ℕ) (zs ls : List ℕ) (r : Reg) (T : zl),
    B + 12 - p ≤ cnt → 17 ≤ p → p ≤ B + 17 →
    P = zs.prod * ls.prod → P * (3 + Sacc) ≤ N → Sacc ≤ (B + 12) ^ 2 →
    (∀ q ∈ zs, 17 ≤ q ∧ q < p ∧ q ≤ B) → (∀ q ∈ ls, 17 ≤ q ∧ q < p ∧ q ≤ B) →
    zs.sum + ls.sum = Sacc →
    Sacc + (B + 12 - p) * B ≤ (B + 12) ^ 2 →
    T .q3 = N.bits.map some → T .q4 = B.bits.map some →
    T .q5 = P.bits.map some → T .q6 = zs.prod.bits.map some → T .q7 = ls.prod.bits.map some →
    T .q8 = Sacc.bits.map some → T .q9 = p.bits.map some →
    T .qa = zs.flatMap (fun x => none :: x.bits.map some) →
    T .qb = ls.flatMap (fun x => none :: x.bits.map some) →
    T .qn = [] → T .qo = (1 : ℕ).bits.map some →
    T .ke = [] → T .kf = [] → T .kg = [] → T .kh = [] → T .ki = [] →
    T .kj = [] → T .kk = [] → T .kl = [] → T .km = [] →
    tempsEmpty T →
    ∃ r' T', EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
      zw .q4 .q9,
      .ite (fun r => r.cmp == 0)
        (z0 .qo)
        (seqs [
          kw,
          xt .qn
            (seqs [
              z9 .q5 .q9 .kj,
              z8 .kk 3,
              zp .kk .q8,
              zp .kk .q9,
              z9 .kj .kk .kl,
              zw .q3 .kl,
              .ite (fun r => r.cmp == 0)
               (z0 .qo)
               (seqs [
                v4 .kj .q5,
                zp .q8 .q9,
                z0 .kk, z0 .kl,
                ze .q3 .q9 .kk .kl,
                xt .kl
                 (seqs [je .q9 .qb, z9 .q7 .q9 .km, v4 .km .q7])
                 (seqs [je .q9 .qa, z9 .q6 .q9 .km, v4 .km .q6]),
                z0 .kk, z0 .kl,
                z8 .kj 12,
                yt .q9 .kj .kv
               ])
            ])
            (seqs [z8 .kj 12, yt .q9 .kj .kv]),
          z0 .qn
        ])
    ]) (z6 .qo)))
    ({ r with a := ((1 : ℕ).bits.map some).head? }, T)
    (2000 * (cnt + 1) * (B + 12) * (L + 1) ^ 2) (r', T') ∧
    let out := zo N B p P Sacc zs ls
    T' .q5 = out.1.bits.map some ∧ T' .q8 = out.2.1.bits.map some ∧
    T' .q6 = out.2.2.1.prod.bits.map some ∧ T' .q7 = out.2.2.2.prod.bits.map some ∧
    T' .qa = out.2.2.1.flatMap (fun x => none :: x.bits.map some) ∧
    T' .qb = out.2.2.2.flatMap (fun x => none :: x.bits.map some) ∧
    T' .qn = [] ∧ T' .qo = [] ∧
    T' .ke = [] ∧ T' .kf = [] ∧ T' .kg = [] ∧ T' .kh = [] ∧ T' .ki = [] ∧
    (T' .kj).length ≤ L ∧ (T' .kk).length ≤ L ∧ (T' .kl).length ≤ L ∧ T' .km = [] ∧ (T' .q9).length ≤ L ∧
    tempsEmpty T' ∧
    ∀ w, w ≠ .q5 → w ≠ .q6 → w ≠ .q7 → w ≠ .q8 → w ≠ .q9 → w ≠ .qa → w ≠ .qb →
      w ≠ .qn → w ≠ .qo →
      w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → w ≠ .kk → w ≠ .kl → w ≠ .km →
      T' w = T w := by
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h3l : (3 : ℕ).bits.length = 2 := by decide
 have hB12_lt : B + 12 < 2 ^ L := by
  have h1 : B + 12 ≤ (N + 1) * (B + 12) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
  omega
 have hN_ltL : N + 1 < 2 ^ L := by
  have h1 : N + 1 ≤ (N + 1) * (B + 12) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
  omega
 have h12l : (12 : ℕ).bits.length ≤ L := bL (by omega)
 have hBl : B.bits.length ≤ L := bL (by omega)
 have hNl : N.bits.length ≤ L := bL (by omega)
 intro cnt
 induction cnt with
 | zero =>
  intro p P Sacc zs ls r T hcnt hp17 hpB hPeq hsz _ hzs_le hls_le hsum_eq hinv
    hTN hTB hTP hTPz hTPl hTS hTp hTZ hTLP hTF hTF2 hTL0 hTL1 hTL2 hTL3 hTL4 hTL5 hTL6 hTL7 hTL8 hTT
  have hgt : p > B := by omega
  have hpl : p.bits.length ≤ L := by
    have h1 : B + 17 < 2 ^ L := by
      have h1a : B + 12 ≤ (N + 1) * (B + 12) := Nat.le_mul_of_pos_left _ (by omega)
      have h1b : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .q4) (b := .q9) rfl rfl B p { r with a := ((1 : ℕ).bits.map some).head? } T hTB hTp hTT
  have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
  obtain ⟨r2, hr2⟩ := z1 .qo r1 T
  let T1 := update T .qo []
  have hpk : EB (z6 .qo) (r2, T1) 1 ({ r2 with a := none }, T1) := by
    simpa [T1] using ePk .qo (fun r x => { r with a := x }) r2 T1
  have hout : zo N B p P Sacc zs ls = (P, Sacc, zs, ls) := by unfold zo; simp [hgt]
  refine ⟨{ r2 with a := none }, T1,
    eM (z3 za (eS (eS hr1 (eIT hc hr2)) hpk) (z5 (by simp))) ?_,
    by simp [hout, T1, hTP], by simp [hout, T1, hTS], by simp [hout, T1, hTPz], by simp [hout, T1, hTPl],
    by simp [hout, T1, hTZ], by simp [hout, T1, hTLP],
    by simp [T1, hTF], by simp [T1],
    by simp [T1, hTL0], by simp [T1, hTL1], by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4],
    by simp [T1, hTL5], by simp [T1, hTL6], by simp [T1, hTL7], by simp [T1, hTL8],
    by simp [T1, hTp]; exact hpl,
    tU hTT rfl,
    fun w _ _ _ _ _ _ _ _ w9 _ _ _ _ _ _ _ _ _ => by simp [T1, w9]⟩
  simp only [hTF2, List.length_map, h1l] at hr2 ⊢
  have hB12_pos : 1 ≤ B + 12 := by omega
  have hlin : 1 + (13 * (B.bits.length + p.bits.length) + 12 + (1 + (3 * 1 + 2)) + 1) + 1 ≤ 2000 * (L + 1) ^ 2 := by
    nlinarith only [hBl, hpl, hL]
  nlinarith only [hlin, hB12_pos]
 | succ cnt ih =>
  intro p P Sacc zs ls r T hcnt hp17 hpB hPeq hsz _ hzs_le hls_le hsum_eq hinv
    hTN hTB hTP hTPz hTPl hTS hTp hTZ hTLP hTF hTF2 hTL0 hTL1 hTL2 hTL3 hTL4 hTL5 hTL6 hTL7 hTL8 hTT
  have hpl : p.bits.length ≤ L := by
    have h1 : B + 17 < 2 ^ L := by
      have h1a : B + 12 ≤ (N + 1) * (B + 12) := Nat.le_mul_of_pos_left _ (by omega)
      have h1b : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact bL (by omega)
  obtain ⟨r1, hr1, hcmp⟩ := j0 (a := .q4) (b := .q9) rfl rfl B p { r with a := ((1 : ℕ).bits.map some).head? } T hTB hTp hTT
  by_cases hgt : p > B
  · have hc : (r1.cmp == 0) = true := by simp [hcmp, z7]; omega
    obtain ⟨r2, hr2⟩ := z1 .qo r1 T
    let T1 := update T .qo []
    have hpk : EB (z6 .qo) (r2, T1) 1 ({ r2 with a := none }, T1) := by
      simpa [T1] using ePk .qo (fun r x => { r with a := x }) r2 T1
    have hout : zo N B p P Sacc zs ls = (P, Sacc, zs, ls) := by unfold zo; simp [hgt]
    refine ⟨{ r2 with a := none }, T1,
      eM (z3 za (eS (eS hr1 (eIT hc hr2)) hpk) (z5 (by simp))) ?_,
      by simp [hout, T1, hTP], by simp [hout, T1, hTS], by simp [hout, T1, hTPz], by simp [hout, T1, hTPl],
      by simp [hout, T1, hTZ], by simp [hout, T1, hTLP],
      by simp [T1, hTF], by simp [T1],
      by simp [T1, hTL0], by simp [T1, hTL1], by simp [T1, hTL2], by simp [T1, hTL3], by simp [T1, hTL4],
      by simp [T1, hTL5], by simp [T1, hTL6], by simp [T1, hTL7], by simp [T1, hTL8],
      by simp [T1, hTp]; exact hpl,
      tU hTT rfl,
      fun w _ _ _ _ _ _ _ _ w9 _ _ _ _ _ _ _ _ _ => by simp [T1, w9]⟩
    simp only [hTF2, List.length_map, h1l] at hr2 ⊢
    have hB12_pos : 1 ≤ B + 12 := by omega
    have hcnt_pos : 1 ≤ cnt + 1 + 1 := by omega
    have hmul_pos : 1 ≤ (cnt + 1 + 1) * (B + 12) := Nat.mul_pos hcnt_pos hB12_pos
    have hlin : 1 + (13 * (B.bits.length + p.bits.length) + 12 + (1 + (3 * 1 + 2)) + 1) + 1 ≤ 2000 * (L + 1) ^ 2 := by
      nlinarith only [hBl, hpl, hL]
    have hgrow : 2000 * (L + 1) ^ 2 ≤ 2000 * (cnt + 1 + 1) * (B + 12) * (L + 1) ^ 2 := by
      have h1 : 2000 * (L + 1) ^ 2 ≤ ((cnt + 1 + 1) * (B + 12)) * (2000 * (L + 1) ^ 2) :=
        Nat.le_mul_of_pos_left _ hmul_pos
      linarith only [h1]
    linarith only [hlin, hgrow]
  · have hle : p ≤ B := by omega
    have hc : (r1.cmp == 0) = false := by simp [hcmp, z7, show ¬ B < p by omega]; split_ifs <;> decide
    have hPz_pos : 1 ≤ zs.prod := List.prod_pos fun q hq => Nat.lt_of_lt_of_le (by decide) (hzs_le q hq).1
    have hPl_pos : 1 ≤ ls.prod := List.prod_pos fun q hq => Nat.lt_of_lt_of_le (by decide) (hls_le q hq).1
    have hP_pos : 1 ≤ P := by rw [hPeq]; exact Nat.mul_pos hPz_pos hPl_pos
    have hP_le : P ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right P (by omega)) hsz
    have hPz_le : zs.prod ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right _ hPl_pos) (hPeq ▸ hP_le)
    have hPl_le : ls.prod ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ hPz_pos) (hPeq ▸ hP_le)
    have hSacc_le : Sacc ≤ (B + 12) ^ 2 := by nlinarith only [hinv]
    have hPl_len : P.bits.length ≤ L := bL (by omega)
    have hPzl_len : zs.prod.bits.length ≤ L := bL (by omega)
    have hPll_len : ls.prod.bits.length ≤ L := bL (by omega)
    have hSl_len : Sacc.bits.length ≤ L := by
      have h1 : Sacc ≤ 3 + (B + 12) ^ 2 + (B + 12) := by omega
      have h2 : 3 + (B + 12) ^ 2 + (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      exact bL (by omega)
    have hPp_le : P * p ≤ N * B := Nat.mul_le_mul hP_le hle
    have hPpl_len : (P * p).bits.length ≤ L := by
      have h1 : N * B ≤ (N + 1) * (B + 12) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact bL (by omega)
    have h3sp_le : 3 + Sacc + p ≤ 3 + (B + 12) ^ 2 + (B + 12) := by omega
    have h3spl_len : (3 + Sacc + p).bits.length ≤ L := by
      have h1 : 3 + (B + 12) ^ 2 + (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      exact bL (by omega)
    have hprod_le : (P * p) * (3 + Sacc + p) ≤ N * B * (3 + (B + 12) ^ 2 + (B + 12)) :=
      Nat.mul_le_mul hPp_le h3sp_le
    have hprodl_len : ((P * p) * (3 + Sacc + p)).bits.length ≤ L := by
      have h1 : N * B * (3 + (B + 12) ^ 2 + (B + 12)) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      exact bL (by omega)
    have hinv_next : Sacc + p + (B + 12 - (p + 12)) * B ≤ (B + 12) ^ 2 := by
      have hsub : B + 12 - p = (B + 12 - (p + 12)) + 12 := by omega
      nlinarith only [hle, hinv, hsub]
    have hp_ip : p ^ 2 + 4 < 2 ^ L := by
      have hp2_le : p ^ 2 ≤ (B + 12) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 3 + (B + 12) ^ 2 + (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨r2, hr2⟩ := eb_isPrime p L (by nlinarith only [hp_ip, hp17]) hL r1 T hTp hTF hTL0 hTL1 hTL2 hTL3 hTL4 hTL5 hTT
    let T1 := update T .qn ((if zy p then 1 else 0 : ℕ).bits.map some)
    have hT1T : tempsEmpty T1 := tU hTT rfl
    by_cases hpr : zy p = true
    · have hT1F : T1 .qn = (1 : ℕ).bits.map some := by simp [T1, hpr]
      obtain ⟨a1, ha1⟩ := zq (a := .q5) (b := .q9) (dst := .kj) wn wn wn rfl rfl rfl P p []
        { r2 with a := ((1 : ℕ).bits.map some).head? } T1
        (by simp [T1, hTP]) (by simp [T1, hTp]) (by simp [T1, hTL5]) hT1T
      let A1 := update T1 .kj ((P * p).bits.map some)
      obtain ⟨a2, ha2⟩ := zb .kk 3 a1 A1
      let A2 := update A1 .kk ((3 : ℕ).bits.map some)
      obtain ⟨a3, ha3⟩ := ji (dst := .kk) (src := .q8) wn rfl rfl 3 Sacc a2 A2
        (by simp [A2]) (by simp [A2, A1, T1, hTS]) (tU (tU hT1T rfl) rfl)
      let A3 := update A2 .kk ((3 + Sacc).bits.map some)
      obtain ⟨a4, ha4⟩ := ji (dst := .kk) (src := .q9) wn rfl rfl (3 + Sacc) p a3 A3
        (by simp [A3]) (by simp [A3, A2, A1, T1, hTp]) (tU (tU (tU hT1T rfl) rfl) rfl)
      let A4 := update A3 .kk ((3 + Sacc + p).bits.map some)
      have hA4T : tempsEmpty A4 := tU (tU (tU (tU hT1T rfl) rfl) rfl) rfl
      obtain ⟨a5, ha5⟩ := zq (a := .kj) (b := .kk) (dst := .kl) wn wn wn rfl rfl rfl (P * p) (3 + Sacc + p) [] a4 A4
        (by simp [A4, A3, A2, A1]) (by simp [A4]) (by simp [A4, A3, A2, A1, T1, hTL7]) hA4T
      let A5 := update A4 .kl (((P * p) * (3 + Sacc + p)).bits.map some)
      have hA5T : tempsEmpty A5 := tU hA4T rfl
      obtain ⟨a6, ha6, hcmpN⟩ := j0 (a := .q3) (b := .kl) rfl rfl N ((P * p) * (3 + Sacc + p)) a5 A5
        (by simp [A5, A4, A3, A2, A1, T1, hTN]) (by simp [A5]) hA5T
      by_cases hfit : (P * p) * (3 + Sacc + p) ≤ N
      · have hcN : (a6.cmp == 0) = false := by simp [hcmpN, z7, show ¬ N < (P * p) * (3 + Sacc + p) by omega]; split_ifs <;> decide
        obtain ⟨b1, hb1⟩ := y1 (src := .kj) (dst := .q5) wn wn wn (P * p) (P.bits.map some) a6 A5
          (by simp [A5, A4, A3, A2, A1]) (by simp [A5, A4, A3, A2, A1, T1, hTP]) hA5T.2.2.2.2.2.2.2.2
        let B1 := update (update A5 .kj []) .q5 ((P * p).bits.map some)
        obtain ⟨b2, hb2⟩ := ji (dst := .q8) (src := .q9) wn rfl rfl Sacc p b1 B1
          (by simp [B1, A5, A4, A3, A2, A1, T1, hTS]) (by simp [B1, A5, A4, A3, A2, A1, T1, hTp])
          (tU (tU hA5T rfl) rfl)
        let B2 := update B1 .q8 ((Sacc + p).bits.map some)
        obtain ⟨b3, hb3⟩ := z1 .kk b2 B2
        obtain ⟨b4, hb4⟩ := z1 .kl b3 (update B2 .kk [])
        let B4 := update (update B2 .kk []) .kl []
        have hB4T : tempsEmpty B4 := tU (tU (tU (tU (tU hA5T rfl) rfl) rfl) rfl) rfl
        obtain ⟨b5, hb5⟩ := zx (a := .q3) (b := .q9) (q := .kk) (rm := .kl) wn wn wn wn wn
          rfl rfl rfl rfl N p (by omega) [] [] b4 B4
          (by simp [B4, B2, B1, A5, A4, A3, A2, A1, T1, hTN])
          (by simp [B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
          (by simp [B4]) (by simp [B4]) hB4T
        let B5 := update (update B4 .kk ((N / p).bits.map some)) .kl ((N % p).bits.map some)
        have hB5T : tempsEmpty B5 := tU (tU hB4T rfl) rfl
        have hdiv_step : ∃ (zs' ls' : List ℕ) (c1 : Reg) (C1 : zl),
            EB (xt .kl
              (seqs [je .q9 .qb, z9 .q7 .q9 .km, v4 .km .q7])
              (seqs [je .q9 .qa, z9 .q6 .q9 .km, v4 .km .q6]))
              (b5, B5) (250 * (L + 1) ^ 2) (c1, C1) ∧
            (zs', ls') = (if N % p = 0 then (p :: zs, ls) else (zs, p :: ls)) ∧
            C1 .q6 = zs'.prod.bits.map some ∧ C1 .q7 = ls'.prod.bits.map some ∧
            C1 .qa = zs'.flatMap (fun x => none :: x.bits.map some) ∧
            C1 .qb = ls'.flatMap (fun x => none :: x.bits.map some) ∧
            C1 .km = [] ∧ tempsEmpty C1 ∧
            ∀ w, w ≠ .q6 → w ≠ .q7 → w ≠ .qa → w ≠ .qb → w ≠ .km → C1 w = B5 w := by
          by_cases hmod : N % p = 0
          · have hB57 : B5 .kl = (0 : ℕ).bits.map some := by simp [B5, hmod]
            obtain ⟨d1, hd1⟩ := jv (src := .q9) (lst := .qa) wn rfl rfl p zs { b5 with a := none } B5
              (by simp [B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
              (by simp [B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTZ]) hB5T
            let D1 := update B5 .qa ((p :: zs).flatMap (fun x => none :: x.bits.map some))
            obtain ⟨d2, hd2⟩ := zq (a := .q6) (b := .q9) (dst := .km) wn wn wn rfl rfl rfl zs.prod p [] d1 D1
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPz])
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL8])
              (tU hB5T rfl)
            let D2 := update D1 .km ((zs.prod * p).bits.map some)
            obtain ⟨d3, hd3⟩ := y1 (src := .km) (dst := .q6) wn wn wn (zs.prod * p) (zs.prod.bits.map some) d2 D2
              (by simp [D2]) (by simp [D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPz])
              (tU (tU hB5T rfl) rfl).2.2.2.2.2.2.2.2
            let D3 := update (update D2 .km []) .q6 ((zs.prod * p).bits.map some)
            have hzpl : (zs.prod * p).bits.length ≤ L := by
              have h1 : zs.prod * p ≤ N * B := Nat.mul_le_mul hPz_le hle
              have h2 : N * B ≤ (N + 1) * (B + 12) := Nat.mul_le_mul (by omega) (by omega)
              have h3 : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
              exact bL (by omega)
            refine ⟨p :: zs, ls, d3, D3, eM (jw hB57 (eS hd1 (eS hd2 hd3))) (by simp only [List.length_nil, List.length_map]; nlinarith only [hpl, hPzl_len, hzpl, hL]),
              by simp [hmod], by simp [D3, mul_comm],
              by simp [D3, D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPl],
              by simp [D3, D2, D1],
              by simp [D3, D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTLP],
              by simp [D3],
              tU (tU (tU (tU hB5T rfl) rfl) rfl) rfl,
              fun w w1 w2 w3 w4 w5 => by simp [D3, D2, D1, w1, w3, w5]⟩
          · have hpos : 0 < N % p := by omega
            have hB57 : B5 .kl = (N % p).bits.map some := by simp [B5]
            obtain ⟨d1, hd1⟩ := jv (src := .q9) (lst := .qb) wn rfl rfl p ls { b5 with a := ((N % p).bits.map some).head? } B5
              (by simp [B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
              (by simp [B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTLP]) hB5T
            let D1 := update B5 .qb ((p :: ls).flatMap (fun x => none :: x.bits.map some))
            obtain ⟨d2, hd2⟩ := zq (a := .q7) (b := .q9) (dst := .km) wn wn wn rfl rfl rfl ls.prod p [] d1 D1
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPl])
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
              (by simp [D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL8])
              (tU hB5T rfl)
            let D2 := update D1 .km ((ls.prod * p).bits.map some)
            obtain ⟨d3, hd3⟩ := y1 (src := .km) (dst := .q7) wn wn wn (ls.prod * p) (ls.prod.bits.map some) d2 D2
              (by simp [D2]) (by simp [D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPl])
              (tU (tU hB5T rfl) rfl).2.2.2.2.2.2.2.2
            let D3 := update (update D2 .km []) .q7 ((ls.prod * p).bits.map some)
            have hlpl : (ls.prod * p).bits.length ≤ L := by
              have h1 : ls.prod * p ≤ N * B := Nat.mul_le_mul hPl_le hle
              have h2 : N * B ≤ (N + 1) * (B + 12) := Nat.mul_le_mul (by omega) (by omega)
              have h3 : (N + 1) * (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) := Nat.le_mul_of_pos_right _ (by omega)
              exact bL (by omega)
            refine ⟨zs, p :: ls, d3, D3, eM (jq hpos hB57 (eS hd1 (eS hd2 hd3))) (by simp only [List.length_nil, List.length_map]; nlinarith only [hpl, hPll_len, hlpl, hL]),
              by simp [hmod],
              by simp [D3, D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTPz],
              by simp [D3, mul_comm],
              by simp [D3, D2, D1, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTZ],
              by simp [D3, D2, D1],
              by simp [D3],
              tU (tU (tU (tU hB5T rfl) rfl) rfl) rfl,
              fun w w1 w2 w3 w4 w5 => by simp [D3, D2, D1, w2, w4, w5]⟩
        obtain ⟨zs', ls', c1, C1, hc1, hzls_eq, hC1Pz, hC1Pl, hC1Z, hC1LP, hC1L8, hC1T, hC1Fr⟩ := hdiv_step
        obtain ⟨c2, hc2⟩ := z1 .kk c1 C1
        obtain ⟨c3, hc3⟩ := z1 .kl c2 (update C1 .kk [])
        obtain ⟨c4, hc4⟩ := zb W.kj 12 c3 (update (update C1 .kk []) .kl [])
        let C4 := update (update (update C1 .kk []) .kl []) .kj ((12 : ℕ).bits.map some)
        obtain ⟨c5, hc5⟩ := yy (dst := .q9) (b := .kj) (tmp := .kv) wn wn wn p 12 c4 C4
          (by simp [C4, hC1Fr .q9 wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTp])
          (by simp [C4])
          (tU (tU (tU hC1T rfl) rfl) rfl).2.2.2.2.2.2.2.2
        let C5 := update (update C4 .kj []) .q9 ((p + 12).bits.map some)
        obtain ⟨c6, hc6⟩ := z1 .qn c5 C5
        let C6 := update C5 .qn []
        have hpk : EB (z6 .qo) (c6, C6) 1 ({ c6 with a := ((1 : ℕ).bits.map some).head? }, C6) := by
          simpa [C6, C5, C4, hC1Fr .qo wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTF2] using
            ePk .qo (fun r x => { r with a := x }) c6 C6
        have hPeq' : P * p = zs'.prod * ls'.prod := by
          by_cases hmd : N % p = 0 <;> simp [hmd] at hzls_eq <;> rcases hzls_eq with ⟨rfl, rfl⟩ <;> simp [hPeq] <;> ring
        have hsum' : zs'.sum + ls'.sum = Sacc + p := by
          by_cases hmd : N % p = 0 <;> simp [hmd] at hzls_eq <;> rcases hzls_eq with ⟨rfl, rfl⟩ <;> simp <;> omega
        have hzs' : ∀ q ∈ zs', 17 ≤ q ∧ q < p + 12 ∧ q ≤ B := by
          intro q hq
          by_cases hmd : N % p = 0
          · simp [hmd] at hzls_eq; rcases hzls_eq with ⟨rfl, _⟩
            rcases List.mem_cons.mp hq with rfl | hm
            · exact ⟨hp17, by omega, hle⟩
            · obtain ⟨h1, h2, h3⟩ := hzs_le q hm; exact ⟨h1, by omega, h3⟩
          · simp [hmd] at hzls_eq; rcases hzls_eq with ⟨rfl, _⟩
            obtain ⟨h1, h2, h3⟩ := hzs_le q hq; exact ⟨h1, by omega, h3⟩
        have hls' : ∀ q ∈ ls', 17 ≤ q ∧ q < p + 12 ∧ q ≤ B := by
          intro q hq
          by_cases hmd : N % p = 0
          · simp [hmd] at hzls_eq; rcases hzls_eq with ⟨_, rfl⟩
            obtain ⟨h1, h2, h3⟩ := hls_le q hq; exact ⟨h1, by omega, h3⟩
          · simp [hmd] at hzls_eq; rcases hzls_eq with ⟨_, rfl⟩
            rcases List.mem_cons.mp hq with rfl | hm
            · exact ⟨hp17, by omega, hle⟩
            · obtain ⟨h1, h2, h3⟩ := hls_le q hm; exact ⟨h1, by omega, h3⟩
        have hsz' : (P * p) * (3 + (Sacc + p)) ≤ N := by simpa [add_assoc] using hfit
        have hC6T : tempsEmpty C6 :=
          tU (tU (tU (tU (tU (tU hC1T rfl) rfl) rfl) rfl) rfl) rfl
        obtain ⟨r', T', hrest, hrp, hrs, hrpz, hrpl, hrz, hrlp, hrf, hrf2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hrplen, hte, hfr⟩ :=
          ih (p + 12) (P * p) (Sacc + p) zs' ls' c6 C6
            (by omega) (by omega) (by omega) hPeq' hsz' (by nlinarith only [hinv_next]) hzs' hls' hsum' hinv_next
            (by simp [C6, C5, C4, hC1Fr .q3 wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTN])
            (by simp [C6, C5, C4, hC1Fr .q4 wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTB])
            (by simp [C6, C5, C4, hC1Fr .q5 wn wn wn wn wn, B5, B4, B2, B1])
            (by simp [C6, C5, C4, hC1Pz]) (by simp [C6, C5, C4, hC1Pl])
            (by simp [C6, C5, C4, hC1Fr .q8 wn wn wn wn wn, B5, B4, B2])
            (by simp [C6, C5])
            (by simp [C6, C5, C4, hC1Z]) (by simp [C6, C5, C4, hC1LP])
            (by simp [C6])
            (by simp [C6, C5, C4, hC1Fr .qo wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTF2])
            (by simp [C6, C5, C4, hC1Fr .ke wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL0])
            (by simp [C6, C5, C4, hC1Fr .kf wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL1])
            (by simp [C6, C5, C4, hC1Fr .kg wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL2])
            (by simp [C6, C5, C4, hC1Fr .kh wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL3])
            (by simp [C6, C5, C4, hC1Fr .ki wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1, hTL4])
            (by simp [C6, C5]) (by simp [C6, C5, C4]) (by simp [C6, C5, C4]) (by simp [C6, C5, C4, hC1L8]) hC6T
        have hout : zo N B p P Sacc zs ls = zo N B (p + 12) (P * p) (Sacc + p) zs' ls' := by
          conv_lhs => unfold zo
          simp only [hgt, hpr, hfit, ite_true, ite_false]
          by_cases hmd : N % p = 0 <;> simp [hmd] at hzls_eq ⊢ <;> rcases hzls_eq with ⟨rfl, rfl⟩ <;> rfl
        have hdivl : (N / p).bits.length ≤ L := (z4 (Nat.div_le_self N p)).trans hNl
        have hmodl : (N % p).bits.length ≤ L := (z4 (Nat.mod_le N p)).trans hNl
        refine ⟨r', T',
          eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS (jq (by decide) hT1F (eS ha1 (eS ha2 (eS ha3 (eS ha4 (eS ha5 (eS ha6 (eIF hcN (eS hb1 (eS hb2 (eS hb3 (eS hb4 (eS hb5 (eS hc1 (eS hc2 (eS hc3 (eS hc4 hc5))))))))))))))))) hc6)))) hpk) hrest) ?_,
          by rw [hout]; exact hrp, by rw [hout]; exact hrs, by rw [hout]; exact hrpz, by rw [hout]; exact hrpl,
          by rw [hout]; exact hrz, by rw [hout]; exact hrlp,
          hrf, hrf2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hrplen, hte,
          fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 => by
            rw [hfr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18]
            simp [C6, C5, C4, hC1Fr w w2 w3 w6 w7 w18, B5, B4, B2, B1, A5, A4, A3, A2, A1, T1,
              w1, w4, w5, w8, w15, w16, w17]⟩
        have h3sl : (3 + Sacc).bits.length ≤ L := (z4 (by omega)).trans h3spl_len
        have ha2l : (A1 .kk).length = 0 := by simp [A1, T1, hTL6]
        have hb3l : (B2 .kk).length ≤ L := by simp [B2, B1, A5, A4, h3spl_len]
        have hb4l : (update B2 .kk [] .kl).length ≤ L := by simp [B2, B1, A5, hprodl_len]
        have hc2l : (C1 .kk).length ≤ L := by rw [hC1Fr .kk wn wn wn wn wn]; simp [B5, hdivl]
        have hc3l : (update C1 .kk [] .kl).length ≤ L := by simp [hC1Fr .kl wn wn wn wn wn, B5, hmodl]
        have hc4l : (update (update C1 .kk []) .kl [] .kj).length = 0 := by simp [hC1Fr .kj wn wn wn wn wn, B5, B4, B2, B1]
        have hc6l : (C5 .qn).length = 1 := by simp [C5, C4, hC1Fr .qn wn wn wn wn wn, B5, B4, B2, B1, A5, A4, A3, A2, A1, hT1F, h1l]
        have hstep : 700 * (p + 2) * (L + 1) ^ 2 ≤ 700 * (B + 12) * (L + 1) ^ 2 := by
          have : p + 2 ≤ B + 12 := by omega
          nlinarith only [this, Nat.zero_le ((L + 1) ^ 2)]
        have hL1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
        have hB1 : 1 ≤ B + 12 := by omega
        have hL2 : (L + 1) ^ 2 ≤ (B + 12) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ hB1
        have hq1 : (P.bits.length + 1) * (P.bits.length + p.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hPl_len, hpl, hL]
        have hq2 : ((P * p).bits.length + 1) * ((P * p).bits.length + (3 + Sacc + p).bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hPpl_len, h3spl_len, hL]
        have hq3 : (N.bits.length + 1) * (N.bits.length + p.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hNl, hpl, hL]
        have hcnt_step : (cnt + 1 + 1) * (B + 12) * (L + 1) ^ 2 = (cnt + 1) * (B + 12) * (L + 1) ^ 2 + (B + 12) * (L + 1) ^ 2 := by ring
        simp only [List.length_nil, List.length_map, h3l, h1l]
        linarith only [hBl, hpl, hPl_len, hPpl_len, hSl_len, h3sl, h3spl_len, hprodl_len, hNl, h12l,
          hdivl, hmodl, ha2l, hb3l, hb4l, hc2l, hc3l, hc4l, hc6l, hstep, hL1, hL2, hL, hq1, hq2, hq3, hcnt_step]
      ·
        have hcN : (a6.cmp == 0) = true := by simp [hcmpN, z7]; omega
        obtain ⟨b1, hb1⟩ := z1 .qo a6 A5
        let B1 := update A5 .qo []
        obtain ⟨b2, hb2⟩ := z1 .qn b1 B1
        let B2 := update B1 .qn []
        have hpk : EB (z6 .qo) (b2, B2) 1 ({ b2 with a := none }, B2) := by
          simpa [B2, B1] using ePk .qo (fun r x => { r with a := x }) b2 B2
        have hout : zo N B p P Sacc zs ls = (P, Sacc, zs, ls) := by
          unfold zo; simp [hgt, hpr, hfit]
        refine ⟨{ b2 with a := none }, B2,
          eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS (jq (by decide) hT1F (eS ha1 (eS ha2 (eS ha3 (eS ha4 (eS ha5 (eS ha6 (eIT hcN hb1)))))))) hb2)))) hpk) (z5 (by simp))) ?_,
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTP],
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTS],
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTPz],
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTPl],
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTZ],
          by simp [hout, B2, B1, A5, A4, A3, A2, A1, T1, hTLP],
          by simp [B2], by simp [B2, B1],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL0],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL1],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL2],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL3],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL4],
          by simp [B2, B1, A5, A4, A3, A2, A1]; exact hPpl_len,
          by simp [B2, B1, A5, A4]; exact h3spl_len,
          by simp [B2, B1, A5]; exact hprodl_len,
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTL8],
          by simp [B2, B1, A5, A4, A3, A2, A1, T1, hTp]; exact hpl,
          tU (tU hA5T rfl) rfl,
          fun w _ _ _ _ _ _ _ w8 w9 _ _ _ _ _ w15 w16 w17 _ => by
            simp [B2, B1, A5, A4, A3, A2, A1, T1, w8, w9, w15, w16, w17]⟩
        have h3sl : (3 + Sacc).bits.length ≤ L := (z4 (by omega)).trans h3spl_len
        have ha2l : (A1 .kk).length = 0 := by simp [A1, T1, hTL6]
        have hb1l : (A5 .qo).length = 1 := by simp [A5, A4, A3, A2, A1, T1, hTF2, h1l]
        have hb2l : (B1 .qn).length = 1 := by simp [B1, A5, A4, A3, A2, A1, hT1F, h1l]
        have hstep : 700 * (p + 2) * (L + 1) ^ 2 ≤ 700 * (B + 12) * (L + 1) ^ 2 := by
          have : p + 2 ≤ B + 12 := by omega
          nlinarith only [this, Nat.zero_le ((L + 1) ^ 2)]
        have hL1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
        have hB1 : 1 ≤ B + 12 := by omega
        have hL2 : (L + 1) ^ 2 ≤ (B + 12) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ hB1
        have hcnt1 : 1 ≤ cnt + 1 + 1 := by omega
        have htot : (B + 12) * (L + 1) ^ 2 ≤ (cnt + 1 + 1) * (B + 12) * (L + 1) ^ 2 := by
          nlinarith only [hcnt1, Nat.zero_le ((B + 12) * (L + 1) ^ 2)]
        have hq1 : (P.bits.length + 1) * (P.bits.length + p.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hPl_len, hpl, hL]
        have hq2 : ((P * p).bits.length + 1) * ((P * p).bits.length + (3 + Sacc + p).bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by nlinarith only [hPpl_len, h3spl_len, hL]
        simp only [List.length_nil, h3l]
        linarith only [hBl, hpl, hPl_len, hPpl_len, hSl_len, h3sl, h3spl_len, hprodl_len, hNl,
          ha2l, hb1l, hb2l, hstep, hL1, hL2, hL, htot, hq1, hq2]
    ·
      have hT1F : T1 .qn = (0 : ℕ).bits.map some := by simp [T1, hpr]
      obtain ⟨a1, ha1⟩ := zb .kj 12 { r2 with a := none } T1
      let A1 := update T1 .kj ((12 : ℕ).bits.map some)
      obtain ⟨a2, ha2⟩ := yy (dst := .q9) (b := .kj) (tmp := .kv) wn wn wn p 12 a1 A1
        (by simp [A1, T1, hTp]) (by simp [A1]) (tU hT1T rfl).2.2.2.2.2.2.2.2
      let A2 := update (update A1 .kj []) .q9 ((p + 12).bits.map some)
      obtain ⟨a3, ha3⟩ := z1 .qn a2 A2
      let A3 := update A2 .qn []
      have hpk : EB (z6 .qo) (a3, A3) 1 ({ a3 with a := ((1 : ℕ).bits.map some).head? }, A3) := by
        simpa [A3, A2, A1, T1, hTF2] using ePk .qo (fun r x => { r with a := x }) a3 A3
      have hA3T : tempsEmpty A3 := tU (tU (tU (tU hT1T rfl) rfl) rfl) rfl
      have hinv_np : Sacc + (B + 12 - (p + 12)) * B ≤ (B + 12) ^ 2 := by
        have hle_sub : (B + 12 - (p + 12)) * B ≤ (B + 12 - p) * B := Nat.mul_le_mul_right B (by omega)
        omega
      obtain ⟨r', T', hrest, hrp, hrs, hrpz, hrpl, hrz, hrlp, hrf, hrf2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hrplen, hte, hfr⟩ :=
        ih (p + 12) P Sacc zs ls a3 A3 (by omega) (by omega) (by omega) hPeq hsz (by nlinarith only [hinv_np])
          (fun q hq => let ⟨h1, h2, h3⟩ := hzs_le q hq; ⟨h1, by omega, h3⟩)
          (fun q hq => let ⟨h1, h2, h3⟩ := hls_le q hq; ⟨h1, by omega, h3⟩)
          hsum_eq hinv_np
          (by simp [A3, A2, A1, T1, hTN]) (by simp [A3, A2, A1, T1, hTB])
          (by simp [A3, A2, A1, T1, hTP]) (by simp [A3, A2, A1, T1, hTPz])
          (by simp [A3, A2, A1, T1, hTPl]) (by simp [A3, A2, A1, T1, hTS])
          (by simp [A3, A2]) (by simp [A3, A2, A1, T1, hTZ]) (by simp [A3, A2, A1, T1, hTLP])
          (by simp [A3]) (by simp [A3, A2, A1, T1, hTF2])
          (by simp [A3, A2, A1, T1, hTL0]) (by simp [A3, A2, A1, T1, hTL1])
          (by simp [A3, A2, A1, T1, hTL2]) (by simp [A3, A2, A1, T1, hTL3])
          (by simp [A3, A2, A1, T1, hTL4]) (by simp [A3, A2])
          (by simp [A3, A2, A1, T1, hTL6]) (by simp [A3, A2, A1, T1, hTL7])
          (by simp [A3, A2, A1, T1, hTL8]) hA3T
      have hout : zo N B p P Sacc zs ls = zo N B (p + 12) P Sacc zs ls := by
        conv_lhs => unfold zo
        simp [hgt, hpr]
      refine ⟨r', T',
        eM (z3 za (eS (eS hr1 (eIF hc (eS hr2 (eS (jw hT1F (eS ha1 ha2)) ha3)))) hpk) hrest) ?_,
        by rw [hout]; exact hrp, by rw [hout]; exact hrs, by rw [hout]; exact hrpz, by rw [hout]; exact hrpl,
        by rw [hout]; exact hrz, by rw [hout]; exact hrlp,
        hrf, hrf2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hrplen, hte,
        fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 => by
          rw [hfr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18]
          simp [A3, A2, A1, T1, w5, w8, w15]⟩
      have ha1l : (T1 .kj).length = 0 := by simp [T1, hTL5]
      have ha3l : (A2 .qn).length = 0 := by simp [A2, A1, hT1F]
      have hstep : 700 * (p + 2) * (L + 1) ^ 2 ≤ 700 * (B + 12) * (L + 1) ^ 2 := by
        have : p + 2 ≤ B + 12 := by omega
        nlinarith only [this, Nat.zero_le ((L + 1) ^ 2)]
      have hL1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
      have hB1 : 1 ≤ B + 12 := by omega
      have hL2 : (L + 1) ^ 2 ≤ (B + 12) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ hB1
      have hcnt_step : (cnt + 1 + 1) * (B + 12) * (L + 1) ^ 2 = (cnt + 1) * (B + 12) * (L + 1) ^ 2 + (B + 12) * (L + 1) ^ 2 := by ring
      linarith only [hBl, hpl, h12l, ha1l, ha3l, hstep, hL1, hL2, hL, hcnt_step]
lemma ww (N B L : ℕ) (hN3 : 3 ≤ N)
 (hL_bd : (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) + 16 < 2 ^ L) (hL : 2 ≤ L)
 (r : Reg) (S : zl)
  (hN : S .q3 = N.bits.map some) (hB : S .q4 = B.bits.map some)
  (hP : S .q5 = []) (hPz : S .q6 = []) (hPl : S .q7 = []) (hS : S .q8 = [])
  (hp : S .q9 = []) (hZ : S .qa = []) (hLP : S .qb = [])
  (hF : S .qn = []) (hF2 : S .qo = [])
  (hL0 : S .ke = []) (hL1 : S .kf = []) (hL2 : S .kg = []) (hL3 : S .kh = [])
  (hL4 : S .ki = []) (hL5 : S .kj = []) (hL6 : S .kk = []) (hL7 : S .kl = []) (hL8 : S .km = [])
  (hT : tempsEmpty S) :
  let res := jc N B 17 1 0 []
  let z := res.filter (fun q => decide (q ∣ N))
  let lPs := res.filter (fun q => !decide (q ∣ N))
  ∃ r' S', EB ya (r, S) (2500 * (B + 12) ^ 2 * (L + 1) ^ 2) (r', S') ∧
   S' .q5 = res.prod.bits.map some ∧ S' .q6 = z.prod.bits.map some ∧
   S' .q7 = lPs.prod.bits.map some ∧ S' .q8 = res.sum.bits.map some ∧
   S' .qa = z.flatMap (fun x => none :: x.bits.map some) ∧
   S' .qb = lPs.flatMap (fun x => none :: x.bits.map some) ∧
   S' .qn = [] ∧ S' .qo = [] ∧
   S' .ke = [] ∧ S' .kf = [] ∧ S' .kg = [] ∧ S' .kh = [] ∧
   S' .ki = [] ∧ S' .kj = [] ∧ S' .kk = [] ∧ S' .kl = [] ∧ S' .km = [] ∧ (S' .q9).length ≤ L ∧
   tempsEmpty S' ∧
   ∀ w, w ≠ .q5 → w ≠ .q6 → w ≠ .q7 → w ≠ .q8 → w ≠ .q9 → w ≠ .qa → w ≠ .qb →
    w ≠ .qn → w ≠ .qo →
    w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → w ≠ .kk → w ≠ .kl → w ≠ .km →
    S' w = S w := by
 intro res z lPs
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have h17l : (17 : ℕ).bits.length ≤ L := by
  have h1 : 17 ≤ 3 + (B + 12) ^ 2 + (B + 12) := by nlinarith only [Nat.zero_le B]
  have h2 : 3 + (B + 12) ^ 2 + (B + 12) ≤ (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) :=
   Nat.le_mul_of_pos_left _ (by positivity)
  exact bL (by omega)
 obtain ⟨s1, hs1⟩ := zb .q5 1 r S
 let S1 := update S .q5 ((1:ℕ).bits.map some)
 obtain ⟨s2, hs2⟩ := zb .q6 1 s1 S1
 let S2 := update S1 .q6 ((1:ℕ).bits.map some)
 obtain ⟨s3, hs3⟩ := zb .q7 1 s2 S2
 let S3 := update S2 .q7 ((1:ℕ).bits.map some)
 obtain ⟨s4, hs4⟩ := z1 .q8 s3 S3
 let S4 := update S3 .q8 []
 obtain ⟨s5, hs5⟩ := zb .q9 17 s4 S4
 let S5 := update S4 .q9 ((17:ℕ).bits.map some)
 obtain ⟨s6, hs6⟩ := z1 .qa s5 S5
 let S6 := update S5 .qa []
 obtain ⟨s7, hs7⟩ := z1 .qb s6 S6
 let S7 := update S6 .qb []
 obtain ⟨s8, hs8⟩ := zb .qo 1 s7 S7
 let S8 := update S7 .qo ((1:ℕ).bits.map some)
 have hS8T : tempsEmpty S8 :=
  tU (tU (tU (tU (tU (tU (tU (tU hT rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
 have hpk8 : EB (z6 .qo) (s8, S8) 1 ({ s8 with a := ((1 : ℕ).bits.map some).head? }, S8) := by
  simpa [S8] using ePk .qo (fun r x => { r with a := x }) s8 S8
 obtain ⟨q0, Q0, hlp, hrp, hrs, hrpz, hrpl, hrz, hrlp, hrf, hrf2, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hrplen, hte, hfr⟩ :=
  yi N B L hN3 hL_bd hL (B + 12 - 17) 17 1 0 [] [] s8 S8
   le_rfl (by omega) (by omega) rfl (by omega) (by nlinarith only [Nat.zero_le B]) (by simp) (by simp) rfl (by
    have hsub : B + 12 - 17 ≤ B + 12 := Nat.sub_le _ _
    nlinarith only [hsub, Nat.zero_le B])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hN]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hB])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1]) (by simp [S8, S7, S6, S5, S4, S3, S2]) (by simp [S8, S7, S6, S5, S4, S3])
   (by simp [S8, S7, S6, S5, S4]) (by simp [S8, S7, S6, S5]) (by simp [S8, S7, S6]) (by simp [S8, S7])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hF]) (by simp [S8])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL0]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL1])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL2]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL3])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL4]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL5])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL6]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL7])
   (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hL8])
   hS8T
 obtain ⟨k1, hk1⟩ := z1 .qn q0 Q0
 let Q1 := update Q0 .qn []
 obtain ⟨k2, hk2⟩ := z1 .qo k1 Q1
 let Q2 := update Q1 .qo []
 obtain ⟨k3, hk3⟩ := z1 .kj k2 Q2
 let Q3 := update Q2 .kj []
 obtain ⟨k4, hk4⟩ := z1 .kk k3 Q3
 let Q4 := update Q3 .kk []
 obtain ⟨k5, hk5⟩ := z1 .kl k4 Q4
 let Q5 := update Q4 .kl []
 obtain ⟨k6, hk6⟩ := z1 .km k5 Q5
 let Q6 := update Q5 .km []
 have heq := xn N B 17 1 0 [] rfl rfl
 simp only [List.filter_nil] at heq
 refine ⟨k6, Q6, eM (eS hs1 (eS hs2 (eS hs3 (eS hs4 (eS hs5 (eS hs6 (eS hs7 (eS hs8 (eS (eS hpk8 hlp) (eS hk1 (eS hk2 (eS hk3 (eS hk4 (eS hk5 hk6)))))))))))))) ?_,
  by dsimp only [res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrp, heq.1],
  by dsimp only [z, res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrpz, heq.2.2.1],
  by dsimp only [lPs, res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrpl, heq.2.2.2],
  by dsimp only [res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrs, heq.2.1],
  by dsimp only [z, res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrz, heq.2.2.1],
  by dsimp only [lPs, res]; simp [Q6, Q5, Q4, Q3, Q2, Q1, hrlp, heq.2.2.2],
  by simp [Q6, Q5, Q4, Q3, Q2, Q1], by simp [Q6, Q5, Q4, Q3, Q2],
  by simp [Q6, Q5, Q4, Q3, Q2, Q1, hl0], by simp [Q6, Q5, Q4, Q3, Q2, Q1, hl1],
  by simp [Q6, Q5, Q4, Q3, Q2, Q1, hl2], by simp [Q6, Q5, Q4, Q3, Q2, Q1, hl3],
  by simp [Q6, Q5, Q4, Q3, Q2, Q1, hl4],
  by simp [Q6, Q5, Q4, Q3], by simp [Q6, Q5, Q4], by simp [Q6, Q5], by simp [Q6],
  by simp [Q6, Q5, Q4, Q3, Q2, Q1]; exact hrplen,
  tU (tU (tU (tU (tU (tU hte rfl) rfl) rfl) rfl) rfl) rfl,
  fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 => by
   simp [Q6, Q5, Q4, Q3, Q2, Q1, w8, w9, w15, w16, w17, w18,
    hfr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18,
    S8, S7, S6, S5, S4, S3, S2, S1, w1, w2, w3, w4, w5, w6, w7, w9]⟩
 have hs1l : (S .q5).length = 0 := by simp [hP]
 have hs2l : (S1 .q6).length = 0 := by simp [S1, hPz]
 have hs3l : (S2 .q7).length = 0 := by simp [S2, S1, hPl]
 have hs4l : (S3 .q8).length = 0 := by simp [S3, S2, S1, hS]
 have hs5l : (S4 .q9).length = 0 := by simp [S4, S3, S2, S1, hp]
 have hs6l : (S5 .qa).length = 0 := by simp [S5, S4, S3, S2, S1, hZ]
 have hs7l : (S6 .qb).length = 0 := by simp [S6, S5, S4, S3, S2, S1, hLP]
 have hs8l : (S7 .qo).length = 0 := by simp [S7, S6, S5, S4, S3, S2, S1, hF2]
 have hk1l : (Q0 .qn).length = 0 := by simp [hrf]
 have hk2l : (Q1 .qo).length = 0 := by simp [Q1, hrf2]
 have hk3l : (Q2 .kj).length ≤ L := by simp [Q2, Q1, hl5]
 have hk4l : (Q3 .kk).length ≤ L := by simp [Q3, Q2, Q1, hl6]
 have hk5l : (Q4 .kl).length ≤ L := by simp [Q4, Q3, Q2, Q1, hl7]
 have hk6l : (Q5 .km).length = 0 := by simp [Q5, Q4, Q3, Q2, Q1, hl8]
 have hB12 : 1 ≤ B + 12 := by omega
 have hB12_2 : B + 12 - 17 + 1 ≤ B + 12 := by omega
 have hL1 : 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
 have hhlp_bd : 2000 * (B + 12 - 17 + 1) * (B + 12) * (L + 1) ^ 2 ≤ 2000 * (B + 12) ^ 2 * (L + 1) ^ 2 := by
  have : (B + 12 - 17 + 1) * (B + 12) ≤ (B + 12) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hB12_2
  nlinarith only [this, hL1]
 have hsmall : 100 * (L + 1) ≤ 500 * (B + 12) ^ 2 * (L + 1) ^ 2 := by
  have h1 : 1 ≤ (B + 12) ^ 2 := by nlinarith only [hB12]
  have h2 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
  nlinarith only [h1, h2]
 simp only [h1l]
 linarith only [hs1l, hs2l, hs3l, hs4l, hs5l, hs6l, hs7l, hs8l, hk1l, hk2l, hk3l, hk4l, hk5l, hk6l, h17l, hL, hhlp_bd, hsmall]
lemma wc (zs : List ℕ) (B L : ℕ)
  (hz : ∀ p ∈ zs, 17 ≤ p ∧ p ≤ B)
  (hL_bd : zs.sum + B + 5 < 2 ^ L) (hL : 2 ≤ L)
  (r : Reg) (S : zl)
  (hZ : S .qa = zs.flatMap (fun x => none :: x.bits.map some))
  (hO : S .qe = []) (hA : S .qf = []) (hEU : S .qj = []) (hEW : S .qk = [])
  (hBP : S .qq = []) (hBM : S .qr = []) (hBJ : S .qt = [])
  (hBN : S .qu = []) (hBNM1 : S .qv = []) (hBU : S .qw = []) (hBTJ : S .qx = [])
  (hBI : S .qy = []) (hBGI : S .qz = []) (hBGI1 : S .k0 = []) (hBX : S .ka = [])
  (hL0 : S .ke = []) (hL1 : S .kf = []) (hL5 : S .kj = []) (hL6 : S .kk = []) (hL7 : S .kl = [])
  (hF : S .qn = []) (hT : tempsEmpty S) :
  let res := (zs.map (fun p => (p, 0, p - 1))).foldl
   (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (0, [])
  ∃ (es : List (ℕ × ℕ)) (r' : Reg) (S' : zl),
   EB vs (r, S) (1500 * (zs.length + 1) * (B + 2) * (L + 1)) (r', S') ∧
   es.length = res.2.length ∧
   (∀ e, e ∈ es ↔ e ∈ res.2) ∧
   res.1 = (zs.map fun p => p - 1).sum ∧
   S' .qa = [] ∧ S' .qe = res.1.bits.map some ∧ S' .qf = res.1.bits.map some ∧
   S' .qj = (es.map Prod.fst).flatMap (fun x => none :: x.bits.map some) ∧
   S' .qk = (es.map Prod.snd).flatMap (fun x => none :: x.bits.map some) ∧
   S' .qq = [] ∧ S' .qr = [] ∧ S' .qt = [] ∧
   S' .qu = [] ∧ S' .qv = [] ∧ S' .qw = [] ∧ S' .qx = [] ∧
   S' .qy = [] ∧ S' .qz = [] ∧ S' .k0 = [] ∧ S' .ka = [] ∧
   S' .ke = [] ∧ S' .kf = [] ∧ S' .kj = [] ∧ S' .kk = [] ∧ S' .kl = [] ∧
   S' .qn = [] ∧ tempsEmpty S' ∧
   ∀ w, w ≠ .qa → w ≠ .qe → w ≠ .qf → w ≠ .qj → w ≠ .qk →
    w ≠ .qq → w ≠ .qr → w ≠ .qt →
    w ≠ .qu → w ≠ .qv → w ≠ .qw → w ≠ .qx →
    w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka →
    w ≠ .ke → w ≠ .kf → w ≠ .kj → w ≠ .kk → w ≠ .kl → w ≠ .qn → S' w = S w := by
 intro res
 have h1l : (1 : ℕ).bits.length = 1 := by decide
 have hloop : ∀ (rem : List ℕ) (o : ℕ) (es0 E0 : List (ℕ × ℕ)) (r : Reg) (T : zl),
   (∀ p ∈ rem, 17 ≤ p ∧ p ≤ B) →
   o + rem.sum + B + 5 < 2 ^ L →
   es0.length = E0.length → (∀ e, e ∈ es0 ↔ e ∈ E0) →
   T .qa = rem.flatMap (fun x => none :: x.bits.map some) →
   T .qe = o.bits.map some →
   T .qj = (es0.map Prod.fst).flatMap (fun x => none :: x.bits.map some) →
   T .qk = (es0.map Prod.snd).flatMap (fun x => none :: x.bits.map some) →
   T .qq = [] → T .qr = [] → T .qt = [] →
   T .qu = [] → T .qv = [] → T .qw = [] → T .qx = [] →
   T .qy = [] → T .qz = [] → T .k0 = [] → T .ka = [] →
   T .ke = [] → T .kf = [] → T .kj = [] → T .kk = [] → T .kl = [] →
   T .qn = [] → tempsEmpty T →
   let out := (rem.map (fun p => (p, 0, p - 1))).foldl
    (fun (o', E') (p, m, j) => (zj o' p m, zk o' p m j ++ E')) (o, E0)
   ∃ (es : List (ℕ × ℕ)) (r' : Reg) (T' : zl),
    EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
     vl .qa .qq, z0 .qr, zc .qq .qt, z8 .ke 1, xz .qt .ke .kv,
     v8, z0 .qq, z0 .qr, z0 .qt
    ]) (z6 .qa)))
    ({ r with a := (T .qa).head? }, T)
    (1400 * (rem.length + 1) * (B + 2) * (L + 1)) (r', T') ∧
    es.length = out.2.length ∧ (∀ e, e ∈ es ↔ e ∈ out.2) ∧
    out.1 = o + (rem.map fun p => p - 1).sum ∧
    T' .qa = [] ∧ T' .qe = out.1.bits.map some ∧
    T' .qj = (es.map Prod.fst).flatMap (fun x => none :: x.bits.map some) ∧
    T' .qk = (es.map Prod.snd).flatMap (fun x => none :: x.bits.map some) ∧
    T' .qq = [] ∧ T' .qr = [] ∧ T' .qt = [] ∧
    T' .qu = [] ∧ T' .qv = [] ∧ T' .qw = [] ∧ T' .qx = [] ∧
    T' .qy = [] ∧ T' .qz = [] ∧ T' .k0 = [] ∧ T' .ka = [] ∧
    T' .ke = [] ∧ T' .kf = [] ∧ T' .kj = [] ∧ T' .kk = [] ∧ T' .kl = [] ∧
    T' .qn = [] ∧ tempsEmpty T' ∧
    ∀ w, w ≠ .qa → w ≠ .qe → w ≠ .qj → w ≠ .qk →
     w ≠ .qq → w ≠ .qr → w ≠ .qt →
     w ≠ .qu → w ≠ .qv → w ≠ .qw → w ≠ .qx →
     w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka →
     w ≠ .ke → w ≠ .kf → w ≠ .kj → w ≠ .kk → w ≠ .kl → w ≠ .qn → T' w = T w := by
  intro rem
  induction rem with
  | nil =>
   intro o es0 E0 r T _ _ hlen hmem hTZ hTO hTEU hTEW hBP hBM hBJ hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX hL0 hL1 hL5 hL6 hL7 hF hTT
   exact ⟨es0, { r with a := (T .qa).head? }, T,
    eM (z5 (by simp [hTZ])) (Nat.succ_le_of_lt (by positivity)),
    hlen, hmem, by simp, by simpa using hTZ, hTO, hTEU, hTEW,
    hBP, hBM, hBJ, hBN, hBNM1, hBU, hBTJ, hBI, hBGI, hBGI1, hBX,
    hL0, hL1, hL5, hL6, hL7, hF, hTT, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons p ps ih =>
   intro o es0 E0 r T hrem hbd hlen hmem hTZ hTO hTEU hTEW hBP hBM hBJ hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX hL0 hL1 hL5 hL6 hL7 hF hTT
   have hp17 : 17 ≤ p := (hrem p (List.mem_cons_self ..)).1
   have hpB : p ≤ B := (hrem p (List.mem_cons_self ..)).2
   have hpl : p.bits.length ≤ L := bL (by omega)
   have hpm1l : (p - 1).bits.length ≤ L := bL (by omega)
   obtain ⟨r1, hr1⟩ := y4 (lst := .qa) (dst := .qq) wn rfl rfl p ps { r with a := (T .qa).head? } T hTZ hBP hTT
   let T1 := update (update T .qa (ps.flatMap (fun x => none :: x.bits.map some))) .qq (p.bits.map some)
   obtain ⟨r2, hr2⟩ := jj .qr r1 T1 (by simp [T1, hBM])
   obtain ⟨r3, hr3⟩ := zm (src := .qq) (dst := .qt) wn wn wn p [] r2 T1
    (by simp [T1]) (by simp [T1, hBJ]) (tU (tU hTT rfl) rfl).2.2.2.2.2.2.2.2
   let T2 := update T1 .qt (p.bits.map some)
   obtain ⟨r4, hr4⟩ := zb .ke 1 r3 T2
   let T3 := update T2 .ke ((1 : ℕ).bits.map some)
   obtain ⟨r5, hr5⟩ := v0 (dst := .qt) (b := .ke) (tmp := .kv) wn wn wn p 1 (by omega) r4 T3
    (by simp [T3, T2]) (by simp [T3]) (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl).2.2.2.2.2.2.2.2
   let T4 := update (update T3 .ke []) .qt ((p - 1).bits.map some)
   have hT4T : tempsEmpty T4 :=
    tU (tU (tU (tU (tU (tU hTT rfl) rfl) rfl) rfl) rfl) rfl
   obtain ⟨eb, r6, T6, hr6, heb_len, heb_mem, hT6O, hT6EU, hT6EW, hT6BN, hT6BNM1, hT6BU, hT6BTJ, hT6BI, hT6BGI, hT6BGI1, hT6BX, hT6L0, hT6L1, hT6L5, hT6L6, hT6L7, hT6F, hT6T, hT6Fr⟩ :=
    yh o p 0 (p - 1) L (es0.map Prod.fst) (es0.map Prod.snd)
     hp17 (by decide) (by simp; omega) (by simp only [List.sum_cons] at hbd; omega) hL r5 T4
     (by simp [T4, T3, T2, T1, hTO]) (by simp [T4, T3, T2, T1])
     (by simp [T4, T3, T2, T1, hBM]) (by simp [T4])
     (by simp [T4, T3, T2, T1, hTEU]) (by simp [T4, T3, T2, T1, hTEW])
     (by simp [T4, T3, T2, T1, hBN]) (by simp [T4, T3, T2, T1, hBNM1]) (by simp [T4, T3, T2, T1, hBU]) (by simp [T4, T3, T2, T1, hBTJ])
     (by simp [T4, T3, T2, T1, hBI]) (by simp [T4, T3, T2, T1, hBGI]) (by simp [T4, T3, T2, T1, hBGI1]) (by simp [T4, T3, T2, T1, hBX])
     (by simp [T4]) (by simp [T4, T3, T2, T1, hL1]) (by simp [T4, T3, T2, T1, hL5]) (by simp [T4, T3, T2, T1, hL6]) (by simp [T4, T3, T2, T1, hL7])
     (by simp [T4, T3, T2, T1, hF]) hT4T
   obtain ⟨c1, hc1⟩ := z1 .qq r6 T6
   obtain ⟨c2, hc2⟩ := jj .qr c1 (update T6 .qq [])
    (by simp [hT6Fr .qr wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T4, T3, T2, T1, hBM])
   obtain ⟨c3, hc3⟩ := z1 .qt c2 (update T6 .qq [])
   let T7 := update (update T6 .qq []) .qt []
   have hpk : EB (z6 .qa) (c3, T7) 1 ({ c3 with a := (T7 .qa).head? }, T7) := by
    simpa using ePk .qa (fun r x => { r with a := x }) c3 T7
   have ho' : zj o p 0 = o + (p - 1) := by simp [zj]; omega
   have hsum_bd : zj o p 0 + ps.sum + B + 5 < 2 ^ L := by rw [ho']; simp at hbd; omega
   obtain ⟨es, r', T', hrest, hes_len, hes_mem, hout1, hr'Z, hr'O, hr'EU, hr'EW, hr'BP, hr'BM, hr'BJ, hr'BN, hr'BNM1, hr'BU, hr'BTJ, hr'BI, hr'BGI, hr'BGI1, hr'BX, hr'L0, hr'L1, hr'L5, hr'L6, hr'L7, hr'F, hr'T, hr'Fr⟩ :=
    ih (zj o p 0) (eb ++ es0) (zk o p 0 (p - 1) ++ E0) c3 T7
     (fun q hq => hrem q (List.mem_cons_of_mem _ hq)) hsum_bd
     (by simp [heb_len, hlen]) (fun e => by simp [heb_mem e, hmem e])
     (by simp [T7, hT6Fr .qa wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T4, T3, T2, T1])
     (by simp [T7, hT6O])
     (by simp [T7, List.map_append, hT6EU]) (by simp [T7, List.map_append, hT6EW])
     (by simp [T7])
     (by simp [T7, hT6Fr .qr wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T4, T3, T2, T1, hBM])
     (by simp [T7])
     (by simp [T7, hT6BN]) (by simp [T7, hT6BNM1]) (by simp [T7, hT6BU]) (by simp [T7, hT6BTJ])
     (by simp [T7, hT6BI]) (by simp [T7, hT6BGI]) (by simp [T7, hT6BGI1]) (by simp [T7, hT6BX])
     (by simp [T7, hT6L0]) (by simp [T7, hT6L1]) (by simp [T7, hT6L5]) (by simp [T7, hT6L6]) (by simp [T7, hT6L7])
     (by simp [T7, hT6F]) (tU (tU hT6T rfl) rfl)
   have his : (T .qa).head?.isSome = true := by simp [hTZ]
   refine ⟨es, r', T',
    eM (z3 his (eS (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hc1 (eS hc2 hc3)))))))) hpk) hrest) ?_,
    by simpa using hes_len, by simpa using hes_mem,
    by simpa [ho', add_assoc] using hout1,
    hr'Z, by simpa using hr'O, hr'EU, hr'EW,
    hr'BP, hr'BM, hr'BJ, hr'BN, hr'BNM1, hr'BU, hr'BTJ, hr'BI, hr'BGI, hr'BGI1, hr'BX,
    hr'L0, hr'L1, hr'L5, hr'L6, hr'L7, hr'F, hr'T,
    fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 => by
     rw [hr'Fr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21]
     simp [T7, hT6Fr w w2 w3 w4 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21, T4, T3, T2, T1, w1, w5, w7, w16]⟩
   have hc1l : (T6 .qq).length = p.bits.length := by simp [hT6Fr .qq wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T4, T3, T2, T1]
   have hc3l : (update T6 .qq [] .qt).length = (p - 1).bits.length := by simp [hT6Fr .qt wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T4]
   have hr4l : (T2 .ke).length = 0 := by simp [T2, T1, hL0]
   have hB1 : 1 ≤ B + 2 := by omega
   have hBL : L + 1 ≤ (B + 2) * (L + 1) := Nat.le_mul_of_pos_left _ hB1
   have hstep : 1200 * (p + 2) * (L + 1) ≤ 1200 * (B + 2) * (L + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
   have hcnt_step : (ps.length + 1 + 1) * (B + 2) * (L + 1) = (ps.length + 1) * (B + 2) * (L + 1) + (B + 2) * (L + 1) := by ring
   simp only [List.length_nil, List.length_cons, h1l]
   linarith only [hpl, hpm1l, hc1l, hc3l, hr4l, hBL, hstep, hcnt_step, hL]
 obtain ⟨s1, hs1⟩ := jj .qe r S hO
 obtain ⟨s2, hs2⟩ := jj .qj s1 S hEU
 obtain ⟨s3, hs3⟩ := jj .qk s2 S hEW
 have hpk : EB (z6 .qa) (s3, S) 1 ({ s3 with a := (S .qa).head? }, S) := ePk .qa (fun r x => { r with a := x }) s3 S
 obtain ⟨es, q0, Q0, hlp, hes_len, hes_mem, hout1, hQ0Z, hQ0O, hQ0EU, hQ0EW, hQ0BP, hQ0BM, hQ0BJ, hQ0BN, hQ0BNM1, hQ0BU, hQ0BTJ, hQ0BI, hQ0BGI, hQ0BGI1, hQ0BX, hQ0L0, hQ0L1, hQ0L5, hQ0L6, hQ0L7, hQ0F, hQ0T, hQ0Fr⟩ :=
  hloop zs 0 [] [] s3 S hz (by omega) rfl (by simp) hZ (by simpa using hO) (by simp [hEU]) (by simp [hEW])
   hBP hBM hBJ hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX hL0 hL1 hL5 hL6 hL7 hF hT
 have hres1_lt : res.1 < 2 ^ L := by
  dsimp [res]; rw [hout1]
  have hle_sub : ∀ l : List ℕ, (l.map (· - 1)).sum ≤ l.sum := fun l => by
   induction l with
   | nil => simp
   | cons x xs ih => simp; omega
  have := hle_sub zs
  omega
 have hres1_len : res.1.bits.length ≤ L := bL hres1_lt
 obtain ⟨q1, hq1⟩ := zm (src := .qe) (dst := .qf) wn wn wn res.1 [] q0 Q0 hQ0O
  (by rw [hQ0Fr .qf wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; exact hA)
  hQ0T.2.2.2.2.2.2.2.2
 refine ⟨es, q1, update Q0 .qf (res.1.bits.map some),
  eM (eS hs1 (eS hs2 (eS hs3 (eS (eS hpk hlp) hq1)))) (by
   simp only [List.length_nil] at hq1 ⊢
   have h1 : 1 ≤ zs.length + 1 := by omega
   have h2 : 1 ≤ B + 2 := by omega
   have h3 : L + 1 ≤ (zs.length + 1) * (B + 2) * (L + 1) := by
    have : 1 ≤ (zs.length + 1) * (B + 2) := Nat.mul_pos h1 h2
    nlinarith only [this, hL]
   nlinarith only [hres1_len, h3, hL]),
  hes_len, hes_mem, by simpa using hout1,
  by simp [hQ0Z], by simpa [res] using hQ0O, by simp, by simp [hQ0EU], by simp [hQ0EW],
  by simp [hQ0BP], by simp [hQ0BM], by simp [hQ0BJ],
  by simp [hQ0BN], by simp [hQ0BNM1], by simp [hQ0BU], by simp [hQ0BTJ],
  by simp [hQ0BI], by simp [hQ0BGI], by simp [hQ0BGI1], by simp [hQ0BX],
  by simp [hQ0L0], by simp [hQ0L1], by simp [hQ0L5], by simp [hQ0L6], by simp [hQ0L7],
  by simp [hQ0F], tU hQ0T rfl,
  fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 => by
   simp [w3, hQ0Fr w w1 w2 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22]⟩
lemma vk (p remP tgt : ℕ) :
  let mj := xc p remP tgt
  mj.1 ≤ 2 ∧ (if mj.1 = 0 then 2 * mj.2 ≤ p else mj.2 ≤ p / 3) := by
 dsimp only [xc]
 match h0 : zz p remP tgt 1 with
 | some (m, j) =>
  obtain ⟨hm, _, hbd, _⟩ := vh le_rfl h0
  exact ⟨by simp [hm], by simp [hm, hbd]⟩
 | none =>
  match h1 : j7 p remP tgt 1 with
  | some (m, j) =>
   obtain ⟨hm, _, hbd, _⟩ := vg le_rfl h1
   exact ⟨by simp [hm], by simp [hm, hbd]⟩
  | none =>
   match h2 : jf p remP tgt 0 with
   | some (m, j) =>
    obtain ⟨hm, hbd, _⟩ := vf h2
    exact ⟨by simp [hm], by simp [hm, hbd]⟩
   | none => exact ⟨by decide, by simp⟩
lemma yx (lPs : List ℕ) (Pl N1 o0 B L : ℕ) (es0 E0 : List (ℕ × ℕ))
  (hlen0 : es0.length = E0.length) (hmem0 : ∀ e, e ∈ es0 ↔ e ∈ E0)
  (hl : ∀ p ∈ lPs, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ≤ B ∧ p ∣ Pl)
  (hPl_pos : 0 < Pl)
  (hL_bd : N1 + Pl * (lPs.sum + 5) + o0 + lPs.sum + B ^ 3 + 10 < 2 ^ L) (hL : 2 ≤ L)
  (r : Reg) (S : zl)
  (hLP : S .qb = lPs.flatMap (fun x => none :: x.bits.map some))
  (hPl : S .q7 = Pl.bits.map some) (hN1 : S .qc = N1.bits.map some)
  (hO : S .qe = o0.bits.map some) (hAcc : S .qd = [])
  (hEU : S .qj = (es0.map Prod.fst).flatMap (fun x => none :: x.bits.map some))
  (hEW : S .qk = (es0.map Prod.snd).flatMap (fun x => none :: x.bits.map some))
  (hBP : S .qq = []) (hBM : S .qr = []) (hBJ : S .qt = [])
  (hBQP : S .kb = []) (hBRem : S .kc = []) (hBTgt : S .kd = [])
  (hBN : S .qu = []) (hBNM1 : S .qv = []) (hBU : S .qw = []) (hBTJ : S .qx = [])
  (hBI : S .qy = []) (hBGI : S .qz = []) (hBGI1 : S .k0 = []) (hBX : S .ka = [])
  (hL0 : S .ke = []) (hL1 : S .kf = []) (hL2 : S .kg = []) (hL3 : S .kh = [])
  (hL4 : S .ki = []) (hL5 : S .kj = []) (hL6 : S .kk = []) (hL7 : S .kl = [])
  (hF : S .qn = []) (hF2 : S .qo = []) (hT : tempsEmpty S) :
  let l := zd lPs Pl N1
  let res := l.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o0, E0)
  ∃ (es : List (ℕ × ℕ)) (r' : Reg) (S' : zl),
   EB vi (r, S) (7000 * (lPs.length + 1) * (B + 2) * (L + 1) ^ 2) (r', S') ∧
   es.length = res.2.length ∧
   (∀ e, e ∈ es ↔ e ∈ res.2) ∧
   S' .qb = [] ∧ S' .qe = res.1.bits.map some ∧
   S' .qd = (x0 l Pl).bits.map some ∧
   S' .qj = (es.map Prod.fst).flatMap (fun x => none :: x.bits.map some) ∧
   S' .qk = (es.map Prod.snd).flatMap (fun x => none :: x.bits.map some) ∧
   S' .q7 = Pl.bits.map some ∧ S' .qc = N1.bits.map some ∧
   S' .qq = [] ∧ S' .qr = [] ∧ S' .qt = [] ∧ S' .kb = [] ∧ S' .kc = [] ∧ S' .kd = [] ∧
   S' .qu = [] ∧ S' .qv = [] ∧ S' .qw = [] ∧ S' .qx = [] ∧
   S' .qy = [] ∧ S' .qz = [] ∧ S' .k0 = [] ∧ S' .ka = [] ∧
   S' .ke = [] ∧ S' .kf = [] ∧ S' .kg = [] ∧ S' .kh = [] ∧ S' .ki = [] ∧
   S' .kj = [] ∧ S' .kk = [] ∧ S' .kl = [] ∧ S' .qn = [] ∧ S' .qo = [] ∧
   tempsEmpty S' ∧
   ∀ w, w ≠ .qb → w ≠ .qe → w ≠ .qd → w ≠ .qj → w ≠ .qk →
    w ≠ .qq → w ≠ .qr → w ≠ .qt → w ≠ .kb → w ≠ .kc → w ≠ .kd →
    w ≠ .qu → w ≠ .qv → w ≠ .qw → w ≠ .qx →
    w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka →
    w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → w ≠ .kk → w ≠ .kl →
    w ≠ .qn → w ≠ .qo → S' w = S w := by
 intro l res
 have hloop : ∀ (rem : List ℕ) (o a0 : ℕ) (es0 E0 : List (ℕ × ℕ)) (r : Reg) (T : zl),
   (∀ p ∈ rem, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ≤ B ∧ p ∣ Pl) →
   N1 + a0 + Pl * (rem.sum + 5) + o + rem.sum + B ^ 3 + 10 < 2 ^ L →
   es0.length = E0.length → (∀ e, e ∈ es0 ↔ e ∈ E0) →
   T .qb = rem.flatMap (fun x => none :: x.bits.map some) →
   T .q7 = Pl.bits.map some → T .qc = N1.bits.map some →
   T .qe = o.bits.map some → T .qd = a0.bits.map some →
   T .qj = (es0.map Prod.fst).flatMap (fun x => none :: x.bits.map some) →
   T .qk = (es0.map Prod.snd).flatMap (fun x => none :: x.bits.map some) →
   T .qq = [] → T .qr = [] → T .qt = [] → T .kb = [] → T .kc = [] → T .kd = [] →
   T .qu = [] → T .qv = [] → T .qw = [] → T .qx = [] →
   T .qy = [] → T .qz = [] → T .k0 = [] → T .ka = [] →
   T .ke = [] → T .kf = [] → T .kg = [] → T .kh = [] → T .ki = [] →
   T .kj = [] → T .kk = [] → T .kl = [] → T .qn = [] → T .qo = [] →
   tempsEmpty T →
   let lr := zd rem Pl N1
   let out := lr.foldl (fun (o', E') (p, m, j) => (zj o' p m, zk o' p m j ++ E')) (o, E0)
   ∃ (es : List (ℕ × ℕ)) (r' : Reg) (T' : zl),
    EB (.while (fun r : Reg => r.a.isSome) (.seq (seqs [
     vl .qb .qq,
     ze .q7 .qq .kb .ke,
     ze .kb .qq .ke .kc,
     z0 .ke,
     ze .qc .qq .ke .kd,
     z0 .ke,
     kx,
     pFVal,
     z9 .kb .ke .kf,
     zp .qd .kf,
     z0 .ke, z0 .kf,
     v8,
     z0 .qq, z0 .qr, z0 .qt, z0 .kb, z0 .kc, z0 .kd
    ]) (z6 .qb)))
    ({ r with a := (T .qb).head? }, T)
    (6800 * (rem.length + 1) * (B + 2) * (L + 1) ^ 2) (r', T') ∧
    es.length = out.2.length ∧ (∀ e, e ∈ es ↔ e ∈ out.2) ∧
    T' .qb = [] ∧ T' .qe = out.1.bits.map some ∧
    T' .qd = (lr.foldl (fun a (p, m, j) => a + (Pl / p) * fVal p m j) a0).bits.map some ∧
    T' .qj = (es.map Prod.fst).flatMap (fun x => none :: x.bits.map some) ∧
    T' .qk = (es.map Prod.snd).flatMap (fun x => none :: x.bits.map some) ∧
    T' .q7 = Pl.bits.map some ∧ T' .qc = N1.bits.map some ∧
    T' .qq = [] ∧ T' .qr = [] ∧ T' .qt = [] ∧ T' .kb = [] ∧ T' .kc = [] ∧ T' .kd = [] ∧
    T' .qu = [] ∧ T' .qv = [] ∧ T' .qw = [] ∧ T' .qx = [] ∧
    T' .qy = [] ∧ T' .qz = [] ∧ T' .k0 = [] ∧ T' .ka = [] ∧
    T' .ke = [] ∧ T' .kf = [] ∧ T' .kg = [] ∧ T' .kh = [] ∧ T' .ki = [] ∧
    T' .kj = [] ∧ T' .kk = [] ∧ T' .kl = [] ∧ T' .qn = [] ∧ T' .qo = [] ∧
    tempsEmpty T' ∧
    ∀ w, w ≠ .qb → w ≠ .qe → w ≠ .qd → w ≠ .qj → w ≠ .qk →
     w ≠ .qq → w ≠ .qr → w ≠ .qt → w ≠ .kb → w ≠ .kc → w ≠ .kd →
     w ≠ .qu → w ≠ .qv → w ≠ .qw → w ≠ .qx →
     w ≠ .qy → w ≠ .qz → w ≠ .k0 → w ≠ .ka →
     w ≠ .ke → w ≠ .kf → w ≠ .kg → w ≠ .kh → w ≠ .ki → w ≠ .kj → w ≠ .kk → w ≠ .kl →
     w ≠ .qn → w ≠ .qo → T' w = T w := by
  intro rem
  induction rem with
  | nil =>
   intro o a0 es0 E0 r T _ _ hlen hmem hTLP hTPl hTN1 hTO hTAcc hTEU hTEW
    hBP hBM hBJ hBQP hBRem hBTgt hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX
    hL0 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hF hF2 hTT
   exact ⟨es0, { r with a := (T .qb).head? }, T,
    eM (z5 (by simp [hTLP])) (Nat.succ_le_of_lt (by positivity)),
    hlen, hmem, by simpa using hTLP, hTO, by simpa [zd] using hTAcc, hTEU, hTEW,
    hTPl, hTN1, hBP, hBM, hBJ, hBQP, hBRem, hBTgt, hBN, hBNM1, hBU, hBTJ, hBI, hBGI, hBGI1, hBX,
    hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hF, hF2, hTT,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons p ps ih =>
   intro o a0 es0 E0 r T hrem hbd hlen hmem hTLP hTPl hTN1 hTO hTAcc hTEU hTEW
    hBP hBM hBJ hBQP hBRem hBTgt hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX
    hL0 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hF hF2 hTT
   obtain ⟨hp17, _, hp12, hpB, hpDvd⟩ := hrem p (List.mem_cons_self ..)
   have hp_pos : 0 < p := by omega
   let qP := Pl / p
   let remP := qP % p
   let tgt := N1 % p
   let mj := xc p remP tgt
   let fv := fVal p mj.1 mj.2
   obtain ⟨hm_le, hmj_bd⟩ := vk p remP tgt
   have hfv_le : fv ≤ p ^ 2 := yb hp12 hmj_bd
   have hqP_mul : qP * p = Pl := Nat.div_mul_cancel hpDvd
   have hterm_le : qP * fv ≤ Pl * p := by
    calc qP * fv ≤ qP * p ^ 2 := Nat.mul_le_mul_left qP hfv_le
    _ = (qP * p) * p := by ring
    _ = Pl * p := by rw [hqP_mul]
   have hmod_zero : Pl % p = 0 := Nat.mod_eq_zero_of_dvd hpDvd
   have hp3_le : p ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hpB 3
   have hp_le2 : p ≤ p ^ 2 := by nlinarith only [hp17]
   have hp2_le3 : p ^ 2 ≤ p ^ 3 := by nlinarith only [hp17, hp_le2]
   have hpl : p.bits.length ≤ L := bL (by omega)
   have hPll : Pl.bits.length ≤ L := bL (by have : Pl ≤ Pl * ((p :: ps).sum + 5) := Nat.le_mul_of_pos_right _ (by omega); omega)
   have hqPl : qP.bits.length ≤ L := (z4 (Nat.div_le_self Pl p)).trans hPll
   have hreml : remP.bits.length ≤ L := bL (by have := Nat.mod_lt qP hp_pos; omega)
   have hN1l : N1.bits.length ≤ L := bL (by omega)
   have htgtl : tgt.bits.length ≤ L := bL (by have := Nat.mod_lt N1 hp_pos; omega)
   have hqdivl : (qP / p).bits.length ≤ L := (z4 (Nat.div_le_self qP p)).trans hqPl
   have hN1divl : (N1 / p).bits.length ≤ L := (z4 (Nat.div_le_self N1 p)).trans hN1l
   have hfvl : fv.bits.length ≤ L := bL (by omega)
   have hterml : (qP * fv).bits.length ≤ L := bL (by
    have h1 : Pl * p ≤ Pl * ((p :: ps).sum + 5) := Nat.mul_le_mul_left Pl (by simp; omega)
    omega)
   have ha0l : a0.bits.length ≤ L := bL (by omega)
   have hmj2_le : mj.2 ≤ p := by dsimp only [mj] at hmj_bd ⊢; split_ifs at hmj_bd <;> omega
   have hmjl : mj.2.bits.length ≤ L := bL (by omega)
   have hml : mj.1.bits.length ≤ 2 := bL (show mj.1 < 2 ^ 2 by dsimp only [mj] at hm_le ⊢; omega)
   obtain ⟨r1, hr1⟩ := y4 (lst := .qb) (dst := .qq) wn rfl rfl p ps { r with a := (T .qb).head? } T hTLP hBP hTT
   let T1 := update (update T .qb (ps.flatMap (fun x => none :: x.bits.map some))) .qq (p.bits.map some)
   have hT1T : tempsEmpty T1 := tU (tU hTT rfl) rfl
   obtain ⟨r2, hr2⟩ := zx (a := .q7) (b := .qq) (q := .kb) (rm := .ke) wn wn wn wn wn
    rfl rfl rfl rfl Pl p hp_pos [] [] r1 T1
    (by simp [T1, hTPl]) (by simp [T1]) (by simp [T1, hBQP]) (by simp [T1, hL0]) hT1T
   let T2 := update (update T1 .kb (qP.bits.map some)) .ke []
   have hT2eq : update (update T1 .kb ((Pl / p).bits.map some)) .ke ((Pl % p).bits.map some) = T2 := by
    simp [T2, qP, hmod_zero]
   rw [hT2eq] at hr2
   have hT2T : tempsEmpty T2 := tU (tU hT1T rfl) rfl
   obtain ⟨r3, hr3⟩ := zx (a := .kb) (b := .qq) (q := .ke) (rm := .kc) wn wn wn wn wn
    rfl rfl rfl rfl qP p hp_pos [] [] r2 T2
    (by simp [T2]) (by simp [T2, T1]) (by simp [T2]) (by simp [T2, T1, hBRem]) hT2T
   let T3 := update (update T2 .ke ((qP / p).bits.map some)) .kc (remP.bits.map some)
   obtain ⟨r4, hr4⟩ := z1 .ke r3 T3
   let T4 := update T3 .ke []
   have hT4T : tempsEmpty T4 := tU (tU (tU hT2T rfl) rfl) rfl
   obtain ⟨r5, hr5⟩ := zx (a := .qc) (b := .qq) (q := .ke) (rm := .kd) wn wn wn wn wn
    rfl rfl rfl rfl N1 p hp_pos [] [] r4 T4
    (by simp [T4, T3, T2, T1, hTN1]) (by simp [T4, T3, T2, T1])
    (by simp [T4]) (by simp [T4, T3, T2, T1, hBTgt]) hT4T
   let T5 := update (update T4 .ke ((N1 / p).bits.map some)) .kd (tgt.bits.map some)
   obtain ⟨r6, hr6⟩ := z1 .ke r5 T5
   let T6 := update T5 .ke []
   have hT6T : tempsEmpty T6 := tU (tU (tU hT4T rfl) rfl) rfl
   obtain ⟨r7, T7, hr7, hT7M, hT7J, hT7F, hT7F2, hT7L0, hT7L1, hT7L2, hT7L3, hT7L4, hT7L5, hT7T, hT7Fr⟩ :=
    eb_findMJ2 p remP tgt L hp17 (Nat.mod_lt qP hp_pos) (Nat.mod_lt N1 hp_pos) (by omega) hL r6 T6
     (by simp [T6, T5, T4, T3, T2, T1])
     (by simp [T6, T5, T4, T3]) (by simp [T6, T5])
     (by simp [T6, T5, T4, T3, T2, T1, hBM]) (by simp [T6, T5, T4, T3, T2, T1, hBJ])
     (by simp [T6, T5, T4, T3, T2, T1, hF]) (by simp [T6, T5, T4, T3, T2, T1, hF2])
     (by simp [T6]) (by simp [T6, T5, T4, T3, T2, T1, hL1])
     (by simp [T6, T5, T4, T3, T2, T1, hL2]) (by simp [T6, T5, T4, T3, T2, T1, hL3])
     (by simp [T6, T5, T4, T3, T2, T1, hL4]) (by simp [T6, T5, T4, T3, T2, T1, hL5]) hT6T
   obtain ⟨r8, hr8⟩ := eb_fVal p mj.1 mj.2 L hm_le hmj_bd (by omega) (by omega) hL r7 T7
    (by rw [hT7Fr .qq wn wn wn wn wn wn wn wn wn wn]; simp [T6, T5, T4, T3, T2, T1])
    hT7M hT7J hT7L0 hT7L1 hT7L2 hT7L3 hT7L4 hT7T
   let T8 := update T7 .ke (fv.bits.map some)
   have hT8T : tempsEmpty T8 := tU hT7T rfl
   obtain ⟨r9, hr9⟩ := zq (a := .kb) (b := .ke) (dst := .kf) wn wn wn rfl rfl rfl qP fv [] r8 T8
    (by simp [T8, hT7Fr .kb wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2])
    (by simp [T8]) (by simp [T8, hT7L1]) hT8T
   let T9 := update T8 .kf ((qP * fv).bits.map some)
   obtain ⟨r10, hr10⟩ := ji (dst := .qd) (src := .kf) wn rfl rfl a0 (qP * fv) r9 T9
    (by simp [T9, T8, hT7Fr .qd wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTAcc])
    (by simp [T9]) (tU hT8T rfl)
   let T10 := update T9 .qd ((a0 + qP * fv).bits.map some)
   obtain ⟨r11, hr11⟩ := z1 .ke r10 T10
   obtain ⟨r12, hr12⟩ := z1 .kf r11 (update T10 .ke [])
   let T12 := update (update T10 .ke []) .kf []
   have hT12T : tempsEmpty T12 :=
    tU (tU (tU (tU hT8T rfl) rfl) rfl) rfl
   obtain ⟨eb, r13, T13, hr13, heb_len, heb_mem, hT13O, hT13EU, hT13EW, hT13BN, hT13BNM1, hT13BU, hT13BTJ, hT13BI, hT13BGI, hT13BGI1, hT13BX, hT13L0, hT13L1, hT13L5, hT13L6, hT13L7, hT13F, hT13T, hT13Fr⟩ :=
    yh o p mj.1 mj.2 L (es0.map Prod.fst) (es0.map Prod.snd)
     hp17 hm_le (by dsimp only [mj] at hmj_bd ⊢; split_ifs at hmj_bd ⊢ <;> omega) (by simp only [List.sum_cons] at hbd; omega) hL r12 T12
     (by simp [T12, T10, T9, T8, hT7Fr .qe wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTO])
     (by simp [T12, T10, T9, T8, hT7Fr .qq wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1])
     (by simp [T12, T10, T9, T8, hT7M, mj]) (by simp [T12, T10, T9, T8, hT7J, mj])
     (by simp [T12, T10, T9, T8, hT7Fr .qj wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTEU])
     (by simp [T12, T10, T9, T8, hT7Fr .qk wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTEW])
     (by simp [T12, T10, T9, T8, hT7Fr .qu wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBN])
     (by simp [T12, T10, T9, T8, hT7Fr .qv wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBNM1])
     (by simp [T12, T10, T9, T8, hT7Fr .qw wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBU])
     (by simp [T12, T10, T9, T8, hT7Fr .qx wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBTJ])
     (by simp [T12, T10, T9, T8, hT7Fr .qy wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBI])
     (by simp [T12, T10, T9, T8, hT7Fr .qz wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBGI])
     (by simp [T12, T10, T9, T8, hT7Fr .k0 wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBGI1])
     (by simp [T12, T10, T9, T8, hT7Fr .ka wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hBX])
     (by simp [T12]) (by simp [T12])
     (by simp [T12, T10, T9, T8, hT7L5])
     (by simp [T12, T10, T9, T8, hT7Fr .kk wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hL6])
     (by simp [T12, T10, T9, T8, hT7Fr .kl wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hL7])
     (by simp [T12, T10, T9, T8, hT7F]) hT12T
   obtain ⟨c1, hc1⟩ := z1 .qq r13 T13
   obtain ⟨c2, hc2⟩ := z1 W.qr c1 _
   obtain ⟨c3, hc3⟩ := z1 W.qt c2 _
   obtain ⟨c4, hc4⟩ := z1 W.kb c3 _
   obtain ⟨c5, hc5⟩ := z1 W.kc c4 _
   obtain ⟨c6, hc6⟩ := z1 W.kd c5 _
   let T14 := update (update (update (update (update (update T13 .qq []) .qr []) .qt []) .kb []) .kc []) .kd []
   have hpk : EB (z6 .qb) (c6, T14) 1 ({ c6 with a := (T14 .qb).head? }, T14) := by
    simpa using ePk .qb (fun r x => { r with a := x }) c6 T14
   have ho_le : zj o p mj.1 ≤ o + p := by dsimp [zj]; split_ifs <;> omega
   have hbd' : N1 + (a0 + qP * fv) + Pl * (ps.sum + 5) + zj o p mj.1 + ps.sum + B ^ 3 + 10 < 2 ^ L := by
    simp only [List.sum_cons] at hbd
    have : Pl * (p + ps.sum + 5) = Pl * p + Pl * (ps.sum + 5) := by ring
    omega
   obtain ⟨es, r', T', hrest, hes_len, hes_mem, hr'LP, hr'O, hr'Acc, hr'EU, hr'EW, hr'Pl, hr'N1,
    hr'BP, hr'BM, hr'BJ, hr'BQP, hr'BRem, hr'BTgt, hr'BN, hr'BNM1, hr'BU, hr'BTJ, hr'BI, hr'BGI, hr'BGI1, hr'BX,
    hr'L0, hr'L1, hr'L2, hr'L3, hr'L4, hr'L5, hr'L6, hr'L7, hr'F, hr'F2, hr'T, hr'Fr⟩ :=
    ih (zj o p mj.1) (a0 + qP * fv) (eb ++ es0) (zk o p mj.1 mj.2 ++ E0) c6 T14
     (fun q hq => hrem q (List.mem_cons_of_mem _ hq)) hbd'
     (by simp [heb_len, hlen]) (fun e => by simp [heb_mem e, hmem e])
     (by simp [T14, hT13Fr .qb wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .qb wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1])
     (by simp [T14, hT13Fr .q7 wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .q7 wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTPl])
     (by simp [T14, hT13Fr .qc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .qc wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hTN1])
     (by simp [T14, hT13O])
     (by simp [T14, hT13Fr .qd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10])
     (by simp [T14, List.map_append, hT13EU]) (by simp [T14, List.map_append, hT13EW])
     (by simp [T14]) (by simp [T14]) (by simp [T14]) (by simp [T14]) (by simp [T14]) (by simp [T14])
     (by simp [T14, hT13BN]) (by simp [T14, hT13BNM1]) (by simp [T14, hT13BU]) (by simp [T14, hT13BTJ])
     (by simp [T14, hT13BI]) (by simp [T14, hT13BGI]) (by simp [T14, hT13BGI1]) (by simp [T14, hT13BX])
     (by simp [T14, hT13L0]) (by simp [T14, hT13L1])
     (by simp [T14, hT13Fr .kg wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7L2])
     (by simp [T14, hT13Fr .kh wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7L3])
     (by simp [T14, hT13Fr .ki wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7L4])
     (by simp [T14, hT13L5]) (by simp [T14, hT13L6]) (by simp [T14, hT13L7])
     (by simp [T14, hT13F])
     (by simp [T14, hT13Fr .qo wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7F2])
     (tU (tU (tU (tU (tU (tU hT13T rfl) rfl) rfl) rfl) rfl) rfl)
   have his : (T .qb).head?.isSome = true := by simp [hTLP]
   refine ⟨es, r', T',
    eM (z3 his (eS (eS hr1 (eS hr2 (eS hr3 (eS hr4 (eS hr5 (eS hr6 (eS hr7 (eS hr8 (eS hr9 (eS hr10 (eS hr11 (eS hr12 (eS hr13 (eS hc1 (eS hc2 (eS hc3 (eS hc4 (eS hc5 hc6)))))))))))))))))) hpk) hrest) ?_,
    by simpa [zd, qP, remP, tgt, mj] using hes_len,
    by simpa [zd, qP, remP, tgt, mj] using hes_mem,
    hr'LP, by simpa [zd, qP, remP, tgt, mj] using hr'O,
    by simpa [zd, qP, remP, tgt, mj, fv] using hr'Acc,
    hr'EU, hr'EW, hr'Pl, hr'N1,
    hr'BP, hr'BM, hr'BJ, hr'BQP, hr'BRem, hr'BTgt, hr'BN, hr'BNM1, hr'BU, hr'BTJ, hr'BI, hr'BGI, hr'BGI1, hr'BX,
    hr'L0, hr'L1, hr'L2, hr'L3, hr'L4, hr'L5, hr'L6, hr'L7, hr'F, hr'F2, hr'T,
    fun w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 => by
     rw [hr'Fr w w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29]
     simp [T14, hT13Fr w w2 w4 w5 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w25 w26 w27 w28,
      T12, T10, T9, T8, hT7Fr w w7 w8 w28 w29 w20 w21 w22 w23 w24 w25,
      T6, T5, T4, T3, T2, T1, w1, w3, w6, w7, w8, w9, w10, w11, w20, w21]⟩
   have hr4l : (T3 .ke).length ≤ L := by simp [T3, hqdivl]
   have hr6l : (T5 .ke).length ≤ L := by simp [T5, hN1divl]
   have hr11l : (T10 .ke).length ≤ L := by simp [T10, T9, T8, hfvl]
   have hr12l : (update T10 .ke [] .kf).length ≤ L := by simp [T10, T9, hterml]
   have hc1l : (T13 .qq).length ≤ L := by simp [hT13Fr .qq wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .qq wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, T1, hpl]
   have hc2l : (update T13 .qq [] .qr).length ≤ 2 := by simp [hT13Fr .qr wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7M]; exact hml
   have hc3l : (update (update T13 .qq []) .qr [] .qt).length ≤ L := by simp [hT13Fr .qt wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7J]; exact hmjl
   have hc4l : (update (update (update T13 .qq []) .qr []) .qt [] .kb).length ≤ L := by simp [hT13Fr .kb wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .kb wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, T2, hqPl]
   have hc5l : (update (update (update (update T13 .qq []) .qr []) .qt []) .kb [] .kc).length ≤ L := by simp [hT13Fr .kc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .kc wn wn wn wn wn wn wn wn wn wn, T6, T5, T4, T3, hreml]
   have hc6l : (update (update (update (update (update T13 .qq []) .qr []) .qt []) .kb []) .kc [] .kd).length ≤ L := by simp [hT13Fr .kd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, T12, T10, T9, T8, hT7Fr .kd wn wn wn wn wn wn wn wn wn wn, T6, T5, htgtl]
   have hL1 : L + 1 ≤ (L + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
   have hB1 : 1 ≤ B + 2 := by omega
   have hBL : (L + 1) ^ 2 ≤ (B + 2) * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ hB1
   have hstep1 : 2500 * (p + 2) * (L + 1) ^ 2 ≤ 2500 * (B + 2) * (L + 1) ^ 2 := by
    have : p + 2 ≤ B + 2 := by omega
    nlinarith only [this, Nat.zero_le ((L + 1) ^ 2)]
   have hstep2 : 1200 * (p + 2) * (L + 1) ≤ 1200 * (B + 2) * (L + 1) ^ 2 := by
    have h1 : p + 2 ≤ B + 2 := by omega
    have h2 : (p + 2) * (L + 1) ≤ (B + 2) * (L + 1) ^ 2 := Nat.mul_le_mul h1 hL1
    nlinarith only [h2]
   have hq1 : 100 * (Pl.bits.length + 1) * (Pl.bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hPll, hpl, hL]
   have hq2 : 100 * (qP.bits.length + 1) * (qP.bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hqPl, hpl, hL]
   have hq3 : 100 * (N1.bits.length + 1) * (N1.bits.length + p.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hN1l, hpl, hL]
   have hq4 : 100 * (qP.bits.length + 1) * (qP.bits.length + fv.bits.length + 1) ≤ 200 * (L + 1) ^ 2 := by nlinarith only [hqPl, hfvl, hL]
   have hcnt_step : (ps.length + 1 + 1) * (B + 2) * (L + 1) ^ 2 = (ps.length + 1) * (B + 2) * (L + 1) ^ 2 + (B + 2) * (L + 1) ^ 2 := by ring
   simp only [List.length_nil, List.length_cons]
   linarith only [hpl, hPll, hqPl, hN1l, hfvl, hterml, ha0l, hr4l, hr6l, hr11l, hr12l,
    hc1l, hc2l, hc3l, hc4l, hc5l, hc6l, hL1, hBL, hstep1, hstep2, hL, hq1, hq2, hq3, hq4, hcnt_step]
 obtain ⟨s1, hs1⟩ := jj .qd r S hAcc
 have hpk : EB (z6 .qb) (s1, S) 1 ({ s1 with a := (S .qb).head? }, S) := ePk .qb (fun r x => { r with a := x }) s1 S
 obtain ⟨es, r', S', hlp, hes_len, hes_mem, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
  hloop lPs o0 0 es0 E0 s1 S hl (by omega) hlen0 hmem0 hLP hPl hN1 hO (by simpa using hAcc) hEU hEW
   hBP hBM hBJ hBQP hBRem hBTgt hBN hBNM1 hBU hBTJ hBI hBGI hBGI1 hBX
   hL0 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hF hF2 hT
 exact ⟨es, r', S', eM (eS hs1 (eS hpk hlp)) (by
  have h1 : 1 ≤ (lPs.length + 1) * (B + 2) := Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  nlinarith only [h1, h2]),
  hes_len, hes_mem, h1, h2, by simpa [x0] using h3, h4, h5, h6, h7,
  h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
end OMA.TM2Build
namespace OMA.P_mo_415994_R1_H2_R1_H2
open OMA.R_mo_415994_R1_H2_R1 OMA.TM2Build
private lemma vr (n : ℕ) : n + 1 ≤ 2 ^ n := by
 induction n with
 | zero => decide
 | succ m ih =>
  have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega
private lemma wo {v₁ v₂ : ℕ} {e₁ e₂ : List (ℕ × ℕ)}
  (hv : v₁ = v₂) (he : ∀ x, x ∈ e₁ ↔ x ∈ e₂) :
  List.replicate v₁ true ++ [false] ++
   (List.ofFn fun i : Fin v₁ => List.ofFn fun j : Fin v₁ =>
    i != j && (e₁.contains (i.val, j.val) || e₁.contains (j.val, i.val))).flatten =
  List.replicate v₂ true ++ [false] ++
   (List.ofFn fun i : Fin v₂ => List.ofFn fun j : Fin v₂ =>
    i != j && (e₂.contains (i.val, j.val) || e₂.contains (j.val, i.val))).flatten := by
 subst hv
 congr 1; congr 1
 apply congrArg List.ofFn; funext i
 apply congrArg List.ofFn; funext j
 simp only [vo he]
private lemma mem_eF_iff (pth esL E2 : List (ℕ × ℕ)) (a v1 : ℕ)
  (hmem : ∀ e, e ∈ esL ↔ e ∈ E2) :
  ∀ x, x ∈ List.zip ((pth.reverse.map Prod.fst) ++ a :: esL.map Prod.fst)
    ((pth.reverse.map Prod.snd) ++ v1 :: esL.map Prod.snd) ↔
   x ∈ ((a, v1) :: (pth ++ E2)) := by
 intro x
 have hz : ∀ l : List (ℕ × ℕ), List.zip (l.map Prod.fst) (l.map Prod.snd) = l := fun l => by
  induction l with | nil => simp | cons q qs ih => simp [ih]
 rw [List.zip_append (by simp), List.zip_cons_cons, hz, hz]
 simp only [List.mem_append, List.mem_cons, List.mem_reverse, hmem]
 tauto
private lemma fold_o_le (B : ℕ) : ∀ (bs : List (ℕ × ℕ × ℕ)) (o0 : ℕ) (E0 : List (ℕ × ℕ)),
  (∀ x ∈ bs, 3 ≤ x.1 ∧ x.1 ≤ B) →
  (bs.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o0, E0)).1 ≤
   o0 + (bs.map Prod.fst).sum := by
 intro bs; induction bs with
 | nil => intro o0 E0 _; simp
 | cons x xs ih =>
  intro o0 E0 hxs
  obtain ⟨p, m, j⟩ := x
  have hp3 := (hxs (p, m, j) (List.mem_cons_self ..)).1
  have hbn : zj o0 p m ≤ o0 + p := by dsimp [zj]; split_ifs <;> omega
  have hih := ih (zj o0 p m) (zk o0 p m j ++ E0) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hih ⊢; omega
private lemma fold_v_lt : ∀ (bs : List (ℕ × ℕ × ℕ)) (o0 : ℕ) (E0 : List (ℕ × ℕ)),
  (∀ x ∈ E0, x.1 < o0 + 1 ∧ x.2 < o0 + 1) →
  (∀ x ∈ bs, 17 ≤ x.1 ∧ x.2.1 ≤ 2 ∧ x.2.2 < (if x.2.1 = 0 then x.1 else x.1 / 3 + 2)) →
  let rf := bs.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o0, E0)
  ∀ x ∈ rf.2, x.1 < rf.1 + 1 ∧ x.2 < rf.1 + 1 := by
 intro bs; induction bs with
 | nil => intro o0 E0 h0 _; exact h0
 | cons x xs ih =>
  intro o0 E0 h0 hbs
  obtain ⟨p, m, j⟩ := x
  obtain ⟨hp17, hm2, hbd⟩ := hbs (p, m, j) (List.mem_cons_self ..)
  let n := if m = 0 then p else p / 3 + 2
  have hn_ge : 7 ≤ n := by dsimp [n]; split_ifs <;> omega
  have hbn : zj o0 p m = o0 + n - 1 := rfl
  have hbe_lt : ∀ y ∈ zk o0 p m j, y.1 < zj o0 p m + 1 ∧ y.2 < zj o0 p m + 1 := by
    intro y hy
    have hg_lt : ∀ i, i < n → o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1)
        (zg 0 (if m = 2 then n - 1 else 0) i) < o0 + n := by
      intro i hi
      have hu : (if m = 2 then n - 1 else 0) < n := by split_ifs <;> omega
      have hj : j < n := by dsimp [n]; split_ifs at hbd ⊢ <;> omega
      have h1 : zg 0 (if m = 2 then n - 1 else 0) j < n := by unfold zg; split_ifs <;> omega
      have h2 : zg 0 (if m = 2 then n - 1 else 0) i < n := by unfold zg; split_ifs <;> omega
      have h3 : zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) i) < n := by
        unfold zg; split_ifs <;> omega
      omega
    dsimp only [zk] at hy
    change y ∈ (if m = 0 then
        (List.range n).map (fun i => (o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) i),
          o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) ((i + 1) % n))))
      else
        (o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) 0),
         o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) (n - 2))) ::
        (List.range n).map (fun i => (o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) i),
          o0 + zg (zg 0 (if m = 2 then n - 1 else 0) j) (n - 1) (zg 0 (if m = 2 then n - 1 else 0) ((i + 1) % n))))) at hy
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ite_true] at hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      rw [List.mem_range] at hi
      exact ⟨by have := hg_lt i hi; omega, by have := hg_lt ((i + 1) % n) (Nat.mod_lt _ (by omega)); omega⟩
    · simp only [hm0, ite_false] at hy
      rcases List.mem_cons.mp hy with rfl | hcyc
      · exact ⟨by have := hg_lt 0 (by omega); omega, by have := hg_lt (n - 2) (by omega); omega⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcyc
        rw [List.mem_range] at hi
        exact ⟨by have := hg_lt i hi; omega, by have := hg_lt ((i + 1) % n) (Nat.mod_lt _ (by omega)); omega⟩
  apply ih (zj o0 p m) (zk o0 p m j ++ E0)
  · intro y hy; rcases List.mem_append.mp hy with h1 | h2
    · exact hbe_lt y h1
    · obtain ⟨a1, a2⟩ := h0 y h2; omega
  · exact fun y hy => hbs y (List.mem_cons_of_mem _ hy)
private lemma fold_len_bd (B : ℕ) : ∀ (bs : List (ℕ × ℕ × ℕ)) (o0 : ℕ) (E0 : List (ℕ × ℕ)),
  (∀ x ∈ bs, 3 ≤ x.1 ∧ x.1 ≤ B) →
  (bs.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (o0, E0)).2.length ≤
   E0.length + bs.length * (B + 1) := by
 intro bs; induction bs with
 | nil => intro o0 E0 _; simp
 | cons x xs ih =>
  intro o0 E0 hxs
  obtain ⟨p, m, j⟩ := x
  obtain ⟨hp3, hpB⟩ := hxs (p, m, j) (List.mem_cons_self ..)
  have hbe_len : (zk o0 p m j).length ≤ B + 1 := by
   simp only [zk]; split_ifs <;> simp <;> omega
  have hih := ih (zj o0 p m) (zk o0 p m j ++ E0) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  simp only [List.foldl_cons, List.length_cons, List.length_append] at hih ⊢
  have hdist : (xs.length + 1) * (B + 1) = xs.length * (B + 1) + (B + 1) := by ring
  linarith only [hbe_len, hih, hdist]
private lemma y2 (L : ℕ) : ∀ (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ L) →
  (xs.flatMap (fun x => none :: x.bits.map some)).length ≤ xs.length * (L + 1) := by
 intro xs; induction xs with
 | nil => intro _; simp
 | cons x xs' ih =>
  intro hx
  have hxl := bL (hx x (List.mem_cons_self ..))
  have hih := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map]
  have hdist : (xs'.length + 1) * (L + 1) = xs'.length * (L + 1) + (L + 1) := by ring
  linarith only [hxl, hih, hdist]
private lemma ye (C d b N : ℕ)
  (hprime : ∀ b : ℕ, 2 ≤ b →
    2 ^ b ≤ ∏ p ∈ (Finset.range (C * (b + 1) ^ d + 1)).filter
      (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5), p)
  (hN_lt : N < 2 ^ b) (hN_ge : 3 ≤ N) (hb2 : 2 ≤ b)
  (r4 : Reg) :
  let B := C * (b + 1) ^ d
  let L := b + 8 * B + 40
  let S1 : zl := update (update (fun _ => []) .q3 (N.bits.map some)) .qp (b.bits.map some)
  let s := jc N B 17 1 0 []
  let z := s.filter (fun p => decide (p ∣ N))
  let lPs := s.filter (fun p => !decide (p ∣ N))
  let N1 := N / z.prod
  let Pl := lPs.prod
  let l := zd lPs Pl N1
  let acc := x0 l Pl
  let k := (N1 - acc) / Pl
  let resL := (z.map (fun p => (p, 0, p - 1)) ++ l).foldl
    (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (0, [])
  let a := (z.map fun p => p - 1).sum
  let v := resL.1 + k
  let pth := (List.range (k - 1)).map fun i => (resL.1 + i, resL.1 + i + 1)
  ∃ (esL : List (ℕ × ℕ)) (u7 : Reg) (U7 : zl),
    let usF := (pth.reverse.map Prod.fst) ++ a :: esL.map Prod.fst
    let wsF := (pth.reverse.map Prod.snd) ++ (v - 1) :: esL.map Prod.snd
    EB (seqs [yl C d, ya, ze .q3 .q6 .qc .ke, z0 .ke,
        vs, vi, ky])
      (r4, S1) (1200000000 * (C + 2) ^ 10 * (b + 1) ^ (10 * d + 20)) (u7, U7) ∧
    esL.length = resL.2.length ∧ (∀ e, e ∈ esL ↔ e ∈ resL.2) ∧
    3 ≤ k ∧ v + 2 < 2 ^ L ∧ v ≤ 9 * (B + 1) ^ 3 ∧ esL.length ≤ 2 * (B + 1) ^ 2 ∧
    k ≤ 8 * (B + 1) ^ 3 ∧ (∀ u ∈ usF, u < 2 ^ L) ∧ (∀ w ∈ wsF, w < 2 ^ L) ∧
    U7 .qi = v.bits.map some ∧
    U7 .qj = usF.flatMap (fun x => none :: x.bits.map some) ∧
    U7 .qk = wsF.flatMap (fun x => none :: x.bits.map some) ∧
    U7 .ql = [] ∧ U7 .qm = [] ∧ U7 .qy = [] ∧ U7 .qt = [] ∧
    U7 .qn = [] ∧ U7 .ke = [] ∧ U7 .kf = [] ∧ tempsEmpty U7 ∧
    (∀ w : W, (U7 w).length ≤ (usF.length + 1) * (L + 1)) := by
 intro B L S1 s z lPs N1 Pl l acc k resL a v pth
 let deg : ℕ := 10 * d + 20
 have hB_pow : B + 1 ≤ 2 ^ B := vr B
 have hL_ge : 2 ≤ L := by omega
 have hL_poly : L + 1 ≤ (8 * C + 42) * (b + 1) ^ (d + 1) := by
  have h1d1 : 1 ≤ (b + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hd_le : (b + 1) ^ d ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbd : b ≤ (b + 1) ^ (d + 1) := by
    calc b ≤ b + 1 := by omega
      _ = (b + 1) ^ 1 := by ring
      _ ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hCB : C * (b + 1) ^ d ≤ C * (b + 1) ^ (d + 1) := Nat.mul_le_mul_left C hd_le
  dsimp [L, B]; linarith only [hCB, hbd, h1d1]
 have hS1T : tempsEmpty S1 :=
  tU (tU ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) rfl
 have hNl : N.bits.length ≤ L := bL (lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) (by omega)))
 have hbl : b.bits.length ≤ L := bL (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))
 have hsel := vv C d N b (hprime b hb2) hN_lt hN_ge
 dsimp only at hsel
 obtain ⟨hs_p, hs_nd, hs_sz, hs_ub⟩ := hsel
 have hs_eq : s = (xh C d N b).reverse := by simp [s, xh, B]
 have hs_pr : ∀ p ∈ s, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 := fun p hp => by
  have := hs_p p (by rw [hs_eq] at hp; exact List.mem_reverse.mp hp); exact ⟨this.1, this.2.1, this.2.2.1⟩
 have hs_leB : ∀ p ∈ s, p ≤ B := fun p hp => (hs_p p (by rw [hs_eq] at hp; exact List.mem_reverse.mp hp)).2.2.2
 have hs_nd' : s.Nodup := by rw [hs_eq]; exact List.nodup_reverse.mpr hs_nd
 have hs_sz' : s.prod * (3 + s.sum) ≤ N := by rw [hs_eq, List.prod_reverse, List.sum_reverse]; exact hs_sz
 have hs_ub' : N < s.prod * (B * (3 + (B + 1) ^ 2 + B)) := by rw [hs_eq, List.prod_reverse]; exact hs_ub
 have hbv := vc s N hs_pr hs_nd' hs_sz'
 dsimp only at hbv
 obtain ⟨hk3, hk_ub, _, _, _⟩ := hbv
 have hPz_pos : 0 < z.prod := List.prod_pos fun p hp => (hs_pr p (List.mem_filter.mp hp).1).2.1.pos
 have hPl_pos : 0 < Pl := List.prod_pos fun p hp => (hs_pr p (List.mem_filter.mp hp).1).2.1.pos
 have hsum_bd : s.sum ≤ (B + 1) ^ 2 := by
  have hsub : s.toFinset ⊆ Finset.range (B + 1) := fun p hp => by
    rw [Finset.mem_range]; have := hs_leB p (List.mem_toFinset.mp hp); omega
  calc s.sum = ∑ p ∈ s.toFinset, p := by simpa using (List.sum_toFinset id hs_nd').symm
    _ ≤ ∑ p ∈ Finset.range (B + 1), p := Finset.sum_le_sum_of_subset hsub
    _ ≤ (B + 1) ^ 2 := by
      rw [Finset.sum_range_id]
      have h1 : (B + 1) * ((B + 1) - 1) / 2 ≤ (B + 1) * ((B + 1) - 1) := Nat.div_le_self _ 2
      simp only [Nat.add_sub_cancel] at h1 ⊢
      have h2 : (B + 1) * B ≤ (B + 1) ^ 2 := by nlinarith only [Nat.zero_le B]
      omega
 have hlen_bd : s.length ≤ B + 1 := by
  have hsub : s.toFinset ⊆ Finset.range (B + 1) := fun p hp => by
    rw [Finset.mem_range]; have := hs_leB p (List.mem_toFinset.mp hp); omega
  calc s.length = s.toFinset.card := (List.toFinset_card_of_nodup hs_nd').symm
    _ ≤ (Finset.range (B + 1)).card := Finset.card_le_card hsub
    _ = B + 1 := Finset.card_range _
 have hprod_split : z.prod * Pl = s.prod := by
  have : ∀ t : List ℕ, (t.filter (fun p => decide (p ∣ N))).prod * (t.filter (fun p => !decide (p ∣ N))).prod = t.prod := by
    intro t; induction t with
    | nil => simp
    | cons p ps ih =>
      by_cases hd : p ∣ N
      · simp [hd, mul_assoc, ih]
      · simp [hd]; rw [← mul_assoc, mul_comm _ p, mul_assoc, ih]
  exact this s
 have hsum_split : z.sum + lPs.sum = s.sum := by
  have : ∀ t : List ℕ, (t.filter (fun p => decide (p ∣ N))).sum + (t.filter (fun p => !decide (p ∣ N))).sum = t.sum := by
    intro t; induction t with
    | nil => simp
    | cons p ps ih => by_cases hd : p ∣ N <;> simp [hd] <;> omega
  exact this s
 have hN1_bd : Pl * (3 + lPs.sum) ≤ N1 := by
  have : z.prod * (Pl * (3 + lPs.sum)) ≤ N := by
    calc z.prod * (Pl * (3 + lPs.sum)) = s.prod * (3 + lPs.sum) := by rw [← mul_assoc, hprod_split]
      _ ≤ s.prod * (3 + s.sum) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N := hs_sz'
  exact (Nat.le_div_iff_mul_le hPz_pos).mpr (by simpa [mul_comm] using this)
 have hacc_le_N1 : acc ≤ N1 := by
  have h1 : acc ≤ Pl * lPs.sum := by
    have hsum_l : ∀ (rem : List ℕ) (a0 : ℕ),
        (∀ p ∈ rem, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ∣ Pl) →
        (zd rem Pl N1).foldl (fun a (p, m, j) => a + (Pl / p) * fVal p m j) a0 ≤ a0 + Pl * rem.sum := by
      intro rem; induction rem with
      | nil => intro a0 _; simp [zd]
      | cons p ps ih =>
        intro a0 hrm
        obtain ⟨_, _, hp12, hpd⟩ := hrm p (List.mem_cons_self ..)
        obtain ⟨_, hbd⟩ := vk p (Pl / p % p) (N1 % p)
        have hf := yb hp12 hbd
        have ht : (Pl / p) * fVal p (xc p (Pl / p % p) (N1 % p)).1 (xc p (Pl / p % p) (N1 % p)).2 ≤ Pl * p := by
          calc _ ≤ (Pl / p) * p ^ 2 := Nat.mul_le_mul_left _ hf
           _ = ((Pl / p) * p) * p := by ring
           _ = Pl * p := by rw [Nat.div_mul_cancel hpd]
        have hih := ih (a0 + (Pl / p) * fVal p (xc p (Pl / p % p) (N1 % p)).1 (xc p (Pl / p % p) (N1 % p)).2)
          (fun q hq => hrm q (List.mem_cons_of_mem _ hq))
        simp only [zd, List.map_cons, List.foldl_cons, List.sum_cons] at hih ⊢
        have hdist : Pl * (p + ps.sum) = Pl * p + Pl * ps.sum := by ring
        linarith only [ht, hih, hdist]
    have hpd_all : ∀ p ∈ lPs, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ∣ Pl := fun p hp =>
      let h := hs_pr p (List.mem_filter.mp hp).1
      ⟨h.1, h.2.1, h.2.2, List.dvd_prod hp⟩
    simpa [acc, x0] using hsum_l lPs 0 hpd_all
  have h2 : Pl * lPs.sum ≤ Pl * (3 + lPs.sum) := Nat.mul_le_mul_left Pl (by omega)
  omega
 have hk_poly : k ≤ 8 * (B + 1) ^ 3 := by
  have h1 : N / s.prod ≤ B * (3 + (B + 1) ^ 2 + B) := by
    have hsp : 0 < s.prod := by rw [← hprod_split]; exact Nat.mul_pos hPz_pos hPl_pos
    have := (Nat.div_lt_iff_lt_mul hsp).mpr (by simpa [mul_comm] using hs_ub')
    omega
  have h2 : B * (3 + (B + 1) ^ 2 + B) ≤ 8 * (B + 1) ^ 3 := by nlinarith only [Nat.zero_le B]
  have h3 : k ≤ N / s.prod := by
    have : k = (N / z.prod - acc) / Pl := rfl
    calc k ≤ (N / z.prod) / Pl := Nat.div_le_div_right (Nat.sub_le _ _)
      _ = N / (z.prod * Pl) := Nat.div_div_eq_div_mul N z.prod Pl
      _ = N / s.prod := by rw [hprod_split]
  omega
 have hL_bd_big : 2 ^ (b + 4 * B + 20) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
 have hB_cube_pow : (B + 1) ^ 6 ≤ 2 ^ (6 * B) := by
  have := Nat.pow_le_pow_left hB_pow 6
  rwa [← pow_mul, mul_comm B 6] at this
 have hL_bd_prime : (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) + 16 < 2 ^ L := by
  have h1 : B + 12 ≤ 12 * (B + 1) := by omega
  have h2 : 3 + (B + 12) ^ 2 + (B + 12) ≤ 200 * (B + 1) ^ 2 := by nlinarith only [Nat.zero_le B]
  have h3 : (N + 1) ≤ 2 ^ b := by omega
  have h4 : 2400 * (B + 1) ^ 3 + 16 < 2 ^ (8 * B + 40) := by
    have h6 : (B + 1) ^ 3 ≤ 2 ^ (3 * B) := by
      have := Nat.pow_le_pow_left hB_pow 3; rwa [← pow_mul, mul_comm B 3] at this
    have h40 : 2416 < 2 ^ 40 := by norm_num
    have hp : 2 ^ (3 * B) * 2 ^ 40 ≤ 2 ^ (8 * B + 40) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ (3 * B) := Nat.one_le_pow (3 * B) 2 (by decide)
    nlinarith only [h6, h40, hp, hpos]
  have hmul : (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) + 16 ≤ 2 ^ b * (2400 * (B + 1) ^ 3 + 16) := by
    have hma : (N + 1) * (B + 12) * (3 + (B + 12) ^ 2 + (B + 12)) ≤ 2 ^ b * (2400 * (B + 1) ^ 3) := by
      calc _ ≤ 2 ^ b * (12 * (B + 1)) * (200 * (B + 1) ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul h3 h1) h2
        _ = 2 ^ b * (2400 * (B + 1) ^ 3) := by ring
    have hpb : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    nlinarith only [hma, hpb]
  calc _ ≤ 2 ^ b * (2400 * (B + 1) ^ 3 + 16) := hmul
    _ < 2 ^ b * 2 ^ (8 * B + 40) := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
    _ = 2 ^ L := by rw [← pow_add]; simp only [L, add_assoc]
 have hpow_B : (B + 1) ^ 4 < 2 ^ (4 * B + 10) := by
  have := Nat.pow_le_pow_left hB_pow 4
  rw [← pow_mul, mul_comm B 4] at this
  have : 2 ^ (4 * B) < 2 ^ (4 * B + 10) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega
 have hC_pos : 1 ≤ C := by
  by_contra h0
  have hC0 : C = 0 := by omega
  have h2 := hprime 2 (by decide)
  simp only [hC0, zero_mul, zero_add] at h2
  have h3 : (∏ p ∈ (Finset.range 1).filter (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5), p) = 1 := by decide
  omega
 have hpow_d_le : (b + 1) ^ d ≤ B := by
  dsimp [B]; exact Nat.le_mul_of_pos_left _ hC_pos
 have hB_lt_L : B < 2 ^ L := by
  have : 2 ^ B < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
  omega
 have hbp1_lt_L : b + 1 < 2 ^ L :=
  lt_of_le_of_lt (vr b) (Nat.pow_lt_pow_right (by decide) (by omega))
 have hC_le_B : C ≤ B := by
  dsimp [B]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
 obtain ⟨u1, hu1⟩ := eb_computeB C d b L hbp1_lt_L (lt_of_le_of_lt hpow_d_le hB_lt_L)
  (lt_of_le_of_lt hC_le_B hB_lt_L) hB_lt_L (by omega) r4 S1 (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1]) hS1T
 let U1 := update S1 .q4 (B.bits.map some)
 have hU1T : tempsEmpty U1 := tU hS1T rfl
 obtain ⟨u2, U2, hu2, hU2P, hU2Pz, hU2Pl, hU2S, hU2Z, hU2LP, hU2F, hU2F2,
  hU2L0, hU2L1, hU2L2, hU2L3, hU2L4, hU2L5, hU2L6, hU2L7, hU2L8, hU2rp, hU2T, hU2Fr⟩ :=
  ww N B L hN_ge hL_bd_prime hL_ge u1 U1
    (by simp [U1, S1]) (by simp [U1])
    (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1])
    (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1])
    (by simp [U1, S1]) (by simp [U1, S1])
    (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1])
    (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1]) (by simp [U1, S1]) hU1T
 have hsp_le_N : s.prod ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right s.prod (by omega)) hs_sz'
 have hPz_le_N : z.prod ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right z.prod hPl_pos) (hprod_split ▸ hsp_le_N)
 have hPl_le_N : Pl ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left Pl hPz_pos) (hprod_split ▸ hsp_le_N)
 have hN1_le_N : N1 ≤ N := Nat.div_le_self N z.prod
 have hN_lt_L : N < 2 ^ L := lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) (by omega))
 have hsp_len : s.prod.bits.length ≤ L := bL (by omega)
 have hPz_len : z.prod.bits.length ≤ L := bL (by omega)
 have hPl_len : Pl.bits.length ≤ L := bL (by omega)
 have hN1_len : N1.bits.length ≤ L := bL (by omega)
 have hacc_len : acc.bits.length ≤ L := bL (by omega)
 have hNmod_len : (N % z.prod).bits.length ≤ L := bL (by have := Nat.mod_lt N hPz_pos; omega)
 have hBl : B.bits.length ≤ L := bL hB_lt_L
 have hssum_len : s.sum.bits.length ≤ L := bL (by
  have h1 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : 2 ^ (4 * B + 10) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  omega)
 obtain ⟨u3, hu3⟩ := zx (a := .q3) (b := .q6) (q := .qc) (rm := .ke) wn wn wn wn wn
  rfl rfl rfl rfl N z.prod hPz_pos [] [] u2 U2
  (by rw [hU2Fr .q3 wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U1, S1])
  hU2Pz
  (by rw [hU2Fr .qc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U1, S1])
  hU2L0 hU2T
 let U3 := update (update U2 .qc (N1.bits.map some)) .ke ((N % z.prod).bits.map some)
 obtain ⟨u4, hu4⟩ := z1 .ke u3 U3
 let U4 := update U3 .ke []
 have hU4T : tempsEmpty U4 := tU (tU (tU hU2T rfl) rfl) rfl
 have hzs_le : ∀ p ∈ z, 17 ≤ p ∧ p ≤ B := fun p hp =>
  let h := (List.mem_filter.mp hp).1; ⟨(hs_pr p h).1, hs_leB p h⟩
 have hzs_sum_le : z.sum ≤ (B + 1) ^ 2 := by omega
 have hL_bd_Z : z.sum + B + 5 < 2 ^ L := by
  have hZ1 : (B + 1) ^ 2 + B + 5 < 2 ^ (8 * B + 40) := by
    have h4 : (B + 1) ^ 2 ≤ 2 ^ (2 * B) := by
      have := Nat.pow_le_pow_left hB_pow 2; rwa [← pow_mul, mul_comm B 2] at this
    have hp : 2 ^ (2 * B) * 2 ^ 10 ≤ 2 ^ (8 * B + 40) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h10 : 10 ≤ 2 ^ 10 := by norm_num
    have hpos : 1 ≤ 2 ^ (2 * B) := Nat.one_le_pow (2 * B) 2 (by decide)
    have hB2 : B + 5 ≤ 5 * (B + 1) ^ 2 := by nlinarith only [Nat.zero_le B]
    nlinarith only [h4, hp, h10, hpos, hB2]
  calc z.sum + B + 5 ≤ (B + 1) ^ 2 + B + 5 := by omega
    _ < 2 ^ (8 * B + 40) := hZ1
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
 obtain ⟨esZ, u5, U5, hu5, hesZ_len, hesZ_mem, hoZ_eq, hU5Z, hU5O, hU5A, hU5EU, hU5EW,
  hU5BP, hU5BM, hU5BJ, hU5BN, hU5BNM1, hU5BU, hU5BTJ, hU5BI, hU5BGI, hU5BGI1, hU5BX,
  hU5L0, hU5L1, hU5L5, hU5L6, hU5L7, hU5F, hU5T, hU5Fr⟩ :=
  wc z B L hzs_le hL_bd_Z hL_ge u4 U4 hU2Z
    (by simp [U4, U3, hU2Fr .qe wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qf wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qj wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qk wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qq wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qr wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qt wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qu wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qv wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qw wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qx wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qy wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .qz wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .k0 wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4, U3, hU2Fr .ka wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by simp [U4]) (by simp [U4, U3, hU2L1]) (by simp [U4, U3, hU2L5]) (by simp [U4, U3, hU2L6]) (by simp [U4, U3, hU2L7])
    (by simp [U4, U3, hU2F]) hU4T
 let resZ := (z.map (fun p => (p, 0, p - 1))).foldl
  (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (0, [])
 have hresL_eq_app : l.foldl (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) resZ = resL := by
  simp [resL, resZ, List.foldl_append]
 have hl_all : ∀ p ∈ lPs, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 ∧ p ≤ B ∧ p ∣ Pl := fun p hp =>
  let h := (List.mem_filter.mp hp).1
  ⟨(hs_pr p h).1, (hs_pr p h).2.1, (hs_pr p h).2.2, hs_leB p h, List.dvd_prod hp⟩
 have hL_bd_LP : N1 + Pl * (lPs.sum + 5) + resZ.1 + lPs.sum + B ^ 3 + 10 < 2 ^ L := by
  have h1 : Pl * (lPs.sum + 5) ≤ 5 * N1 := by
    have h1a : Pl * (lPs.sum + 5) ≤ 5 * (Pl * (3 + lPs.sum)) := by
      have : lPs.sum + 5 ≤ 5 * (3 + lPs.sum) := by omega
      calc Pl * (lPs.sum + 5) ≤ Pl * (5 * (3 + lPs.sum)) := Nat.mul_le_mul_left Pl this
        _ = 5 * (Pl * (3 + lPs.sum)) := by ring
    omega
  have h2 : resZ.1 ≤ z.sum := by
    rw [hoZ_eq]
    have hsub : ∀ xs : List ℕ, (xs.map (· - 1)).sum ≤ xs.sum := fun xs => by
      induction xs with | nil => simp | cons p ps ih => simp; omega
    exact hsub z
  have h3 : B ^ 3 + 10 + (B + 1) ^ 2 ≤ 12 * (B + 1) ^ 3 := by nlinarith only [Nat.zero_le B]
  have h4 : 6 * N1 ≤ 6 * 2 ^ b := by omega
  have h5 : 6 * 2 ^ b + 12 * (B + 1) ^ 3 < 2 ^ (b + 8 * B + 40) := by
    have h6 : (B + 1) ^ 3 ≤ 2 ^ (3 * B) := by
      have := Nat.pow_le_pow_left hB_pow 3; rwa [← pow_mul, mul_comm B 3] at this
    have h40 : 18 < 2 ^ 40 := by norm_num
    have hp : 2 ^ (3 * B) * 2 ^ 40 ≤ 2 ^ (8 * B + 40) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpb : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hp3 : 1 ≤ 2 ^ (3 * B) := Nat.one_le_pow (3 * B) 2 (by decide)
    have hmul : 2 ^ b * (2 ^ (3 * B) * 2 ^ 40) ≤ 2 ^ (b + 8 * B + 40) := by
      calc 2 ^ b * (2 ^ (3 * B) * 2 ^ 40) ≤ 2 ^ b * 2 ^ (8 * B + 40) := Nat.mul_le_mul_left _ hp
        _ = 2 ^ (b + (8 * B + 40)) := (pow_add 2 b (8 * B + 40)).symm
        _ = 2 ^ (b + 8 * B + 40) := by rw [add_assoc]
    nlinarith only [h6, h40, hpb, hp3, hmul]
  calc _ ≤ 6 * N1 + (resZ.1 + lPs.sum) + (B ^ 3 + 10) := by omega
    _ ≤ 6 * 2 ^ b + (B + 1) ^ 2 + (B ^ 3 + 10) := by omega
    _ ≤ 6 * 2 ^ b + 12 * (B + 1) ^ 3 := by omega
    _ < 2 ^ L := h5
 obtain ⟨esL, u6, U6, hu6, hesL_len, hesL_mem, hU6LP, hU6O, hU6Acc, hU6EU, hU6EW, hU6Pl, hU6N1,
  hU6BP, hU6BM, hU6BJ, hU6BQP, hU6BRem, hU6BTgt, hU6BN, hU6BNM1, hU6BU, hU6BTJ,
  hU6BI, hU6BGI, hU6BGI1, hU6BX, hU6L0, hU6L1, hU6L2, hU6L3, hU6L4, hU6L5, hU6L6, hU6L7,
  hU6F, hU6F2, hU6T, hU6Fr⟩ :=
  yx lPs Pl N1 resZ.1 B L esZ resZ.2 hesZ_len hesZ_mem hl_all hPl_pos hL_bd_LP hL_ge u5 U5
    (by rw [hU5Fr .qb wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2LP, lPs, s])
    (by rw [hU5Fr .q7 wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Pl, Pl, lPs, s])
    (by rw [hU5Fr .qc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3])
    hU5O
    (by rw [hU5Fr .qd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .qd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    hU5EU hU5EW hU5BP hU5BM hU5BJ
    (by rw [hU5Fr .kb wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .kb wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by rw [hU5Fr .kc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .kc wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by rw [hU5Fr .kd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .kd wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    hU5BN hU5BNM1 hU5BU hU5BTJ hU5BI hU5BGI hU5BGI1 hU5BX
    hU5L0 hU5L1
    (by rw [hU5Fr .kg wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2L2])
    (by rw [hU5Fr .kh wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2L3])
    (by rw [hU5Fr .ki wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2L4])
    hU5L5 hU5L6 hU5L7 hU5F
    (by rw [hU5Fr .qo wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2F2])
    hU5T
 have hresL_le : resL.1 ≤ s.sum := by
  have h1 : resL.1 ≤ resZ.1 + (l.map Prod.fst).sum := by rw [← hresL_eq_app]; exact fold_o_le B l resZ.1 resZ.2 (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h := hl_all p hp; have h17 := h.1; dsimp only; exact ⟨by omega, h.2.2.2.1⟩)
  have h2 : (l.map Prod.fst).sum = lPs.sum := by simp [l, zd, List.map_map, Function.comp_def]
  have h3 : resZ.1 ≤ z.sum := by
    rw [hoZ_eq]
    have hsub : ∀ xs : List ℕ, (xs.map (· - 1)).sum ≤ xs.sum := fun xs => by
      induction xs with | nil => simp | cons p ps ih => simp; omega
    exact hsub z
  omega
 have hv_le : v ≤ 9 * (B + 1) ^ 3 := by
  have h1 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  dsimp [v]; omega
 have hv_lt_L : v + 2 < 2 ^ L := by
  have h6 : (B + 1) ^ 3 ≤ 2 ^ (3 * B) := by
    have := Nat.pow_le_pow_left hB_pow 3; rwa [← pow_mul, mul_comm B 3] at this
  have h40 : 12 < 2 ^ 40 := by norm_num
  have hp : 2 ^ (3 * B) * 2 ^ 40 ≤ 2 ^ (8 * B + 40) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ (3 * B) := Nat.one_le_pow (3 * B) 2 (by decide)
  have hL8 : 2 ^ (8 * B + 40) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith only [hv_le, h6, h40, hp, hpos, hL8]
 have ha_le : a ≤ s.sum := by
  have hsub : ∀ xs : List ℕ, (xs.map (· - 1)).sum ≤ xs.sum := fun xs => by
    induction xs with | nil => simp | cons p ps ih => simp; omega
  have : a ≤ z.sum := hsub z
  omega
 have ha_lt_L : a < 2 ^ L := by
  have h1 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : (B + 1) ^ 3 ≤ 2 ^ (3 * B) := by
    have := Nat.pow_le_pow_left hB_pow 3; rwa [← pow_mul, mul_comm B 3] at this
  have h3 : 2 ^ (3 * B) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
  omega
 have hU6O' : U6 .qe = resL.1.bits.map some := by rw [hU6O, hresL_eq_app]
 have hesL_len' : esL.length = resL.2.length := by rw [hesL_len, hresL_eq_app]
 have hesL_mem' : ∀ e, e ∈ esL ↔ e ∈ resL.2 := fun e => by rw [hesL_mem e, hresL_eq_app]
 obtain ⟨u7, U7, hu7, hU7V, hU7R1, hU7K, hU7A, hU7EU, hU7EW, hU7BI, hU7BN, hU7BGI, hU7BGI1, hU7L0, hU7L1, hU7F, hU7T, hU7Fr⟩ :=
  eb_addPath a resL.1 k L (esL.map Prod.fst) (esL.map Prod.snd) hk3 hv_lt_L ha_lt_L hL_ge
    N1 acc Pl hPl_pos hacc_le_N1 rfl (by omega) (by omega) (by omega) u6 U6
    hU6O'
    (by rw [hU6Fr .qf wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, hU5A, hoZ_eq])
    hU6N1 hU6Acc hU6Pl
    (by rw [hU6Fr .qg wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, hU5Fr .qg wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .qg wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by rw [hU6Fr .qh wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, hU5Fr .qh wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .qh wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    (by rw [hU6Fr .qi wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, hU5Fr .qi wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .qi wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1])
    hU6EU hU6EW hU6BI hU6BN hU6BGI hU6BGI1 hU6L0 hU6L1 hU6F hU6T
 let usF := (pth.reverse.map Prod.fst) ++ a :: esL.map Prod.fst
 let wsF := (pth.reverse.map Prod.snd) ++ (v - 1) :: esL.map Prod.snd
 let eF := List.zip usF wsF
 have hall_bd : ∀ x ∈ z.map (fun p => (p, 0, p - 1)) ++ l,
    17 ≤ x.1 ∧ x.2.1 ≤ 2 ∧ x.2.2 < (if x.2.1 = 0 then x.1 else x.1 / 3 + 2) := by
  intro x hx
  rcases List.mem_append.mp hx with hz' | hl'
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz'
    have hp17 := (hzs_le p hp).1
    exact ⟨hp17, by dsimp only; omega, by simp; omega⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨hm, hbd⟩ := vk p (Pl / p % p) (N1 % p)
    have hp17 := (hl_all p hp).1
    refine ⟨hp17, hm, ?_⟩
    dsimp only at hbd ⊢; split_ifs at hbd ⊢ <;> omega
 have hresL_e_lt : ∀ x ∈ resL.2, x.1 < v ∧ x.2 < v := by
  intro x hx
  have hfv : x.1 < resL.1 + 1 ∧ x.2 < resL.1 + 1 :=
    fold_v_lt (z.map (fun p => (p, 0, p - 1)) ++ l) 0 [] (by simp) hall_bd x hx
  have hk3' : 3 ≤ k := hk3
  exact ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
 have hus_lt : ∀ u ∈ usF, u < 2 ^ L := by
  intro u hu
  simp only [usF, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hu
  rcases hu with ⟨e, he, rfl⟩ | rfl | ⟨e, he, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hi; omega
  · omega
  · have := (hresL_e_lt e ((hesL_mem' e).mp he)).1; omega
 have hws_lt : ∀ w ∈ wsF, w < 2 ^ L := by
  intro w hw
  simp only [wsF, List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse] at hw
  rcases hw with ⟨e, he, rfl⟩ | rfl | ⟨e, he, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he; rw [List.mem_range] at hi; omega
  · omega
  · have := (hresL_e_lt e ((hesL_mem' e).mp he)).2; omega
 have hlen_us_ws : usF.length = wsF.length := by simp [usF, wsF]
 have hlen_esL_bd : esL.length ≤ 2 * (B + 1) ^ 2 := by
  rw [hesL_len']
  have h1 := fold_len_bd B (z.map (fun p => (p, 0, p - 1)) ++ l) 0 [] (fun x hx => by
    rcases List.mem_append.mp hx with hz' | hl'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz'; have h := hzs_le p hp; have h17 := h.1; dsimp only; exact ⟨by omega, h.2⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl'; have h := hl_all p hp; have h17 := h.1; dsimp only; exact ⟨by omega, h.2.2.2.1⟩)
  have hlen_bs : (z.map (fun p => (p, 0, p - 1)) ++ l).length = s.length := by
    simp [l, zd]
    have : z.length + lPs.length = s.length := by
      have : ∀ t : List ℕ, (t.filter (fun p => decide (p ∣ N))).length + (t.filter (fun p => !decide (p ∣ N))).length = t.length := by
        intro t; induction t with | nil => simp | cons p ps ih => by_cases hd : p ∣ N <;> simp [hd] <;> omega
      exact this s
    omega
  rw [hlen_bs] at h1
  simp only [List.length_nil, zero_add] at h1
  have h2 : s.length * (B + 1) ≤ (B + 1) * (B + 1) := Nat.mul_le_mul_right (B + 1) hlen_bd
  have h3 : (B + 1) * (B + 1) = (B + 1) ^ 2 := by ring
  linarith only [h1, h2, h3]
 have hU7_len : ∀ w : W, (U7 w).length ≤ (usF.length + 1) * (L + 1) := by
  have hresL_len : resL.1.bits.length ≤ L := bL (by have : resL.1 ≤ v := Nat.le_add_right _ _; omega)
  have ha_len : a.bits.length ≤ L := bL ha_lt_L
  have hv_len : v.bits.length ≤ L := bL (by omega)
  have hk_len : k.bits.length ≤ L := bL (by have : k ≤ v := Nat.le_add_left _ _; omega)
  have hL_le_big : L ≤ (usF.length + 1) * (L + 1) :=
    (Nat.le_succ L).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hU1_len : ∀ w, (U1 w).length ≤ L := fun w => by
    by_cases h1 : w = .q4; · subst h1; simp [U1, hBl]
    by_cases h2 : w = .qp; · subst h2; simp [U1, S1, hbl]
    by_cases h3 : w = .q3; · subst h3; simp [U1, S1, hNl]
    simp [U1, S1, h1, h2, h3]
  have hU2_len : ∀ w, w ≠ .qa → w ≠ .qb → (U2 w).length ≤ L := fun w hwZ hwLP => by
    by_cases h1 : w = .q5; · subst h1; rw [hU2P, List.length_map]; exact hsp_len
    by_cases h2 : w = .q6; · subst h2; rw [hU2Pz, List.length_map]; exact hPz_len
    by_cases h3 : w = .q7; · subst h3; rw [hU2Pl, List.length_map]; exact hPl_len
    by_cases h4 : w = .q8; · subst h4; rw [hU2S, List.length_map]; exact hssum_len
    by_cases h5 : w = .q9; · subst h5; exact hU2rp
    by_cases h8 : w = .qn; · subst h8; simp [hU2F]
    by_cases h9 : w = .qo; · subst h9; simp [hU2F2]
    by_cases h10 : w = .ke; · subst h10; simp [hU2L0]
    by_cases h11 : w = .kf; · subst h11; simp [hU2L1]
    by_cases h12 : w = .kg; · subst h12; simp [hU2L2]
    by_cases h13 : w = .kh; · subst h13; simp [hU2L3]
    by_cases h14 : w = .ki; · subst h14; simp [hU2L4]
    by_cases h15 : w = .kj; · subst h15; simp [hU2L5]
    by_cases h16 : w = .kk; · subst h16; simp [hU2L6]
    by_cases h17 : w = .kl; · subst h17; simp [hU2L7]
    by_cases h18 : w = .km; · subst h18; simp [hU2L8]
    rw [hU2Fr w h1 h2 h3 h4 h5 hwZ hwLP h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18]; exact hU1_len w
  have hU4_len : ∀ w, w ≠ .qa → w ≠ .qb → (U4 w).length ≤ L := fun w hwZ hwLP => by
    by_cases h1 : w = .ke; · subst h1; simp [U4]
    by_cases h2 : w = .qc; · subst h2; simp [U4, U3, hN1_len]
    simp only [U4, U3, update_of_ne h1, update_of_ne h2]; exact hU2_len w hwZ hwLP
  have hU5_len : ∀ w, w ≠ .qb → w ≠ .qj → w ≠ .qk → (U5 w).length ≤ L := fun w hwLP hwEU hwEW => by
    by_cases h1 : w = .qa; · subst h1; simp [hU5Z]
    by_cases h2 : w = .qe; · subst h2; rw [hU5O, hoZ_eq, List.length_map]; exact ha_len
    by_cases h3 : w = .qf; · subst h3; rw [hU5A, hoZ_eq, List.length_map]; exact ha_len
    by_cases h6 : w = .qq; · subst h6; simp [hU5BP]
    by_cases h7 : w = .qr; · subst h7; simp [hU5BM]
    by_cases h8 : w = .qt; · subst h8; simp [hU5BJ]
    by_cases h9 : w = .qu; · subst h9; simp [hU5BN]
    by_cases h10 : w = .qv; · subst h10; simp [hU5BNM1]
    by_cases h11 : w = .qw; · subst h11; simp [hU5BU]
    by_cases h12 : w = .qx; · subst h12; simp [hU5BTJ]
    by_cases h13 : w = .qy; · subst h13; simp [hU5BI]
    by_cases h14 : w = .qz; · subst h14; simp [hU5BGI]
    by_cases h15 : w = .k0; · subst h15; simp [hU5BGI1]
    by_cases h16 : w = .ka; · subst h16; simp [hU5BX]
    by_cases h17 : w = .ke; · subst h17; simp [hU5L0]
    by_cases h18 : w = .kf; · subst h18; simp [hU5L1]
    by_cases h19 : w = .kj; · subst h19; simp [hU5L5]
    by_cases h20 : w = .kk; · subst h20; simp [hU5L6]
    by_cases h21 : w = .kl; · subst h21; simp [hU5L7]
    by_cases h22 : w = .qn; · subst h22; simp [hU5F]
    rw [hU5Fr w h1 h2 h3 hwEU hwEW h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22]
    exact hU4_len w h1 hwLP
  have hU6_len : ∀ w, w ≠ .qj → w ≠ .qk → (U6 w).length ≤ L := fun w hwEU hwEW => by
    by_cases h1 : w = .qb; · subst h1; simp [hU6LP]
    by_cases h2 : w = .qe; · subst h2; rw [hU6O', List.length_map]; exact hresL_len
    by_cases h3 : w = .qd; · subst h3; rw [hU6Acc, List.length_map]; exact hacc_len
    by_cases h6 : w = .qq; · subst h6; simp [hU6BP]
    by_cases h7 : w = .qr; · subst h7; simp [hU6BM]
    by_cases h8 : w = .qt; · subst h8; simp [hU6BJ]
    by_cases h9 : w = .kb; · subst h9; simp [hU6BQP]
    by_cases h10 : w = .kc; · subst h10; simp [hU6BRem]
    by_cases h11 : w = .kd; · subst h11; simp [hU6BTgt]
    by_cases h12 : w = .qu; · subst h12; simp [hU6BN]
    by_cases h13 : w = .qv; · subst h13; simp [hU6BNM1]
    by_cases h14 : w = .qw; · subst h14; simp [hU6BU]
    by_cases h15 : w = .qx; · subst h15; simp [hU6BTJ]
    by_cases h16 : w = .qy; · subst h16; simp [hU6BI]
    by_cases h17 : w = .qz; · subst h17; simp [hU6BGI]
    by_cases h18 : w = .k0; · subst h18; simp [hU6BGI1]
    by_cases h19 : w = .ka; · subst h19; simp [hU6BX]
    by_cases h20 : w = .ke; · subst h20; simp [hU6L0]
    by_cases h21 : w = .kf; · subst h21; simp [hU6L1]
    by_cases h22 : w = .kg; · subst h22; simp [hU6L2]
    by_cases h23 : w = .kh; · subst h23; simp [hU6L3]
    by_cases h24 : w = .ki; · subst h24; simp [hU6L4]
    by_cases h25 : w = .kj; · subst h25; simp [hU6L5]
    by_cases h26 : w = .kk; · subst h26; simp [hU6L6]
    by_cases h27 : w = .kl; · subst h27; simp [hU6L7]
    by_cases h28 : w = .qn; · subst h28; simp [hU6F]
    by_cases h29 : w = .qo; · subst h29; simp [hU6F2]
    rw [hU6Fr w h1 h2 h3 hwEU hwEW h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29]
    exact hU5_len w h1 hwEU hwEW
  intro w
  by_cases h1 : w = .qg; · subst h1; rw [hU7R1, List.length_map]; exact hresL_len.trans hL_le_big
  by_cases h2 : w = .qh; · subst h2; rw [hU7K, List.length_map]; exact hk_len.trans hL_le_big
  by_cases h3 : w = .qi; · subst h3; rw [hU7V, List.length_map]; exact hv_len.trans hL_le_big
  by_cases h4 : w = .qj; · subst h4; rw [hU7EU]; exact (y2 L usF hus_lt).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  by_cases h5 : w = .qk; · subst h5; rw [hU7EW]; have h := y2 L wsF hws_lt; rw [← hlen_us_ws] at h; exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  by_cases h6 : w = .qy; · subst h6; simp [hU7BI]
  by_cases h7 : w = .qu; · subst h7; simp [hU7BN]
  by_cases h8 : w = .qz; · subst h8; simp [hU7BGI]
  by_cases h9 : w = .k0; · subst h9; simp [hU7BGI1]
  by_cases h10 : w = .ke; · subst h10; simp [hU7L0]
  by_cases h11 : w = .kf; · subst h11; simp [hU7L1]
  by_cases h12 : w = .qn; · subst h12; simp [hU7F]
  rw [hU7Fr w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12]; exact (hU6_len w h4 h5).trans hL_le_big
 refine ⟨esL, u7, U7, eM (eS hu1 (eS hu2 (eS hu3 (eS hu4 (eS hu5 (eS hu6 hu7)))))) ?_,
  hesL_len', hesL_mem',
  hk3, hv_lt_L, hv_le, hlen_esL_bd, hk_poly, hus_lt, hws_lt,
  hU7V, hU7EU, hU7EW,
  by rw [hU7Fr .ql wn wn wn wn wn wn wn wn wn wn wn wn,
         hU6Fr .ql wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn,
         hU5Fr .ql wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .ql wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1],
  by rw [hU7Fr .qm wn wn wn wn wn wn wn wn wn wn wn wn,
         hU6Fr .qm wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn,
         hU5Fr .qm wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn]; simp [U4, U3, hU2Fr .qm wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn wn, U1, S1],
  hU7BI,
  by rw [hU7Fr .qt wn wn wn wn wn wn wn wn wn wn wn wn]; exact hU6BJ,
  hU7F, hU7L0, hU7L1, hU7T, hU7_len⟩
 let P := (C + 2) * (b + 1) ^ (d + 1)
 have hP1 : 1 ≤ P := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
 have hB_P : B + 1 ≤ P := by
  have h1 : 1 ≤ (b + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : (b + 1) ^ d ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : C * (b + 1) ^ d ≤ C * (b + 1) ^ (d + 1) := Nat.mul_le_mul_left C h2
  dsimp [P, B]; nlinarith only [h1, h3]
 have hB12_P : B + 12 ≤ 12 * P := by omega
 have hL_P : L + 1 ≤ 50 * P := by
  have h1 : 8 * C + 42 ≤ 50 * (C + 2) := by omega
  calc L + 1 ≤ (8 * C + 42) * (b + 1) ^ (d + 1) := hL_poly
    _ ≤ 50 * (C + 2) * (b + 1) ^ (d + 1) := Nat.mul_le_mul_right _ h1
    _ = 50 * P := by ring
 have hP10 : P ^ 10 ≤ (C + 2) ^ 10 * (b + 1) ^ deg := by
  dsimp [P]; rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
 have hpow_mono : ∀ m, m ≤ 10 → P ^ m ≤ P ^ 10 := fun m hm => Nat.pow_le_pow_right hP1 hm
 have h10_pos : 1 ≤ P ^ 10 := Nat.one_le_pow _ _ hP1
 have h_u1 : 400 * (d + 2) * (L + 1) ^ 2 ≤ 4000000 * P ^ 10 := by
  have hd_le : d + 1 ≤ 2 ^ d := vr d
  have hd_P : d ≤ (b + 1) ^ (d + 1) := by
    have h1 : 2 ^ d ≤ (b + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : (b + 1) ^ d ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd_P' : 400 * (d + 2) ≤ 1200 * P := by
    have : (b + 1) ^ (d + 1) ≤ P := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith only [hd_P, this, hP1]
  have hL2 : (L + 1) ^ 2 ≤ 2500 * P ^ 2 := by nlinarith only [hL_P]
  have hP3 : P ^ 3 ≤ P ^ 10 := hpow_mono 3 (by decide)
  calc 400 * (d + 2) * (L + 1) ^ 2 ≤ (1200 * P) * (2500 * P ^ 2) := Nat.mul_le_mul hd_P' hL2
    _ = 3000000 * P ^ 3 := by ring
    _ ≤ 4000000 * P ^ 10 := Nat.mul_le_mul (by decide) hP3
 have h_u2 : 2500 * (B + 12) ^ 2 * (L + 1) ^ 2 ≤ 1000000000 * P ^ 10 := by
  have h1 : (B + 12) ^ 2 ≤ 144 * P ^ 2 := by nlinarith only [hB12_P]
  have h2 : (L + 1) ^ 2 ≤ 2500 * P ^ 2 := by nlinarith only [hL_P]
  have h3 : P ^ 4 ≤ P ^ 10 := hpow_mono 4 (by decide)
  calc 2500 * (B + 12) ^ 2 * (L + 1) ^ 2 ≤ 2500 * (144 * P ^ 2) * (2500 * P ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 900000000 * P ^ 4 := by ring
    _ ≤ 1000000000 * P ^ 10 := Nat.mul_le_mul (by decide) h3
 have h_u5 : 1500 * (z.length + 1) * (B + 2) * (L + 1) ≤ 1000000 * P ^ 10 := by
  have hz_le : z.length + 1 ≤ 2 * P := by
    have : z.length ≤ s.length := List.length_filter_le _ _
    omega
  have hB2 : B + 2 ≤ 2 * P := by omega
  have h3 : P ^ 3 ≤ P ^ 10 := hpow_mono 3 (by decide)
  calc 1500 * (z.length + 1) * (B + 2) * (L + 1) ≤ 1500 * (2 * P) * (2 * P) * (50 * P) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hz_le) hB2) hL_P
    _ = 300000 * P ^ 3 := by ring
    _ ≤ 1000000 * P ^ 10 := Nat.mul_le_mul (by decide) h3
 have h_u6 : 7000 * (lPs.length + 1) * (B + 2) * (L + 1) ^ 2 ≤ 100000000 * P ^ 10 := by
  have hlp_le : lPs.length + 1 ≤ 2 * P := by
    have : lPs.length ≤ s.length := List.length_filter_le _ _
    omega
  have hB2 : B + 2 ≤ 2 * P := by omega
  have hL2 : (L + 1) ^ 2 ≤ 2500 * P ^ 2 := by nlinarith only [hL_P]
  have h4 : P ^ 4 ≤ P ^ 10 := hpow_mono 4 (by decide)
  calc 7000 * (lPs.length + 1) * (B + 2) * (L + 1) ^ 2 ≤ 7000 * (2 * P) * (2 * P) * (2500 * P ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlp_le) hB2) hL2
    _ = 70000000 * P ^ 4 := by ring
    _ ≤ 100000000 * P ^ 10 := Nat.mul_le_mul (by decide) h4
 have h_u7 : 900 * (k + 2) * (L + 1) ^ 2 ≤ 50000000 * P ^ 10 := by
  have hkP : k + 2 ≤ 10 * P ^ 3 := by
    have h1 : (B + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hB_P 3
    have h2 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
    nlinarith only [hk_poly, h1, h2]
  have hL2 : (L + 1) ^ 2 ≤ 2500 * P ^ 2 := by nlinarith only [hL_P]
  have h5 : P ^ 5 ≤ P ^ 10 := hpow_mono 5 (by decide)
  calc 900 * (k + 2) * (L + 1) ^ 2 ≤ 900 * (10 * P ^ 3) * (2500 * P ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hkP) hL2
    _ = 22500000 * P ^ 5 := by ring
    _ ≤ 50000000 * P ^ 10 := Nat.mul_le_mul (by decide) h5
 have h_dm : 100 * (N.bits.length + 1) * (N.bits.length + z.prod.bits.length + 1) ≤ 1000000 * P ^ 10 := by
  have h1 : (N.bits.length + 1) * (N.bits.length + z.prod.bits.length + 1) ≤ 2 * (L + 1) ^ 2 := by
    nlinarith only [hNl, hPz_len, hL_ge]
  have h2 : (L + 1) ^ 2 ≤ 2500 * P ^ 2 := by nlinarith only [hL_P]
  have h3 : P ^ 2 ≤ P ^ 10 := hpow_mono 2 (by decide)
  nlinarith only [h1, h2, h3]
 have hu4l : (U3 .ke).length ≤ L := by simp [U3, hNmod_len]
 have hL_10 : L + 1 ≤ 50 * P ^ 10 := by
  have h1 : P ≤ P ^ 10 := by simpa using hpow_mono 1 (by decide)
  nlinarith only [hL_P, h1]
 have hP10' : 1200000000 * P ^ 10 ≤ 1200000000 * (C + 2) ^ 10 * (b + 1) ^ (10 * d + 20) := by
  have h1 := Nat.mul_le_mul_left 1200000000 hP10
  dsimp only [deg] at h1
  rw [← mul_assoc] at h1
  exact h1
 simp only [List.length_nil]
 linarith only [h_u1, h_u2, h_u5, h_u6, h_u7, h_dm, hu4l, hL_10, hP10', h10_pos, hL_ge]
private lemma vj (C d : ℕ)
   (hprime : ∀ b : ℕ, 2 ≤ b →
     2 ^ b ≤ ∏ p ∈ (Finset.range (C * (b + 1) ^ d + 1)).filter
      (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5), p) :
   let K : ℕ := 2000000000 * (C + 2) ^ 10
   let deg : ℕ := 10 * d + 20
   ∀ inp : List Bool,
     ∃ (out : List Bool),
      EB (v7 C d) ({}, z2 inp [] (fun _ => []))
        (K * (inp.length + 1) ^ deg)
        ({}, z2 [] out (fun _ => [])) ∧
      (∀ M : ℕ, bitsVal inp = M → 3 ≤ M →
       let B := C * (inp.length + 1) ^ d
       let s := jc M B 17 1 0 []
       let z := s.filter (fun p => decide (p ∣ M))
       let lPs := s.filter (fun p => !decide (p ∣ M))
       let N1 := M / z.prod
       let Pl := lPs.prod
       let l := zd lPs Pl N1
       let acc := x0 l Pl
       let k := (N1 - acc) / Pl
       let r := (z.map (fun p => (p, 0, p - 1)) ++ l).foldl
         (fun (o, E) (p, m, j) =>
           let n := if m = 0 then p else p / 3 + 2
           let t := Equiv.swap 0 (if m = 2 then n - 1 else 0)
           let g := fun i => o + Equiv.swap (t j) (n - 1) (t i)
           (o + n - 1, ((List.range n).map fun i => (g i, g ((i + 1) % n))) ++
             (if m = 0 then E else (g 0, g (n - 2)) :: E))) ((0, []) : ℕ × List (ℕ × ℕ))
       let a := (z.map fun p => p - 1).sum
       let v := r.1 + k
       let e := (a, v - 1) :: (((List.range (k - 1)).map fun i => (r.1 + i, r.1 + i + 1)) ++ r.2)
       out = List.replicate v true ++ [false] ++
         (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
           i != j && (e.contains (i.val, j.val) || e.contains (j.val, i.val))).flatten) := by
 intro K deg inp
 let b := inp.length
 let N := bitsVal inp
 let B := C * (b + 1) ^ d
 let L := b + 8 * B + 40
 have hB_pow : B + 1 ≤ 2 ^ B := vr B
 have hN_lt : N < 2 ^ b := bitsVal_lt inp
 have hL_ge : 2 ≤ L := by omega
 have hB_poly : B ≤ C * (b + 1) ^ d := le_rfl
 have hL_poly : L + 1 ≤ (8 * C + 42) * (b + 1) ^ (d + 1) := by
   have h1d : 1 ≤ (b + 1) ^ d := Nat.one_le_pow _ _ (by omega)
   have h1d1 : 1 ≤ (b + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
   have hd_le : (b + 1) ^ d ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
   have hbd : b ≤ (b + 1) ^ (d + 1) := by
     calc b ≤ b + 1 := by omega
      _ = (b + 1) ^ 1 := by ring
      _ ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
   have hCB : C * (b + 1) ^ d ≤ C * (b + 1) ^ (d + 1) := Nat.mul_le_mul_left C hd_le
   dsimp [L, B]; linarith only [hCB, hbd, h1d1]
 obtain ⟨r1, hr1⟩ := eb_readInp inp {} (fun _ => []) (fun _ => rfl)
 let S1 : zl := update (update (fun _ => []) .q3 (N.bits.map some)) .qp (b.bits.map some)
 have hS1T : tempsEmpty S1 :=
   tU (tU ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) rfl
 have hNl : N.bits.length ≤ L := bL (lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) (by omega)))
 have hbl : b.bits.length ≤ L := bL (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))
 obtain ⟨r2, hr2⟩ := zb .ke 3 r1 S1
 let S2 := update S1 .ke ((3 : ℕ).bits.map some)
 obtain ⟨r3, hr3, hcmp3⟩ := j0 (a := .q3) (b := .ke) rfl rfl N 3 r2 S2 (by simp [S2, S1]) (by simp [S2]) (tU hS1T rfl)
 obtain ⟨r4, hr4, hr4cmp⟩ := j8 .ke r3 S2
 have hS4 : update S2 .ke [] = S1 := by funext w; by_cases h : w = .ke <;> simp [h, S2, S1]
 rw [hS4] at hr4
 by_cases hN3 : N < 3
 · have hc0 : (r4.cmp == 0) = true := by simp [hr4cmp, hcmp3, z7, hN3]
   obtain ⟨r5, hr5⟩ := yv L r4 S1 (fun w => by cases w <;> simp [S1] <;> omega)
   have hld : EB (.load (fun _ => {})) (r5, z2 ([] : List Bool) [] (fun _ : W => [])) 1 ({}, z2 ([] : List Bool) [] (fun _ : W => [])) :=
     eLd (fun _ => {}) r5 (z2 ([] : List Bool) [] (fun _ : W => []))
   refine ⟨[], eM (eS hr1 (eS (jd hr2 [] []) (eS (jd hr3 [] []) (eS (jd hr4 [] []) (eIT hc0 (eS (jd hr5 [] []) hld)))))) ?_,
     fun M hMN hge => absurd hge (by omega)⟩
   have h3l : (3 : ℕ).bits.length = 2 := by decide
   have hpw : (b + 1) ^ 2 ≤ (b + 1) ^ deg := Nat.pow_le_pow_right (by omega) (by omega)
   have hpw2 : (b + 1) ^ (d + 1) ≤ (b + 1) ^ deg := Nat.pow_le_pow_right (by omega) (by omega)
   have hC1 : 1 ≤ (C + 2) ^ 10 := Nat.one_le_pow _ _ (by omega)
   have hC2 : 8 * C + 42 ≤ 50 * (C + 2) ^ 10 := by
     have : C + 2 ≤ (C + 2) ^ 10 := Nat.le_self_pow (by decide) _
     nlinarith only [this, hC1]
   have hL_deg : L + 1 ≤ 50 * (C + 2) ^ 10 * (b + 1) ^ deg := by
     calc L + 1 ≤ (8 * C + 42) * (b + 1) ^ (d + 1) := hL_poly
      _ ≤ 50 * (C + 2) ^ 10 * (b + 1) ^ deg := Nat.mul_le_mul hC2 hpw2
   have hall : allW.length = 55 := by decide
   have hs1l0 : (S1 .ke).length = 0 := by simp [S1]
   have hs2l0 : (S2 .ke).length = 2 := by simp [S2, h3l]
   have hpw_C : (b + 1) ^ 2 ≤ (C + 2) ^ 10 * (b + 1) ^ deg := by nlinarith only [hpw, hC1]
   dsimp only [K, b] at *
   simp only [h3l, hall, hs1l0, hs2l0]
   linarith only [hNl, hL_deg, hpw_C, hL_ge]
 · have hN_ge : 3 ≤ N := by omega
   have hb2 : 2 ≤ b := by
     by_contra hlt
     have : b ≤ 1 := by omega
     have : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
     omega
   have hc0 : (r4.cmp == 0) = false := by simp [hr4cmp, hcmp3, z7, hN3]; split_ifs <;> decide
   let s := jc N B 17 1 0 []
   let z := s.filter (fun p => decide (p ∣ N))
   let lPs := s.filter (fun p => !decide (p ∣ N))
   let N1 := N / z.prod
   let Pl := lPs.prod
   let l := zd lPs Pl N1
   let acc := x0 l Pl
   let k := (N1 - acc) / Pl
   let resL := (z.map (fun p => (p, 0, p - 1)) ++ l).foldl
     (fun (o, E) (p, m, j) => (zj o p m, zk o p m j ++ E)) (0, [])
   let a := (z.map fun p => p - 1).sum
   let v := resL.1 + k
   let pth := (List.range (k - 1)).map fun i => (resL.1 + i, resL.1 + i + 1)
   obtain ⟨esL, u7, U7, hbuild1, hesL_len, hesL_mem, hk3, hv_lt_L, hv_le, hlen_esL_bd, hk_poly,
     hus_lt, hws_lt, hU7V, hU7EU, hU7EW, hU7TU, hU7TW, hU7BI, hU7BJ, hU7F, hU7L0, hU7L1, hU7T, hU7_len⟩ :=
     ye C d b N hprime hN_lt hN_ge hb2 r4
   change ∀ e, e ∈ esL ↔ e ∈ resL.2 at hesL_mem
   change 3 ≤ k at hk3
   change v + 2 < 2 ^ L at hv_lt_L
   change v ≤ 9 * (B + 1) ^ 3 at hv_le
   change esL.length ≤ 2 * (B + 1) ^ 2 at hlen_esL_bd
   change k ≤ 8 * (B + 1) ^ 3 at hk_poly
   let usF := (pth.reverse.map Prod.fst) ++ a :: esL.map Prod.fst
   let wsF := (pth.reverse.map Prod.snd) ++ (v - 1) :: esL.map Prod.snd
   let eF := List.zip usF wsF
   have hlen_us_ws : usF.length = wsF.length := by simp [usF, wsF]
   have hEM := wh v L usF wsF hlen_us_ws (by omega) hus_lt hws_lt (by omega) u7 U7
     hU7V hU7EU hU7EW hU7TU hU7TW hU7BI hU7BJ hU7F hU7L0 hU7L1 hU7T hU7_len
   let out := List.replicate v true ++ [false] ++
     (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
      i != j && (eF.contains (i.val, j.val) || eF.contains (j.val, i.val))).flatten
   refine ⟨out, eM (eS hr1 (eS (jd hr2 [] []) (eS (jd hr3 [] []) (eS (jd hr4 [] [])
     (eIF hc0 (eS (jd hbuild1 [] []) hEM)))))) ?_, ?_⟩
   · have h3l : (3 : ℕ).bits.length = 2 := by decide
     have hs1l0 : (S1 .ke).length = 0 := by simp [S1]
     have hs2l0 : (S2 .ke).length = 2 := by simp [S2, h3l]
     have hus_le : usF.length ≤ 10 * (B + 1) ^ 3 := by
      have hB23 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      simp only [usF, pth, List.length_append, List.length_cons, List.length_map, List.length_reverse, List.length_range]
      omega
     let P := (C + 2) * (b + 1) ^ (d + 1)
     have hP1 : 1 ≤ P := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
     have hB_P : B + 1 ≤ P := by
      have h1 : 1 ≤ (b + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : (b + 1) ^ d ≤ (b + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : C * (b + 1) ^ d ≤ C * (b + 1) ^ (d + 1) := Nat.mul_le_mul_left C h2
      dsimp [P, B]; nlinarith only [h1, h3]
     have hL_P : L + 1 ≤ 50 * P := by
      have h1 : 8 * C + 42 ≤ 50 * (C + 2) := by omega
      calc L + 1 ≤ (8 * C + 42) * (b + 1) ^ (d + 1) := hL_poly
        _ ≤ 50 * (C + 2) * (b + 1) ^ (d + 1) := Nat.mul_le_mul_right _ h1
        _ = 50 * P := by ring
     have hP10 : P ^ 10 ≤ (C + 2) ^ 10 * (b + 1) ^ deg := by
      dsimp [P]; rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
     have hpow_mono : ∀ m, m ≤ 10 → P ^ m ≤ P ^ 10 := fun m hm => Nat.pow_le_pow_right hP1 hm
     have h10_pos : 1 ≤ P ^ 10 := Nat.one_le_pow _ _ hP1
     have hbp2 : (b + 1) ^ 2 ≤ (C + 2) ^ 10 * (b + 1) ^ deg := by
      have h1 : 1 ≤ (C + 2) ^ 10 := Nat.one_le_pow _ _ (by omega)
      have h2 : (b + 1) ^ 2 ≤ (b + 1) ^ deg := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith only [h1, h2]
     have hL_10 : L + 1 ≤ 50 * P ^ 10 := by
      have h1 : P ≤ P ^ 10 := by simpa using hpow_mono 1 (by decide)
      nlinarith only [hL_P, h1]
     have h_em : 1000 * (v + 1) ^ 2 * (usF.length + 1) * (L + 1) + allW.length * (3 * ((usF.length + 1) * (L + 1) + L + 1) + 2) + 50 ≤ 500000000 * P ^ 10 := by
      have hall : allW.length = 55 := by decide
      have hvP : v + 1 ≤ 10 * P ^ 3 := by
        have h1 : (B + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hB_P 3
        have h2 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
        nlinarith only [hv_le, h1, h2]
      have husP : usF.length + 1 ≤ 11 * P ^ 3 := by
        have h1 : (B + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hB_P 3
        have h2 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
        nlinarith only [hus_le, h1, h2]
      have hv2 : (v + 1) ^ 2 ≤ 100 * P ^ 6 := by nlinarith only [hvP]
      have h4 : P ^ 4 ≤ P ^ 10 := hpow_mono 4 (by decide)
      have ht1 : 1000 * (v + 1) ^ 2 * (usF.length + 1) * (L + 1) ≤ 55000000 * P ^ 10 := by
        calc 1000 * (v + 1) ^ 2 * (usF.length + 1) * (L + 1)
            ≤ 1000 * (100 * P ^ 6) * (11 * P ^ 3) * (50 * P) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv2) husP) hL_P
          _ = 55000000 * P ^ 10 := by ring
      have hmul : (usF.length + 1) * (L + 1) ≤ 550 * P ^ 10 := by
        calc (usF.length + 1) * (L + 1) ≤ (11 * P ^ 3) * (50 * P) := Nat.mul_le_mul husP hL_P
          _ = 550 * P ^ 4 := by ring
          _ ≤ 550 * P ^ 10 := Nat.mul_le_mul_left 550 h4
      rw [hall]
      linarith only [ht1, hmul, hL_10, h10_pos]
     have hP10' : 600000000 * P ^ 10 ≤ 600000000 * (C + 2) ^ 10 * (inp.length + 1) ^ (10 * d + 20) := by
      have h1 := Nat.mul_le_mul_left 600000000 hP10
      dsimp only [deg, b] at h1
      rw [← mul_assoc] at h1
      exact h1
     dsimp only [K, deg, b] at *
     simp only [h3l, hs1l0, hs2l0]
     linarith only [h_em, hL_10, hNl, hP10', hbp2, h10_pos, hL_ge]
   · intro M hMN _
     subst hMN
     let rH2 := (z.map (fun p => (p, 0, p - 1)) ++ l).foldl
      (fun (o, E) (p, m, j) =>
        let n := if m = 0 then p else p / 3 + 2
        let t := Equiv.swap 0 (if m = 2 then n - 1 else 0)
        let g := fun i => o + Equiv.swap (t j) (n - 1) (t i)
        (o + n - 1, ((List.range n).map fun i => (g i, g ((i + 1) % n))) ++
          (if m = 0 then E else (g 0, g (n - 2)) :: E))) ((0, []) : ℕ × List (ℕ × ℕ))
     have hmem_fold := wq (z.map (fun p => (p, 0, p - 1)) ++ l) 0 []
     dsimp only at hmem_fold
     have hmem_e := mem_eF_iff pth esL rH2.2 a (v - 1) (fun y => (hesL_mem y).trans (hmem_fold.2 y).symm)
     have hrf1 : resL.1 = rH2.1 := hmem_fold.1.symm
     have hv_eq : v = rH2.1 + k := by
      dsimp only [v]; rw [hrf1]
     have hmem_e2 : ∀ x, x ∈ eF ↔ x ∈ ((a, (rH2.1 + k) - 1) :: (((List.range (k - 1)).map fun i => (rH2.1 + i, rH2.1 + i + 1)) ++ rH2.2)) := by
      intro x; rw [hmem_e x]; dsimp only [v, pth]; rw [hrf1]
     exact wo hv_eq hmem_e2
theorem main : OMA.R_mo_415994_R1_H2_R1.H2 := by
 intro C d hprime
 let K : ℕ := 2000000000 * (C + 2) ^ 10
 let deg : ℕ := 10 * d + 20
 let select : ℕ → Finset ℕ := fun N => (xh C d N N.bits.length).toFinset
 let build : List Bool → List Bool := fun inp => (vj C d hprime inp).choose
 refine ⟨select, build, ?_, ?_⟩
 · refine ⟨{
    tm := compileProg CΓ .inp .out ({} : Reg) (v7 C d)
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 1 + Polynomial.C K * (Polynomial.X + Polynomial.C 1) ^ deg
    outputsFun := fun xs => Classical.choice (by
     have hex : EB (v7 C d) ({}, z2 xs [] (fun _ => []))
       (K * (xs.length + 1) ^ deg) ({}, z2 [] (build xs) (fun _ => [])) :=
      (vj C d hprime xs).choose_spec.1
     have hinit_st : z2 xs [] (fun _ => []) = update (fun k : CK W => ([] : List (CΓ k))) (.inp : CK W) xs := by
      funext k; cases k <;> rfl
     have hhalt_st : z2 [] (build xs) (fun _ => []) = update (fun k : CK W => ([] : List (CΓ k))) (.out : CK W) (build xs) := by
      funext k; cases k <;> rfl
     rw [hinit_st, hhalt_st] at hex
     rcases hex with ⟨t, ht, hExec⟩
     let T : ℕ := (Polynomial.C 1 + Polynomial.C K * (Polynomial.X + Polynomial.C 1) ^ deg : Polynomial ℕ).eval xs.length
     have hEval : T = 1 + K * (xs.length + 1) ^ deg := by
      dsimp only [T]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
       Polynomial.eval_C, Polynomial.eval_X]
     have hOut := compileProg_outputs CΓ .inp .out ({} : Reg) (v7 C d) xs (build xs) t T
      (by omega) hExec
     have h1 : List.map id xs = xs := List.map_id xs
     have h2 : List.map id (build xs) = build xs := List.map_id (build xs)
     have hOut2 : Nonempty (Turing.TM2OutputsInTime (compileProg CΓ .inp .out ({} : Reg) (v7 C d))
       xs (some (List.map id (build xs))) T) :=
      (congrArg (fun b : List Bool => Nonempty (Turing.TM2OutputsInTime (compileProg CΓ .inp .out ({} : Reg) (v7 C d))
       xs (some b) T)) h2).mpr hOut
     exact (congrArg (fun a : List Bool => Nonempty (Turing.TM2OutputsInTime (compileProg CΓ .inp .out ({} : Reg) (v7 C d))
       a (some (List.map id (build xs))) T)) h1).mpr hOut2)
   }⟩
 · intro N hN
   let b := N.bits.length
   have hNlt : N < 2 ^ b := vu N
   have hb2 : 2 ≤ b := by
    by_contra hlt
    have : b ≤ 1 := by omega
    have : 2 ^ b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
    omega
   have hspec := vv C d N b (hprime b hb2) hNlt hN
   dsimp only at hspec
   obtain ⟨hs_p, hs_nd, hs_sz, _⟩ := hspec
   have hsel_p : ∀ p ∈ select N, p.Prime ∧ p % 12 = 5 := fun p hp =>
    let h := hs_p p (List.mem_toFinset.mp hp); ⟨h.2.1, h.2.2.1⟩
   refine ⟨hsel_p, by
    have hp_eq : ∏ p ∈ select N, p = (xh C d N b).prod := by simpa [select, b] using List.prod_toFinset id hs_nd
    have hs_eq : ∑ p ∈ select N, p = (xh C d N b).sum := by simpa [select, b] using List.sum_toFinset id hs_nd
    rw [hp_eq, hs_eq]; exact hs_sz, ?_⟩
   intro _good
   let s := jc N (C * (b + 1) ^ d) 17 1 0 []
   have hs_eq_rev : s = (xh C d N b).reverse := by simp [s, xh]
   have hs_pr : ∀ p ∈ s, 17 ≤ p ∧ p.Prime ∧ p % 12 = 5 := fun p hp =>
    let h := hs_p p (by rw [hs_eq_rev] at hp; exact List.mem_reverse.mp hp); ⟨h.1, h.2.1, h.2.2.1⟩
   have hs_nd' : s.Nodup := by rw [hs_eq_rev]; exact List.nodup_reverse.mpr hs_nd
   have hs_sz' : s.prod * (3 + s.sum) ≤ N := by rw [hs_eq_rev, List.prod_reverse, List.sum_reverse]; exact hs_sz
   have hbv := vc s N hs_pr hs_nd' hs_sz'
   dsimp only at hbv
   obtain ⟨hk3, _, hz_p, hl_p, hN_eq⟩ := hbv
   let z := s.filter (fun p => decide (p ∣ N))
   let lPs := s.filter (fun p => !decide (p ∣ N))
   let l := zd lPs lPs.prod (N / z.prod)
   let k := (N / z.prod - x0 l lPs.prod) / lPs.prod
   refine ⟨z, l, k, hk3, hz_p, hl_p, by simpa [fVal] using hN_eq, ?_⟩
   exact (vj C d hprime N.bits).choose_spec.2 N (bitsVal_bits N) hN
end OMA.P_mo_415994_R1_H2_R1_H2
theorem OMA.solution : OMA.R_mo_415994_R1_H2_R1.H2 :=
 OMA.P_mo_415994_R1_H2_R1_H2.main
