import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Closure of `Σ₂^P` (`inS2`) under polynomial-time many-one reductions.

Given `A` in `inS2` (witnessed by `p₁, V₁, p₂, V₂` with `V₂ ∈ P`) and a
polynomial-time function `f`, we define:
- `V₁' x₁ := match undelimit x₁ with | none => true | some (x, w₁) =>`
  `if w₁.length ≤ p₁.eval (f x).length then V₁ (delimit (f x) ++ w₁) else true`
- `V₂' z := match undelimit z with | none => true | some (x₁, w₂) =>`
  `match undelimit x₁ with | none => false | some (x, w₁) =>`
  `if w₁.length ≤ p₁.eval (f x).length then`
  `if w₂.length ≤ p₂.eval (delimit (f x) ++ w₁).length then`
  `V₂ (delimit (delimit (f x) ++ w₁) ++ w₂) else true else false`

We prove `V₂' ∈ P` by explicitly constructing a `FinTM2` machine combining
the given machines for `f` and `V₂` with scratch stacks (7 `Bool` stacks
and 4 `Unit` unary counters) and unary Horner evaluation for `p₁` and `p₂`.
-/

namespace OMA_PNP_H2

open BitstringEncoding ComplexityTheory Turing Turing.TM2 StateTransition Polynomial

/- ### Elementary utilities -/

private lemma eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma bitEncode_list_bool_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ([true, b, false] ++ BitstringEncoding.bitEncode l).length = 3 * (l.length + 1)
    rw [List.length_append, ih]
    simp
    omega

private lemma bitEncode_list_bool_eq (l : List Bool) :
    BitstringEncoding.bitEncode l = (l.map fun b => [true, b, false]).flatten := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change [true, b, false] ++ BitstringEncoding.bitEncode l =
      [true, b, false] ++ (l.map fun b => [true, b, false]).flatten
    rw [ih]

private lemma undelimit_length_eq {input blk rest : List Bool}
    (h : undelimit input = some (blk, rest)) :
    2 * blk.length + 1 + rest.length = input.length := by
  have haux : ∀ (n : ℕ) (inp b r : List Bool), inp.length ≤ n →
      undelimit inp = some (b, r) → 2 * b.length + 1 + r.length = inp.length := by
    intro n
    induction n with
    | zero =>
      intro inp b r hn h'
      cases inp with
      | nil => simp [undelimit] at h'
      | cons _ _ => simp at hn
    | succ n ih =>
      intro inp b r hn h'
      cases inp with
      | nil => simp [undelimit] at h'
      | cons b1 t =>
        cases b1 with
        | false =>
          simp [undelimit] at h'
          rcases h' with ⟨rfl, rfl⟩
          simp [Nat.add_comm]
        | true =>
          cases t with
          | nil => simp [undelimit] at h'
          | cons b2 t2 =>
            change (undelimit t2).map (fun p => (b2 :: p.1, p.2)) = some (b, r) at h'
            rw [Option.map_eq_some_iff] at h'
            rcases h' with ⟨⟨b', r'⟩, h'', hp⟩
            have hb : b2 :: b' = b := congrArg Prod.fst hp
            have hr : r' = r := congrArg Prod.snd hp
            subst hb; subst hr
            have := ih t2 b' r' (by simp at hn; omega) h''
            simp; omega
  exact haux input.length input blk rest le_rfl h

private lemma delimit_append_of_undelimit {input blk rest : List Bool}
    (h : undelimit input = some (blk, rest)) :
    delimit blk ++ rest = input := by
  have haux : ∀ (n : ℕ) (inp b r : List Bool), inp.length ≤ n →
      undelimit inp = some (b, r) → delimit b ++ r = inp := by
    intro n
    induction n with
    | zero =>
      intro inp b r hn h'
      cases inp with
      | nil => simp [undelimit] at h'
      | cons _ _ => simp at hn
    | succ n ih =>
      intro inp b r hn h'
      cases inp with
      | nil => simp [undelimit] at h'
      | cons b1 t =>
        cases b1 with
        | false =>
          simp [undelimit] at h'
          rcases h' with ⟨rfl, rfl⟩
          rfl
        | true =>
          cases t with
          | nil => simp [undelimit] at h'
          | cons b2 rest' =>
            simp [undelimit] at h'
            rcases h' with ⟨b', hsub, rfl, rfl⟩
            have hrec := ih rest' b' r (by simp at hn; omega) hsub
            simp [delimit, hrec]
  exact haux input.length input blk rest le_rfl h

@[simp]
private lemma map_cast_eq_self {α : Type} (h : α = α) (l : List α) :
    l.map (cast h) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma horner_eq_eval (p : Polynomial ℕ) (n : ℕ) :
    ((List.range (p.natDegree + 1)).map p.coeff).reverse.foldl
      (fun acc c => acc * n + c) 0 = p.eval n := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      l.reverse.foldl (fun a c => a * n + c) acc =
        l.foldr (fun c a => c + n * a) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp [List.reverse_cons, List.foldl_append, Nat.mul_comm, Nat.add_comm]
  have hrange : ∀ (k : ℕ) (f : ℕ → ℕ),
      ((List.range k).map f).foldr (fun c a => c + n * a) 0 =
        ∑ i ∈ Finset.range k, f i * n ^ i := by
    intro k f
    induction k generalizing f with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map]
      change f 0 + n * ((List.range k).map (fun i => f (i + 1))).foldr (fun c a => c + n * a) 0 = _
      rw [ih (fun i => f (i + 1))]
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [hfold, hrange, Polynomial.eval_eq_sum_range]

private lemma foldl_horner_take_le (cs : List ℕ) (n k : ℕ) :
    (cs.take k).foldl (fun a c => a * n + c) 0 ≤
      cs.foldl (fun a c => a * (n + 1) + c) 0 := by
  have hstep : ∀ (l : List ℕ) (a b : ℕ), a ≤ b →
      l.foldl (fun x c => x * n + c) a ≤ l.foldl (fun x c => x * (n + 1) + c) b := by
    intro l a b hab
    induction l generalizing a b with
    | nil => exact hab
    | cons c cs ih =>
      exact ih _ _ (Nat.add_le_add_right (Nat.mul_le_mul hab (Nat.le_succ n)) c)
  have hmono : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl (fun x c => x * (n + 1) + c) a := by
    intro l a
    induction l generalizing a with
    | nil => exact le_rfl
    | cons c cs ih =>
      exact le_trans (le_trans (Nat.le_mul_of_pos_right a (Nat.succ_pos n)) (Nat.le_add_right _ _))
        (ih _)
  have hsplit : cs = cs.take k ++ cs.drop k := (List.take_append_drop k cs).symm
  conv_rhs => rw [hsplit, List.foldl_append]
  exact le_trans (hstep (cs.take k) 0 0 le_rfl) (hmono (cs.drop k) _)

private lemma horner_take_le_eval (p : Polynomial ℕ) (n k : ℕ) :
    (((List.range (p.natDegree + 1)).map p.coeff).reverse.take k).foldl
      (fun a c => a * n + c) 0 ≤ p.eval (n + 1) := by
  have h := foldl_horner_take_le ((List.range (p.natDegree + 1)).map p.coeff).reverse n k
  rwa [horner_eq_eval] at h

/- ### Output length bound for `FinTM2` -/

private def pushCount {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : Stmt Γ Λ σ → ℕ
  | .push k' _ q => (if k' = k then 1 else 0) + pushCount k q
  | .peek _ _ q => pushCount k q
  | .pop _ _ q => pushCount k q
  | .load _ q => pushCount k q
  | .branch _ q₁ q₂ => max (pushCount k q₁) (pushCount k q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : Stmt Γ Λ σ) (v : σ) (S : ∀ i, List (Γ i)) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushCount k q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [stepAux, pushCount]
    refine (ih v _).trans ?_
    by_cases h : k' = k
    · subst h
      simp only [Function.update_self, List.length_cons, ↓reduceIte]
      omega
    · simp only [Function.update_of_ne (Ne.symm h), h, ↓reduceIte]
      omega
  | peek _ _ q ih => exact ih _ _
  | pop k' _ q ih =>
    simp only [stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k' = k
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · simp only [Function.update_of_ne (Ne.symm h)]
      omega
  | load _ q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushCount]
    cases f v with
    | false =>
      simp only [Bool.cond_false]
      exact (ih₂ _ _).trans (by omega)
    | true =>
      simp only [Bool.cond_true]
      exact (ih₁ _ _).trans (by omega)
  | goto _ => simp [stepAux, pushCount]
  | halt => simp [stepAux, pushCount]

private lemma iterate_none {α : Type} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

private lemma tm2_output_length_poly {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  rcases hf with ⟨c⟩
  letI := c.tm.ΛFin
  letI := c.tm.kDecidableEq
  let B : ℕ := Finset.univ.sup (fun l : c.tm.Λ => pushCount c.tm.k₁ (c.tm.m l))
  have hB : ∀ (t : ℕ) (a b : c.tm.Cfg),
      (flip bind c.tm.step)^[t] (some a) = some b →
      (b.stk c.tm.k₁).length ≤ (a.stk c.tm.k₁).length + B * t := by
    intro t
    induction t with
    | zero =>
      intro a b h
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      simp
    | succ t ih =>
      intro a b h
      rw [Function.iterate_succ_apply] at h
      cases hst : c.tm.step a with
      | none =>
        change (flip bind c.tm.step)^[t] (c.tm.step a) = some b at h
        rw [hst, iterate_none] at h
        cases h
      | some a' =>
        have ha' : (a'.stk c.tm.k₁).length ≤ (a.stk c.tm.k₁).length + B := by
          cases a with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hst
            | some l =>
              have hst' : stepAux (c.tm.m l) v S = a' := Option.some.inj hst
              rw [← hst']
              have h1 := stepAux_length_le c.tm.k₁ (c.tm.m l) v S
              have h2 : pushCount c.tm.k₁ (c.tm.m l) ≤ B :=
                Finset.le_sup (f := fun l' : c.tm.Λ => pushCount c.tm.k₁ (c.tm.m l'))
                  (Finset.mem_univ l)
              change ((stepAux (c.tm.m l) v S).stk c.tm.k₁).length ≤ (S c.tm.k₁).length + B
              omega
        have hrec := ih a' b (by
          change (flip bind c.tm.step)^[t] (c.tm.step a) = some b at h
          rwa [hst] at h)
        rw [Nat.mul_succ]
        omega
  refine ⟨C 3 * X + C B * c.time.comp (C 3 * X), fun x => ?_⟩
  have hout := c.outputsFun x
  have hlen := hB hout.steps _ _ hout.evals_in_steps
  have hdite_len : ∀ (k₀ k₁ : c.tm.K) (l : List (c.tm.Γ k₀)),
      (@dite (List (c.tm.Γ k₁)) (k₁ = k₀) (c.tm.kDecidableEq k₁ k₀)
        (fun h => by rw [h]; exact l) (fun _ => [])).length ≤ l.length := by
    intro k₀ k₁ l
    by_cases h : k₁ = k₀
    · subst h; simp
    · simp [h]
  have hdite_eq : ∀ (k₁ : c.tm.K) (l : List (c.tm.Γ k₁)),
      (@dite (List (c.tm.Γ k₁)) (k₁ = k₁) (c.tm.kDecidableEq k₁ k₁)
        (fun h => by rw [h]; exact l) (fun _ => [])).length = l.length := by
    intro k₁ l; simp
  have hin : ((initList c.tm (List.map c.inputAlphabet.invFun (bitEncode x))).stk c.tm.k₁).length
      ≤ 3 * x.length := by
    refine (hdite_len c.tm.k₀ c.tm.k₁ _).trans ?_
    rw [List.length_map, bitEncode_list_bool_length]
  have hres : ((haltList c.tm (List.map c.outputAlphabet.invFun (bitEncode (f x)))).stk
      c.tm.k₁).length = 3 * (f x).length := by
    refine (hdite_eq c.tm.k₁ _).trans ?_
    rw [List.length_map, bitEncode_list_bool_length]
  have hstep : hout.steps ≤ c.time.eval (3 * x.length) := by
    have h1 : hout.steps ≤ c.time.eval (BitstringEncoding.bitEncode x).length := hout.steps_le_m
    rwa [bitEncode_list_bool_length x] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  have hmul : B * hout.steps ≤ B * c.time.eval (3 * x.length) := Nat.mul_le_mul_left B hstep
  have h1 : 3 * (f x).length ≤ 3 * x.length + B * hout.steps := by
    rw [← hres]; exact hlen.trans (Nat.add_le_add_right hin _)
  have h2 : 3 * (f x).length ≤ 3 * x.length + B * c.time.eval (3 * x.length) :=
    h1.trans (Nat.add_le_add_left hmul _)
  exact le_trans (by omega : (f x).length ≤ 3 * (f x).length) h2

/- ### Generic `RunIn` combinator -/

private def RunIn {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (m : ℕ) (c₁ c₂ : Cfg Γ Λ σ) : Prop :=
  ∃ k ≤ m, (flip bind (step M))^[k] (some c₁) = some c₂

private lemma RunIn.single {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {c₁ c₂ : Cfg Γ Λ σ} (h : step M c₁ = some c₂) :
    RunIn M 1 c₁ c₂ :=
  ⟨1, le_rfl, by simp [flip, h]⟩

private lemma RunIn.trans {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {m₁ m₂ : ℕ} {c₁ c₂ c₃ : Cfg Γ Λ σ}
    (h₁ : RunIn M m₁ c₁ c₂) (h₂ : RunIn M m₂ c₂ c₃) :
    RunIn M (m₁ + m₂) c₁ c₃ := by
  rcases h₁ with ⟨k₁, hk₁, he₁⟩
  rcases h₂ with ⟨k₂, hk₂, he₂⟩
  exact ⟨k₂ + k₁, by omega, by rw [Function.iterate_add_apply, he₁, he₂]⟩

private lemma RunIn.mono {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {m₁ m₂ : ℕ} {c₁ c₂ : Cfg Γ Λ σ}
    (hm : m₁ ≤ m₂) (h : RunIn M m₁ c₁ c₂) : RunIn M m₂ c₁ c₂ := by
  rcases h with ⟨k, hk, he⟩
  exact ⟨k, hk.trans hm, he⟩

private lemma RunIn.of_decEq {K : Type} {d₁ d₂ : DecidableEq K} {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {m : ℕ} {c₁ c₂ : Cfg Γ Λ σ}
    (h : @RunIn K d₁ Γ Λ σ M m c₁ c₂) : @RunIn K d₂ Γ Λ σ M m c₁ c₂ := by
  cases Subsingleton.elim d₁ d₂; exact h

private lemma RunIn.trans_d {K : Type} {d₁ d₂ d₃ : DecidableEq K} {Γ : K → Type} {Λ σ : Type}
    {M : Λ → Stmt Γ Λ σ} {m₁ m₂ : ℕ} {c₁ c₂ c₃ : Cfg Γ Λ σ}
    (h₁ : @RunIn K d₁ Γ Λ σ M m₁ c₁ c₂) (h₂ : @RunIn K d₂ Γ Λ σ M m₂ c₂ c₃) :
    @RunIn K d₃ Γ Λ σ M (m₁ + m₂) c₁ c₃ :=
  RunIn.trans (RunIn.of_decEq (d₂ := d₃) h₁) (RunIn.of_decEq (d₂ := d₃) h₂)

private lemma initList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = Function.update (fun _ => []) tm.k₀ s := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList, Function.update]
  · simp [initList, Function.update, h]

private lemma haltList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = Function.update (fun _ => []) tm.k₁ s := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp [haltList, Function.update]
  · simp [haltList, Function.update, h]

/- ### Stack universe and state -/

private inductive MyStk : Type
  | sIn | sOut | sZ | sX1 | sX | sFx | sTmp
  | uArg | uAcc | uPow | uTmp
  deriving DecidableEq

private def myStkEquivFin : MyStk ≃ Fin 11 where
  toFun
    | .sIn => 0 | .sOut => 1 | .sZ => 2 | .sX1 => 3 | .sX => 4 | .sFx => 5 | .sTmp => 6
    | .uArg => 7 | .uAcc => 8 | .uPow => 9 | .uTmp => 10
  invFun
    | ⟨0, _⟩ => .sIn | ⟨1, _⟩ => .sOut | ⟨2, _⟩ => .sZ | ⟨3, _⟩ => .sX1
    | ⟨4, _⟩ => .sX | ⟨5, _⟩ => .sFx | ⟨6, _⟩ => .sTmp
    | ⟨7, _⟩ => .uArg | ⟨8, _⟩ => .uAcc | ⟨9, _⟩ => .uPow | ⟨10, _⟩ => .uTmp
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance : Fintype MyStk := Fintype.ofEquiv (Fin 11) myStkEquivFin.symm

private def scratchStk : Fin 10 → MyStk
  | ⟨0, _⟩ => .sIn | ⟨1, _⟩ => .sZ | ⟨2, _⟩ => .sX1 | ⟨3, _⟩ => .sX
  | ⟨4, _⟩ => .sFx | ⟨5, _⟩ => .sTmp
  | ⟨6, _⟩ => .uArg | ⟨7, _⟩ => .uAcc | ⟨8, _⟩ => .uPow | ⟨9, _⟩ => .uTmp

private abbrev myΓ : MyStk → Type
  | .sIn | .sOut | .sZ | .sX1 | .sX | .sFx | .sTmp => Bool
  | .uArg | .uAcc | .uPow | .uTmp => Unit

private abbrev KAll (Kf Kv : Type) : Type := MyStk ⊕ (Kf ⊕ Kv)

private abbrev ΓAll {Kf Kv : Type} (Γf : Kf → Type) (Γv : Kv → Type) : KAll Kf Kv → Type
  | .inl s => myΓ s
  | .inr (.inl k) => Γf k
  | .inr (.inr k) => Γv k

private abbrev σAll (σf σv : Type) : Type := Option Bool × σf × σv

/- ### Lifting `tmF` and `tmV` -/

private def liftStmtF {Kf Kv Λf σf σv Λ : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (emb : Λf → Λ) (ret : Λ) :
    Stmt Γf Λf σf → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (liftStmtF emb ret q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtF emb ret q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftStmtF emb ret q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (liftStmtF emb ret q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftStmtF emb ret q₁) (liftStmtF emb ret q₂)
  | .goto f => .goto (fun v => emb (f v.2.1))
  | .halt => .goto (fun _ => ret)

private def liftStmtV {Kf Kv Λv σf σv Λ : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (emb : Λv → Λ) (ret : Λ) :
    Stmt Γv Λv σv → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)
  | .push k f q => .push (.inr (.inr k)) (fun v => f v.2.2) (liftStmtV emb ret q)
  | .peek k f q => .peek (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftStmtV emb ret q)
  | .pop k f q => .pop (.inr (.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (liftStmtV emb ret q)
  | .load f q => .load (fun v => (v.1, v.2.1, f v.2.2)) (liftStmtV emb ret q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.2) (liftStmtV emb ret q₁) (liftStmtV emb ret q₂)
  | .goto f => .goto (fun v => emb (f v.2.2))
  | .halt => .goto (fun _ => ret)

private def setStkF {Kf Kv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sf : ∀ k, List (Γf k)) : ∀ k, List (ΓAll Γf Γv k)
  | .inl s => S (.inl s)
  | .inr (.inl k) => Sf k
  | .inr (.inr k) => S (.inr (.inr k))

private def setStkV {Kf Kv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sv : ∀ k, List (Γv k)) : ∀ k, List (ΓAll Γf Γv k)
  | .inl s => S (.inl s)
  | .inr (.inl k) => S (.inr (.inl k))
  | .inr (.inr k) => Sv k

private lemma setStkF_update {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sf : ∀ k, List (Γf k))
    (k : Kf) (val : List (Γf k)) :
    Function.update (setStkF S Sf) (.inr (.inl k)) val =
      setStkF S (Function.update Sf k val) := by
  funext x
  cases x with
  | inl _ => simp [Function.update, setStkF]
  | inr y =>
    cases y with
    | inl k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update, setStkF]
      · simp [Function.update, setStkF, h]
    | inr _ => simp [Function.update, setStkF]

private lemma setStkV_update {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sv : ∀ k, List (Γv k))
    (k : Kv) (val : List (Γv k)) :
    Function.update (setStkV S Sv) (.inr (.inr k)) val =
      setStkV S (Function.update Sv k val) := by
  funext x
  cases x with
  | inl _ => simp [Function.update, setStkV]
  | inr y =>
    cases y with
    | inl _ => simp [Function.update, setStkV]
    | inr k' =>
      by_cases h : k' = k
      · subst h; simp [Function.update, setStkV]
      · simp [Function.update, setStkV, h]

private lemma setStkF_update_inl {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sf : ∀ k, List (Γf k))
    (s : MyStk) (val : List (myΓ s)) :
    Function.update (setStkF S Sf) (.inl s) val =
      setStkF (Function.update S (.inl s) val) Sf := by
  funext x
  cases x with
  | inl s' =>
    by_cases h : s' = s
    · subst h; simp [Function.update, setStkF]
    · simp [Function.update, setStkF, h]
  | inr y => cases y <;> simp [Function.update, setStkF]

private lemma setStkV_update_inl {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sv : ∀ k, List (Γv k))
    (s : MyStk) (val : List (myΓ s)) :
    Function.update (setStkV S Sv) (.inl s) val =
      setStkV (Function.update S (.inl s) val) Sv := by
  funext x
  cases x with
  | inl s' =>
    by_cases h : s' = s
    · subst h; simp [Function.update, setStkV]
    · simp [Function.update, setStkV, h]
  | inr y => cases y <;> simp [Function.update, setStkV]

private lemma stepAux_liftStmtF {Kf Kv Λf σf σv Λ : Type}
    [DecidableEq Kf] [DecidableEq Kv] {Γf : Kf → Type} {Γv : Kv → Type}
    (emb : Λf → Λ) (ret : Λ) (q : Stmt Γf Λf σf)
    (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sf : ∀ k, List (Γf k)) :
    let res := stepAux q sf Sf
    stepAux (liftStmtF (Γv := Γv) emb ret q) (r, sf, sv) (setStkF S Sf) =
      ⟨some (match res.l with | some l' => emb l' | none => ret),
       (r, res.var, sv),
       setStkF S res.stk⟩ := by
  induction q generalizing sf Sf with
  | push k f q ih =>
    simp only [liftStmtF, stepAux]; rw [setStkF_update]
    exact ih sf (Function.update Sf k (f sf :: Sf k))
  | peek k f q ih =>
    simp only [liftStmtF, stepAux]
    exact ih (f sf (Sf k).head?) Sf
  | pop k f q ih =>
    simp only [liftStmtF, stepAux]; rw [setStkF_update]
    exact ih (f sf (Sf k).head?) (Function.update Sf k (Sf k).tail)
  | load f q ih =>
    simp only [liftStmtF, stepAux]
    exact ih (f sf) Sf
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtF, stepAux]
    cases f sf with
    | false => simpa using ih₂ sf Sf
    | true => simpa using ih₁ sf Sf
  | goto f => simp [liftStmtF, stepAux]
  | halt => simp [liftStmtF, stepAux]

private lemma stepAux_liftStmtV {Kf Kv Λv σf σv Λ : Type}
    [DecidableEq Kf] [DecidableEq Kv] {Γf : Kf → Type} {Γv : Kv → Type}
    (emb : Λv → Λ) (ret : Λ) (q : Stmt Γv Λv σv)
    (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ k, List (ΓAll Γf Γv k)) (Sv : ∀ k, List (Γv k)) :
    let res := stepAux q sv Sv
    stepAux (liftStmtV (Γf := Γf) emb ret q) (r, sf, sv) (setStkV S Sv) =
      ⟨some (match res.l with | some l' => emb l' | none => ret),
       (r, sf, res.var),
       setStkV S res.stk⟩ := by
  induction q generalizing sv Sv with
  | push k f q ih =>
    simp only [liftStmtV, stepAux]; rw [setStkV_update]
    exact ih sv (Function.update Sv k (f sv :: Sv k))
  | peek k f q ih =>
    simp only [liftStmtV, stepAux]
    exact ih (f sv (Sv k).head?) Sv
  | pop k f q ih =>
    simp only [liftStmtV, stepAux]; rw [setStkV_update]
    exact ih (f sv (Sv k).head?) (Function.update Sv k (Sv k).tail)
  | load f q ih =>
    simp only [liftStmtV, stepAux]
    exact ih (f sv) Sv
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtV, stepAux]
    cases f sv with
    | false => simpa using ih₂ sv Sv
    | true => simpa using ih₁ sv Sv
  | goto f => simp [liftStmtV, stepAux]
  | halt => simp [liftStmtV, stepAux]

private lemma run_embedF {Kf Kv Λf σf σv Λ : Type}
    [DecidableEq Kf] [DecidableEq Kv] {Γf : Kf → Type} {Γv : Kv → Type}
    (M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv))
    (Mf : Λf → Stmt Γf Λf σf)
    (emb : Λf → Λ) (ret : Λ)
    (hm : ∀ l, M (emb l) = liftStmtF (Γv := Γv) emb ret (Mf l))
    (r : Option Bool) (sv : σv) (S : ∀ k, List (ΓAll Γf Γv k))
    {t : ℕ} {l₀ : Λf} {sf₀ sf₁ : σf} {Sf₀ Sf₁ : ∀ k, List (Γf k)}
    (h : (flip bind (step Mf))^[t] (some ⟨some l₀, sf₀, Sf₀⟩) = some ⟨none, sf₁, Sf₁⟩) :
    (flip bind (step M))^[t] (some ⟨some (emb l₀), (r, sf₀, sv), setStkF S Sf₀⟩) =
      some ⟨some ret, (r, sf₁, sv), setStkF S Sf₁⟩ := by
  induction t generalizing l₀ sf₀ Sf₀ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    exact absurd (congrArg Cfg.l h) (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (step Mf))^[t] (step Mf ⟨some l₀, sf₀, Sf₀⟩) = _ at h
    change (flip bind (step M))^[t] (step M ⟨some (emb l₀), (r, sf₀, sv), setStkF S Sf₀⟩) = _
    have hstep1 : step Mf ⟨some l₀, sf₀, Sf₀⟩ = some (stepAux (Mf l₀) sf₀ Sf₀) := rfl
    have hstep2 : step M ⟨some (emb l₀), (r, sf₀, sv), setStkF S Sf₀⟩ =
        some ⟨some (match (stepAux (Mf l₀) sf₀ Sf₀).l with | some l' => emb l' | none => ret),
              (r, (stepAux (Mf l₀) sf₀ Sf₀).var, sv),
              setStkF S (stepAux (Mf l₀) sf₀ Sf₀).stk⟩ := by
      simp only [step, hm, stepAux_liftStmtF]
    rw [hstep1] at h
    rw [hstep2]
    cases hr : (stepAux (Mf l₀) sf₀ Sf₀) with
    | mk l' sf' Sf' =>
      rw [hr] at h
      simp only at *
      cases l' with
      | some lnext => exact ih h
      | none =>
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
          rcases Cfg.mk.inj h with ⟨_, hsf, hSf⟩
          subst hsf; subst hSf
          rfl
        | succ t' =>
          rw [Function.iterate_succ_apply] at h
          change (flip bind (step Mf))^[t'] none = _ at h
          rw [iterate_none] at h
          cases h

private lemma run_embedV {Kf Kv Λv σf σv Λ : Type}
    [DecidableEq Kf] [DecidableEq Kv] {Γf : Kf → Type} {Γv : Kv → Type}
    (M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv))
    (Mv : Λv → Stmt Γv Λv σv)
    (emb : Λv → Λ) (ret : Λ)
    (hm : ∀ l, M (emb l) = liftStmtV (Γf := Γf) emb ret (Mv l))
    (r : Option Bool) (sf : σf) (S : ∀ k, List (ΓAll Γf Γv k))
    {t : ℕ} {l₀ : Λv} {sv₀ sv₁ : σv} {Sv₀ Sv₁ : ∀ k, List (Γv k)}
    (h : (flip bind (step Mv))^[t] (some ⟨some l₀, sv₀, Sv₀⟩) = some ⟨none, sv₁, Sv₁⟩) :
    (flip bind (step M))^[t] (some ⟨some (emb l₀), (r, sf, sv₀), setStkV S Sv₀⟩) =
      some ⟨some ret, (r, sf, sv₁), setStkV S Sv₁⟩ := by
  induction t generalizing l₀ sv₀ Sv₀ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    exact absurd (congrArg Cfg.l h) (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (step Mv))^[t] (step Mv ⟨some l₀, sv₀, Sv₀⟩) = _ at h
    change (flip bind (step M))^[t] (step M ⟨some (emb l₀), (r, sf, sv₀), setStkV S Sv₀⟩) = _
    have hstep1 : step Mv ⟨some l₀, sv₀, Sv₀⟩ = some (stepAux (Mv l₀) sv₀ Sv₀) := rfl
    have hstep2 : step M ⟨some (emb l₀), (r, sf, sv₀), setStkV S Sv₀⟩ =
        some ⟨some (match (stepAux (Mv l₀) sv₀ Sv₀).l with | some l' => emb l' | none => ret),
              (r, sf, (stepAux (Mv l₀) sv₀ Sv₀).var),
              setStkV S (stepAux (Mv l₀) sv₀ Sv₀).stk⟩ := by
      simp only [step, hm, stepAux_liftStmtV]
    rw [hstep1] at h
    rw [hstep2]
    cases hr : (stepAux (Mv l₀) sv₀ Sv₀) with
    | mk l' sv' Sv' =>
      rw [hr] at h
      simp only at *
      cases l' with
      | some lnext => exact ih h
      | none =>
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
          rcases Cfg.mk.inj h with ⟨_, hsv, hSv⟩
          subst hsv; subst hSv
          rfl
        | succ t' =>
          rw [Function.iterate_succ_apply] at h
          change (flip bind (step Mv))^[t'] none = _ at h
          rw [iterate_none] at h
          cases h

/- ### Reusable statement builders -/

private def pushUnits {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    : ℕ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv) → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)
  | 0, q => q
  | n + 1, q => .push (.inl .uAcc) (fun _ => ()) (pushUnits n q)

private lemma stepAux_pushUnits {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (n : ℕ) (q : Stmt (ΓAll Γf Γv) Λ (σAll σf σv)) (v : σAll σf σv)
    (S : ∀ k, List (ΓAll Γf Γv k)) :
    stepAux (pushUnits n q) v S =
      stepAux q v (Function.update S (.inl .uAcc)
        (List.append (α := ΓAll Γf Γv (.inl .uAcc)) (List.replicate n ()) (S (.inl .uAcc)))) := by
  induction n generalizing S with
  | zero =>
    change stepAux q v S = stepAux q v (Function.update S (.inl .uAcc) (S (.inl .uAcc)))
    rw [Function.update_eq_self]
  | succ n ih =>
    simp only [pushUnits, stepAux]
    rw [ih]
    have hupd : Function.update (Function.update S (.inl .uAcc) (() :: S (.inl .uAcc))) (.inl .uAcc)
        (List.append (α := ΓAll Γf Γv (.inl .uAcc)) (List.replicate n ())
          (Function.update S (.inl .uAcc) (() :: S (.inl .uAcc)) (.inl .uAcc))) =
      Function.update S (.inl .uAcc)
        (List.append (α := ΓAll Γf Γv (.inl .uAcc)) (List.replicate (n + 1) ()) (S (.inl .uAcc))) := by
      funext i
      by_cases h : i = .inl .uAcc
      · subst h
        simp only [Function.update_self]
        change List.replicate n () ++ (() :: S (.inl .uAcc)) =
          List.replicate (n + 1) () ++ S (.inl .uAcc)
        rw [List.replicate_succ', List.append_assoc]
        simp
      · simp [Function.update_of_ne h]
    rw [hupd]

private def clearStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (s : MyStk) (self next : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl s) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome) (.goto fun _ => self) (.goto fun _ => next))

private def moveRevBool {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (src dst : MyStk) (hs : myΓ src = Bool) (hd : myΓ dst = Bool)
    (self next : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl src) (fun v o => (o.map (cast hs), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl dst) (fun v => cast hd.symm (v.1.getD false)) (.goto fun _ => self))
      (.goto fun _ => next))

private def measLen1 {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (src : MyStk) (hs : myΓ src = Bool) (usePow : Bool) (self next : Λ) :
    Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl src) (fun v o => (o.map (cast hs), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl .sTmp) (fun v => v.1.getD false)
        (.push (.inl (if usePow then .uPow else .uArg)) (fun _ => cast (by cases usePow <;> rfl) ()) (.goto fun _ => self)))
      (.goto fun _ => next))

private def decodeStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (k : KAll Kf Kv) (toBool : ΓAll Γf Γv k → Bool)
    (self next : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop k (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome)
      (.pop k (fun v o => (o.map toBool, v.2))
        (.pop k (fun v _ => v)
          (.push (.inl .sTmp) (fun v => v.1.getD false) (.goto fun _ => self))))
      (.goto fun _ => next))

private def encodeStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (k : KAll Kf Kv) (ofBool : Bool → ΓAll Γf Γv k)
    (self next : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .sTmp) (fun v o => (o, v.2))
    (.branch (fun v => v.1.isSome)
      (.push k (fun _ => ofBool false)
        (.push k (fun v => ofBool (v.1.getD false))
          (.push k (fun _ => ofBool true) (.goto fun _ => self))))
      (.goto fun _ => next))

private def splitStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (src : MyStk) (hs : myΓ src = Bool) (self okLbl failLbl : Λ) :
    Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl src) (fun v o => (o.map (cast hs), v.2))
    (.branch (fun v => v.1.isSome)
      (.branch (fun v => v.1.getD false)
        (.pop (.inl src) (fun v o => (o.map (cast hs), v.2))
          (.branch (fun v => v.1.isSome)
            (.push (.inl .sTmp) (fun v => v.1.getD false) (.goto fun _ => self))
            (.goto fun _ => failLbl)))
        (.goto fun _ => okLbl))
      (.goto fun _ => failLbl))

private def delLoopStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (dst : MyStk) (hd : myΓ dst = Bool) (self next : Λ) :
    Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .sTmp) (fun v o => (o, v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl dst) (fun v => cast hd.symm (v.1.getD false))
        (.push (.inl dst) (fun _ => cast hd.symm true) (.goto fun _ => self)))
      (.goto fun _ => next))

private def cmpStmt {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (self okLbl failLbl : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .uPow) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome)
      (.pop (.inl .uAcc) (fun v o => ((match o with | none => none | some _ => some true), v.2))
        (.branch (fun v => v.1.isSome) (.goto fun _ => self) (.goto fun _ => failLbl)))
      (.goto fun _ => okLbl))

private def evalMulA {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (copyB1 moveAcc : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .uAcc) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome) (.goto fun _ => copyB1) (.goto fun _ => moveAcc))

private def evalCopyB1 {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (self copyB2 : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .uArg) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl .uTmp) (fun _ => ()) (.goto fun _ => self))
      (.goto fun _ => copyB2))

private def evalCopyB2 {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (self mulA : Λ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .uTmp) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl .uArg) (fun _ => ())
        (.push (.inl .uPow) (fun _ => ()) (.goto fun _ => self)))
      (.goto fun _ => mulA))

private def evalMoveAcc {Kf Kv Λ σf σv : Type} {Γf : Kf → Type} {Γv : Kv → Type}
    (self next : Λ) (c : ℕ) : Stmt (ΓAll Γf Γv) Λ (σAll σf σv) :=
  .pop (.inl .uPow) (fun v o => ((match o with | none => none | some _ => some true), v.2))
    (.branch (fun v => v.1.isSome)
      (.push (.inl .uAcc) (fun _ => ()) (.goto fun _ => self))
      (pushUnits c (.goto fun _ => next)))

/- ### `RunIn` proofs for statement builders -/

private lemma run_clear {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (s : MyStk) (self next : Λ) (hm : M self = clearStmt s self next)
    (xs : List (myΓ s)) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i)) (hS : S (.inl s) = xs) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv), Function.update S (.inl s) []⟩ := by
  induction xs generalizing r S with
  | nil =>
    refine ⟨none, RunIn.single (M := M) ?_⟩
    simp [step, hm, clearStmt, hS]
  | cons x xs ih =>
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some self, (some true, sf, sv), Function.update S (.inl s) xs⟩ :=
      RunIn.single (M := M) (by simp [step, hm, clearStmt, hS])
    obtain ⟨r', h2⟩ := ih (some true) (Function.update S (.inl s) xs) (by simp)
    refine ⟨r', ?_⟩
    rw [Function.update_idem] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_moveRevBool {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (src dst : MyStk) (hs : myΓ src = Bool) (hd : myΓ dst = Bool)
    (hne : src ≠ dst) (self next : Λ)
    (hm : M self = moveRevBool src dst hs hd self next)
    (xs acc : List Bool) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hsrc : S (.inl src) = xs.map (cast hs.symm))
    (hdst : S (.inl dst) = acc.map (cast hd.symm)) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S (.inl src) []) (.inl dst)
          ((xs.reverse ++ acc).map (cast hd.symm))⟩ := by
  induction xs generalizing acc r S with
  | nil =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv), Function.update S (.inl src) []⟩ :=
      RunIn.single (M := M) (by simp [step, hm, moveRevBool, hsrc])
    have heq : Function.update (Function.update S (.inl src) []) (.inl dst)
        (acc.map (cast hd.symm)) = Function.update S (.inl src) [] := by
      funext i
      by_cases h : i = .inl dst
      · subst h
        simp [Function.update, show (Sum.inl dst : KAll Kf Kv) ≠ .inl src from
          fun e => hne (Sum.inl.inj e).symm, hdst]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | cons x xs ih =>
    let S' := Function.update (Function.update S (.inl src) (xs.map (cast hs.symm))) (.inl dst)
      ((x :: acc).map (cast hd.symm))
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some x, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by
        simp [step, hm, moveRevBool, hsrc, hdst, S', Function.update,
          show (Sum.inl dst : KAll Kf Kv) ≠ .inl src from fun e => hne (Sum.inl.inj e).symm])
    obtain ⟨r', h2⟩ := ih (x :: acc) (some x) S'
      (by simp [S', Function.update_of_ne (show (Sum.inl src : KAll Kf Kv) ≠ .inl dst from
        fun e => hne (Sum.inl.inj e))])
      (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl src) []) (.inl dst)
        ((xs.reverse ++ x :: acc).map (cast hd.symm)) =
      Function.update (Function.update S (.inl src) []) (.inl dst)
        (((x :: xs).reverse ++ acc).map (cast hd.symm)) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext i
      by_cases hi1 : i = .inl dst
      · subst hi1; simp
      · by_cases hi2 : i = .inl src
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_measLen1_aux {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (src : MyStk) (hs : myΓ src = Bool) (hne_tmp : src ≠ .sTmp)
    (usePow : Bool) (uStk : MyStk) (huEq : uStk = if usePow then .uPow else .uArg)
    (huΓ : myΓ uStk = Unit) (self next : Λ)
    (hm : M self = measLen1 src hs usePow self next)
    (xs acc : List Bool) (c : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hsrc : S (.inl src) = xs.map (cast hs.symm))
    (htmp : S (.inl .sTmp) = acc)
    (hu : S (.inl uStk) = List.replicate c (cast huΓ.symm ())) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update
          (Function.update (Function.update S (.inl src) []) (.inl .sTmp) (xs.reverse ++ acc))
          (.inl uStk) (List.replicate (xs.length + c) (cast huΓ.symm ()))⟩ := by
  subst huEq
  have hUnitNeBool : Unit ≠ Bool := fun e => by
    have := Fintype.card_congr (Equiv.cast e); simp at this
  have hu_ne_src : (Sum.inl (if usePow then MyStk.uPow else MyStk.uArg) : KAll Kf Kv) ≠ .inl src := by
    intro e
    have h1 : myΓ (if usePow then MyStk.uPow else MyStk.uArg) = Unit := by cases usePow <;> rfl
    have h2 : myΓ (if usePow then MyStk.uPow else MyStk.uArg) = Bool := by rw [Sum.inl.inj e]; exact hs
    exact hUnitNeBool (h1.symm.trans h2)
  have htmp_ne_src : (Sum.inl MyStk.sTmp : KAll Kf Kv) ≠ .inl src :=
    fun e => hne_tmp (Sum.inl.inj e).symm
  induction xs generalizing acc c r S with
  | nil =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv), Function.update S (.inl src) []⟩ :=
      RunIn.single (M := M) (by simp [step, hm, measLen1, hsrc])
    have heq : Function.update
        (Function.update (Function.update S (.inl src) []) (.inl .sTmp) acc)
        (.inl (if usePow then MyStk.uPow else MyStk.uArg)) (List.replicate c (cast huΓ.symm ())) =
      Function.update S (.inl src) [] := by
      funext i
      by_cases h1i : i = .inl (if usePow then MyStk.uPow else MyStk.uArg)
      · subst h1i; simp [Function.update, hu_ne_src, hu]
      · by_cases h2i : i = .inl .sTmp
        · subst h2i; simp [Function.update, h1i, htmp_ne_src, htmp]
        · simp [Function.update, h1i, h2i]
    simpa [heq] using h1
  | cons x xs ih =>
    let uS : MyStk := if usePow then .uPow else .uArg
    have hne_u_tmp : (Sum.inl uS : KAll Kf Kv) ≠ .inl .sTmp := by cases usePow <;> simp [uS]
    let S' := Function.update
      (Function.update (Function.update S (.inl src) (xs.map (cast hs.symm))) (.inl .sTmp) (x :: acc))
      (.inl uS) (List.replicate (c + 1) (cast huΓ.symm ()))
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some x, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by
        have hup : (Sum.inl MyStk.uPow : KAll Kf Kv) ≠ .inl src := fun e => by
          have h2 : myΓ MyStk.uPow = Bool := by rw [Sum.inl.inj e]; exact hs
          exact hUnitNeBool h2
        have hua : (Sum.inl MyStk.uArg : KAll Kf Kv) ≠ .inl src := fun e => by
          have h2 : myΓ MyStk.uArg = Bool := by rw [Sum.inl.inj e]; exact hs
          exact hUnitNeBool h2
        have hup' : MyStk.uPow ≠ src := fun e => hup (congrArg Sum.inl e)
        have hua' : MyStk.uArg ≠ src := fun e => hua (congrArg Sum.inl e)
        cases usePow <;> (
          try simp only [Bool.false_eq_true, ↓reduceIte] at hu
          simp only [step, hm, measLen1, hsrc, htmp, hu, S', uS, List.map_cons, List.head?_cons,
            List.tail_cons, Option.map_some, cast_cast, cast_eq, Option.isSome_some,
            Bool.cond_true, Option.getD_some, List.replicate_succ, stepAux,
            Function.update_of_ne htmp_ne_src, Function.update_of_ne hup, Function.update_of_ne hua,
            dif_neg hup', dif_neg hua',
            Function.update_of_ne (by simp : (Sum.inl MyStk.uPow : KAll Kf Kv) ≠ .inl .sTmp),
            Function.update_of_ne (by simp : (Sum.inl MyStk.uArg : KAll Kf Kv) ≠ .inl .sTmp)]
          try rfl
          try (congr 2; funext i; by_cases h1 : i = .inl .uPow <;> by_cases h2 : i = .inl .uArg <;> by_cases h3 : i = .inl .sTmp <;> by_cases h4 : i = .inl src <;> simp_all [Function.update])))
    obtain ⟨r', h2⟩ := ih (x :: acc) (c + 1) (some x) S'
      (by simp [S', uS, Function.update, hu_ne_src.symm, htmp_ne_src.symm])
      (by simp [S', uS, Function.update, hne_u_tmp.symm])
      (by simp [S', uS, Function.update])
    refine ⟨r', ?_⟩
    have heq : Function.update
        (Function.update (Function.update S' (.inl src) []) (.inl .sTmp) (xs.reverse ++ x :: acc))
        (.inl uS) (List.replicate (xs.length + (c + 1)) (cast huΓ.symm ())) =
      Function.update
        (Function.update (Function.update S (.inl src) []) (.inl .sTmp) ((x :: xs).reverse ++ acc))
        (.inl uS) (List.replicate ((x :: xs).length + c) (cast huΓ.symm ())) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      rw [show xs.length + (c + 1) = xs.length + 1 + c by omega]
      funext i
      by_cases hi1 : i = .inl uS
      · subst hi1; simp [Function.update]
      · by_cases hi2 : i = .inl .sTmp
        · subst hi2; simp [Function.update, hi1]
        · by_cases hi3 : i = .inl src
          · subst hi3; simp [Function.update, hi1, hi2]
          · simp [S', Function.update, hi1, hi2, hi3]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_measLen1 {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (src : MyStk) (hs : myΓ src = Bool) (hne_tmp : src ≠ .sTmp)
    (usePow : Bool) (self next : Λ)
    (hm : M self = measLen1 src hs usePow self next)
    (xs acc : List Bool) (c : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hsrc : S (.inl src) = xs.map (cast hs.symm))
    (htmp : S (.inl .sTmp) = acc)
    (hu : S (.inl (if usePow then .uPow else .uArg)) = List.replicate c (cast (by cases usePow <;> rfl : Unit = myΓ (if usePow then .uPow else .uArg)) ())) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update
          (Function.update (Function.update S (.inl src) []) (.inl .sTmp) (xs.reverse ++ acc))
          (.inl (if usePow then .uPow else .uArg)) (List.replicate (xs.length + c) (cast (by cases usePow <;> rfl : Unit = myΓ (if usePow then .uPow else .uArg)) ()))⟩ :=
  run_measLen1_aux src hs hne_tmp usePow (if usePow then .uPow else .uArg) rfl
    (by cases usePow <;> rfl) self next hm xs acc c r sf sv S hsrc htmp hu

private lemma run_decode {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (k : KAll Kf Kv) (toBool : ΓAll Γf Γv k → Bool) (ofBool : Bool → ΓAll Γf Γv k)
    (hinv : ∀ b, toBool (ofBool b) = b)
    (hne : k ≠ .inl .sTmp)
    (self next : Λ) (hm : M self = decodeStmt k toBool self next)
    (xs acc : List Bool) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hk : S k = (xs.map fun b => [true, b, false]).flatten.map ofBool)
    (htmp : S (.inl .sTmp) = acc) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S k []) (.inl .sTmp) (xs.reverse ++ acc)⟩ := by
  induction xs generalizing acc r S with
  | nil =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv), Function.update S k []⟩ :=
      RunIn.single (M := M) (by simp [step, hm, decodeStmt, hk])
    have heq : Function.update (Function.update S k []) (.inl .sTmp) acc =
        Function.update S k [] := by
      funext i
      by_cases h : i = .inl .sTmp
      · subst h; simp [Function.update_of_ne hne.symm, htmp]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | cons x xs ih =>
    let rest := (xs.map fun b => [true, b, false]).flatten.map ofBool
    let S' := Function.update (Function.update S k rest) (.inl .sTmp) (x :: acc)
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some x, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by
        simp [step, hm, decodeStmt, hk, htmp, hinv, S', rest, Function.update_of_ne hne.symm])
    obtain ⟨r', h2⟩ := ih (x :: acc) (some x) S'
      (by simp [S', rest, Function.update_of_ne hne]) (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' k []) (.inl .sTmp) (xs.reverse ++ x :: acc) =
        Function.update (Function.update S k []) (.inl .sTmp) ((x :: xs).reverse ++ acc) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext i
      by_cases hi1 : i = .inl .sTmp
      · subst hi1; simp
      · by_cases hi2 : i = k
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_encode {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (k : KAll Kf Kv) (ofBool : Bool → ΓAll Γf Γv k)
    (hne : k ≠ .inl .sTmp)
    (self next : Λ) (hm : M self = encodeStmt k ofBool self next)
    (xs : List Bool) (acc : List (ΓAll Γf Γv k)) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (htmp : S (.inl .sTmp) = xs) (hk : S k = acc) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S (.inl .sTmp) []) k
          ((xs.reverse.map fun b => [true, b, false]).flatten.map ofBool ++ acc)⟩ := by
  induction xs generalizing acc r S with
  | nil =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv), Function.update S (.inl .sTmp) []⟩ :=
      RunIn.single (M := M) (by simp [step, hm, encodeStmt, htmp])
    have heq : Function.update (Function.update S (.inl .sTmp) []) k acc =
        Function.update S (.inl .sTmp) [] := by
      funext i
      by_cases h : i = k
      · subst h; simp [Function.update_of_ne hne, hk]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | cons x xs ih =>
    let acc' := [ofBool true, ofBool x, ofBool false] ++ acc
    let S' := Function.update (Function.update S (.inl .sTmp) xs) k acc'
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some x, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by simp [step, hm, encodeStmt, htmp, hk, S', acc', Function.update_of_ne hne])
    obtain ⟨r', h2⟩ := ih acc' (some x) S'
      (by simp [S', Function.update_of_ne hne.symm]) (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl .sTmp) []) k
        ((xs.reverse.map fun b => [true, b, false]).flatten.map ofBool ++ acc') =
      Function.update (Function.update S (.inl .sTmp) []) k
        (((x :: xs).reverse.map fun b => [true, b, false]).flatten.map ofBool ++ acc) := by
      simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, acc',
        List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      funext i
      by_cases hi1 : i = k
      · subst hi1; simp
      · by_cases hi2 : i = .inl .sTmp
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_split_some {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (src : MyStk) (hs : myΓ src = Bool) (hne : src ≠ .sTmp)
    (self okLbl failLbl : Λ)
    (hm : M self = splitStmt src hs self okLbl failLbl)
    (blk rest acc : List Bool) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hsrc : S (.inl src) = (delimit blk ++ rest).map (cast hs.symm))
    (htmp : S (.inl .sTmp) = acc) :
    ∃ r', RunIn M (blk.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some okLbl, (r', sf, sv),
        Function.update (Function.update S (.inl src) (rest.map (cast hs.symm)))
          (.inl .sTmp) (blk.reverse ++ acc)⟩ := by
  induction blk generalizing acc r S with
  | nil =>
    refine ⟨some false, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some okLbl, (some false, sf, sv),
          Function.update S (.inl src) (rest.map (cast hs.symm))⟩ :=
      RunIn.single (M := M) (by simp [step, hm, splitStmt, delimit, hsrc])
    have heq : Function.update (Function.update S (.inl src) (rest.map (cast hs.symm)))
        (.inl .sTmp) acc = Function.update S (.inl src) (rest.map (cast hs.symm)) := by
      funext i
      by_cases h : i = .inl .sTmp
      · subst h
        simp [Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
          fun e => hne (Sum.inl.inj e).symm), htmp]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | cons b blk ih =>
    let S' := Function.update
      (Function.update S (.inl src) ((delimit blk ++ rest).map (cast hs.symm)))
      (.inl .sTmp) (b :: acc)
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some b, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by
        simp [step, hm, splitStmt, delimit, hsrc, htmp, S',
          Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
            fun e => hne (Sum.inl.inj e).symm)])
    obtain ⟨r', h2⟩ := ih (b :: acc) (some b) S'
      (by simp [S', Function.update_of_ne (show (Sum.inl src : KAll Kf Kv) ≠ .inl .sTmp from
        fun e => hne (Sum.inl.inj e))])
      (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl src) (rest.map (cast hs.symm)))
        (.inl .sTmp) (blk.reverse ++ b :: acc) =
      Function.update (Function.update S (.inl src) (rest.map (cast hs.symm)))
        (.inl .sTmp) ((b :: blk).reverse ++ acc) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext i
      by_cases hi1 : i = .inl .sTmp
      · subst hi1; simp
      · by_cases hi2 : i = .inl src
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_split_none {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (src : MyStk) (hs : myΓ src = Bool) (hne : src ≠ .sTmp)
    (self okLbl failLbl : Λ)
    (hm : M self = splitStmt src hs self okLbl failLbl)
    (len : ℕ) :
    ∀ (input acc : List Bool) (_ : input.length ≤ len)
      (r : Option Bool) (sf : σf) (sv : σv)
      (S : ∀ i, List (ΓAll Γf Γv i)),
      S (.inl src) = input.map (cast hs.symm) →
      S (.inl .sTmp) = acc →
      undelimit input = none →
      ∃ r' S', RunIn M (input.length + 1)
        ⟨some self, (r, sf, sv), S⟩ ⟨some failLbl, (r', sf, sv), S'⟩ ∧
        (∀ k, k ≠ .inl src → k ≠ .inl .sTmp → S' k = S k) ∧
        (S' (.inl src)).length ≤ input.length ∧
        (S' (.inl .sTmp)).length ≤ input.length + acc.length := by
  induction len with
  | zero =>
    intro input acc hlen r sf sv S hsrc htmp _
    cases input with
    | nil =>
      refine ⟨none, Function.update S (.inl src) [], ?_, ?_, by simp, ?_⟩
      · exact RunIn.single (M := M) (by simp [step, hm, splitStmt, hsrc])
      · intro k hk1 _; exact Function.update_of_ne hk1 _ _
      · rw [Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
          fun e => hne (Sum.inl.inj e).symm)]; simp [htmp]
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro input acc hlen r sf sv S hsrc htmp hnone
    cases input with
    | nil =>
      refine ⟨none, Function.update S (.inl src) [], ?_, ?_, by simp, ?_⟩
      · exact RunIn.single (M := M) (by simp [step, hm, splitStmt, hsrc])
      · intro k hk1 _; exact Function.update_of_ne hk1 _ _
      · rw [Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
          fun e => hne (Sum.inl.inj e).symm)]; simp [htmp]
    | cons b1 t =>
      cases b1 with
      | false => simp [undelimit] at hnone
      | true =>
        cases t with
        | nil =>
          refine ⟨none, Function.update S (.inl src) [], ?_, ?_, by simp, ?_⟩
          · refine (RunIn.single (M := M) ?_).mono (by decide)
            change step M ⟨some self, (r, sf, sv), S⟩ = some ⟨some failLbl, (none, sf, sv), Function.update S (.inl src) []⟩
            simp only [step, hm, splitStmt, hsrc, List.map_cons, List.map_nil, List.head?_cons,
              List.head?_nil, List.tail_cons, List.tail_nil, Option.map_some, Option.map_none,
              cast_cast, cast_eq, Option.isSome_some, Option.isSome_none, Bool.cond_true,
              Bool.cond_false, Option.getD_some, stepAux, Function.update_self,
              Function.update_idem]
          · intro k hk1 _; exact Function.update_of_ne hk1 _ _
          · simp [Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
              fun e => hne (Sum.inl.inj e).symm), htmp]
        | cons b2 rest =>
          have hrest_none : undelimit rest = none := by
            simp [undelimit] at hnone
            exact hnone
          let S' := Function.update (Function.update S (.inl src) (rest.map (cast hs.symm)))
            (.inl .sTmp) (b2 :: acc)
          have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some b2, sf, sv), S'⟩ :=
            RunIn.single (M := M) (by
              simp [step, hm, splitStmt, hsrc, htmp, S',
                Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl src from
                  fun e => hne (Sum.inl.inj e).symm)])
          obtain ⟨r', S'', h2, hpres, hls, hlt⟩ :=
            ih rest (b2 :: acc) (by simp at hlen; omega) (some b2) sf sv S'
              (by simp [S', Function.update_of_ne (show (Sum.inl src : KAll Kf Kv) ≠ .inl .sTmp from
                fun e => hne (Sum.inl.inj e))])
              (by simp [S']) hrest_none
          refine ⟨r', S'', (h1.trans h2).mono (by simp; omega), ?_, ?_, ?_⟩
          · intro k hk1 hk2
            rw [hpres k hk1 hk2]
            simp [S', Function.update_of_ne hk1, Function.update_of_ne hk2]
          · simp at hls ⊢; omega
          · simp at hlt ⊢; omega

private lemma run_delLoop {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (dst : MyStk) (hd : myΓ dst = Bool) (hne : dst ≠ .sTmp)
    (self next : Λ) (hm : M self = delLoopStmt dst hd self next)
    (xs acc : List Bool) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (htmp : S (.inl .sTmp) = xs)
    (hdst : S (.inl dst) = acc.map (cast hd.symm)) :
    ∃ r', RunIn M (xs.length + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S (.inl .sTmp) []) (.inl dst)
          (((xs.reverse.map fun b => [true, b]).flatten ++ acc).map (cast hd.symm))⟩ := by
  induction xs generalizing acc r S with
  | nil =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv), Function.update S (.inl .sTmp) []⟩ :=
      RunIn.single (M := M) (by simp [step, hm, delLoopStmt, htmp])
    have heq : Function.update (Function.update S (.inl .sTmp) []) (.inl dst)
        (acc.map (cast hd.symm)) = Function.update S (.inl .sTmp) [] := by
      funext i
      by_cases h : i = .inl dst
      · subst h
        simp [Function.update_of_ne (show (Sum.inl dst : KAll Kf Kv) ≠ .inl .sTmp from
          fun e => hne (Sum.inl.inj e)), hdst]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | cons x xs ih =>
    let S' := Function.update (Function.update S (.inl .sTmp) xs) (.inl dst)
      ((true :: x :: acc).map (cast hd.symm))
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some x, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by
        simp [step, hm, delLoopStmt, htmp, hdst, S',
          Function.update_of_ne (show (Sum.inl dst : KAll Kf Kv) ≠ .inl .sTmp from
            fun e => hne (Sum.inl.inj e))])
    obtain ⟨r', h2⟩ := ih (true :: x :: acc) (some x) S'
      (by simp [S', Function.update_of_ne (show (Sum.inl .sTmp : KAll Kf Kv) ≠ .inl dst from
        fun e => hne (Sum.inl.inj e).symm)])
      (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl .sTmp) []) (.inl dst)
        (((xs.reverse.map fun b => [true, b]).flatten ++ true :: x :: acc).map (cast hd.symm)) =
      Function.update (Function.update S (.inl .sTmp) []) (.inl dst)
        ((((x :: xs).reverse.map fun b => [true, b]).flatten ++ acc).map (cast hd.symm)) := by
      simp only [List.reverse_cons, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      funext i
      by_cases hi1 : i = .inl dst
      · subst hi1; simp
      · by_cases hi2 : i = .inl .sTmp
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by simp; omega)

private lemma run_cmpLe {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (self okLbl failLbl : Λ) (hm : M self = cmpStmt self okLbl failLbl)
    (a b : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hp : S (.inl .uPow) = List.replicate a ())
    (ha : S (.inl .uAcc) = List.replicate b ()) :
    (a ≤ b → ∃ r', RunIn M (a + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some okLbl, (r', sf, sv),
        Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
          (List.replicate (b - a) ())⟩) ∧
    (b < a → ∃ r', RunIn M (b + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some failLbl, (r', sf, sv),
        Function.update (Function.update S (.inl .uPow) (List.replicate (a - b - 1) ()))
          (.inl .uAcc) []⟩) := by
  induction b generalizing a r S with
  | zero =>
    constructor
    · intro hle
      have ha0 : a = 0 := by omega
      subst ha0
      refine ⟨none, ?_⟩
      have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
          ⟨some okLbl, (none, sf, sv), Function.update S (.inl .uPow) []⟩ :=
        RunIn.single (M := M) (by simp [step, hm, cmpStmt, hp])
      have heq : Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc) [] =
          Function.update S (.inl .uPow) [] := by
        funext i
        by_cases h : i = .inl .uAcc
        · subst h; simp [ha]
        · simp [Function.update_of_ne h]
      simpa [heq] using h1
    · intro hlt
      cases a with
      | zero => omega
      | succ a' => exact ⟨none, RunIn.single (M := M) (by simp [step, hm, cmpStmt, hp, ha, List.replicate_succ])⟩
  | succ b ih =>
    cases a with
    | zero =>
      constructor
      · intro _
        refine ⟨none, ?_⟩
        have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
            ⟨some okLbl, (none, sf, sv), Function.update S (.inl .uPow) []⟩ :=
          RunIn.single (M := M) (by simp [step, hm, cmpStmt, hp])
        have heq : Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
            (List.replicate (b + 1) ()) = Function.update S (.inl .uPow) [] := by
          funext i
          by_cases h : i = .inl .uAcc
          · subst h; simp [ha]
          · simp [Function.update_of_ne h]
        simpa [heq] using h1
      · intro hlt; omega
    | succ a' =>
      let S' := Function.update (Function.update S (.inl .uPow) (List.replicate a' ()))
        (.inl .uAcc) (List.replicate b ())
      have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some true, sf, sv), S'⟩ :=
        RunIn.single (M := M) (by simp [step, hm, cmpStmt, hp, ha, S', List.replicate_succ])
      have hrec := ih a' (some true) S' (by simp [S']) (by simp [S'])
      constructor
      · intro hle
        obtain ⟨r', h2⟩ := hrec.1 (by omega)
        refine ⟨r', ?_⟩
        have heq : Function.update (Function.update S' (.inl .uPow) []) (.inl .uAcc)
            (List.replicate (b - a') ()) =
          Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
            (List.replicate (b + 1 - (a' + 1)) ()) := by
          funext i
          by_cases hi1 : i = .inl .uAcc
          · subst hi1; simp
          · by_cases hi2 : i = .inl .uPow
            · subst hi2; simp [hi1]
            · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
        rw [heq] at h2
        exact (h1.trans h2).mono (by omega)
      · intro hlt
        obtain ⟨r', h2⟩ := hrec.2 (by omega)
        refine ⟨r', ?_⟩
        have heq : Function.update (Function.update S' (.inl .uPow)
            (List.replicate (a' - b - 1) ())) (.inl .uAcc) [] =
          Function.update (Function.update S (.inl .uPow)
            (List.replicate (a' + 1 - (b + 1) - 1) ())) (.inl .uAcc) [] := by
          funext i
          by_cases hi1 : i = .inl .uAcc
          · subst hi1; simp
          · by_cases hi2 : i = .inl .uPow
            · subst hi2; simp [hi1]
            · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
        rw [heq] at h2
        exact (h1.trans h2).mono (by omega)

private lemma run_evalCopyB1 {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (self next : Λ) (hm : M self = evalCopyB1 self next)
    (a b : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (ha : S (.inl .uArg) = List.replicate a ())
    (hb : S (.inl .uTmp) = List.replicate b ()) :
    ∃ r', RunIn M (a + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S (.inl .uArg) []) (.inl .uTmp)
          (List.replicate (a + b) ())⟩ := by
  induction a generalizing b r S with
  | zero =>
    refine ⟨none, ?_⟩
    have h1 := RunIn.single (M := M) (c₁ := ⟨some self, (r, sf, sv), S⟩)
      (c₂ := ⟨some next, (none, sf, sv), Function.update S (.inl .uArg) []⟩)
      (by simp [step, hm, evalCopyB1, ha])
    have heq : Function.update (Function.update S (.inl .uArg) []) (.inl .uTmp)
        (List.replicate b ()) = Function.update S (.inl .uArg) [] := by
      funext i
      by_cases h : i = .inl .uTmp
      · subst h; simp [hb]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | succ a ih =>
    let S' := Function.update (Function.update S (.inl .uArg) (List.replicate a ()))
      (.inl .uTmp) (List.replicate (b + 1) ())
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some true, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by simp [step, hm, evalCopyB1, ha, hb, S', List.replicate_succ])
    obtain ⟨r', h2⟩ := ih (b + 1) (some true) S' (by simp [S']) (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl .uArg) []) (.inl .uTmp)
        (List.replicate (a + (b + 1)) ()) =
      Function.update (Function.update S (.inl .uArg) []) (.inl .uTmp)
        (List.replicate (a + 1 + b) ()) := by
      rw [show a + (b + 1) = a + 1 + b by omega]
      funext i
      by_cases hi1 : i = .inl .uTmp
      · subst hi1; simp
      · by_cases hi2 : i = .inl .uArg
        · subst hi2; simp [hi1]
        · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2]
    rw [heq] at h2
    exact (h1.trans h2).mono (by omega)

private lemma run_evalCopyB2 {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (self next : Λ) (hm : M self = evalCopyB2 self next)
    (t a p : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (ht : S (.inl .uTmp) = List.replicate t ())
    (ha : S (.inl .uArg) = List.replicate a ())
    (hp : S (.inl .uPow) = List.replicate p ()) :
    ∃ r', RunIn M (t + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update
          (Function.update (Function.update S (.inl .uTmp) []) (.inl .uArg)
            (List.replicate (t + a) ()))
          (.inl .uPow) (List.replicate (t + p) ())⟩ := by
  induction t generalizing a p r S with
  | zero =>
    refine ⟨none, ?_⟩
    have h1 := RunIn.single (M := M) (c₁ := ⟨some self, (r, sf, sv), S⟩)
      (c₂ := ⟨some next, (none, sf, sv), Function.update S (.inl .uTmp) []⟩)
      (by simp [step, hm, evalCopyB2, ht])
    have heq : Function.update
        (Function.update (Function.update S (.inl .uTmp) []) (.inl .uArg) (List.replicate a ()))
        (.inl .uPow) (List.replicate p ()) = Function.update S (.inl .uTmp) [] := by
      funext i
      by_cases h1i : i = .inl .uPow
      · subst h1i; simp [hp]
      · by_cases h2i : i = .inl .uArg
        · subst h2i; simp [h1i, ha]
        · simp [Function.update_of_ne h1i, Function.update_of_ne h2i]
    simpa [heq] using h1
  | succ t ih =>
    let S' := Function.update
      (Function.update (Function.update S (.inl .uTmp) (List.replicate t ()))
        (.inl .uArg) (List.replicate (a + 1) ()))
      (.inl .uPow) (List.replicate (p + 1) ())
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some true, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by simp [step, hm, evalCopyB2, ht, ha, hp, S', List.replicate_succ])
    obtain ⟨r', h2⟩ := ih (a + 1) (p + 1) (some true) S'
      (by simp [S']) (by simp [S']) (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update
        (Function.update (Function.update S' (.inl .uTmp) []) (.inl .uArg)
          (List.replicate (t + (a + 1)) ()))
        (.inl .uPow) (List.replicate (t + (p + 1)) ()) =
      Function.update
        (Function.update (Function.update S (.inl .uTmp) []) (.inl .uArg)
          (List.replicate (t + 1 + a) ()))
        (.inl .uPow) (List.replicate (t + 1 + p) ()) := by
      rw [show t + (a + 1) = t + 1 + a by omega, show t + (p + 1) = t + 1 + p by omega]
      funext i
      by_cases hi1 : i = .inl .uPow
      · subst hi1; simp
      · by_cases hi2 : i = .inl .uArg
        · subst hi2; simp [hi1]
        · by_cases hi3 : i = .inl .uTmp
          · subst hi3; simp [hi1, hi2]
          · simp [S', Function.update_of_ne hi1, Function.update_of_ne hi2, Function.update_of_ne hi3]
    rw [heq] at h2
    exact (h1.trans h2).mono (by omega)

private lemma run_evalMulLoop {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (lA lB1 lB2 lM : Λ)
    (hmA : M lA = evalMulA lB1 lM)
    (hmB1 : M lB1 = evalCopyB1 lB1 lB2)
    (hmB2 : M lB2 = evalCopyB2 lB2 lA)
    (a n p : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (ha : S (.inl .uAcc) = List.replicate a ())
    (hn : S (.inl .uArg) = List.replicate n ())
    (hp : S (.inl .uPow) = List.replicate p ())
    (ht : S (.inl .uTmp) = []) :
    ∃ r', RunIn M (a * (2 * n + 3) + 1)
      ⟨some lA, (r, sf, sv), S⟩
      ⟨some lM, (r', sf, sv),
        Function.update (Function.update S (.inl .uAcc) []) (.inl .uPow)
          (List.replicate (a * n + p) ())⟩ := by
  induction a generalizing p r S with
  | zero =>
    refine ⟨none, ?_⟩
    have h1 := RunIn.single (M := M) (c₁ := ⟨some lA, (r, sf, sv), S⟩)
      (c₂ := ⟨some lM, (none, sf, sv), Function.update S (.inl .uAcc) []⟩)
      (by simp [step, hmA, evalMulA, ha])
    have heq : Function.update (Function.update S (.inl .uAcc) []) (.inl .uPow)
        (List.replicate p ()) = Function.update S (.inl .uAcc) [] := by
      funext i
      by_cases h : i = .inl .uPow
      · subst h; simp [hp]
      · simp [Function.update_of_ne h]
    simpa [heq] using h1
  | succ a ih =>
    let S1 := Function.update S (.inl .uAcc) (List.replicate a ())
    have h1 : RunIn M 1 ⟨some lA, (r, sf, sv), S⟩ ⟨some lB1, (some true, sf, sv), S1⟩ :=
      RunIn.single (M := M) (by simp [step, hmA, evalMulA, ha, S1, List.replicate_succ])
    obtain ⟨r2, h2⟩ := run_evalCopyB1 lB1 lB2 hmB1 n 0 (some true) sf sv S1
      (by simp [S1, hn]) (by simp [S1, ht])
    let S2 := Function.update (Function.update S1 (.inl .uArg) []) (.inl .uTmp)
      (List.replicate n ())
    obtain ⟨r3, h3⟩ := run_evalCopyB2 lB2 lA hmB2 n 0 p r2 sf sv S2
      (by simp [S2]) (by simp [S2]) (by simp [S2, S1, hp])
    let S3 := Function.update
      (Function.update (Function.update S2 (.inl .uTmp) []) (.inl .uArg) (List.replicate n ()))
      (.inl .uPow) (List.replicate (n + p) ())
    have hS3 : S3 = Function.update (Function.update S (.inl .uAcc) (List.replicate a ()))
        (.inl .uPow) (List.replicate (n + p) ()) := by
      funext i
      by_cases h1i : i = .inl .uPow
      · subst h1i; simp [S3]
      · by_cases h2i : i = .inl .uArg
        · subst h2i; simp [S3, h1i, hn]
        · by_cases h3i : i = .inl .uTmp
          · subst h3i; simp [S3, h1i, h2i, ht]
          · by_cases h4i : i = .inl .uAcc
            · subst h4i; simp [S3, S2, S1, h1i, h2i, h3i]
            · simp [S3, S2, S1, Function.update, h1i, h2i, h3i, h4i]
    have h3_s : RunIn M (n + 1) ⟨some lB2, (r2, sf, sv), S2⟩ ⟨some lA, (r3, sf, sv), S3⟩ := by
      simpa only [Nat.add_zero] using h3
    rw [hS3] at h3_s
    obtain ⟨r4, h4⟩ := ih (n + p) r3
      (Function.update (Function.update S (.inl .uAcc) (List.replicate a ())) (.inl .uPow) (List.replicate (n + p) ()))
      (by rw [Function.update_of_ne (by simp : (Sum.inl .uAcc : KAll Kf Kv) ≠ .inl .uPow), Function.update_self])
      (by rw [Function.update_of_ne (by simp : (Sum.inl .uArg : KAll Kf Kv) ≠ .inl .uPow), Function.update_of_ne (by simp : (Sum.inl .uArg : KAll Kf Kv) ≠ .inl .uAcc)]; exact hn)
      (by rw [Function.update_self])
      (by rw [Function.update_of_ne (by simp : (Sum.inl .uTmp : KAll Kf Kv) ≠ .inl .uPow), Function.update_of_ne (by simp : (Sum.inl .uTmp : KAll Kf Kv) ≠ .inl .uAcc)]; exact ht)
    refine ⟨r4, ?_⟩
    have heq : Function.update
        (Function.update (Function.update (Function.update S (.inl .uAcc) (List.replicate a ()))
          (.inl .uPow) (List.replicate (n + p) ())) (.inl .uAcc) [])
        (.inl .uPow) (List.replicate (a * n + (n + p)) ()) =
      Function.update (Function.update S (.inl .uAcc) []) (.inl .uPow)
        (List.replicate ((a + 1) * n + p) ()) := by
      rw [show a * n + (n + p) = (a + 1) * n + p by ring]
      funext i
      by_cases h1i : i = .inl .uPow
      · subst h1i; simp
      · by_cases h2i : i = .inl .uAcc
        · subst h2i; simp [h1i]
        · simp [Function.update_of_ne h1i, Function.update_of_ne h2i]
    rw [heq] at h4
    exact (((h1.trans h2).trans h3_s).trans h4).mono (by ring_nf; omega)

private lemma run_evalMoveAcc {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (self next : Λ) (c : ℕ) (hm : M self = evalMoveAcc self next c)
    (q a : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hq : S (.inl .uPow) = List.replicate q ())
    (ha : S (.inl .uAcc) = List.replicate a ()) :
    ∃ r', RunIn M (q + 1)
      ⟨some self, (r, sf, sv), S⟩
      ⟨some next, (r', sf, sv),
        Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
          (List.replicate (c + (q + a)) ())⟩ := by
  induction q generalizing a r S with
  | zero =>
    refine ⟨none, ?_⟩
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩
        ⟨some next, (none, sf, sv),
          Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
            (List.replicate (c + a) ())⟩ :=
      RunIn.single (M := M) (by
        simp only [step, hm, evalMoveAcc, hq, List.replicate_zero, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil,
          stepAux_pushUnits, stepAux, Function.update_of_ne (by simp : (Sum.inl .uAcc : KAll Kf Kv) ≠ .inl .uPow), ha,
          List.append_eq, ← List.replicate_add])
    exact by simpa using h1
  | succ q ih =>
    let S' := Function.update (Function.update S (.inl .uPow) (List.replicate q ()))
      (.inl .uAcc) (List.replicate (a + 1) ())
    have h1 : RunIn M 1 ⟨some self, (r, sf, sv), S⟩ ⟨some self, (some true, sf, sv), S'⟩ :=
      RunIn.single (M := M) (by simp [step, hm, evalMoveAcc, hq, ha, S', List.replicate_succ])
    obtain ⟨r', h2⟩ := ih (a + 1) (some true) S' (by simp [S']) (by simp [S'])
    refine ⟨r', ?_⟩
    have heq : Function.update (Function.update S' (.inl .uPow) []) (.inl .uAcc)
        (List.replicate (c + (q + (a + 1))) ()) =
      Function.update (Function.update S (.inl .uPow) []) (.inl .uAcc)
        (List.replicate (c + (q + 1 + a)) ()) := by
      rw [show c + (q + (a + 1)) = c + (q + 1 + a) by omega]
      funext i
      by_cases h1i : i = .inl .uAcc
      · subst h1i; simp
      · by_cases h2i : i = .inl .uPow
        · subst h2i; simp [h1i]
        · simp [S', Function.update_of_ne h1i, Function.update_of_ne h2i]
    rw [heq] at h2
    exact (h1.trans h2).mono (by omega)

private lemma run_evalPoly {Kf Kv Λ σf σv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    {M : Λ → Stmt (ΓAll Γf Γv) Λ (σAll σf σv)}
    (p : Polynomial ℕ)
    (lA lB1 lB2 lM : Fin (p.natDegree + 1) → Λ) (after : Λ)
    (hmA : ∀ i, M (lA i) = evalMulA (lB1 i) (lM i))
    (hmB1 : ∀ i, M (lB1 i) = evalCopyB1 (lB1 i) (lB2 i))
    (hmB2 : ∀ i, M (lB2 i) = evalCopyB2 (lB2 i) (lA i))
    (hmM : ∀ i : Fin (p.natDegree + 1),
      M (lM i) = evalMoveAcc (lM i)
        (if h : i.val + 1 < p.natDegree + 1 then lA ⟨i.val + 1, h⟩ else after)
        (((List.range (p.natDegree + 1)).map p.coeff).reverse.getD i.val 0))
    (n : ℕ) (r : Option Bool) (sf : σf) (sv : σv)
    (S : ∀ i, List (ΓAll Γf Γv i))
    (hn : S (.inl .uArg) = List.replicate n ())
    (ha : S (.inl .uAcc) = [])
    (hp : S (.inl .uPow) = [])
    (ht : S (.inl .uTmp) = []) :
    ∃ r', RunIn M ((p.natDegree + 1) * (p.eval (n + 1) * (3 * n + 4) + 2))
      ⟨some (lA ⟨0, Nat.succ_pos _⟩), (r, sf, sv), S⟩
      ⟨some after, (r', sf, sv),
        Function.update S (.inl .uAcc) (List.replicate (p.eval n) ())⟩ := by
  let cs := ((List.range (p.natDegree + 1)).map p.coeff).reverse
  have hcs_len : cs.length = p.natDegree + 1 := by simp [cs]
  have hloop : ∀ (j : ℕ) (hj : j ≤ p.natDegree + 1) (r₀ : Option Bool)
      (S₀ : ∀ i, List (ΓAll Γf Γv i)),
      S₀ (.inl .uArg) = List.replicate n () →
      S₀ (.inl .uAcc) = List.replicate ((cs.take (p.natDegree + 1 - j)).foldl (fun x c => x * n + c) 0) () →
      S₀ (.inl .uPow) = [] →
      S₀ (.inl .uTmp) = [] →
      ∃ r', RunIn M (j * (p.eval (n + 1) * (3 * n + 4) + 2))
        ⟨some (if h : p.natDegree + 1 - j < p.natDegree + 1 then lA ⟨p.natDegree + 1 - j, h⟩ else after),
          (r₀, sf, sv), S₀⟩
        ⟨some after, (r', sf, sv),
          Function.update S₀ (.inl .uAcc) (List.replicate (p.eval n) ())⟩ := by
    intro j
    induction j with
    | zero =>
      intro _ r₀ S₀ _ ha₀ _ _
      refine ⟨r₀, ?_⟩
      simp only [Nat.sub_zero, lt_irrefl, ↓reduceDIte, Nat.zero_mul]
      have htake : cs.take (p.natDegree + 1) = cs := by
        rw [← hcs_len, List.take_length]
      rw [Nat.sub_zero, htake, horner_eq_eval] at ha₀
      have heq : Function.update S₀ (.inl .uAcc) (List.replicate (p.eval n) ()) = S₀ := by
        funext i
        by_cases h : i = .inl .uAcc
        · subst h; simp [ha₀]
        · simp [Function.update_of_ne h]
      rw [heq]
      exact ⟨0, le_rfl, rfl⟩
    | succ j ih =>
      intro hj r₀ S₀ hn₀ ha₀ hp₀ ht₀
      let idx := p.natDegree + 1 - (j + 1)
      have hidx : idx < p.natDegree + 1 := by omega
      have hidx_succ : idx + 1 = p.natDegree + 1 - j := by omega
      let iFin : Fin (p.natDegree + 1) := ⟨idx, hidx⟩
      let acc := (cs.take idx).foldl (fun x c => x * n + c) 0
      let c := cs.getD idx 0
      have hacc_le : acc ≤ p.eval (n + 1) := horner_take_le_eval p n idx
      let nextL := if h : idx + 1 < p.natDegree + 1 then lA ⟨idx + 1, h⟩ else after
      have hidx' : p.natDegree + 1 - (j + 1) < p.natDegree + 1 := hidx
      rw [dif_pos hidx']
      obtain ⟨r1, h1⟩ := run_evalMulLoop (M := M) (lA iFin) (lB1 iFin) (lB2 iFin) (lM iFin)
        (hmA iFin) (hmB1 iFin) (hmB2 iFin) acc n 0 r₀ sf sv S₀
        ha₀ hn₀ (by simpa using hp₀) ht₀
      let S1 := Function.update (Function.update S₀ (.inl .uAcc) []) (.inl .uPow)
        (List.replicate (acc * n) ())
      obtain ⟨r2, h2⟩ := run_evalMoveAcc (M := M) (lM iFin) nextL c (by dsimp only [iFin, nextL, c, cs]; exact hmM iFin)
        (acc * n) 0 r1 sf sv S1 (by simp [S1]) (by simp [S1])
      let S2 := Function.update (Function.update S1 (.inl .uPow) []) (.inl .uAcc)
        (List.replicate (c + acc * n) ())
      have hS2 : S2 = Function.update S₀ (.inl .uAcc) (List.replicate (acc * n + c) ()) := by
        dsimp only [S2]
        rw [show c + acc * n = acc * n + c by omega]
        funext i
        by_cases h1i : i = .inl .uAcc
        · subst h1i; simp [S2]
        · by_cases h2i : i = .inl .uPow
          · subst h2i; simp [S2, h1i, hp₀]
          · simp [S2, S1, Function.update_of_ne h1i, Function.update_of_ne h2i]
      have htake_succ : (cs.take (idx + 1)).foldl (fun x y => x * n + y) 0 = acc * n + c := by
        have hlt : idx < cs.length := by omega
        have hget : cs[idx] = c := by simp [c, List.getD_eq_getElem?_getD, hlt]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil, hget]
      rw [Nat.add_zero] at h2
      change RunIn M (acc * n + 1) ⟨some (lM iFin), (r1, sf, sv), S1⟩ ⟨some nextL, (r2, sf, sv), S2⟩ at h2
      rw [hS2] at h2
      obtain ⟨r3, h3⟩ := ih (by omega) r2 (Function.update S₀ (.inl .uAcc) (List.replicate (acc * n + c) ()))
        (by simp [hn₀])
        (by simp [← hidx_succ, htake_succ])
        (by simp [hp₀]) (by simp [ht₀])
      have hstep_cost : acc * (2 * n + 3) + 1 + (acc * n + 1) ≤
          p.eval (n + 1) * (3 * n + 4) + 2 := by
        have hm := Nat.mul_le_mul_right (3 * n + 4) hacc_le
        linarith
      have h3' : RunIn M (j * (p.eval (n + 1) * (3 * n + 4) + 2))
          ⟨some nextL, (r2, sf, sv),
            Function.update S₀ (.inl .uAcc) (List.replicate (acc * n + c) ())⟩
          ⟨some after, (r3, sf, sv),
            Function.update S₀ (.inl .uAcc) (List.replicate (p.eval n) ())⟩ := by
        simpa [nextL, hidx_succ, Function.update_idem] using h3
      refine ⟨r3, ?_⟩
      have htot := (h1.trans (by simpa [S1] using h2)).trans h3'
      exact htot.mono (by
        rw [Nat.succ_mul]
        linarith [hstep_cost])
  simpa using hloop (p.natDegree + 1) le_rfl r S hn (by simp [ha]) hp ht

/- ### Complete `FinTM2` label type for `V₂'` -/

private inductive Lbl (Λf Λv : Type) (n₁ n₂ : ℕ) : Type
  | plain (k : Fin 33)
  | callF (l : Λf)
  | callV (l : Λv)
  | eval1 (op : Fin 4) (i : Fin n₁)
  | eval2 (op : Fin 4) (i : Fin n₂)
  | finishClr (b : Bool) (i : Fin 10)
  | finishBool (b : Bool)

private def lblEquiv (Λf Λv : Type) (n₁ n₂ : ℕ) :
    Lbl Λf Λv n₁ n₂ ≃
      (Fin 33 ⊕ (Λf ⊕ Λv)) ⊕ ((Fin 4 × Fin n₁) ⊕ (Fin 4 × Fin n₂)) ⊕ (Bool × Fin 10 ⊕ Bool) where
  toFun
    | .plain k => .inl (.inl k)
    | .callF l => .inl (.inr (.inl l))
    | .callV l => .inl (.inr (.inr l))
    | .eval1 op i => .inr (.inl (.inl (op, i)))
    | .eval2 op i => .inr (.inl (.inr (op, i)))
    | .finishClr b i => .inr (.inr (.inl (b, i)))
    | .finishBool b => .inr (.inr (.inr b))
  invFun
    | .inl (.inl k) => .plain k
    | .inl (.inr (.inl l)) => .callF l
    | .inl (.inr (.inr l)) => .callV l
    | .inr (.inl (.inl (op, i))) => .eval1 op i
    | .inr (.inl (.inr (op, i))) => .eval2 op i
    | .inr (.inr (.inl (b, i))) => .finishClr b i
    | .inr (.inr (.inr b)) => .finishBool b
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (k | l | l) | (p | p) | (q | b)
    · rfl
    · rfl
    · rfl
    · rcases p with ⟨op, i⟩; rfl
    · rcases p with ⟨op, i⟩; rfl
    · rcases q with ⟨b, i⟩; rfl
    · rfl

private instance instFintypeLbl (Λf Λv : Type) [Fintype Λf] [Fintype Λv] (n₁ n₂ : ℕ) :
    Fintype (Lbl Λf Λv n₁ n₂) :=
  Fintype.ofEquiv _ (lblEquiv Λf Λv n₁ n₂).symm

/- ### The composed `FinTM2` machine -/

private def mkM {f : List Bool → List Bool} {V₂ : DecisionProblem}
    (p₁ p₂ : Polynomial ℕ)
    (cf : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := List Bool)).encode f)
    (cv : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode V₂) :
    Lbl cf.tm.Λ cv.tm.Λ (p₁.natDegree + 1) (p₂.natDegree + 1) →
      Stmt (ΓAll cf.tm.Γ cv.tm.Γ)
        (Lbl cf.tm.Λ cv.tm.Λ (p₁.natDegree + 1) (p₂.natDegree + 1))
        (σAll cf.tm.σ cv.tm.σ)
  | .plain ⟨0, _⟩ => decodeStmt (.inl .sIn) id (.plain 0) (.plain 1)
  | .plain ⟨1, _⟩ => moveRevBool .sTmp .sZ rfl rfl (.plain 1) (.plain 2)
  | .plain ⟨2, _⟩ => splitStmt .sZ rfl (.plain 2) (.plain 3) (.finishClr true 0)
  | .plain ⟨3, _⟩ => moveRevBool .sTmp .sX1 rfl rfl (.plain 3) (.plain 4)
  | .plain ⟨4, _⟩ => splitStmt .sX1 rfl (.plain 4) (.plain 5) (.finishClr false 0)
  | .plain ⟨5, _⟩ => moveRevBool .sTmp .sX rfl rfl (.plain 5) (.plain 6)
  | .plain ⟨6, _⟩ => moveRevBool .sX .sTmp rfl rfl (.plain 6) (.plain 7)
  | .plain ⟨7, _⟩ =>
      encodeStmt (.inr (.inl cf.tm.k₀)) cf.inputAlphabet.invFun (.plain 7) (.callF cf.tm.main)
  | .plain ⟨8, _⟩ =>
      decodeStmt (.inr (.inl cf.tm.k₁)) cf.outputAlphabet.toFun (.plain 8) (.plain 9)
  | .plain ⟨9, _⟩ => moveRevBool .sTmp .sFx rfl rfl (.plain 9) (.plain 10)
  | .plain ⟨10, _⟩ => measLen1 .sFx rfl false (.plain 10) (.plain 11)
  | .plain ⟨11, _⟩ => moveRevBool .sTmp .sFx rfl rfl (.plain 11) (.eval1 0 ⟨0, Nat.succ_pos _⟩)
  | .plain ⟨12, _⟩ => measLen1 .sX1 rfl true (.plain 12) (.plain 13)
  | .plain ⟨13, _⟩ => moveRevBool .sTmp .sX1 rfl rfl (.plain 13) (.plain 14)
  | .plain ⟨14, _⟩ => cmpStmt (.plain 14) (.plain 15) (.finishClr false 0)
  | .plain ⟨15, _⟩ => clearStmt .uArg (.plain 15) (.plain 16)
  | .plain ⟨16, _⟩ => clearStmt .uAcc (.plain 16) (.plain 17)
  | .plain ⟨17, _⟩ => moveRevBool .sFx .sTmp rfl rfl (.plain 17) (.plain 18)
  | .plain ⟨18, _⟩ => .push (.inl .sX1) (fun _ => false) (.goto fun _ => .plain 19)
  | .plain ⟨19, _⟩ => delLoopStmt .sX1 rfl (.plain 19) (.plain 20)
  | .plain ⟨20, _⟩ => measLen1 .sX1 rfl false (.plain 20) (.plain 21)
  | .plain ⟨21, _⟩ => moveRevBool .sTmp .sX1 rfl rfl (.plain 21) (.eval2 0 ⟨0, Nat.succ_pos _⟩)
  | .plain ⟨22, _⟩ => measLen1 .sZ rfl true (.plain 22) (.plain 23)
  | .plain ⟨23, _⟩ => moveRevBool .sTmp .sZ rfl rfl (.plain 23) (.plain 24)
  | .plain ⟨24, _⟩ => cmpStmt (.plain 24) (.plain 25) (.finishClr true 0)
  | .plain ⟨25, _⟩ => clearStmt .uArg (.plain 25) (.plain 26)
  | .plain ⟨26, _⟩ => clearStmt .uAcc (.plain 26) (.plain 27)
  | .plain ⟨27, _⟩ => moveRevBool .sX1 .sTmp rfl rfl (.plain 27) (.plain 28)
  | .plain ⟨28, _⟩ => .push (.inl .sZ) (fun _ => false) (.goto fun _ => .plain 29)
  | .plain ⟨29, _⟩ => delLoopStmt .sZ rfl (.plain 29) (.plain 30)
  | .plain ⟨30, _⟩ => moveRevBool .sZ .sTmp rfl rfl (.plain 30) (.plain 31)
  | .plain ⟨31, _⟩ =>
      encodeStmt (.inr (.inr cv.tm.k₀)) cv.inputAlphabet.invFun (.plain 31) (.callV cv.tm.main)
  | .plain ⟨32, _⟩ =>
      .pop (.inr (.inr cv.tm.k₁)) (fun v o => (o.map cv.outputAlphabet.toFun, v.2))
        (.push (.inl .sOut) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2)) .halt))
  | .callF l => liftStmtF .callF (.plain 8) (cf.tm.m l)
  | .callV l => liftStmtV .callV (.plain 32) (cv.tm.m l)
  | .eval1 ⟨0, _⟩ i => evalMulA (.eval1 1 i) (.eval1 3 i)
  | .eval1 ⟨1, _⟩ i => evalCopyB1 (.eval1 1 i) (.eval1 2 i)
  | .eval1 ⟨2, _⟩ i => evalCopyB2 (.eval1 2 i) (.eval1 0 i)
  | .plain ⟨_ + 33, h⟩ => absurd h (by omega)
  | .eval1 ⟨3, _⟩ i =>
      evalMoveAcc (.eval1 3 i)
        (if h : i.val + 1 < p₁.natDegree + 1 then .eval1 0 ⟨i.val + 1, h⟩ else .plain 12)
        (((List.range (p₁.natDegree + 1)).map p₁.coeff).reverse.getD i.val 0)
  | .eval2 ⟨0, _⟩ i => evalMulA (.eval2 1 i) (.eval2 3 i)
  | .eval2 ⟨1, _⟩ i => evalCopyB1 (.eval2 1 i) (.eval2 2 i)
  | .eval2 ⟨2, _⟩ i => evalCopyB2 (.eval2 2 i) (.eval2 0 i)
  | .eval2 ⟨3, _⟩ i =>
      evalMoveAcc (.eval2 3 i)
        (if h : i.val + 1 < p₂.natDegree + 1 then .eval2 0 ⟨i.val + 1, h⟩ else .plain 22)
        (((List.range (p₂.natDegree + 1)).map p₂.coeff).reverse.getD i.val 0)
  | .finishClr b i =>
      clearStmt (scratchStk i) (.finishClr b i)
        (if h : i.val + 1 < 10 then .finishClr b ⟨i.val + 1, h⟩ else .finishBool b)
  | .finishBool b => .push (.inl .sOut) (fun _ => b) (.load (fun v => (none, v.2)) .halt)

private def mkFinTM {f : List Bool → List Bool} {V₂ : DecisionProblem}
    (p₁ p₂ : Polynomial ℕ)
    (cf : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := List Bool)).encode f)
    (cv : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode V₂) : FinTM2 :=
  { K := KAll cf.tm.K cv.tm.K
    kDecidableEq := @instDecidableEqSum MyStk (cf.tm.K ⊕ cv.tm.K) inferInstance
      (@instDecidableEqSum cf.tm.K cv.tm.K cf.tm.kDecidableEq cv.tm.kDecidableEq)
    kFin := @instFintypeSum MyStk (cf.tm.K ⊕ cv.tm.K) inferInstance
      (@instFintypeSum cf.tm.K cv.tm.K cf.tm.kFin cv.tm.kFin)
    k₀ := .inl .sIn
    k₁ := .inl .sOut
    Γ := ΓAll cf.tm.Γ cv.tm.Γ
    Λ := Lbl cf.tm.Λ cv.tm.Λ (p₁.natDegree + 1) (p₂.natDegree + 1)
    ΛFin := @instFintypeLbl cf.tm.Λ cv.tm.Λ cf.tm.ΛFin cv.tm.ΛFin (p₁.natDegree + 1) (p₂.natDegree + 1)
    main := .plain 0
    σ := σAll cf.tm.σ cv.tm.σ
    σFin := @instFintypeProd (Option Bool) (cf.tm.σ × cv.tm.σ) inferInstance
      (@instFintypeProd cf.tm.σ cv.tm.σ cf.tm.σFin cv.tm.σFin)
    initialState := (none, cf.tm.initialState, cv.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := mkM p₁ p₂ cf cv }

/- ### Helper for clean stack states -/

private def emptyStk {Kf Kv : Type} {Γf : Kf → Type} {Γv : Kv → Type} :
    ∀ k : KAll Kf Kv, List (ΓAll Γf Γv k) := fun _ => []

private lemma setStkF_eq {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k : KAll Kf Kv, List (ΓAll Γf Γv k)) (k₀ : Kf) (val : List (Γf k₀))
    (hF : ∀ k, S (.inr (.inl k)) = []) :
    Function.update S (.inr (.inl k₀)) val =
      setStkF S (Function.update (fun _ => []) k₀ val) := by
  funext x
  cases x with
  | inl _ => simp [Function.update, setStkF]
  | inr y =>
    cases y with
    | inl k =>
      by_cases h : k = k₀
      · subst h; simp [Function.update, setStkF]
      · simp [Function.update, setStkF, h, hF k]
    | inr _ => simp [Function.update, setStkF]

private lemma setStkV_eq {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k : KAll Kf Kv, List (ΓAll Γf Γv k)) (k₀ : Kv) (val : List (Γv k₀))
    (hV : ∀ k, S (.inr (.inr k)) = []) :
    Function.update S (.inr (.inr k₀)) val =
      setStkV S (Function.update (fun _ => []) k₀ val) := by
  funext x
  cases x with
  | inl _ => simp [Function.update, setStkV]
  | inr y =>
    cases y with
    | inl _ => simp [Function.update, setStkV]
    | inr k =>
      by_cases h : k = k₀
      · subst h; simp [Function.update, setStkV]
      · simp [Function.update, setStkV, h, hV k]

private lemma setStkF_halt_eq {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k : KAll Kf Kv, List (ΓAll Γf Γv k)) (k₁ : Kf) (val : List (Γf k₁))
    (hF : ∀ k, S (.inr (.inl k)) = []) :
    setStkF S (Function.update (fun _ => []) k₁ val) =
      Function.update S (.inr (.inl k₁)) val :=
  (setStkF_eq S k₁ val hF).symm

private lemma setStkV_halt_eq {Kf Kv : Type} [DecidableEq Kf] [DecidableEq Kv]
    {Γf : Kf → Type} {Γv : Kv → Type}
    (S : ∀ k : KAll Kf Kv, List (ΓAll Γf Γv k)) (k₁ : Kv) (val : List (Γv k₁))
    (hV : ∀ k, S (.inr (.inr k)) = []) :
    setStkV S (Function.update (fun _ => []) k₁ val) =
      Function.update S (.inr (.inr k₁)) val :=
  (setStkV_eq S k₁ val hV).symm

private lemma scratchStk_inj : Function.Injective scratchStk := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [scratchStk] at h ⊢

private lemma scratchStk_ne_sOut (i : Fin 10) : scratchStk i ≠ .sOut := by
  fin_cases i <;> simp [scratchStk]

private lemma run_finishClr {f : List Bool → List Bool} {V₂ : DecisionProblem}
    (p₁ p₂ : Polynomial ℕ)
    (cf : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := List Bool)).encode f)
    (cv : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode V₂)
    (b : Bool) (B : ℕ) (r : Option Bool)
    (S : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k))
    (hout : S (.inl .sOut) = [])
    (hF : ∀ k, S (.inr (.inl k)) = [])
    (hV : ∀ k, S (.inr (.inr k)) = [])
    (hB : ∀ i : Fin 10, (S (.inl (scratchStk i))).length ≤ B) :
    let tm := mkFinTM p₁ p₂ cf cv
    RunIn tm.m (10 * (B + 1) + 1)
      ⟨some (.finishClr b 0), (r, cf.tm.initialState, cv.tm.initialState), S⟩
      (haltList tm [b]) := by
  letI := cf.tm.kDecidableEq
  letI := cv.tm.kDecidableEq
  intro tm
  have hloop : ∀ (j : ℕ) (hj : j ≤ 10) (r₀ : Option Bool)
      (S₀ : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k)),
      S₀ (.inl .sOut) = [] →
      (∀ k, S₀ (.inr (.inl k)) = []) →
      (∀ k, S₀ (.inr (.inr k)) = []) →
      (∀ i : Fin 10, i.val < 10 - j → S₀ (.inl (scratchStk i)) = []) →
      (∀ i : Fin 10, (S₀ (.inl (scratchStk i))).length ≤ B) →
      RunIn tm.m (j * (B + 1) + 1)
        ⟨some (if h : 10 - j < 10 then .finishClr b ⟨10 - j, h⟩ else .finishBool b),
          (r₀, cf.tm.initialState, cv.tm.initialState), S₀⟩
        (haltList tm [b]) := by
    intro j
    induction j with
    | zero =>
      intro _ r₀ S₀ ho hF0 hV0 hcl _
      simp only [Nat.sub_zero, lt_irrefl, ↓reduceDIte, Nat.zero_mul, Nat.zero_add]
      apply RunIn.single
      have heq : (stepAux (tm.m (.finishBool b)) (r₀, cf.tm.initialState, cv.tm.initialState) S₀) =
          haltList tm [b] := by
        have hstep : stepAux (tm.m (.finishBool b)) (r₀, cf.tm.initialState, cv.tm.initialState) S₀ =
            ⟨none, (none, cf.tm.initialState, cv.tm.initialState),
              Function.update S₀ (.inl .sOut) (b :: S₀ (.inl .sOut))⟩ := by
          change (⟨none, (none, cf.tm.initialState, cv.tm.initialState),
            @Function.update (KAll cf.tm.K cv.tm.K) (fun k => List (ΓAll cf.tm.Γ cv.tm.Γ k))
              tm.decidableEqK S₀ (.inl .sOut) (b :: S₀ (.inl .sOut))⟩ : Cfg tm.Γ tm.Λ tm.σ) = _
          congr 1
        have hhalt : haltList tm [b] =
            ⟨none, (none, cf.tm.initialState, cv.tm.initialState),
              Function.update (fun _ => []) (.inl .sOut) [b]⟩ := by
          change (⟨none, (none, cf.tm.initialState, cv.tm.initialState), (haltList tm [b]).stk⟩ :
            Cfg tm.Γ tm.Λ tm.σ) = _
          rw [haltList_stk_eq tm [b]]
          congr 1
        rw [hstep, hhalt]
        congr 1
        funext k
        cases k with
        | inl s =>
          cases s with
          | sOut => simp only [Function.update, ho]; split_ifs <;> first | rfl | contradiction
          | sIn => simp [Function.update]; exact hcl ⟨0, by decide⟩ (by omega)
          | sZ => simp [Function.update]; exact hcl ⟨1, by decide⟩ (by omega)
          | sX1 => simp [Function.update]; exact hcl ⟨2, by decide⟩ (by omega)
          | sX => simp [Function.update]; exact hcl ⟨3, by decide⟩ (by omega)
          | sFx => simp [Function.update]; exact hcl ⟨4, by decide⟩ (by omega)
          | sTmp => simp [Function.update]; exact hcl ⟨5, by decide⟩ (by omega)
          | uArg => simp [Function.update]; exact hcl ⟨6, by decide⟩ (by omega)
          | uAcc => simp [Function.update]; exact hcl ⟨7, by decide⟩ (by omega)
          | uPow => simp [Function.update]; exact hcl ⟨8, by decide⟩ (by omega)
          | uTmp => simp [Function.update]; exact hcl ⟨9, by decide⟩ (by omega)
        | inr y => cases y with | inl k => simp [Function.update, hF0 k]; rfl | inr k => simp [Function.update, hV0 k]; rfl
      simp only [step, heq]
    | succ j ih =>
      intro hj r₀ S₀ ho hF0 hV0 hcl hB0
      let idx := 10 - (j + 1)
      have hidx : idx < 10 := by omega
      have hidx_succ : idx + 1 = 10 - j := by omega
      let iFin : Fin 10 := ⟨idx, hidx⟩
      let nextL : Lbl cf.tm.Λ cv.tm.Λ (p₁.natDegree + 1) (p₂.natDegree + 1) :=
        if h : idx + 1 < 10 then .finishClr b ⟨idx + 1, h⟩ else .finishBool b
      have hidx' : 10 - (j + 1) < 10 := hidx
      simp only [hidx', ↓reduceDIte]
      obtain ⟨r1, h1⟩ := run_clear (M := tm.m) (scratchStk iFin) (.finishClr b iFin) nextL
        (by simp [tm, mkFinTM, mkM, nextL, iFin]) (S₀ (.inl (scratchStk iFin)))
        r₀ cf.tm.initialState cv.tm.initialState S₀ rfl
      have h2 := ih (by omega) r1 (Function.update S₀ (.inl (scratchStk iFin)) [])
        (by simp [Function.update_of_ne (show (Sum.inl .sOut : KAll cf.tm.K cv.tm.K) ≠ .inl (scratchStk iFin) from
          fun e => scratchStk_ne_sOut iFin (Sum.inl.inj e).symm), ho])
        (by intro k; simp [hF0 k])
        (by intro k; simp [hV0 k])
        (by
          intro i hi
          by_cases he : i = iFin
          · subst he; simp
          · have hne : (Sum.inl (scratchStk i) : KAll cf.tm.K cv.tm.K) ≠ .inl (scratchStk iFin) :=
              fun e => he (scratchStk_inj (Sum.inl.inj e))
            rw [Function.update_of_ne hne]
            have hne_val : i.val ≠ idx := fun e => he (Fin.ext e)
            exact hcl i (by omega))
        (by
          intro i
          by_cases he : i = iFin
          · subst he; simp
          · have hne : (Sum.inl (scratchStk i) : KAll cf.tm.K cv.tm.K) ≠ .inl (scratchStk iFin) :=
              fun e => he (scratchStk_inj (Sum.inl.inj e))
            rw [Function.update_of_ne hne]
            exact hB0 i)
      have h2' : RunIn tm.m (j * (B + 1) + 1)
          ⟨some nextL, (r1, cf.tm.initialState, cv.tm.initialState),
            Function.update S₀ (.inl (scratchStk iFin)) []⟩
          (haltList tm [b]) := by
        have hnext_eq : nextL = if h : 10 - j < 10 then .finishClr b ⟨10 - j, h⟩ else .finishBool b := by
          dsimp only [nextL]
          by_cases h : 10 - j < 10
          · rw [dif_pos (by omega), dif_pos h]; congr 1; exact Fin.ext hidx_succ
          · rw [dif_neg (by omega), dif_neg h]
        rw [hnext_eq]
        exact h2
      have hlen : (S₀ (.inl (scratchStk iFin))).length ≤ B := hB0 iFin
      exact (h1.trans h2').mono (by rw [Nat.succ_mul]; omega)
  simpa using hloop 10 le_rfl r S hout hF hV (by intro i hi; omega) hB

/- ### Main poly-time proof for `V₂'` -/

private lemma composed_isPolyTime {f : List Bool → List Bool} {V₂ : DecisionProblem}
    (p₁ p₂ : Polynomial ℕ) (hf : IsPolyTime f) (hv : V₂ ∈ P) :
    IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => true
      | some (x₁, w₂) =>
        match undelimit x₁ with
        | none => false
        | some (x, w₁) =>
          if w₁.length ≤ p₁.eval (f x).length then
            if w₂.length ≤ p₂.eval (delimit (f x) ++ w₁).length then
              V₂ (delimit (delimit (f x) ++ w₁) ++ w₂)
            else true
          else false) := by
  obtain ⟨q, hq⟩ := tm2_output_length_poly hf
  rcases hf with ⟨cf⟩
  rcases hv with ⟨cv⟩
  letI := cf.tm.kDecidableEq
  letI := cv.tm.kDecidableEq
  let tm := mkFinTM p₁ p₂ cf cv
  let Q : Polynomial ℕ := q
  let R : Polynomial ℕ := C 2 * Q + C 1 + X
  let SL : Polynomial ℕ := C 2 * R + C 1 + X
  let P1b : Polynomial ℕ := p₁.comp (Q + C 1)
  let P2b : Polynomial ℕ := p₂.comp (R + C 1)
  let E1 : Polynomial ℕ := C (p₁.natDegree + 1) * (P1b * (C 3 * Q + C 4) + C 2)
  let E2 : Polynomial ℕ := C (p₂.natDegree + 1) * (P2b * (C 3 * R + C 4) + C 2)
  let Bm : Polynomial ℕ := X + Q + R + SL + P1b + P2b
  let Tclr : Polynomial ℕ := C 10 * (Bm + C 1) + C 1
  let Ttot : Polynomial ℕ :=
    C 40 * (Bm + C 1) + cf.time + E1 + E2 + cv.time.comp (C 3 * SL) + Tclr
  let target : List Bool → Bool := fun z =>
    match undelimit z with
    | none => true
    | some (x₁, w₂) =>
      match undelimit x₁ with
      | none => false
      | some (x, w₁) =>
        if w₁.length ≤ p₁.eval (f x).length then
          if w₂.length ≤ p₂.eval (delimit (f x) ++ w₁).length then
            V₂ (delimit (delimit (f x) ++ w₁) ++ w₂)
          else true
        else false
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Ttot
    outputsFun := fun z => by
      have hmap_in : List.map (Equiv.refl Bool).invFun (BitstringEncoding.toEncoding.encode z) = bitEncode z :=
        List.map_id _
      have hmap_out : List.map (Equiv.refl Bool).invFun (BitstringEncoding.toEncoding.encode (target z)) = [target z] :=
        List.map_id _
      have hlen_in : (BitstringEncoding.toEncoding.encode z).length = (bitEncode z).length := rfl
      rw [hlen_in]
      let N := (bitEncode z).length
      have hN : N = 3 * z.length := bitEncode_list_bool_length z
      have hz_le : z.length ≤ N := by omega
      let sf0 := cf.tm.initialState
      let sv0 := cv.tm.initialState
      have hrun : RunIn tm.m (Ttot.eval N) (initList tm (bitEncode z)) (haltList tm [target z]) := by
        let S0 : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k) := (initList tm (bitEncode z)).stk
        have hS0_in : S0 (.inl .sIn) = (z.map fun b => [true, b, false]).flatten.map id := by
          change bitEncode z = (z.map fun b => [true, b, false]).flatten.map id
          rw [List.map_id, bitEncode_list_bool_eq]
        have hS0_other : ∀ k : KAll cf.tm.K cv.tm.K, k ≠ .inl .sIn → S0 k = [] := by
          intro k hk; simp [S0, initList, tm, mkFinTM, hk]
        -- P0: decodeIn
        obtain ⟨r0, hp0⟩ := run_decode (M := tm.m) (.inl .sIn) id id (fun _ => rfl) (by simp)
          (.plain 0) (.plain 1) (by simp [tm, mkFinTM, mkM]) z [] none sf0 sv0 S0 hS0_in
          (hS0_other (.inl .sTmp) (by simp))
        let S1 : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k) := Function.update (Function.update S0 (.inl .sIn) []) (.inl .sTmp) z.reverse
        obtain ⟨r1, hp1⟩ := run_moveRevBool (M := tm.m) .sTmp .sZ rfl rfl (by decide)
          (.plain 1) (.plain 2) (by simp [tm, mkFinTM, mkM]) z.reverse [] r0 sf0 sv0 S1
          (by simp [S1, cast_eq]) (by simp [S1, hS0_other (.inl .sZ) (by simp)])
        let S2 : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k) := Function.update S0 (.inl .sIn) []
        let S2' : ∀ k : KAll cf.tm.K cv.tm.K, List (ΓAll cf.tm.Γ cv.tm.Γ k) := Function.update S2 (.inl .sZ) z
        have hS2_eq : Function.update (Function.update S1 (.inl .sTmp) []) (.inl .sZ)
            ((z.reverse.reverse ++ []).map (cast rfl)) = S2' := by
          funext i
          by_cases h1i : i = .inl .sZ
          · subst h1i; simp [S2']
          · by_cases h2i : i = .inl .sTmp
            · subst h2i; simp [S2', S2, h1i, hS0_other (.inl .sTmp) (by simp)]
            · simp [S2', S2, S1, Function.update_of_ne h1i, Function.update_of_ne h2i]
        have hp01 : RunIn tm.m (2 * z.length + 2)
            (initList tm (bitEncode z)) ⟨some (.plain 2), (r1, sf0, sv0), S2'⟩ := by
          have hcfg : initList tm (bitEncode z) = ⟨some (.plain 0), (none, sf0, sv0), S0⟩ := rfl
          rw [hcfg]
          rw [hS2_eq] at hp1
          simp only [List.append_nil] at hp0
          exact (RunIn.trans_d hp0 hp1).mono (by simp; omega)
        have hS2'_other : ∀ k, k ≠ .inl .sZ → S2' k = [] := by
          intro k hk
          by_cases hi : k = .inl .sIn
          · subst hi; simp [S2', S2]
          · simp [S2', S2, Function.update_of_ne hk, Function.update_of_ne hi, hS0_other k hi]
        -- helper bounds
        have hQm : ∀ {a}, a ≤ N → q.eval a ≤ Q.eval N := fun h => eval_mono_nat q h
        have hBm_ge : N + Q.eval N + R.eval N + SL.eval N + P1b.eval N + P2b.eval N = Bm.eval N := by
          simp [Bm]
        have hE1_val : E1.eval N =
            (p₁.natDegree + 1) * (P1b.eval N * (3 * Q.eval N + 4) + 2) := by simp [E1]
        have hE2_val : E2.eval N =
            (p₂.natDegree + 1) * (P2b.eval N * (3 * R.eval N + 4) + 2) := by simp [E2]
        have hTclr_val : Tclr.eval N = 10 * (Bm.eval N + 1) + 1 := by simp [Tclr]
        have hTtot_val : Ttot.eval N =
            40 * (Bm.eval N + 1) + cf.time.eval N + E1.eval N + E2.eval N +
              cv.time.eval (3 * SL.eval N) + Tclr.eval N := by
          simp [Ttot, Polynomial.eval_comp]
        -- P1: splitZ
        cases huz : undelimit z with
        | none =>
          have htgt : target z = true := by simp [target, huz]
          obtain ⟨r2, Sbad, hp2, hpres, hlz, hlt⟩ :=
            run_split_none (M := tm.m) .sZ rfl (by decide) (.plain 2) (.plain 3) (.finishClr true 0)
              (by simp [tm, mkFinTM, mkM]) z.length z [] le_rfl r1 sf0 sv0 S2'
              (by simp [S2']) (by simp [hS2'_other (.inl .sTmp) (by simp)]) huz
          have hp_clr := run_finishClr p₁ p₂ cf cv true (Bm.eval N) r2 Sbad
            (by rw [hpres _ (by simp) (by simp)]; exact hS2'_other _ (by simp))
            (by intro k; rw [hpres _ (by simp) (by simp)]; exact hS2'_other _ (by simp))
            (by intro k; rw [hpres _ (by simp) (by simp)]; exact hS2'_other _ (by simp))
            (by
              intro i
              fin_cases i <;> simp [scratchStk]
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · omega
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · simp at hlt; omega
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp
              · rw [hpres _ (by simp) (by simp), hS2'_other _ (by simp)]; simp)
          rw [htgt]
          exact (((RunIn.of_decEq hp01).trans (RunIn.of_decEq hp2)).trans (RunIn.of_decEq hp_clr)).mono (by rw [hTtot_val, hTclr_val]; omega)
        | some pr =>
          rcases pr with ⟨x₁, w₂⟩
          have hlen_z : 2 * x₁.length + 1 + w₂.length = z.length := undelimit_length_eq huz
          have hdz : delimit x₁ ++ w₂ = z := delimit_append_of_undelimit huz
          obtain ⟨r2, hp2⟩ := run_split_some (M := tm.m) .sZ rfl (by decide)
            (.plain 2) (.plain 3) (.finishClr true 0) (by simp [tm, mkFinTM, mkM])
            x₁ w₂ [] r1 sf0 sv0 S2' (by simp [S2', hdz])
            (by simp [hS2'_other (.inl .sTmp) (by simp)])
          let S3 := Function.update (Function.update S2' (.inl .sZ) w₂) (.inl .sTmp) x₁.reverse
          obtain ⟨r3, hp3⟩ := run_moveRevBool (M := tm.m) .sTmp .sX1 rfl rfl (by decide)
            (.plain 3) (.plain 4) (by simp [tm, mkFinTM, mkM]) x₁.reverse [] r2 sf0 sv0 S3
            (by simp [S3]) (by simp [S3, hS2'_other (.inl .sX1) (by simp)])
          let S4 := Function.update (Function.update S2' (.inl .sZ) w₂) (.inl .sX1) x₁
          have hS4_eq : Function.update (Function.update S3 (.inl .sTmp) []) (.inl .sX1)
              ((x₁.reverse.reverse ++ []).map (cast rfl)) = S4 := by
            funext i
            by_cases h1i : i = .inl .sX1
            · subst h1i; simp [S4]
            · by_cases h2i : i = .inl .sTmp
              · subst h2i; simp [S4, h1i, hS2'_other (.inl .sTmp) (by simp)]
              · simp [S4, S3, Function.update_of_ne h1i, Function.update_of_ne h2i]
          have hp23 : RunIn tm.m (2 * x₁.length + 2)
              ⟨some (.plain 2), (r1, sf0, sv0), S2'⟩
              ⟨some (.plain 4), (r3, sf0, sv0), S4⟩ := by
            rw [hS4_eq] at hp3
            simp only [List.append_nil, map_cast_eq_self] at hp2
            exact (RunIn.trans_d hp2 hp3).mono (by simp only [List.length_reverse]; omega)
          have hS4_other : ∀ k, k ≠ .inl .sZ → k ≠ .inl .sX1 → S4 k = [] := by
            intro k h1 h2; simp [S4, Function.update_of_ne h1, Function.update_of_ne h2, hS2'_other k h1]
          -- P2: splitX1
          cases hux : undelimit x₁ with
          | none =>
            have htgt : target z = false := by simp [target, huz, hux]
            obtain ⟨r4, Sbad, hp4, hpres, hlx, hlt⟩ :=
              run_split_none (M := tm.m) .sX1 rfl (by decide) (.plain 4) (.plain 5) (.finishClr false 0)
                (by simp [tm, mkFinTM, mkM]) x₁.length x₁ [] le_rfl r3 sf0 sv0 S4
                (by simp [S4]) (by simp [hS4_other (.inl .sTmp) (by simp) (by simp)]) hux
            have hp_clr := run_finishClr p₁ p₂ cf cv false (Bm.eval N) r4 Sbad
              (by rw [hpres _ (by simp) (by simp)]; exact hS4_other _ (by simp) (by simp))
              (by intro k; rw [hpres _ (by simp) (by simp)]; exact hS4_other _ (by simp) (by simp))
              (by intro k; rw [hpres _ (by simp) (by simp)]; exact hS4_other _ (by simp) (by simp))
              (by
                intro i
                fin_cases i <;> simp [scratchStk]
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · rw [hpres _ (by simp) (by simp)]; simp [S4]; omega
                · omega
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · simp at hlt; omega
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp
                · rw [hpres _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; simp)
            rw [htgt]
            exact ((((RunIn.of_decEq hp01).trans (RunIn.of_decEq hp23)).trans (RunIn.of_decEq hp4)).trans (RunIn.of_decEq hp_clr)).mono
              (by rw [hTtot_val, hTclr_val]; omega)
          | some pr2 =>
            rcases pr2 with ⟨x, w₁⟩
            have hlen_x : 2 * x.length + 1 + w₁.length = x₁.length := undelimit_length_eq hux
            have hdx : delimit x ++ w₁ = x₁ := delimit_append_of_undelimit hux
            obtain ⟨r4, hp4⟩ := run_split_some (M := tm.m) .sX1 rfl (by decide)
              (.plain 4) (.plain 5) (.finishClr false 0) (by simp [tm, mkFinTM, mkM])
              x w₁ [] r3 sf0 sv0 S4 (by simp [S4, hdx])
              (by simp [hS4_other (.inl .sTmp) (by simp) (by simp)])
            let S5 := Function.update (Function.update S4 (.inl .sX1) w₁) (.inl .sTmp) x.reverse
            obtain ⟨r5, hp5⟩ := run_moveRevBool (M := tm.m) .sTmp .sX rfl rfl (by decide)
              (.plain 5) (.plain 6) (by simp [tm, mkFinTM, mkM]) x.reverse [] r4 sf0 sv0 S5
              (by simp [S5]) (by simp [S5, hS4_other (.inl .sX) (by simp) (by simp)])
            let S6 := Function.update (Function.update S4 (.inl .sX1) w₁) (.inl .sX) x
            have hS6_eq : Function.update (Function.update S5 (.inl .sTmp) []) (.inl .sX)
                ((x.reverse.reverse ++ []).map (cast rfl)) = S6 := by
              funext i
              by_cases h1i : i = .inl .sX
              · subst h1i; simp [S6]
              · by_cases h2i : i = .inl .sTmp
                · subst h2i; simp [S6, h1i, hS4_other (.inl .sTmp) (by simp) (by simp)]
                · simp [S6, S5, Function.update_of_ne h1i, Function.update_of_ne h2i]
            have hS6_other : ∀ k, k ≠ .inl .sZ → k ≠ .inl .sX1 → k ≠ .inl .sX → S6 k = [] := by
              intro k h1 h2 h3
              simp [S6, Function.update_of_ne h1, Function.update_of_ne h2,
                Function.update_of_ne h3, hS4_other k h1 h2]
            -- P3: moveXToTmp, encodeF, callF, decodeF, moveRev sTmp->sFx
            obtain ⟨r6, hp6⟩ := run_moveRevBool (M := tm.m) .sX .sTmp rfl rfl (by decide)
              (.plain 6) (.plain 7) (by simp [tm, mkFinTM, mkM]) x [] r5 sf0 sv0 S6
              (by simp [S6]) (by simp [hS6_other (.inl .sTmp) (by simp) (by simp) (by simp)])
            let S7 := Function.update (Function.update S6 (.inl .sX) []) (.inl .sTmp) x.reverse
            obtain ⟨r7, hp7⟩ := run_encode (M := tm.m) (.inr (.inl cf.tm.k₀)) cf.inputAlphabet.invFun
              (by simp) (.plain 7) (.callF cf.tm.main) (by simp [tm, mkFinTM, mkM])
              x.reverse [] r6 sf0 sv0 S7 (by simp [S7])
              (by simp [S7, hS6_other (.inr (.inl cf.tm.k₀)) (by simp) (by simp) (by simp)])
            let SbaseF := Function.update S6 (.inl .sX) []
            have hSbaseF_other : ∀ k, k ≠ .inl .sZ → k ≠ .inl .sX1 → SbaseF k = [] := by
              intro k h1 h2
              by_cases h3 : k = .inl .sX
              · subst h3; simp [SbaseF]
              · simp [SbaseF, Function.update_of_ne h3, hS6_other k h1 h2 h3]
            have hS8_eq : Function.update (Function.update S7 (.inl .sTmp) []) (.inr (.inl cf.tm.k₀))
                ((x.reverse.reverse.map fun b => [true, b, false]).flatten.map
                  cf.inputAlphabet.invFun ++ []) =
                setStkF SbaseF (initList cf.tm (List.map cf.inputAlphabet.invFun (bitEncode x))).stk := by
              simp only [List.reverse_reverse, List.append_nil, ← bitEncode_list_bool_eq]
              rw [initList_stk_eq, ← setStkF_eq SbaseF cf.tm.k₀ _ (fun k => hSbaseF_other _ (by simp) (by simp))]
              funext i
              by_cases h1i : i = .inr (.inl cf.tm.k₀)
              · subst h1i; simp
              · by_cases h2i : i = .inl .sTmp
                · subst h2i; simp [SbaseF, h1i, hS6_other (.inl .sTmp) (by simp) (by simp) (by simp)]
                · simp [S7, SbaseF, Function.update_of_ne h1i, Function.update_of_ne h2i]
            have hf_out := cf.outputsFun x
            have hf_step : hf_out.steps ≤ cf.time.eval N := by
              have h1 := hf_out.steps_le_m
              have h2 : (bitEncode x).length ≤ N := by rw [bitEncode_list_bool_length]; omega
              exact h1.trans (eval_mono_nat cf.time h2)
            have hp_callF : RunIn tm.m (cf.time.eval N)
                ⟨some (.callF cf.tm.main), (r7, sf0, sv0),
                  setStkF SbaseF (initList cf.tm (List.map cf.inputAlphabet.invFun (bitEncode x))).stk⟩
                ⟨some (.plain 8), (r7, sf0, sv0),
                  setStkF SbaseF (haltList cf.tm (List.map cf.inputAlphabet.invFun (bitEncode (f x)) |> fun _ =>
                    List.map cf.outputAlphabet.invFun (bitEncode (f x)))).stk⟩ := by
              refine ⟨hf_out.steps, hf_step, ?_⟩
              exact run_embedF tm.m cf.tm.m .callF (.plain 8)
                (fun l => by simp [tm, mkFinTM, mkM]) r7 sv0 SbaseF hf_out.evals_in_steps
            have hS8_post : setStkF SbaseF
                (haltList cf.tm (List.map cf.outputAlphabet.invFun (bitEncode (f x)))).stk =
                Function.update SbaseF (.inr (.inl cf.tm.k₁))
                  (List.map cf.outputAlphabet.invFun (bitEncode (f x))) := by
              rw [haltList_stk_eq]
              exact setStkF_halt_eq SbaseF cf.tm.k₁ _ (fun k => hSbaseF_other _ (by simp) (by simp))
            let S9 := Function.update SbaseF (.inr (.inl cf.tm.k₁))
              (((f x).map fun b => [true, b, false]).flatten.map cf.outputAlphabet.invFun)
            obtain ⟨r8, hp8⟩ := run_decode (M := tm.m) (.inr (.inl cf.tm.k₁))
              cf.outputAlphabet.toFun cf.outputAlphabet.invFun
              (fun b => cf.outputAlphabet.apply_symm_apply b) (by simp)
              (.plain 8) (.plain 9) (by simp [tm, mkFinTM, mkM]) (f x) [] r7 sf0 sv0 S9
              (by simp [S9]) (by simp [S9, hSbaseF_other (.inl .sTmp) (by simp) (by simp)])
            let S10 := Function.update (Function.update S9 (.inr (.inl cf.tm.k₁)) [])
              (.inl .sTmp) (f x).reverse
            obtain ⟨r9, hp9⟩ := run_moveRevBool (M := tm.m) .sTmp .sFx rfl rfl (by decide)
              (.plain 9) (.plain 10) (by simp [tm, mkFinTM, mkM]) (f x).reverse [] r8 sf0 sv0 S10
              (by simp [S10]) (by simp [S10, S9, hSbaseF_other (.inl .sFx) (by simp) (by simp)])
            let S10' := Function.update SbaseF (.inl .sFx) (f x)
            have hS10'_eq : Function.update (Function.update S10 (.inl .sTmp) []) (.inl .sFx)
                (((f x).reverse.reverse ++ []).map (cast rfl)) = S10' := by
              funext i
              by_cases h1i : i = .inl .sFx
              · subst h1i; simp [S10']
              · by_cases h2i : i = .inl .sTmp
                · subst h2i; simp [S10', h1i, hSbaseF_other (.inl .sTmp) (by simp) (by simp)]
                · by_cases h3i : i = .inr (.inl cf.tm.k₁)
                  · subst h3i; simp [S10', S10, h1i, h2i, hSbaseF_other (.inr (.inl cf.tm.k₁)) (by simp) (by simp)]
                  · simp [S10', S10, S9, Function.update_of_ne h1i, Function.update_of_ne h2i,
                      Function.update_of_ne h3i]
            have hfx_le : (f x).length ≤ Q.eval N := (hq x).trans (hQm (by omega))
            have hp_F : RunIn tm.m (4 * x.length + 4 + cf.time.eval N + 2 * (f x).length + 2)
                ⟨some (.plain 4), (r3, sf0, sv0), S4⟩
                ⟨some (.plain 10), (r9, sf0, sv0), S10'⟩ := by
              rw [hS6_eq] at hp5
              rw [hS8_eq] at hp7
              rw [hS8_post] at hp_callF
              rw [hS10'_eq] at hp9
              simp only [List.append_nil, map_cast_eq_self] at hp4 hp6 hp8
              simp only [bitEncode_list_bool_eq] at hp_callF
              have hstep1 := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp4 hp5) (RunIn.trans_d (d₃ := tm.decidableEqK) hp6 hp7)
              have hstep2 := RunIn.trans_d (d₃ := tm.decidableEqK) hp_callF hp8
              have hstep3 := RunIn.trans_d (d₃ := tm.decidableEqK) hstep2 hp9
              rw [← bitEncode_list_bool_eq] at hstep3
              have htot := RunIn.trans_d (d₃ := tm.decidableEqK) hstep1 hstep3
              exact htot.mono (by simp only [List.length_reverse]; omega)
            have hS10'_other : ∀ k, k ≠ .inl .sZ → k ≠ .inl .sX1 → k ≠ .inl .sFx → S10' k = [] := by
              intro k h1 h2 h3
              simp [S10', Function.update_of_ne h3, hSbaseF_other k h1 h2]
            -- P4: measure |fx|, eval p₁, measure |w₁|, cmp
            obtain ⟨r10, hp10⟩ := run_measLen1 (M := tm.m) .sFx rfl (by decide) false
              (.plain 10) (.plain 11) (by simp [tm, mkFinTM, mkM]) (f x) [] 0 r9 sf0 sv0 S10'
              (by simp [S10']) (by simp [hS10'_other (.inl .sTmp) (by simp) (by simp) (by simp)])
              (by simp [hS10'_other (.inl .uArg) (by simp) (by simp) (by simp)])
            let S11 := Function.update
              (Function.update (Function.update S10' (.inl .sFx) []) (.inl .sTmp) (f x).reverse)
              (.inl .uArg) (List.replicate (f x).length ())
            obtain ⟨r11, hp11⟩ := run_moveRevBool (M := tm.m) .sTmp .sFx rfl rfl (by decide)
              (.plain 11) (.eval1 0 ⟨0, Nat.succ_pos _⟩) (by simp [tm, mkFinTM, mkM])
              (f x).reverse [] r10 sf0 sv0 S11 (by simp [S11]) (by simp [S11])
            let S11' := Function.update S10' (.inl .uArg) (List.replicate (f x).length ())
            have hS11'_eq : Function.update (Function.update S11 (.inl .sTmp) []) (.inl .sFx)
                (((f x).reverse.reverse ++ []).map (cast rfl)) = S11' := by
              funext i
              by_cases h1i : i = .inl .sFx
              · subst h1i; simp [S11', S10']
              · by_cases h2i : i = .inl .sTmp
                · subst h2i; simp [S11', h1i, hS10'_other (.inl .sTmp) (by simp) (by simp) (by simp)]
                · by_cases h3i : i = .inl .uArg <;> simp [S11', S11, Function.update, h1i, h2i, h3i]
            obtain ⟨r11e, hp11e⟩ := run_evalPoly (M := tm.m) p₁
              (fun i => .eval1 0 i) (fun i => .eval1 1 i)
              (fun i => .eval1 2 i) (fun i => .eval1 3 i) (.plain 12)
              (fun i => by simp [tm, mkFinTM, mkM])
              (fun i => by simp [tm, mkFinTM, mkM])
              (fun i => by simp [tm, mkFinTM, mkM])
              (fun i => by simp [tm, mkFinTM, mkM])
              (f x).length r11 sf0 sv0 S11'
              (by simp [S11'])
              (by simp [S11', hS10'_other (.inl .uAcc) (by simp) (by simp) (by simp)])
              (by simp [S11', hS10'_other (.inl .uPow) (by simp) (by simp) (by simp)])
              (by simp [S11', hS10'_other (.inl .uTmp) (by simp) (by simp) (by simp)])
            let S12 := Function.update S11' (.inl .uAcc) (List.replicate (p₁.eval (f x).length) ())
            obtain ⟨r12, hp12⟩ := run_measLen1 (M := tm.m) .sX1 rfl (by decide) true
              (.plain 12) (.plain 13) (by simp [tm, mkFinTM, mkM]) w₁ [] 0 r11e sf0 sv0 S12
              (by simp [S12, S11', S10', SbaseF, S6, S4])
              (by simp [S12, S11', hS10'_other (.inl .sTmp) (by simp) (by simp) (by simp)])
              (by simp [S12, S11', hS10'_other (.inl .uPow) (by simp) (by simp) (by simp)])
            let S13 := Function.update
              (Function.update (Function.update S12 (.inl .sX1) []) (.inl .sTmp) w₁.reverse)
              (.inl .uPow) (List.replicate w₁.length ())
            obtain ⟨r13, hp13⟩ := run_moveRevBool (M := tm.m) .sTmp .sX1 rfl rfl (by decide)
              (.plain 13) (.plain 14) (by simp [tm, mkFinTM, mkM]) w₁.reverse [] r12 sf0 sv0 S13
              (by simp [S13]) (by simp [S13])
            let S14 := Function.update S12 (.inl .uPow) (List.replicate w₁.length ())
            have hS14_eq : Function.update (Function.update S13 (.inl .sTmp) []) (.inl .sX1)
                ((w₁.reverse.reverse ++ []).map (cast rfl)) = S14 := by
              funext i
              by_cases h1i : i = .inl .sX1
              · subst h1i; simp [S14, S12, S11', S10', SbaseF, S6, S4]
              · by_cases h2i : i = .inl .sTmp
                · subst h2i; simp [S14, S12, S11', h1i, hS10'_other (.inl .sTmp) (by simp) (by simp) (by simp)]
                · by_cases h3i : i = .inl .uPow <;> simp [S14, S13, S12, Function.update, h1i, h2i, h3i]
            have hp1_le : p₁.eval (f x).length ≤ P1b.eval N := by
              simp only [P1b, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C]
              exact eval_mono_nat p₁ (by omega)
            have hE1_le : (p₁.natDegree + 1) * (p₁.eval ((f x).length + 1) * (3 * (f x).length + 4) + 2) ≤
                E1.eval N := by
              rw [hE1_val]
              have hpe : p₁.eval ((f x).length + 1) ≤ P1b.eval N := by
                simp only [P1b, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C]
                exact eval_mono_nat p₁ (by omega)
              exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
                (Nat.mul_le_mul hpe (by omega)) 2)
            have hp_P4 : RunIn tm.m (2 * (f x).length + 2 + E1.eval N + 2 * w₁.length + 2)
                ⟨some (.plain 10), (r9, sf0, sv0), S10'⟩
                ⟨some (.plain 14), (r13, sf0, sv0), S14⟩ := by
              rw [hS11'_eq] at hp11
              rw [hS14_eq] at hp13
              simp only [List.append_nil, map_cast_eq_self] at hp10 hp12
              have htot := RunIn.trans_d (d₃ := tm.decidableEqK)
                (RunIn.trans_d (d₃ := tm.decidableEqK) hp10 hp11)
                (RunIn.trans_d (d₃ := tm.decidableEqK) (hp11e.mono hE1_le)
                  (RunIn.trans_d (d₃ := tm.decidableEqK) hp12 hp13))
              exact htot.mono (by simp only [List.length_reverse]; omega)
            have hcmp1 := run_cmpLe (M := tm.m) (.plain 14) (.plain 15) (.finishClr false 0)
              (by simp [tm, mkFinTM, mkM]) w₁.length (p₁.eval (f x).length) r13 sf0 sv0 S14
              (by simp [S14]) (by simp [S14, S12])
            by_cases hw1 : w₁.length ≤ p₁.eval (f x).length
            · -- P4 passed; clear uArg, uAcc, build y₁
              obtain ⟨r14, hp14⟩ := hcmp1.1 hw1
              let S15 := Function.update (Function.update S14 (.inl .uPow) []) (.inl .uAcc)
                (List.replicate (p₁.eval (f x).length - w₁.length) ())
              obtain ⟨r15, hp15⟩ := run_clear (M := tm.m) .uArg (.plain 15) (.plain 16)
                (by simp [tm, mkFinTM, mkM]) (List.replicate (f x).length ()) r14 sf0 sv0 S15
                (by simp [S15, S14, S12, S11'])
              let S16 := Function.update S15 (.inl .uArg) []
              obtain ⟨r16, hp16⟩ := run_clear (M := tm.m) .uAcc (.plain 16) (.plain 17)
                (by simp [tm, mkFinTM, mkM]) (List.replicate (p₁.eval (f x).length - w₁.length) ()) r15 sf0 sv0 S16
                (by simp [S16, S15])
              let S17 := Function.update S16 (.inl .uAcc) []
              -- P5: build y₁ := delimit (f x) ++ w₁ onto sX1
              obtain ⟨r17, hp17⟩ := run_moveRevBool (M := tm.m) .sFx .sTmp rfl rfl (by decide)
                (.plain 17) (.plain 18) (by simp [tm, mkFinTM, mkM]) (f x) [] r16 sf0 sv0 S17
                (by simp [S17, S16, S15, S14, S12, S11', S10'])
                (by simp [S17, S16, S15, S14, S12, S11', hS10'_other (.inl .sTmp) (by simp) (by simp) (by simp)])
              let S18 := Function.update (Function.update S17 (.inl .sFx) []) (.inl .sTmp) (f x).reverse
              let S19 := Function.update S18 (.inl .sX1) (false :: w₁)
              have hp18 : RunIn tm.m 1 ⟨some (.plain 18), (r17, sf0, sv0), S18⟩
                  ⟨some (.plain 19), (r17, sf0, sv0), S19⟩ :=
                RunIn.single (M := tm.m) (by
                  simp only [step, tm, mkFinTM, mkM, stepAux]
                  congr 2)
              obtain ⟨r19, hp19⟩ := run_delLoop (M := tm.m) .sX1 rfl (by decide)
                (.plain 19) (.plain 20) (by simp [tm, mkFinTM, mkM]) (f x).reverse (false :: w₁)
                r17 sf0 sv0 S19 (by simp [S19, S18]) (by simp [S19])
              let y₁ := delimit (f x) ++ w₁
              have hdel_fx : (((f x).reverse.reverse.map fun b => [true, b]).flatten ++ false :: w₁) = y₁ := by
                simp only [List.reverse_reverse, y₁]
                induction (f x) with
                | nil => rfl
                | cons b bs ih => simp [delimit, ih]
              let S20 := Function.update (Function.update SbaseF (.inl .sZ) w₂) (.inl .sX1) y₁
              have hS20_eq : Function.update (Function.update S19 (.inl .sTmp) []) (.inl .sX1)
                  ((((f x).reverse.reverse.map fun b => [true, b]).flatten ++ false :: w₁).map (cast rfl)) = S20 := by
                rw [hdel_fx]
                funext i
                by_cases h1i : i = .inl .sX1
                · subst h1i; simp [S20]
                · by_cases h2i : i = .inl .sZ
                  · subst h2i; simp [S20, h1i, S19, S18, S17, S16, S15, S14, S12, S11', S10', SbaseF, S6, S4]
                  · simp [S20, Function.update_of_ne h1i, Function.update_of_ne h2i]
                    by_cases h3i : i = .inl .sTmp
                    · subst h3i; simp [hSbaseF_other _ h2i h1i]
                    · by_cases h4i : i = .inl .sFx
                      · subst h4i; simp [S19, S18, h1i, h3i, hSbaseF_other _ h2i h1i]
                      · by_cases h5i : i = .inl .uAcc
                        · subst h5i; simp [S19, S18, S17, h1i, h3i, h4i, hSbaseF_other _ h2i h1i]
                        · by_cases h6i : i = .inl .uArg
                          · subst h6i; simp [S19, S18, S17, S16, h1i, h3i, h4i, h5i, hSbaseF_other _ h2i h1i]
                          · by_cases h7i : i = .inl .uPow
                            · subst h7i; simp [S19, S18, S17, S16, S15, h1i, h3i, h4i, h5i, h6i, hSbaseF_other _ h2i h1i]
                            · simp [S19, S18, S17, S16, S15, S14, S12, S11', S10',
                                Function.update_of_ne h1i, Function.update_of_ne h3i,
                                Function.update_of_ne h4i, Function.update_of_ne h5i,
                                Function.update_of_ne h6i, Function.update_of_ne h7i]
              have hy1_len : y₁.length ≤ R.eval N := by
                have : y₁.length = 2 * (f x).length + 1 + w₁.length := by simp [y₁]
                have hR : R.eval N = 2 * Q.eval N + 1 + N := by simp [R]
                omega
              have hS20_other : ∀ k, k ≠ .inl .sZ → k ≠ .inl .sX1 → S20 k = [] := by
                intro k h1 h2; simp [S20, Function.update_of_ne h1, Function.update_of_ne h2, hSbaseF_other k h1 h2]
              -- P6: measure |y₁|, eval p₂, measure |w₂|, cmp
              obtain ⟨r20, hp20⟩ := run_measLen1 (M := tm.m) .sX1 rfl (by decide) false
                (.plain 20) (.plain 21) (by simp [tm, mkFinTM, mkM]) y₁ [] 0 r19 sf0 sv0 S20
                (by simp [S20]) (by simp [hS20_other (.inl .sTmp) (by simp) (by simp)])
                (by simp [hS20_other (.inl .uArg) (by simp) (by simp)])
              let S21 := Function.update
                (Function.update (Function.update S20 (.inl .sX1) []) (.inl .sTmp) y₁.reverse)
                (.inl .uArg) (List.replicate y₁.length ())
              obtain ⟨r21, hp21⟩ := run_moveRevBool (M := tm.m) .sTmp .sX1 rfl rfl (by decide)
                (.plain 21) (.eval2 0 ⟨0, Nat.succ_pos _⟩) (by simp [tm, mkFinTM, mkM])
                y₁.reverse [] r20 sf0 sv0 S21 (by simp [S21]) (by simp [S21])
              let S21' := Function.update S20 (.inl .uArg) (List.replicate y₁.length ())
              have hS21'_eq : Function.update (Function.update S21 (.inl .sTmp) []) (.inl .sX1)
                  ((y₁.reverse.reverse ++ []).map (cast rfl)) = S21' := by
                funext i
                by_cases h1i : i = .inl .sX1
                · subst h1i; simp [S21', S20]
                · by_cases h2i : i = .inl .sTmp
                  · subst h2i; simp [S21', h1i, hS20_other (.inl .sTmp) (by simp) (by simp)]
                  · by_cases h3i : i = .inl .uArg <;> simp [S21', S21, Function.update, h1i, h2i, h3i]
              obtain ⟨r21e, hp21e⟩ := run_evalPoly (M := tm.m) p₂
                (fun i => .eval2 0 i) (fun i => .eval2 1 i)
                (fun i => .eval2 2 i) (fun i => .eval2 3 i) (.plain 22)
                (fun i => by simp [tm, mkFinTM, mkM])
                (fun i => by simp [tm, mkFinTM, mkM])
                (fun i => by simp [tm, mkFinTM, mkM])
                (fun i => by simp [tm, mkFinTM, mkM])
                y₁.length r21 sf0 sv0 S21'
                (by simp [S21'])
                (by simp [S21', hS20_other (.inl .uAcc) (by simp) (by simp)])
                (by simp [S21', hS20_other (.inl .uPow) (by simp) (by simp)])
                (by simp [S21', hS20_other (.inl .uTmp) (by simp) (by simp)])
              let S22 := Function.update S21' (.inl .uAcc) (List.replicate (p₂.eval y₁.length) ())
              obtain ⟨r22, hp22⟩ := run_measLen1 (M := tm.m) .sZ rfl (by decide) true
                (.plain 22) (.plain 23) (by simp [tm, mkFinTM, mkM]) w₂ [] 0 r21e sf0 sv0 S22
                (by simp [S22, S21', S20])
                (by simp [S22, S21', hS20_other (.inl .sTmp) (by simp) (by simp)])
                (by simp [S22, S21', hS20_other (.inl .uPow) (by simp) (by simp)])
              let S23 := Function.update
                (Function.update (Function.update S22 (.inl .sZ) []) (.inl .sTmp) w₂.reverse)
                (.inl .uPow) (List.replicate w₂.length ())
              obtain ⟨r23, hp23b⟩ := run_moveRevBool (M := tm.m) .sTmp .sZ rfl rfl (by decide)
                (.plain 23) (.plain 24) (by simp [tm, mkFinTM, mkM]) w₂.reverse [] r22 sf0 sv0 S23
                (by simp [S23]) (by simp [S23])
              let S24 := Function.update S22 (.inl .uPow) (List.replicate w₂.length ())
              have hS24_eq : Function.update (Function.update S23 (.inl .sTmp) []) (.inl .sZ)
                  ((w₂.reverse.reverse ++ []).map (cast rfl)) = S24 := by
                funext i
                by_cases h1i : i = .inl .sZ
                · subst h1i; simp [S24, S22, S21', S20]
                · by_cases h2i : i = .inl .sTmp
                  · subst h2i; simp [S24, S22, S21', h1i, hS20_other (.inl .sTmp) (by simp) (by simp)]
                  · by_cases h3i : i = .inl .uPow <;> simp [S24, S23, S22, Function.update, h1i, h2i, h3i]
              have hp2_le : p₂.eval y₁.length ≤ P2b.eval N := by
                simp only [P2b, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C]
                exact eval_mono_nat p₂ (by omega)
              have hE2_le : (p₂.natDegree + 1) * (p₂.eval (y₁.length + 1) * (3 * y₁.length + 4) + 2) ≤
                  E2.eval N := by
                rw [hE2_val]
                have hpe : p₂.eval (y₁.length + 1) ≤ P2b.eval N := by
                  simp only [P2b, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C]
                  exact eval_mono_nat p₂ (by omega)
                exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
                  (Nat.mul_le_mul hpe (by omega)) 2)
              have hcmp2 := run_cmpLe (M := tm.m) (.plain 24) (.plain 25) (.finishClr true 0)
                (by simp [tm, mkFinTM, mkM]) w₂.length (p₂.eval y₁.length) r23 sf0 sv0 S24
                (by simp [S24]) (by simp [S24, S22])
              have hp_mid : RunIn tm.m
                  ((2 * z.length + 2) + (2 * x₁.length + 2) +
                    (4 * x.length + 4 + cf.time.eval N + 2 * (f x).length + 2) +
                    (2 * (f x).length + 2 + E1.eval N + 2 * w₁.length + 2) +
                    (w₁.length + 1 + (f x).length + 1 + (p₁.eval (f x).length - w₁.length) + 1) +
                    (2 * (f x).length + 3) +
                    (2 * y₁.length + 2 + E2.eval N + 2 * w₂.length + 2))
                  (initList tm (bitEncode z)) ⟨some (.plain 24), (r23, sf0, sv0), S24⟩ := by
                rw [hS20_eq] at hp19
                rw [hS21'_eq] at hp21
                rw [hS24_eq] at hp23b
                simp only [List.append_nil, map_cast_eq_self] at hp17 hp20 hp22
                have hA := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp01 hp23) hp_F) hp_P4
                have hB := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp14 hp15) hp16)
                  (RunIn.trans_d (d₃ := tm.decidableEqK) hp17 (RunIn.trans_d (d₃ := tm.decidableEqK) hp18 hp19))
                have hC := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp20 hp21) (hp21e.mono hE2_le)
                have hD := RunIn.trans_d (d₃ := tm.decidableEqK) hC (RunIn.trans_d (d₃ := tm.decidableEqK) hp22 hp23b)
                have htot := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hA hB) hD
                exact htot.mono (by simp only [List.length_reverse, List.length_replicate]; omega)
              by_cases hw2 : w₂.length ≤ p₂.eval y₁.length
              · -- P6 passed; clear uArg, uAcc, build z₂, call V₂, finishV
                have htgt : target z = V₂ (delimit y₁ ++ w₂) := by
                  dsimp only [target]; rw [huz]; dsimp only; rw [hux]; dsimp only; rw [if_pos hw1, if_pos hw2]
                obtain ⟨r24, hp24⟩ := hcmp2.1 hw2
                let S25 := Function.update (Function.update S24 (.inl .uPow) []) (.inl .uAcc)
                  (List.replicate (p₂.eval y₁.length - w₂.length) ())
                obtain ⟨r25, hp25⟩ := run_clear (M := tm.m) .uArg (.plain 25) (.plain 26)
                  (by simp [tm, mkFinTM, mkM]) (List.replicate y₁.length ()) r24 sf0 sv0 S25
                  (by simp [S25, S24, S22, S21'])
                let S26 := Function.update S25 (.inl .uArg) []
                obtain ⟨r26, hp26⟩ := run_clear (M := tm.m) .uAcc (.plain 26) (.plain 27)
                  (by simp [tm, mkFinTM, mkM]) (List.replicate (p₂.eval y₁.length - w₂.length) ()) r25 sf0 sv0 S26
                  (by simp [S26, S25])
                let S27 := Function.update S26 (.inl .uAcc) []
                obtain ⟨r27, hp27⟩ := run_moveRevBool (M := tm.m) .sX1 .sTmp rfl rfl (by decide)
                  (.plain 27) (.plain 28) (by simp [tm, mkFinTM, mkM]) y₁ [] r26 sf0 sv0 S27
                  (by simp [S27, S26, S25, S24, S22, S21', S20])
                  (by simp [S27, S26, S25, S24, S22, S21', hS20_other (.inl .sTmp) (by simp) (by simp)])
                let S28 := Function.update (Function.update S27 (.inl .sX1) []) (.inl .sTmp) y₁.reverse
                let S29 := Function.update S28 (.inl .sZ) (false :: w₂)
                have hp28 : RunIn tm.m 1 ⟨some (.plain 28), (r27, sf0, sv0), S28⟩
                    ⟨some (.plain 29), (r27, sf0, sv0), S29⟩ :=
                  RunIn.single (M := tm.m) (by
                    simp only [step, tm, mkFinTM, mkM, stepAux]
                    congr 2)
                obtain ⟨r29, hp29⟩ := run_delLoop (M := tm.m) .sZ rfl (by decide)
                  (.plain 29) (.plain 30) (by simp [tm, mkFinTM, mkM]) y₁.reverse (false :: w₂)
                  r27 sf0 sv0 S29 (by simp [S29, S28]) (by simp [S29])
                let z₂ := delimit y₁ ++ w₂
                have hdel_y1 : ((y₁.reverse.reverse.map fun b => [true, b]).flatten ++ false :: w₂) = z₂ := by
                  simp only [List.reverse_reverse, z₂]
                  induction y₁ with
                  | nil => rfl
                  | cons b bs ih => simp [delimit, ih]
                let S30 := Function.update (emptyStk (Γf := cf.tm.Γ) (Γv := cv.tm.Γ)) (.inl .sZ) z₂
                have hS30_eq : Function.update (Function.update S29 (.inl .sTmp) []) (.inl .sZ)
                    (((y₁.reverse.reverse.map fun b => [true, b]).flatten ++ false :: w₂).map (cast rfl)) = S30 := by
                  rw [hdel_y1]
                  funext i
                  by_cases h1i : i = .inl .sZ
                  · subst h1i; simp [S30]
                  · simp [S30, emptyStk, Function.update_of_ne h1i]
                    by_cases h2i : i = .inl .sTmp
                    · subst h2i; simp
                    · by_cases h3i : i = .inl .sX1
                      · subst h3i; simp [S29, S28, h1i, h2i]
                      · by_cases h4i : i = .inl .uAcc
                        · subst h4i; simp [S29, S28, S27, h1i, h2i, h3i]
                        · by_cases h5i : i = .inl .uArg
                          · subst h5i; simp [S29, S28, S27, S26, h1i, h2i, h3i, h4i]
                          · by_cases h6i : i = .inl .uPow
                            · subst h6i; simp [S29, S28, S27, S26, S25, h1i, h2i, h3i, h4i, h5i]
                            · simp only [S29, S28, S27, S26, S25, S24, S22, S21',
                                Function.update_of_ne h1i, Function.update_of_ne h2i,
                                Function.update_of_ne h3i, Function.update_of_ne h4i,
                                Function.update_of_ne h5i, Function.update_of_ne h6i]
                              exact hS20_other i h1i h3i
                obtain ⟨r30, hp30⟩ := run_moveRevBool (M := tm.m) .sZ .sTmp rfl rfl (by decide)
                  (.plain 30) (.plain 31) (by simp [tm, mkFinTM, mkM]) z₂ [] r29 sf0 sv0 S30
                  (by simp [S30]) (by simp [S30, emptyStk])
                let S31 := Function.update (emptyStk (Γf := cf.tm.Γ) (Γv := cv.tm.Γ)) (.inl .sTmp) z₂.reverse
                have hS31_eq : Function.update (Function.update S30 (.inl .sZ) []) (.inl .sTmp)
                    ((z₂.reverse ++ []).map (cast rfl)) = S31 := by
                  funext i
                  by_cases h1i : i = .inl .sTmp
                  · subst h1i; simp [S31]
                  · by_cases h2i : i = .inl .sZ
                    · subst h2i; simp [S31, h1i, emptyStk]
                    · simp [S31, S30, emptyStk, Function.update_of_ne h1i, Function.update_of_ne h2i]
                obtain ⟨r31, hp31⟩ := run_encode (M := tm.m) (.inr (.inr cv.tm.k₀)) cv.inputAlphabet.invFun
                  (by simp) (.plain 31) (.callV cv.tm.main) (by simp [tm, mkFinTM, mkM])
                  z₂.reverse [] r30 sf0 sv0 S31 (by simp [S31]) (by simp [S31, emptyStk])
                have hS32_eq : Function.update (Function.update S31 (.inl .sTmp) []) (.inr (.inr cv.tm.k₀))
                    ((z₂.reverse.reverse.map fun b => [true, b, false]).flatten.map
                      cv.inputAlphabet.invFun ++ []) =
                    setStkV (emptyStk (Γf := cf.tm.Γ) (Γv := cv.tm.Γ))
                      (initList cv.tm (List.map cv.inputAlphabet.invFun (bitEncode z₂))).stk := by
                  simp only [List.reverse_reverse, List.append_nil, ← bitEncode_list_bool_eq]
                  rw [initList_stk_eq, ← setStkV_eq emptyStk cv.tm.k₀ _ (fun _ => rfl)]
                  funext i
                  by_cases h1i : i = .inr (.inr cv.tm.k₀)
                  · subst h1i; simp
                  · by_cases h2i : i = .inl .sTmp
                    · subst h2i; simp [emptyStk, h1i]
                    · simp [S31, emptyStk, Function.update_of_ne h1i, Function.update_of_ne h2i]
                have hz2_le : z₂.length ≤ SL.eval N := by
                  have : z₂.length = 2 * y₁.length + 1 + w₂.length := by simp [z₂]
                  have hS : SL.eval N = 2 * R.eval N + 1 + N := by simp [SL]
                  omega
                have hv_out := cv.outputsFun z₂
                have hres : List.map cv.outputAlphabet.invFun
                    ((BitstringEncoding.toEncoding (α := Bool)).encode (V₂ z₂)) =
                    [cv.outputAlphabet.invFun (V₂ z₂)] := rfl
                have hv_step : hv_out.steps ≤ cv.time.eval (3 * SL.eval N) := by
                  have h1 := hv_out.steps_le_m
                  have h2 : (bitEncode z₂).length ≤ 3 * SL.eval N := by
                    rw [bitEncode_list_bool_length]; omega
                  exact h1.trans (eval_mono_nat cv.time h2)
                have hp_callV : RunIn tm.m (cv.time.eval (3 * SL.eval N))
                    ⟨some (.callV cv.tm.main), (r31, sf0, sv0),
                      setStkV emptyStk (initList cv.tm (List.map cv.inputAlphabet.invFun (bitEncode z₂))).stk⟩
                    ⟨some (.plain 32), (r31, sf0, sv0),
                      setStkV emptyStk (haltList cv.tm [cv.outputAlphabet.invFun (V₂ z₂)]).stk⟩ := by
                  refine ⟨hv_out.steps, hv_step, ?_⟩
                  have hv_ev : (flip bind (step cv.tm.m))^[hv_out.steps]
                      (some ⟨some cv.tm.main, sv0,
                        (initList cv.tm (List.map cv.inputAlphabet.invFun (bitEncode z₂))).stk⟩) =
                      some ⟨none, sv0, (haltList cv.tm [cv.outputAlphabet.invFun (V₂ z₂)]).stk⟩ := by
                    have h1 := hv_out.evals_in_steps
                    have hmap_out_v : List.map cv.outputAlphabet.invFun (instBool.encode (V₂ z₂)) =
                        [cv.outputAlphabet.invFun (V₂ z₂)] := rfl
                    have hmap_in_v : List.map cv.inputAlphabet.invFun (instList.encode z₂) =
                        List.map cv.inputAlphabet.invFun (bitEncode z₂) := rfl
                    change (flip bind (step cv.tm.m))^[hv_out.steps]
                        (some ⟨some cv.tm.main, sv0,
                          (initList cv.tm (List.map cv.inputAlphabet.invFun (instList.encode z₂))).stk⟩) =
                        some ⟨none, sv0, (haltList cv.tm (List.map cv.outputAlphabet.invFun (instBool.encode (V₂ z₂)))).stk⟩ at h1
                    exact h1
                  exact run_embedV tm.m cv.tm.m .callV (.plain 32)
                    (fun l => by simp [tm, mkFinTM, mkM]) r31 sf0 emptyStk hv_ev
                have hfinV : RunIn tm.m 1
                    ⟨some (.plain 32), (r31, sf0, sv0),
                      setStkV emptyStk (haltList cv.tm [cv.outputAlphabet.invFun (V₂ z₂)]).stk⟩
                    (haltList tm [V₂ z₂]) := by
                  rw [haltList_stk_eq, setStkV_halt_eq emptyStk cv.tm.k₁ _ (fun _ => rfl)]
                  apply RunIn.single
                  rw [show haltList tm [V₂ z₂] = ⟨none, (none, sf0, sv0),
                      Function.update (fun _ => []) (.inl .sOut) [V₂ z₂]⟩ by
                    change (⟨none, (none, sf0, sv0), (haltList tm [V₂ z₂]).stk⟩ : Cfg tm.Γ tm.Λ tm.σ) = _
                    rw [haltList_stk_eq tm [V₂ z₂]]
                    congr 1]
                  simp only [step, tm, mkFinTM, mkM, stepAux]
                  congr 2; funext k
                  cases k with
                  | inl s => cases s <;> simp [Function.update, emptyStk]
                  | inr y =>
                    cases y with
                    | inl k => simp [Function.update, emptyStk]
                    | inr k =>
                      by_cases hk : k = cv.tm.k₁
                      · subst hk; simp [Function.update, emptyStk]
                      · simp [Function.update, emptyStk, hk]
                rw [htgt]
                rw [hS30_eq] at hp29
                rw [hS31_eq] at hp30
                rw [hS32_eq] at hp31
                simp only [List.append_nil, map_cast_eq_self] at hp27 hp30
                have hp_tail := RunIn.trans_d (d₃ := tm.decidableEqK)
                  (RunIn.trans_d (d₃ := tm.decidableEqK)
                    (RunIn.trans_d (d₃ := tm.decidableEqK)
                      (RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp24 hp25) hp26)
                      (RunIn.trans_d (d₃ := tm.decidableEqK) hp27 (RunIn.trans_d (d₃ := tm.decidableEqK) hp28 hp29)))
                    (RunIn.trans_d (d₃ := tm.decidableEqK) hp30 hp31))
                  (RunIn.trans_d (d₃ := tm.decidableEqK) hp_callV hfinV)
                have htot := RunIn.trans_d (d₃ := tm.decidableEqK) hp_mid hp_tail
                exact htot.mono (by rw [hTtot_val, hTclr_val]; simp only [List.length_reverse, List.length_replicate]; omega)
              · -- P6 failed -> finishClr true 0
                have htgt : target z = true := by dsimp only [target]; rw [huz]; dsimp only; rw [hux]; dsimp only; rw [if_pos hw1, if_neg hw2]
                obtain ⟨r24, hp24⟩ := hcmp2.2 (by omega)
                let Sbad := Function.update (Function.update S24 (.inl .uPow)
                  (List.replicate (w₂.length - p₂.eval y₁.length - 1) ())) (.inl .uAcc) []
                have hp_clr := run_finishClr p₁ p₂ cf cv true (Bm.eval N) r24 Sbad
                  (by simp [Sbad, S24, S22, S21']; exact hS20_other _ (by simp) (by simp))
                  (by intro k; simp [Sbad, S24, S22, S21']; exact hS20_other _ (by simp) (by simp))
                  (by intro k; simp [Sbad, S24, S22, S21']; exact hS20_other _ (by simp) (by simp))
                  (by
                    intro i
                    fin_cases i <;> (simp [scratchStk, Sbad, S24, S22, S21', S20]; try (first | omega | (rw [hS20_other _ (by simp) (by simp)]; try simp) | (rw [hSbaseF_other _ (by simp) (by simp)]; try simp))))
                rw [htgt]
                have htot := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp_mid hp24) hp_clr
                exact htot.mono (by rw [hTtot_val, hTclr_val]; omega)
            · -- P4 failed -> finishClr false 0
              have htgt : target z = false := by simp [target, huz, hux, hw1]
              obtain ⟨r14, hp14⟩ := hcmp1.2 (by omega)
              let Sbad := Function.update (Function.update S14 (.inl .uPow)
                (List.replicate (w₁.length - p₁.eval (f x).length - 1) ())) (.inl .uAcc) []
              have hp_clr := run_finishClr p₁ p₂ cf cv false (Bm.eval N) r14 Sbad
                (by simp [Sbad, S14, S12, S11']; exact hS10'_other _ (by simp) (by simp) (by simp))
                (by intro k; simp [Sbad, S14, S12, S11']; exact hS10'_other _ (by simp) (by simp) (by simp))
                (by intro k; simp [Sbad, S14, S12, S11']; exact hS10'_other _ (by simp) (by simp) (by simp))
                (by
                  intro i
                  fin_cases i <;> (simp [scratchStk, Sbad, S14, S12, S11', S10', SbaseF, S6, S4]; try (first | omega | (rw [hS10'_other _ (by simp) (by simp) (by simp)]; try simp) | (rw [hS2'_other _ (by simp)]; try simp))))
              rw [htgt]
              have hp_A := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp01 hp23) hp_F) hp_P4
              have htot := RunIn.trans_d (d₃ := tm.decidableEqK) (RunIn.trans_d (d₃ := tm.decidableEqK) hp_A hp14) hp_clr
              exact htot.mono (by rw [hTtot_val, hTclr_val]; omega)
      let k := Classical.choose hrun
      have hkhe := Classical.choose_spec hrun
      refine ⟨⟨k, ?_⟩, hkhe.1⟩
      rw [Option.map_some]
      exact Eq.trans
        (congrArg (fun l => (flip bind tm.step)^[k] (some (initList tm l))) hmap_in)
        (hkhe.2.trans (congrArg (fun l => some (haltList tm l)) hmap_out.symm))
  }⟩

end OMA_PNP_H2

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro A f hA hf
  rcases hA with ⟨p₁, V₁, ⟨p₂, V₂, hV₂P, hV₁⟩, hAeq⟩
  obtain ⟨q, hq⟩ := OMA_PNP_H2.tm2_output_length_poly hf
  let p₁' : Polynomial ℕ := p₁.comp q
  let r : Polynomial ℕ := Polynomial.C 2 * q + Polynomial.C 1 + Polynomial.X
  let p₂' : Polynomial ℕ := p₂.comp r
  let V₁' : ComplexityTheory.DecisionProblem := fun x₁ =>
    match BitstringEncoding.undelimit x₁ with
    | none => true
    | some (x, w₁) =>
      if w₁.length ≤ p₁.eval (f x).length then V₁ (BitstringEncoding.delimit (f x) ++ w₁)
      else true
  let V₂' : ComplexityTheory.DecisionProblem := fun z =>
    match BitstringEncoding.undelimit z with
    | none => true
    | some (x₁, w₂) =>
      match BitstringEncoding.undelimit x₁ with
      | none => false
      | some (x, w₁) =>
        if w₁.length ≤ p₁.eval (f x).length then
          if w₂.length ≤ p₂.eval (BitstringEncoding.delimit (f x) ++ w₁).length then
            V₂ (BitstringEncoding.delimit (BitstringEncoding.delimit (f x) ++ w₁) ++ w₂)
          else true
        else false
  refine ⟨p₁', V₁', ⟨p₂', V₂', OMA_PNP_H2.composed_isPolyTime p₁ p₂ hf hV₂P, ?_⟩, ?_⟩
  · intro x₁
    dsimp only [V₁', V₂']
    cases hux : BitstringEncoding.undelimit x₁ with
    | none =>
      constructor
      · intro _
        refine ⟨[], by simp, ?_⟩
        rw [BitstringEncoding.undelimit_delimit x₁ []]; dsimp only; rw [hux]
      · intro _; rfl
    | some pr =>
      rcases pr with ⟨x, w₁⟩
      by_cases hw1 : w₁.length ≤ p₁.eval (f x).length
      · simp only [hw1, ↓reduceIte]
        rw [hV₁ (BitstringEncoding.delimit (f x) ++ w₁)]
        have hlen_x1 : 2 * x.length + 1 + w₁.length = x₁.length :=
          OMA_PNP_H2.undelimit_length_eq hux
        have hy_le : (BitstringEncoding.delimit (f x) ++ w₁).length ≤ r.eval x₁.length := by
          have hfx := (hq x).trans (OMA_PNP_H2.eval_mono_nat q (by omega : x.length ≤ x₁.length))
          simp only [List.length_append, BitstringEncoding.length_delimit, r,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
        have hp2_le : p₂.eval (BitstringEncoding.delimit (f x) ++ w₁).length ≤ p₂'.eval x₁.length := by
          simp only [p₂', Polynomial.eval_comp]
          exact OMA_PNP_H2.eval_mono_nat p₂ hy_le
        constructor
        · rintro ⟨w₂, hw2, hV2⟩
          refine ⟨w₂, hw2.trans hp2_le, ?_⟩
          rw [BitstringEncoding.undelimit_delimit]; dsimp only; rw [hux]; dsimp only
          rw [if_pos hw1, if_pos hw2]; exact hV2
        · rintro ⟨w₂, _, hV2⟩
          rw [BitstringEncoding.undelimit_delimit] at hV2; simp only [hux, hw1, ↓reduceIte] at hV2
          by_cases hw2 : w₂.length ≤ p₂.eval (BitstringEncoding.delimit (f x) ++ w₁).length
          · rw [if_pos hw2] at hV2
            exact ⟨w₂, hw2, hV2⟩
          · rw [if_neg hw2] at hV2; cases hV2
      · simp only [hw1, ↓reduceIte]
        constructor
        · intro _
          refine ⟨[], by simp, ?_⟩; rw [BitstringEncoding.undelimit_delimit]; dsimp only; rw [hux]; dsimp only; rw [if_neg hw1]
        · intro _; trivial
  · intro x
    dsimp only [V₁']
    rw [hAeq (f x)]
    have hp1_le : p₁.eval (f x).length ≤ p₁'.eval x.length := by
      simp only [p₁', Polynomial.eval_comp]
      exact OMA_PNP_H2.eval_mono_nat p₁ (hq x)
    constructor
    · rintro ⟨w₁, hw1, hV1⟩
      refine ⟨w₁, hw1.trans hp1_le, ?_⟩
      rw [BitstringEncoding.undelimit_delimit]; simp [hw1, hV1]
    · rintro ⟨w₁, _, hV1⟩
      rw [BitstringEncoding.undelimit_delimit] at hV1
      by_cases hw1 : w₁.length ≤ p₁.eval (f x).length
      · simp only [hw1, ↓reduceIte] at hV1
        exact ⟨w₁, hw1, hV1⟩
      · simp [hw1] at hV1
