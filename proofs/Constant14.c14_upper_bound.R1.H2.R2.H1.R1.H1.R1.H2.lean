import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1
/-
# Uniform truth for set-sized structures, with a primitive recursive diagonal

Compile formulas to equality, membership, truth, NAND and existential
quantification on stacks. For a diagonal sentence use the program for the
one-variable formula together with a primitive recursive numeral builder.
The two agree on every structure, including the empty one.

Inside ZF, a certificate is a set of rows containing a program number,
a domain of stacks and a set of satisfying stacks. Each row is justified
by its immediate subprograms. The domain below a quantifier is a product.
For standard programs, separation and finite unions give a certificate,
and external induction forces the answers on all genuine stacks. The proof
never assumes the ambient model has only standard natural numbers.

The parent reduction supplies the completeness and relativization arguments.
-/

-- Credit: @oneski
-- The Henkin argument, evaluation rules and elementary ZF constructions below
-- are from the parent reduction by @bigdegenenergy. Its lemmas are private.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4d127c85296f6f4d1f327c0abb9aac6ec19418/reductions/Constant14.c14_upper_bound.R1.H2.R2.H1.R1.H1.R1.lean#L30-L3034 (via LTS Wiki)
namespace C14Cert
namespace C14PadZFComplete

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open scoped Classical

/-  1. Zero-def Tarski Semantics on Arbitrary `(V, req, rmem)` -/

lemma exTvRaw : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma tvRaw_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTvRaw.choose e ε (Semiterm.bvar i) = e i := exTvRaw.choose_spec.1 e ε i

lemma tvRaw_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTvRaw.choose e ε (Semiterm.fvar x) = ε x := exTvRaw.choose_spec.2 e ε x

lemma exEvalRaw : ∃ ev : ∀ {V : Type}, (V → V → Prop) → (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev req rmem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev req rmem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        req (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1))) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        rmem (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1))) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        ¬ req (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1))) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ rmem (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1))) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.and φ ψ) ↔ ev req rmem e ε φ ∧ ev req rmem e ε ψ) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev req rmem e ε (Semiformula.or φ ψ) ↔ ev req rmem e ε φ ∨ ev req rmem e ε ψ) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev req rmem e ε (Semiformula.all φ) ↔ ∀ d : V, ev req rmem (d :> e) ε φ) ∧
    (∀ {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev req rmem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev req rmem (d :> e) ε φ) :=
  ⟨fun {V} req rmem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True)
        (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => req (exTvRaw.choose e' ε (w 0)) (exTvRaw.choose e' ε (w 1)))
            (fun w => rmem (exTvRaw.choose e' ε (w 0)) (exTvRaw.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => req (exTvRaw.choose e' ε (w 0)) (exTvRaw.choose e' ε (w 1)))
            (fun w => rmem (exTvRaw.choose e' ε (w 0)) (exTvRaw.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ _ {_} {_} _ _ => Iff.rfl, fun {_} _ _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ _ {_} {_} _ _ _ => Iff.rfl⟩

lemma ev_verum {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEvalRaw.choose req rmem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True :=
  exEvalRaw.choose_spec.1 req rmem e ε

lemma ev_falsum {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEvalRaw.choose req rmem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEvalRaw.choose_spec.2.1 req rmem e ε

lemma ev_rel_eq {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      req (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1)) :=
  exEvalRaw.choose_spec.2.2.1 req rmem e ε v

lemma ev_rel_mem {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      rmem (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1)) :=
  exEvalRaw.choose_spec.2.2.2.1 req rmem e ε v

lemma ev_nrel_eq {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      ¬ req (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1)) :=
  exEvalRaw.choose_spec.2.2.2.2.1 req rmem e ε v

lemma ev_nrel_mem {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ rmem (exTvRaw.choose e ε (v 0)) (exTvRaw.choose e ε (v 1)) :=
  exEvalRaw.choose_spec.2.2.2.2.2.1 req rmem e ε v

lemma ev_and {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.and φ ψ) ↔
      exEvalRaw.choose req rmem e ε φ ∧ exEvalRaw.choose req rmem e ε ψ :=
  exEvalRaw.choose_spec.2.2.2.2.2.2.1 req rmem e ε φ ψ

lemma ev_or {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEvalRaw.choose req rmem e ε (Semiformula.or φ ψ) ↔
      exEvalRaw.choose req rmem e ε φ ∨ exEvalRaw.choose req rmem e ε ψ :=
  exEvalRaw.choose_spec.2.2.2.2.2.2.2.1 req rmem e ε φ ψ

lemma ev_all {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEvalRaw.choose req rmem e ε (Semiformula.all φ) ↔
      ∀ d : V, exEvalRaw.choose req rmem (d :> e) ε φ :=
  exEvalRaw.choose_spec.2.2.2.2.2.2.2.2.1 req rmem e ε φ

lemma ev_exs {V : Type} (req rmem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEvalRaw.choose req rmem e ε (Semiformula.exs φ) ↔
      ∃ d : V, exEvalRaw.choose req rmem (d :> e) ε φ :=
  exEvalRaw.choose_spec.2.2.2.2.2.2.2.2.2 req rmem e ε φ

lemma evalRaw_neg {V : Type} (req rmem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEvalRaw.choose req rmem e ε (∼φ) ↔ ¬ exEvalRaw.choose req rmem e ε φ
  | _, e, ε, Semiformula.verum => by
      change exEvalRaw.choose req rmem e ε Semiformula.falsum ↔ _
      rw [ev_falsum, ev_verum]; simp
  | _, e, ε, Semiformula.falsum => by
      change exEvalRaw.choose req rmem e ε Semiformula.verum ↔ _
      rw [ev_verum, ev_falsum]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _
      rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _
      rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _
      rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _
      rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _
      rw [ev_or, ev_and, evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _
      rw [ev_and, ev_or, evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.exs (∼φ)) ↔ _
      rw [ev_exs, ev_all]
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.all (∼φ)) ↔ _
      rw [ev_all, ev_exs]
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_exists.symm

lemma tvRaw_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTvRaw.choose e ε (ω t) =
      exTvRaw.choose (fun i => exTvRaw.choose e ε (ω #i)) (fun x => exTvRaw.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tvRaw_bvar]
  | fvar x => rw [tvRaw_fvar]
  | func f _ => exact (f : Empty).elim

lemma tvRaw_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTvRaw.choose (d :> e) ε (Rew.bShift t) = exTvRaw.choose e ε t := by
  cases t with
  | bvar i => exact (tvRaw_bvar (d :> e) ε i.succ).trans (tvRaw_bvar e ε i).symm
  | fvar x => exact (tvRaw_fvar (d :> e) ε x).trans (tvRaw_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

lemma evalRaw_congr {V : Type} (req rmem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n),
      e₁ = e₂ → ε₁ = ε₂ →
      (exEvalRaw.choose req rmem e₁ ε₁ φ ↔ exEvalRaw.choose req rmem e₂ ε₂ φ) := by
  intro n e₁ e₂ ε₁ ε₂ φ he hε
  subst he hε; rfl

lemma evalRaw_rew {V : Type} (req rmem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEvalRaw.choose req rmem e ε (ω ▹ φ) ↔
        exEvalRaw.choose req rmem (fun i => exTvRaw.choose e ε (ω #i))
          (fun x => exTvRaw.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by
      change exEvalRaw.choose req rmem e ε Semiformula.verum ↔ _
      rw [ev_verum, ev_verum]
  | _, _, e, ε, _, Semiformula.falsum => by
      change exEvalRaw.choose req rmem e ε Semiformula.falsum ↔ _
      rw [ev_falsum, ev_falsum]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply,
        tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply,
        tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply,
        tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEvalRaw.choose req rmem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply,
        tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and, ev_and]
      exact and_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or, ev_or]
      exact or_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all, ev_all]
      refine forall_congr' fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tvRaw_bvar (d :> e) ε 0
        | succ i =>
          change exTvRaw.choose (d :> e) ε (Rew.bShift (ω #i)) = exTvRaw.choose e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change exTvRaw.choose (d :> e) ε (Rew.bShift (ω &x)) = exTvRaw.choose e ε (ω &x)
        exact tvRaw_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEvalRaw.choose req rmem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs, ev_exs]
      refine exists_congr fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tvRaw_bvar (d :> e) ε 0
        | succ i =>
          change exTvRaw.choose (d :> e) ε (Rew.bShift (ω #i)) = exTvRaw.choose e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change exTvRaw.choose (d :> e) ε (Rew.bShift (ω &x)) = exTvRaw.choose e ε (ω &x)
        exact tvRaw_bShift d e ε _

/-  2. Basic syntactic properties of `Semiformula` and `Rew` -/

lemma neg_neg_formula {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), ∼(∼φ) = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.or φ ψ => by
      change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.all φ => by
      change Semiformula.all (∼(∼φ)) = Semiformula.all φ
      rw [neg_neg_formula φ]
  | _, Semiformula.exs φ => by
      change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
      rw [neg_neg_formula φ]

lemma rew_ext {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂}
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i) (hf : ∀ x : ξ₁, ω₁ &x = ω₂ &x) : ω₁ = ω₂ := by
  rcases ω₁ with ⟨f₁, _⟩
  rcases ω₂ with ⟨f₂, _⟩
  congr 1
  funext t
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f _ => exact (f : Empty).elim

lemma rew_q_comp {ξ₁ ξ₂ ξ₃ : Type*} {n₁ n₂ n₃ : ℕ}
    (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) :
    (ω₂.comp ω₁).q = ω₂.q.comp ω₁.q := by
  apply rew_ext
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Rew.bShift (ω₂ (ω₁ #i)) = ω₂.q (Rew.bShift (ω₁ #i))
      cases ω₁ #i with
      | bvar j => rfl
      | fvar x => rfl
      | func f _ => exact (f : Empty).elim
  · intro x
    change Rew.bShift (ω₂ (ω₁ &x)) = ω₂.q (Rew.bShift (ω₁ &x))
    cases ω₁ &x with
    | bvar j => rfl
    | fvar y => rfl
    | func f _ => exact (f : Empty).elim

lemma rew_comp {ξ₁ ξ₂ ξ₃ : Type*} :
    ∀ {n₁ n₂ n₃ : ℕ} (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      ω₂ ▹ (ω₁ ▹ φ) = (ω₂.comp ω₁) ▹ φ
  | _, _, _, _, _, Semiformula.verum => rfl
  | _, _, _, _, _, Semiformula.falsum => rfl
  | _, _, _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, _, ω₂, ω₁, Semiformula.and φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋏ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.or φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋎ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.all φ => by
      change ∀¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∀¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]
  | _, _, _, ω₂, ω₁, Semiformula.exs φ => by
      change ∃¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∃¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]

lemma rew_id_q {ξ : Type*} (n : ℕ) :
    (Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q = Rew.id := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

lemma rew_id_eq {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), Rew.id ▹ φ = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change (Rew.id ▹ φ) ⋏ (Rew.id ▹ ψ) = φ ⋏ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | _, Semiformula.or φ ψ => by
      change (Rew.id ▹ φ) ⋎ (Rew.id ▹ ψ) = φ ⋎ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | n, Semiformula.all φ => by
      change ∀¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∀¹ φ
      rw [rew_id_q n, rew_id_eq φ]
  | n, Semiformula.exs φ => by
      change ∃¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∃¹ φ
      rw [rew_id_q n, rew_id_eq φ]

lemma rew_term_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] {n₁ n₂ : ℕ}
    {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (t : Semiterm ℒₛₑₜ ξ₁ n₁)
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i)
    (hf : ∀ x ∈ t.freeVariables, ω₁ &x = ω₂ &x) : ω₁ t = ω₂ t := by
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma rew_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] :
    ∀ {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      (∀ i : Fin n₁, ω₁ #i = ω₂ #i) →
      (∀ x ∈ φ.freeVariables, ω₁ &x = ω₂ &x) →
      ω₁ ▹ φ = ω₂ ▹ φ
  | _, _, _, _, Semiformula.verum, _, _ => rfl
  | _, _, _, _, Semiformula.falsum, _, _ => rfl
  | _, _, _, _, Semiformula.rel r v, hb, hf => by
      change Semiformula.rel r _ = Semiformula.rel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.nrel r v, hb, hf => by
      change Semiformula.nrel r _ = Semiformula.nrel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.and φ ψ, hb, hf => by
      change (_ ▹ φ) ⋏ (_ ▹ ψ) = (_ ▹ φ) ⋏ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, _, _, Semiformula.or φ ψ, hb, hf => by
      change (_ ▹ φ) ⋎ (_ ▹ ψ) = (_ ▹ φ) ⋎ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, ω₁, ω₂, Semiformula.all φ, hb, hf => by
      change ∀¹ (ω₁.q ▹ φ) = ∀¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]
  | _, _, ω₁, ω₂, Semiformula.exs φ, hb, hf => by
      change ∃¹ (ω₁.q ▹ φ) = ∃¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]

lemma exComp : ∃ c : ∀ {ξ : Type} {n : ℕ}, Semiformula ℒₛₑₜ ξ n → ℕ,
    (∀ {ξ : Type} {n : ℕ}, c (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) = 0) ∧
    (∀ {ξ : Type} {n : ℕ}, c (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) = 0) ∧
    (∀ {ξ : Type} {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n),
      c (Semiformula.rel r v) = 0) ∧
    (∀ {ξ : Type} {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n),
      c (Semiformula.nrel r v) = 0) ∧
    (∀ {ξ : Type} {n : ℕ} (φ ψ : Semiformula ℒₛₑₜ ξ n),
      c (Semiformula.and φ ψ) = c φ + c ψ + 1) ∧
    (∀ {ξ : Type} {n : ℕ} (φ ψ : Semiformula ℒₛₑₜ ξ n),
      c (Semiformula.or φ ψ) = c φ + c ψ + 1) ∧
    (∀ {ξ : Type} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      c (Semiformula.all φ) = c φ + 1) ∧
    (∀ {ξ : Type} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      c (Semiformula.exs φ) = c φ + 1) :=
  ⟨fun {ξ} {n} φ => @Semiformula.rec ℒₛₑₜ ξ (fun _ _ => ℕ)
      0 0 (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ a b => a + b + 1) (fun _ _ a b => a + b + 1)
      (fun _ a => a + 1) (fun _ a => a + 1) n φ,
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

lemma comp_verum {ξ : Type} {n : ℕ} :
    exComp.choose (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) = 0 := exComp.choose_spec.1
lemma comp_falsum {ξ : Type} {n : ℕ} :
    exComp.choose (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) = 0 := exComp.choose_spec.2.1
lemma comp_rel {ξ : Type} {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    exComp.choose (Semiformula.rel r v) = 0 := exComp.choose_spec.2.2.1 r v
lemma comp_nrel {ξ : Type} {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    exComp.choose (Semiformula.nrel r v) = 0 := exComp.choose_spec.2.2.2.1 r v
lemma comp_and {ξ : Type} {n : ℕ} (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exComp.choose (Semiformula.and φ ψ) = exComp.choose φ + exComp.choose ψ + 1 :=
  exComp.choose_spec.2.2.2.2.1 φ ψ
lemma comp_or {ξ : Type} {n : ℕ} (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exComp.choose (Semiformula.or φ ψ) = exComp.choose φ + exComp.choose ψ + 1 :=
  exComp.choose_spec.2.2.2.2.2.1 φ ψ
lemma comp_all {ξ : Type} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exComp.choose (Semiformula.all φ) = exComp.choose φ + 1 :=
  exComp.choose_spec.2.2.2.2.2.2.1 φ
lemma comp_exs {ξ : Type} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exComp.choose (Semiformula.exs φ) = exComp.choose φ + 1 :=
  exComp.choose_spec.2.2.2.2.2.2.2 φ

lemma complexity_neg {ξ : Type} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n),
    exComp.choose (∼φ) = exComp.choose φ
  | _, Semiformula.verum => by
      change exComp.choose (Semiformula.falsum : Semiformula ℒₛₑₜ ξ _) = _
      rw [comp_falsum, comp_verum]
  | _, Semiformula.falsum => by
      change exComp.choose (Semiformula.verum : Semiformula ℒₛₑₜ ξ _) = _
      rw [comp_verum, comp_falsum]
  | _, Semiformula.rel r v => by
      change exComp.choose (Semiformula.nrel r v) = _
      rw [comp_nrel, comp_rel]
  | _, Semiformula.nrel r v => by
      change exComp.choose (Semiformula.rel r v) = _
      rw [comp_rel, comp_nrel]
  | _, Semiformula.and φ ψ => by
      change exComp.choose (Semiformula.or (∼φ) (∼ψ)) = _
      rw [comp_or, comp_and, complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.or φ ψ => by
      change exComp.choose (Semiformula.and (∼φ) (∼ψ)) = _
      rw [comp_and, comp_or, complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.all φ => by
      change exComp.choose (Semiformula.exs (∼φ)) = _
      rw [comp_exs, comp_all, complexity_neg φ]
  | _, Semiformula.exs φ => by
      change exComp.choose (Semiformula.all (∼φ)) = _
      rw [comp_all, comp_exs, complexity_neg φ]

lemma complexity_rew {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exComp.choose (ω ▹ φ) = exComp.choose φ
  | _, _, _, Semiformula.verum => by
      change exComp.choose (Semiformula.verum : Semiformula ℒₛₑₜ ξ₂ _) = _
      rw [comp_verum, comp_verum]
  | _, _, _, Semiformula.falsum => by
      change exComp.choose (Semiformula.falsum : Semiformula ℒₛₑₜ ξ₂ _) = _
      rw [comp_falsum, comp_falsum]
  | _, _, ω, Semiformula.rel r v => by
      change exComp.choose (Semiformula.rel r (ω ∘ v)) = _
      rw [comp_rel, comp_rel]
  | _, _, ω, Semiformula.nrel r v => by
      change exComp.choose (Semiformula.nrel r (ω ∘ v)) = _
      rw [comp_nrel, comp_nrel]
  | _, _, ω, Semiformula.and φ ψ => by
      change exComp.choose (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) = _
      rw [comp_and, comp_and, complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.or φ ψ => by
      change exComp.choose (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) = _
      rw [comp_or, comp_or, complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.all φ => by
      change exComp.choose (Semiformula.all (ω.q ▹ φ)) = _
      rw [comp_all, comp_all, complexity_rew ω.q φ]
  | _, _, ω, Semiformula.exs φ => by
      change exComp.choose (Semiformula.exs (ω.q ▹ φ)) = _
      rw [comp_exs, comp_exs, complexity_rew ω.q φ]

lemma fv_lt_fvSup {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) {x : ℕ} (hx : x ∈ φ.freeVariables) :
    x < φ.fvSup := by
  unfold Semiformula.fvSup
  have hne : φ.freeVariables.Nonempty := ⟨x, hx⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm]
  exact Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

lemma rew_emb_q (m : ℕ) :
    (Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q = Rew.emb := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; exact x.elim

lemma freeVariables_emb {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (Rewriting.emb φ : Semiproposition ℒₛₑₜ n).freeVariables = ∅ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | nrel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | and φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | or φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | @all m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih
  | @exs m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih

lemma freeVariables_neg {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) :
    (∼φ).freeVariables = φ.freeVariables := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | or φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | all φ ih => exact ih
  | exs φ ih => exact ih

lemma neg_map {α : Type*} [Tilde α] (A : Multiset α) : ∼A = A.map (∼·) := rfl
lemma atom_eq {α : Type*} (a : α) : ⦃a⦄ = {a} := rfl
lemma neg_exs (ψ : Semiproposition ℒₛₑₜ 1) : ∼(∃¹ ψ) = ∀¹ (∼ψ) := rfl
lemma neg_and (φ ψ : Proposition ℒₛₑₜ) : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ := rfl

/-  3. Derivation constructors: renaming, fresh universal generalization, excluded middle -/

lemma fvarMap_q (f : ℕ → ℕ) (n : ℕ) :
    (Rew.map id f : SyntacticRew ℒₛₑₜ n n).q = (Rew.map id f : SyntacticRew ℒₛₑₜ (n + 1) (n + 1)) := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

lemma deriv_fvarMap (f : ℕ → ℕ) {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    Nonempty (Derivation (Γ.map ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ·))) := by
  induction d generalizing f with
  | identity r v =>
    have heq : (⦃Semiformula.rel r v, Semiformula.nrel r v⦄ : Sequent ℒₛₑₜ).map
        ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ·) =
        ⦃Semiformula.rel r ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ∘ v),
         Semiformula.nrel r ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ∘ v)⦄ := by
      simp [atom_eq]; rfl
    rw [heq]
    exact ⟨Derivation.identity r ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ∘ v)⟩
  | @cut Γ φ Δ _ _ ih1 ih2 =>
    obtain ⟨h1⟩ := ih1 f
    obtain ⟨h2⟩ := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    have hneg : (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (∼φ) =
        ∼((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ φ) :=
      (Semiformula.rew (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0)).map_neg' φ
    rw [hneg] at h2
    exact ⟨Derivation.cut h1 h2⟩
  | contraction _ hsub ih =>
    obtain ⟨h⟩ := ih f
    exact ⟨Derivation.contraction h (Multiset.map_subset_map hsub)⟩
  | verum =>
    have heq : (⦃⊤⦄ : Sequent ℒₛₑₜ).map ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ·) = ⦃⊤⦄ := by
      simp [atom_eq]; rfl
    rw [heq]
    exact ⟨Derivation.verum⟩
  | or _ ih =>
    obtain ⟨h⟩ := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    exact ⟨Derivation.or h⟩
  | and _ _ ih1 ih2 =>
    obtain ⟨h1⟩ := ih1 f
    obtain ⟨h2⟩ := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    exact ⟨Derivation.and h1 h2⟩
  | @all Γ φ _ ih =>
    let f' : ℕ → ℕ := Nat.cases 0 (fun k => f k + 1)
    obtain ⟨h⟩ := ih f'
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hshift : Γ⁺.map ((Rew.map id f' : SyntacticRew ℒₛₑₜ 0 0) ▹ ·) =
        Rewriting.shifts (Γ.map ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ·)) := by
      simp only [Rewriting.shifts, Multiset.map_map]
      congr 1; funext ψ
      change (Rew.map id f' : SyntacticRew ℒₛₑₜ 0 0) ▹ (Rew.shift ▹ ψ) =
        Rew.shift ▹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ψ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 0 0 => ω ▹ ψ)
        (rew_ext (fun i => Fin.elim0 i) (fun _ => rfl))
    have hfree : (Rew.map id f' : SyntacticRew ℒₛₑₜ 0 0) ▹ φ.free =
        ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ).free := by
      change (Rew.map id f' : SyntacticRew ℒₛₑₜ 0 0) ▹ (Rew.free ▹ φ) =
        Rew.free ▹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
    rw [hshift, hfree] at h
    have hall : (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (∀¹ φ) =
        ∀¹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ) := by
      change ∀¹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0).q ▹ φ) = _
      rw [fvarMap_q]
    rw [hall]
    exact ⟨Derivation.all h⟩
  | @exs Γ φ t _ ih =>
    obtain ⟨h⟩ := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hsubst : (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (φ/[t]) =
        ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ)/[(Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) t] := by
      change (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (Rew.subst ![t] ▹ φ) =
        Rew.subst ![(Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) t] ▹
          ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl) (fun _ => rfl))
    rw [hsubst] at h
    have hexs : (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (∃¹ φ) =
        ∃¹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 1 1) ▹ φ) := by
      change ∃¹ ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0).q ▹ φ) = _
      rw [fvarMap_q]
    rw [hexs]
    exact ⟨Derivation.exs h⟩

lemma deriv_all_of_fresh {Γ : Sequent ℒₛₑₜ} {φ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables) (hφ : c ∉ φ.freeVariables)
    (d : Derivation (Γ + ⦃φ/[&c]⦄)) : Nonempty (Derivation (Γ + ⦃∀¹ φ⦄)) := by
  let f : ℕ → ℕ := fun k => if k = c then 0 else k + 1
  obtain ⟨hd⟩ := deriv_fvarMap f d
  simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at hd
  have hΓ' : Γ.map ((Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ ·) = Γ⁺ := by
    unfold Rewriting.shifts
    apply Multiset.map_congr rfl
    intro ψ hψ
    refine rew_congr_fv ψ (fun i => Fin.elim0 i) ?_
    intro x hx
    have hxc : x ≠ c := fun h => hΓ ψ hψ (h ▸ hx)
    change &(if x = c then 0 else x + 1) = &(x + 1)
    rw [if_neg hxc]
  have hφ' : (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (φ/[&c]) = φ.free := by
    change (Rew.map id f : SyntacticRew ℒₛₑₜ 0 0) ▹ (Rew.subst ![&c] ▹ φ) = Rew.free ▹ φ
    rw [rew_comp]
    refine rew_congr_fv φ ?_ ?_
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change &(if c = c then 0 else c + 1) = &0
      rw [if_pos rfl]
    · intro x hx
      have hxc : x ≠ c := fun h => hφ (h ▸ hx)
      change &(if x = c then 0 else x + 1) = &(x + 1)
      rw [if_neg hxc]
  rw [hΓ', hφ'] at hd
  exact ⟨Derivation.all hd⟩

lemma deriv_em : ∀ (φ : Proposition ℒₛₑₜ), Nonempty (Derivation ⦃∼φ, φ⦄) := by
  intro φ
  suffices h : ∀ k : ℕ, ∀ φ : Proposition ℒₛₑₜ, exComp.choose φ ≤ k → Nonempty (Derivation ⦃∼φ, φ⦄) from
    h (exComp.choose φ) φ le_rfl
  intro k
  induction k with
  | zero =>
    intro φ hk
    cases φ with
    | verum =>
      exact ⟨Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)⟩
    | falsum =>
      exact ⟨Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)⟩
    | rel r v =>
      exact ⟨Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)⟩
    | nrel r v =>
      exact ⟨Derivation.identity r v⟩
    | and φ₁ φ₂ => rw [comp_and] at hk; omega
    | or φ₁ φ₂ => rw [comp_or] at hk; omega
    | all φ₁ => rw [comp_all] at hk; omega
    | exs φ₁ => rw [comp_exs] at hk; omega
  | succ k ih =>
    intro φ hk
    cases φ with
    | verum =>
      exact ⟨Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)⟩
    | falsum =>
      exact ⟨Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)⟩
    | rel r v =>
      exact ⟨Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)⟩
    | nrel r v => exact ⟨Derivation.identity r v⟩
    | and ψ₁ ψ₂ =>
      rw [comp_and] at hk
      obtain ⟨ih1⟩ := ih ψ₁ (by omega)
      obtain ⟨ih2⟩ := ih ψ₂ (by omega)
      have d1 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
        Derivation.contraction ih1 (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl)
      have d2 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
        Derivation.contraction ih2 (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl)
      have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      have dor := Derivation.or dand
      exact ⟨Derivation.contraction dor (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)⟩
    | or ψ₁ ψ₂ =>
      rw [comp_or] at hk
      obtain ⟨ih1⟩ := ih ψ₁ (by omega)
      obtain ⟨ih2⟩ := ih ψ₂ (by omega)
      have d1 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
        Derivation.contraction ih1 (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl))
      have d2 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
        Derivation.contraction ih2 (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inr rfl))
      have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      exact ⟨Derivation.or dand⟩
    | all ψ =>
      rw [comp_all] at hk
      have hcomp : exComp.choose ψ.free ≤ k := by
        change exComp.choose (Rew.free ▹ ψ) ≤ k
        rw [complexity_rew]; omega
      obtain ⟨d0⟩ := ih ψ.free hcomp
      have hshift_subst : (Rew.shift.q ▹ (∼ψ))/[&0] = ∼ψ.free := by
        have h1 : ∼ψ.free = (∼ψ).free := ((Semiformula.rew Rew.free).map_neg' ψ).symm
        rw [h1]
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ (∼ψ)) = Rew.free ▹ (∼ψ)
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ (∼ψ)) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃ψ.free⦄ + ⦃(Rew.shift.q ▹ (∼ψ))/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃ψ.free⦄ + ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ (∼ψ)⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄ := rfl
      have d3 : Derivation (⦃∃¹ (∼ψ)⦄⁺ + ⦃ψ.free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      exact ⟨Derivation.all d3⟩
    | exs ψ =>
      rw [comp_exs] at hk
      have hcomp : exComp.choose (∼ψ).free ≤ k := by
        change exComp.choose (Rew.free ▹ (∼ψ)) ≤ k
        rw [complexity_rew, complexity_neg]; omega
      obtain ⟨d0⟩ := ih (∼ψ).free hcomp
      have hneg_free : ∼(∼ψ).free = ψ.free := by
        have h1 : ∼(∼ψ).free = (∼(∼ψ)).free := ((Semiformula.rew Rew.free).map_neg' (∼ψ)).symm
        rw [h1, neg_neg_formula]
      have hshift_subst : (Rew.shift.q ▹ ψ)/[&0] = ψ.free := by
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ ψ) = Rew.free ▹ ψ
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ ψ) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃(∼ψ).free⦄ + ⦃(Rew.shift.q ▹ ψ)/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hneg_free, hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃(∼ψ).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ)⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ ψ⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ)⦄ := rfl
      have d3 : Derivation (⦃∃¹ ψ⦄⁺ + ⦃(∼ψ).free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d4 : Derivation (⦃∃¹ ψ⦄ + ⦃∀¹ (∼ψ)⦄) := Derivation.all d3
      exact ⟨Derivation.contraction d4 (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)⟩

/-  4. Countability of `Proposition ℒₛₑₜ` (zero top-level `def`s) -/

lemma exists_enum_prop : ∃ enum : ℕ → Proposition ℒₛₑₜ, Function.Surjective enum := by
  let encodeTerm : ∀ {n : ℕ}, Semiterm ℒₛₑₜ ℕ n → ℕ
    | _, Semiterm.bvar i => Nat.pair 0 i.val
    | _, Semiterm.fvar x => Nat.pair 1 x
    | _, Semiterm.func f _ => (f : Empty).elim
  have encodeTerm_injective : ∀ {n : ℕ}, Function.Injective (encodeTerm (n := n)) := by
    intro n t₁ t₂ h
    cases t₁ with
    | func f _ => exact (f : Empty).elim
    | bvar i =>
      cases t₂ with
      | func f _ => exact (f : Empty).elim
      | bvar j =>
        have h1 := congrArg (fun k => (Nat.unpair k).2) h
        simp only [encodeTerm, Nat.unpair_pair] at h1
        exact congrArg Semiterm.bvar (Fin.ext h1)
      | fvar y =>
        have h1 := congrArg (fun k => (Nat.unpair k).1) h
        simp only [encodeTerm, Nat.unpair_pair] at h1
        omega
    | fvar x =>
      cases t₂ with
      | func f _ => exact (f : Empty).elim
      | bvar j =>
        have h1 := congrArg (fun k => (Nat.unpair k).1) h
        simp only [encodeTerm, Nat.unpair_pair] at h1
        omega
      | fvar y =>
        have h1 := congrArg (fun k => (Nat.unpair k).2) h
        simp only [encodeTerm, Nat.unpair_pair] at h1
        exact congrArg Semiterm.fvar h1
  let encodeFormula : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ℕ n → ℕ := fun {n} φ =>
    @Semiformula.rec ℒₛₑₜ ℕ (fun _ _ => ℕ)
      (Nat.pair 0 0)
      (Nat.pair 1 0)
      (fun {m k} r v => @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ℕ m) → ℕ)
        (fun w => Nat.pair 2 (Nat.pair (encodeTerm (w 0)) (encodeTerm (w 1))))
        (fun w => Nat.pair 3 (Nat.pair (encodeTerm (w 0)) (encodeTerm (w 1)))) k r v)
      (fun {m k} r v => @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ℕ m) → ℕ)
        (fun w => Nat.pair 4 (Nat.pair (encodeTerm (w 0)) (encodeTerm (w 1))))
        (fun w => Nat.pair 5 (Nat.pair (encodeTerm (w 0)) (encodeTerm (w 1)))) k r v)
      (fun _ _ a b => Nat.pair 6 (Nat.pair a b))
      (fun _ _ a b => Nat.pair 7 (Nat.pair a b))
      (fun _ a => Nat.pair 8 a)
      (fun _ a => Nat.pair 9 a) n φ
  have vec2_eq_of_encode : ∀ {n : ℕ} {v₁ v₂ : Fin 2 → Semiterm ℒₛₑₜ ℕ n},
      Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1)) =
        Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1)) → v₁ = v₂ := by
    intro n v₁ v₂ h
    have h0 : encodeTerm (v₁ 0) = encodeTerm (v₂ 0) := by
      have := congrArg (fun k => (Nat.unpair k).1) h; simpa [Nat.unpair_pair] using this
    have h1 : encodeTerm (v₁ 1) = encodeTerm (v₂ 1) := by
      have := congrArg (fun k => (Nat.unpair k).2) h; simpa [Nat.unpair_pair] using this
    funext i; fin_cases i
    · exact encodeTerm_injective h0
    · exact encodeTerm_injective h1
  let formulaTag : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ℕ n → ℕ
    | _, Semiformula.verum => 0
    | _, Semiformula.falsum => 1
    | _, Semiformula.rel Language.Set.Rel.eq _ => 2
    | _, Semiformula.rel Language.Set.Rel.mem _ => 3
    | _, Semiformula.nrel Language.Set.Rel.eq _ => 4
    | _, Semiformula.nrel Language.Set.Rel.mem _ => 5
    | _, Semiformula.and _ _ => 6
    | _, Semiformula.or _ _ => 7
    | _, Semiformula.all _ => 8
    | _, Semiformula.exs _ => 9
  have unpair_fst_encodeFormula : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n),
      (Nat.unpair (encodeFormula φ)).1 = formulaTag φ := by
    intro n φ
    cases φ with
    | verum => exact congrArg Prod.fst (Nat.unpair_pair 0 0)
    | falsum => exact congrArg Prod.fst (Nat.unpair_pair 1 0)
    | rel r _ => cases r <;> exact congrArg Prod.fst (Nat.unpair_pair _ _)
    | nrel r _ => cases r <;> exact congrArg Prod.fst (Nat.unpair_pair _ _)
    | and _ _ => exact congrArg Prod.fst (Nat.unpair_pair 6 _)
    | or _ _ => exact congrArg Prod.fst (Nat.unpair_pair 7 _)
    | all _ => exact congrArg Prod.fst (Nat.unpair_pair 8 _)
    | exs _ => exact congrArg Prod.fst (Nat.unpair_pair 9 _)
  have tag_eq : ∀ {n : ℕ} (φ₁ φ₂ : Semiformula ℒₛₑₜ ℕ n),
      encodeFormula φ₁ = encodeFormula φ₂ → formulaTag φ₁ = formulaTag φ₂ :=
    fun {_} φ₁ φ₂ h => (unpair_fst_encodeFormula φ₁).symm.trans
      ((congrArg (fun k => (Nat.unpair k).1) h).trans (unpair_fst_encodeFormula φ₂))
  have encodeFormula_injective : ∀ {n : ℕ}, Function.Injective (encodeFormula (n := n)) := by
    intro n φ₁ φ₂ h
    induction φ₁ with
    | verum =>
      have ht := tag_eq Semiformula.verum φ₂ h
      cases φ₂ with
      | verum => rfl
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | falsum =>
      have ht := tag_eq Semiformula.falsum φ₂ h
      cases φ₂ with
      | falsum => rfl
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | rel r₁ v₁ =>
      have ht := tag_eq (Semiformula.rel r₁ v₁) φ₂ h
      cases r₁ with
      | eq =>
        cases φ₂ with
        | rel r₂ v₂ =>
          cases r₂ with
          | eq =>
            have h2 := congrArg (fun k => (Nat.unpair k).2) h
            change (Nat.unpair (Nat.pair 2 (Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1))))).2 =
              (Nat.unpair (Nat.pair 2 (Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))))).2 at h2
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            rw [vec2_eq_of_encode h2]
          | mem => simp [formulaTag] at ht
        | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
        | _ => simp [formulaTag] at ht
      | mem =>
        cases φ₂ with
        | rel r₂ v₂ =>
          cases r₂ with
          | eq => simp [formulaTag] at ht
          | mem =>
            have h2 := congrArg (fun k => (Nat.unpair k).2) h
            change (Nat.unpair (Nat.pair 3 (Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1))))).2 =
              (Nat.unpair (Nat.pair 3 (Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))))).2 at h2
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            rw [vec2_eq_of_encode h2]
        | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
        | _ => simp [formulaTag] at ht
    | nrel r₁ v₁ =>
      have ht := tag_eq (Semiformula.nrel r₁ v₁) φ₂ h
      cases r₁ with
      | eq =>
        cases φ₂ with
        | nrel r₂ v₂ =>
          cases r₂ with
          | eq =>
            have h2 := congrArg (fun k => (Nat.unpair k).2) h
            change (Nat.unpair (Nat.pair 4 (Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1))))).2 =
              (Nat.unpair (Nat.pair 4 (Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))))).2 at h2
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            rw [vec2_eq_of_encode h2]
          | mem => simp [formulaTag] at ht
        | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
        | _ => simp [formulaTag] at ht
      | mem =>
        cases φ₂ with
        | nrel r₂ v₂ =>
          cases r₂ with
          | eq => simp [formulaTag] at ht
          | mem =>
            have h2 := congrArg (fun k => (Nat.unpair k).2) h
            change (Nat.unpair (Nat.pair 5 (Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1))))).2 =
              (Nat.unpair (Nat.pair 5 (Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))))).2 at h2
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            rw [vec2_eq_of_encode h2]
        | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
        | _ => simp [formulaTag] at ht
    | and φ₁ ψ₁ ih1 ih2 =>
      have ht := tag_eq (φ₁.and ψ₁) φ₂ h
      cases φ₂ with
      | and φ₂ ψ₂ =>
        have h2 := congrArg (fun k => (Nat.unpair k).2) h
        change (Nat.unpair (Nat.pair 6 (Nat.pair (encodeFormula φ₁) (encodeFormula ψ₁)))).2 =
          (Nat.unpair (Nat.pair 6 (Nat.pair (encodeFormula φ₂) (encodeFormula ψ₂)))).2 at h2
        rw [Nat.unpair_pair, Nat.unpair_pair] at h2
        have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
          have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
        have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
          have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
        rw [ih1 ha, ih2 hb]
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | or φ₁ ψ₁ ih1 ih2 =>
      have ht := tag_eq (φ₁.or ψ₁) φ₂ h
      cases φ₂ with
      | or φ₂ ψ₂ =>
        have h2 := congrArg (fun k => (Nat.unpair k).2) h
        change (Nat.unpair (Nat.pair 7 (Nat.pair (encodeFormula φ₁) (encodeFormula ψ₁)))).2 =
          (Nat.unpair (Nat.pair 7 (Nat.pair (encodeFormula φ₂) (encodeFormula ψ₂)))).2 at h2
        rw [Nat.unpair_pair, Nat.unpair_pair] at h2
        have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
          have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
        have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
          have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
        rw [ih1 ha, ih2 hb]
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | all φ₁ ih =>
      have ht := tag_eq φ₁.all φ₂ h
      cases φ₂ with
      | all φ₂ =>
        have h2 := congrArg (fun k => (Nat.unpair k).2) h
        change (Nat.unpair (Nat.pair 8 (encodeFormula φ₁))).2 =
          (Nat.unpair (Nat.pair 8 (encodeFormula φ₂))).2 at h2
        rw [Nat.unpair_pair, Nat.unpair_pair] at h2
        rw [ih h2]
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | exs φ₁ ih =>
      have ht := tag_eq φ₁.exs φ₂ h
      cases φ₂ with
      | exs φ₂ =>
        have h2 := congrArg (fun k => (Nat.unpair k).2) h
        change (Nat.unpair (Nat.pair 9 (encodeFormula φ₁))).2 =
          (Nat.unpair (Nat.pair 9 (encodeFormula φ₂))).2 at h2
        rw [Nat.unpair_pair, Nat.unpair_pair] at h2
        rw [ih h2]
      | rel r _ => cases r <;> simp [formulaTag] at ht
      | nrel r _ => cases r <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  have : Countable (Proposition ℒₛₑₜ) := Function.Injective.countable encodeFormula_injective
  have : Nonempty (Proposition ℒₛₑₜ) := ⟨Semiformula.verum⟩
  exact exists_surjective_nat (Proposition ℒₛₑₜ)

/-  5. Henkin maximal consistent set construction & `zf_complete` -/

lemma exConsistent : ∃ con : Set (Proposition ℒₛₑₜ) → Prop,
    ∀ S, con S ↔ ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A)) :=
  ⟨fun S => ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A)),
    fun _ => Iff.rfl⟩

lemma consistent_iff {S : Set (Proposition ℒₛₑₜ)} :
    exConsistent.choose S ↔
      ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A)) :=
  exConsistent.choose_spec S

lemma consistent_mono {S₁ S₂ : Set (Proposition ℒₛₑₜ)} (h : S₁ ⊆ S₂)
    (h2 : exConsistent.choose S₂) : exConsistent.choose S₁ :=
  consistent_iff.mpr fun A hA => (consistent_iff.mp h2) A (fun φ hφ => h (hA φ hφ))

lemma consistent_base {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    exConsistent.choose ({∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}) := by
  rw [consistent_iff]
  intro A hA ⟨d⟩
  have hsplit : ∃ axms : Multiset (Sentence ℒₛₑₜ),
      (∀ ψ ∈ axms, ψ ∈ T) ∧ ∼A ⊆ (⦃σ⦄ + ∼axms).map Rewriting.emb := by
    clear d
    induction A using Multiset.induction_on with
    | empty => refine ⟨0, by simp, by simp [neg_map]⟩
    | cons a s ih =>
      obtain ⟨axms, hax, hsub⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
      have ha := hA a (Multiset.mem_cons_self a s)
      rcases ha with rfl | ⟨ψ, hψT, rfl⟩
      · refine ⟨axms, hax, ?_⟩
        intro x hx
        rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
        rcases hx with rfl | hxs
        · rw [neg_neg_formula, Multiset.map_add, atom_eq, Multiset.map_singleton, Multiset.mem_add]
          exact Or.inl (Multiset.mem_singleton_self _)
        · exact hsub hxs
      · refine ⟨ψ ::ₘ axms, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact hψT
          · exact hax x hx'
        · intro x hx
          rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
          rcases hx with rfl | hxs
          · have hneg : ∼(Rewriting.emb ψ : Proposition ℒₛₑₜ) = Rewriting.emb (∼ψ) :=
              ((Semiformula.rew Rew.emb).map_neg' ψ).symm
            rw [hneg, Multiset.map_add, Multiset.mem_add]
            right
            rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
            exact Or.inl rfl
          · have hmem := hsub hxs
            simp only [Multiset.map_add, Multiset.mem_add] at hmem ⊢
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · right
              rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
              exact Or.inr h2
  obtain ⟨axms, hax, hsub⟩ := hsplit
  exact hnp ⟨⟨axms, hax, Derivation.contraction d hsub⟩⟩

lemma consistent_union_witness {S : Set (Proposition ℒₛₑₜ)}
    {ψ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hcon : exConsistent.choose (S ∪ {∃¹ ψ}))
    (hfreshS : ∀ φ ∈ S, c ∉ φ.freeVariables)
    (hfreshψ : c ∉ ψ.freeVariables) :
    exConsistent.choose (S ∪ {∃¹ ψ, ψ/[&c]}) := by
  rw [consistent_iff]
  intro A hA ⟨d⟩
  let B := A.filter (fun φ => φ ∈ S)
  have hB_mem : ∀ φ ∈ B, φ ∈ S := fun φ hφ => (Multiset.mem_filter.mp hφ).2
  have hsub : ∼A ⊆ (∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄ := by
    intro x hx
    obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
    have ha := hA a haA
    by_cases haS : a ∈ S
    · have haB : a ∈ B := Multiset.mem_filter.mpr ⟨haA, haS⟩
      have hnaB : ∼a ∈ ∼B := Multiset.mem_map.mpr ⟨a, haB, rfl⟩
      simp [atom_eq, hnaB]
    · rcases ha with h1 | (rfl | rfl)
      · exact (haS h1).elim
      · rw [neg_exs]; simp [atom_eq]
      · have hneg : ∼(ψ/[&c]) = (∼ψ)/[&c] :=
          ((Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ).symm
        rw [hneg]; simp [atom_eq]
  have d1 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄) := Derivation.contraction d hsub
  have hfresh_ctx : ∀ φ ∈ ∼B + ⦃∀¹ (∼ψ)⦄, c ∉ φ.freeVariables := by
    intro φ hφ
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hφ
    rcases hφ with h1 | rfl
    · obtain ⟨b, hbB, rfl⟩ := Multiset.mem_map.mp h1
      rw [freeVariables_neg]
      exact hfreshS b (hB_mem b hbB)
    · exact (freeVariables_neg ψ) ▸ hfreshψ
  have hfresh_negψ : c ∉ (∼ψ).freeVariables := (freeVariables_neg ψ) ▸ hfreshψ
  obtain ⟨d2⟩ := deriv_all_of_fresh hfresh_ctx hfresh_negψ d1
  have d3 : Derivation (∼((∃¹ ψ) ::ₘ B)) := by
    refine Derivation.contraction d2 ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with (h1 | rfl) | rfl
    · exact Or.inr h1
    · exact Or.inl (neg_exs ψ).symm
    · exact Or.inl (neg_exs ψ).symm
  refine (consistent_iff.mp hcon) ((∃¹ ψ) ::ₘ B) ?_ ⟨d3⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hxB
  · exact Or.inr rfl
  · exact Or.inl (hB_mem x hxB)

lemma exHenkin : ∃ he : Set (Proposition ℒₛₑₜ) → (ℕ → Proposition ℒₛₑₜ) →
      ℕ → Finset (Proposition ℒₛₑₜ),
    (∀ S₀ enum, he S₀ enum 0 = ∅) ∧
    (∀ S₀ enum k, he S₀ enum (k + 1) =
      let E := he S₀ enum k
      let φ := enum k
      if exConsistent.choose (S₀ ∪ (E : Set (Proposition ℒₛₑₜ)) ∪ {φ}) then
        match φ with
        | Semiformula.exs ψ =>
          let c := max ψ.fvSup (E.sup Semiformula.fvSup)
          insert (ψ/[&c]) (insert (Semiformula.exs ψ) E)
        | _ => insert φ E
      else E) := by
  refine ⟨fun S₀ enum => Nat.rec ∅ (fun k E =>
    let φ := enum k
    if exConsistent.choose (S₀ ∪ (E : Set (Proposition ℒₛₑₜ)) ∪ {φ}) then
      match φ with
      | Semiformula.exs ψ =>
        let c := max ψ.fvSup (E.sup Semiformula.fvSup)
        insert (ψ/[&c]) (insert (Semiformula.exs ψ) E)
      | _ => insert φ E
    else E), fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma henkinExtra_mono (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) :
    exHenkin.choose S₀ enum k ⊆ exHenkin.choose S₀ enum (k + 1) := by
  rw [exHenkin.choose_spec.2]
  dsimp only
  split_ifs
  · intro x hx
    cases enum k <;> simp [hx]
  · exact Finset.Subset.refl _

lemma henkinExtra_mono_le (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    {j k : ℕ} (h : j ≤ k) :
    exHenkin.choose S₀ enum j ⊆ exHenkin.choose S₀ enum k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (henkinExtra_mono S₀ enum _)

lemma henkin_consistent (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    (hS₀_con : exConsistent.choose S₀) (hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅) :
    ∀ k : ℕ, exConsistent.choose (S₀ ∪ (exHenkin.choose S₀ enum k : Set (Proposition ℒₛₑₜ))) := by
  intro k
  induction k with
  | zero =>
    rw [exHenkin.choose_spec.1]
    simpa using hS₀_con
  | succ k ih =>
    rw [exHenkin.choose_spec.2]
    dsimp only
    split_ifs with hcon
    · cases hφ : enum k with
      | exs ψ =>
        rw [hφ] at hcon
        set E := exHenkin.choose S₀ enum k
        set c := max ψ.fvSup (E.sup Semiformula.fvSup)
        have hfreshS : ∀ χ ∈ S₀ ∪ (E : Set (Proposition ℒₛₑₜ)), c ∉ χ.freeVariables := by
          intro χ hχ hc
          rcases hχ with h1 | h2
          · rw [hS₀_closed χ h1] at hc; exact Finset.notMem_empty c hc
          · have hlt := fv_lt_fvSup χ hc
            have hle : χ.fvSup ≤ E.sup Semiformula.fvSup :=
              Finset.le_sup (f := Semiformula.fvSup) h2
            omega
        have hfreshψ : c ∉ ψ.freeVariables := by
          intro hc
          have hlt := fv_lt_fvSup ψ hc
          omega
        have hcon' := consistent_union_witness hcon hfreshS hfreshψ
        refine consistent_mono ?_ hcon'
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | rfl | hE
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr hE)
      | _ =>
        refine consistent_mono ?_ hcon
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | hE
          · rw [← hφ]; exact Or.inr rfl
          · exact Or.inl (Or.inr hE)
    · exact ih

lemma deriv_neg_elim {S : Set (Proposition ℒₛₑₜ)} (hcon : exConsistent.choose S)
    {φ : Proposition ℒₛₑₜ} (hmax : ∀ ψ, exConsistent.choose (S ∪ {ψ}) → ψ ∈ S) :
    φ ∈ S ↔ ∼φ ∉ S := by
  constructor
  · intro hφ hnφ
    obtain ⟨dem⟩ := deriv_em φ
    exact (consistent_iff.mp hcon) ⦃∼φ, φ⦄ (by
      intro x hx
      simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      ⟨Derivation.contraction dem (by
        intro x hx
        simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton,
          neg_map, Multiset.map_add, Multiset.map_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg_formula _).symm)⟩
  · intro hnφ
    by_contra hφ
    have h1 : ¬ exConsistent.choose (S ∪ {φ}) := fun hc => hφ (hmax φ hc)
    have h2 : ¬ exConsistent.choose (S ∪ {∼φ}) := fun hc => hnφ (hmax (∼φ) hc)
    rw [consistent_iff] at h1 h2
    push Not at h1 h2
    obtain ⟨A₁, hA₁, ⟨d₁⟩⟩ := h1
    obtain ⟨A₂, hA₂, ⟨d₂⟩⟩ := h2
    let B₁ := A₁.filter (· ∈ S)
    let B₂ := A₂.filter (· ∈ S)
    have hsub₁ : ∼A₁ ⊆ ∼B₁ + ⦃∼φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₁ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr rfl
    have hsub₂ : ∼A₂ ⊆ ∼B₂ + ⦃φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₂ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr (neg_neg_formula _)
    have dcut : Derivation (∼B₂ + ∼B₁) :=
      Derivation.cut (Derivation.contraction d₂ hsub₂) (Derivation.contraction d₁ hsub₁)
    refine (consistent_iff.mp hcon) (B₂ + B₁) ?_ ⟨by simpa [neg_map] using dcut⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (Multiset.mem_filter.mp h).2
    · exact (Multiset.mem_filter.mp h).2

lemma mem_of_deriv {S : Set (Proposition ℒₛₑₜ)} (hcon : exConsistent.choose S)
    (hmax : ∀ ψ, exConsistent.choose (S ∪ {ψ}) → ψ ∈ S)
    {A : Multiset (Proposition ℒₛₑₜ)} (hA : ∀ ψ ∈ A, ψ ∈ S)
    {φ : Proposition ℒₛₑₜ} (d : Derivation (∼A + ⦃φ⦄)) : φ ∈ S := by
  rw [deriv_neg_elim hcon hmax]
  intro hnφ
  refine (consistent_iff.mp hcon) ((∼φ) ::ₘ A) ?_ ⟨?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hxA
    · exact hnφ
    · exact hA x hxA
  · refine Derivation.contraction d ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with h | rfl
    · exact Or.inr h
    · exact Or.inl (neg_neg_formula _).symm

lemma completeness_raw {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    ∃ (req rmem : ℕ → ℕ → Prop),
      (∀ ψ ∈ T, exEvalRaw.choose req rmem Fin.elim0 id (Rewriting.emb ψ)) ∧
      ¬ exEvalRaw.choose req rmem Fin.elim0 id (Rewriting.emb σ) := by
  let S₀ : Set (Proposition ℒₛₑₜ) :=
    {∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}
  have hS₀_con : exConsistent.choose S₀ := consistent_base hnp
  have hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅ := by
    intro φ hφ
    rcases hφ with rfl | ⟨ψ, _, rfl⟩
    · rw [freeVariables_neg]; exact freeVariables_emb σ
    · exact freeVariables_emb ψ
  obtain ⟨enum, henum⟩ := exists_enum_prop
  let Sk : ℕ → Set (Proposition ℒₛₑₜ) := fun k => S₀ ∪ (exHenkin.choose S₀ enum k : Set _)
  let S : Set (Proposition ℒₛₑₜ) := ⋃ k : ℕ, Sk k
  have hSk_con : ∀ k, exConsistent.choose (Sk k) := henkin_consistent S₀ enum hS₀_con hS₀_closed
  have hS_con : exConsistent.choose S := by
    rw [consistent_iff]
    intro A hA hd
    have hex : ∃ N : ℕ, ∀ φ ∈ A, φ ∈ Sk N := by
      clear hd
      induction A using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons a s ih =>
        obtain ⟨N₁, hN₁⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (hA a (Multiset.mem_cons_self a s))
        refine ⟨max N₁ N₂, fun φ hφ => ?_⟩
        rcases Multiset.mem_cons.mp hφ with rfl | hs
        · rcases hN₂ with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_right N₁ N₂) hE)
        · rcases hN₁ φ hs with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_left N₁ N₂) hE)
    obtain ⟨N, hN⟩ := hex
    exact (consistent_iff.mp (hSk_con N)) A hN hd
  have hS_max : ∀ φ : Proposition ℒₛₑₜ, exConsistent.choose (S ∪ {φ}) → φ ∈ S := by
    intro φ hcon
    obtain ⟨k, rfl⟩ := henum φ
    have hsub : Sk k ∪ {enum k} ⊆ S ∪ {enum k} := by
      intro x hx
      rcases hx with h | h
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩)
      · exact Or.inr h
    have hconk : exConsistent.choose (Sk k ∪ {enum k}) := consistent_mono hsub hcon
    refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
    show enum k ∈ exHenkin.choose S₀ enum (k + 1)
    rw [exHenkin.choose_spec.2]
    dsimp only
    rw [if_pos hconk]
    cases enum k <;> simp
  have hS_witness : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S → ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ hmem
    obtain ⟨k, hk⟩ := henum (∃¹ ψ)
    have hconk : exConsistent.choose (Sk k ∪ {enum k}) := by
      rw [hk]
      refine consistent_mono ?_ hS_con
      intro x hx
      rcases hx with h | rfl
      · exact Set.mem_iUnion.mpr ⟨k, h⟩
      · exact hmem
    refine ⟨max ψ.fvSup ((exHenkin.choose S₀ enum k).sup Semiformula.fvSup),
      Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩⟩
    show ψ/[&_] ∈ exHenkin.choose S₀ enum (k + 1)
    rw [exHenkin.choose_spec.2]
    dsimp only
    rw [if_pos hconk, hk]
    simp
  have hS_neg : ∀ φ, φ ∈ S ↔ ∼φ ∉ S := fun _ => deriv_neg_elim hS_con hS_max
  have hS_verum : (⊤ : Proposition ℒₛₑₜ) ∈ S :=
    mem_of_deriv hS_con hS_max (A := 0) (by simp) (by
      have h0 : ∼(0 : Multiset (Proposition ℒₛₑₜ)) + ⦃⊤⦄ = ⦃⊤⦄ := by simp [neg_map]
      rw [h0]; exact Derivation.verum)
  have hS_falsum : (⊥ : Proposition ℒₛₑₜ) ∉ S := fun h => (hS_neg ⊤).mp hS_verum h
  have hS_and : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋏ ψ) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
    intro φ ψ
    constructor
    · intro h
      obtain ⟨demφ⟩ := deriv_em φ
      obtain ⟨demψ⟩ := deriv_em ψ
      have h1 : φ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction demφ (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      have h2 : ψ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction demψ (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨demφ⟩ := deriv_em φ
      obtain ⟨demψ⟩ := deriv_em ψ
      exact mem_of_deriv hS_con hS_max (A := ⦃φ, ψ⦄) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by
        have d1 : Derivation (∼⦃φ, ψ⦄ + ⦃φ⦄) :=
          Derivation.contraction demφ (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have d2 : Derivation (∼⦃φ, ψ⦄ + ⦃ψ⦄) :=
          Derivation.contraction demψ (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        exact Derivation.and d1 d2)
  have hS_or : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋎ ψ) ∈ S ↔ φ ∈ S ∨ ψ ∈ S := by
    intro φ ψ
    rw [hS_neg (φ ⋎ ψ)]
    change (∼φ ⋏ ∼ψ) ∉ S ↔ _
    rw [hS_and, not_and_or, ← hS_neg φ, ← hS_neg ψ]
  have hS_exs : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S ↔ ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    constructor
    · exact hS_witness ψ
    · rintro ⟨c, hc⟩
      obtain ⟨dem⟩ := deriv_em (ψ/[&c])
      exact mem_of_deriv hS_con hS_max (A := ⦃ψ/[&c]⦄) (by simpa [atom_eq]) (by
        have d0 : Derivation (∼⦃ψ/[&c]⦄ + ⦃ψ/[&c]⦄) :=
          Derivation.contraction dem (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
              Multiset.mem_singleton] at hx ⊢
            exact hx)
        exact Derivation.exs d0)
  have hS_all : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ S ↔ ∀ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    rw [hS_neg (∀¹ ψ)]
    change (∃¹ (∼ψ)) ∉ S ↔ _
    rw [hS_exs, not_exists]
    refine forall_congr' fun c => ?_
    have hneg : (∼ψ)/[&c] = ∼(ψ/[&c]) :=
      (Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ
    rw [hneg, ← hS_neg]
  let req : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.eq ![&a, &b]) ∈ S
  let rmem : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.mem ![&a, &b]) ∈ S
  have hvec_subst : ∀ {n : ℕ} (e : Fin n → ℕ) (v : Fin 2 → Semiterm ℒₛₑₜ ℕ n),
      (fun i : Fin 2 => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) =
        ![(&(exTvRaw.choose e id (v 0)) : Semiterm ℒₛₑₜ ℕ 0),
          (&(exTvRaw.choose e id (v 1)) : Semiterm ℒₛₑₜ ℕ 0)] := by
    intro n e v
    funext i; fin_cases i
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 0) = &(exTvRaw.choose e id (v 0))
      cases v 0 with
      | bvar j => rw [tvRaw_bvar]; rfl
      | fvar x => rw [tvRaw_fvar]; rfl
      | func f _ => exact (f : Empty).elim
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 1) = &(exTvRaw.choose e id (v 1))
      cases v 1 with
      | bvar j => rw [tvRaw_bvar]; rfl
      | fvar x => rw [tvRaw_fvar]; rfl
      | func f _ => exact (f : Empty).elim
  have htruth : ∀ (k : ℕ) {n : ℕ} (φ : Semiproposition ℒₛₑₜ n), exComp.choose φ ≤ k →
      ∀ (e : Fin n → ℕ),
        exEvalRaw.choose req rmem e id φ ↔ (Rew.subst (fun i => &(e i)) ▹ φ) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro n φ hk e
      cases φ with
      | verum => rw [ev_verum]; exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => rw [ev_falsum]; exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v =>
        cases r with
        | eq =>
          rw [ev_rel_eq]
          change req (exTvRaw.choose e id (v 0)) (exTvRaw.choose e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
        | mem =>
          rw [ev_rel_mem]
          change rmem (exTvRaw.choose e id (v 0)) (exTvRaw.choose e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
      | nrel r v =>
        cases r with
        | eq =>
          rw [ev_nrel_eq]
          change ¬ req (exTvRaw.choose e id (v 0)) (exTvRaw.choose e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
        | mem =>
          rw [ev_nrel_mem]
          change ¬ rmem (exTvRaw.choose e id (v 0)) (exTvRaw.choose e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
      | and _ _ => rw [comp_and] at hk; omega
      | or _ _ => rw [comp_or] at hk; omega
      | all _ => rw [comp_all] at hk; omega
      | exs _ => rw [comp_exs] at hk; omega
    | succ k ih =>
      intro n φ hk e
      cases φ with
      | verum => rw [ev_verum]; exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => rw [ev_falsum]; exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v => exact ih (Semiformula.rel r v) (by rw [comp_rel]; omega) e
      | nrel r v => exact ih (Semiformula.nrel r v) (by rw [comp_nrel]; omega) e
      | and φ₁ φ₂ =>
        rw [comp_and] at hk
        rw [ev_and]
        change (exEvalRaw.choose req rmem e id φ₁ ∧ exEvalRaw.choose req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋏ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_and, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | or φ₁ φ₂ =>
        rw [comp_or] at hk
        rw [ev_or]
        change (exEvalRaw.choose req rmem e id φ₁ ∨ exEvalRaw.choose req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋎ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_or, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | all φ =>
        rw [comp_all] at hk
        rw [ev_all]
        change (∀ d : ℕ, exEvalRaw.choose req rmem (d :> e) id φ) ↔
          (∀¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_all]
        refine forall_congr' fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
      | exs φ =>
        rw [comp_exs] at hk
        rw [ev_exs]
        change (∃ d : ℕ, exEvalRaw.choose req rmem (d :> e) id φ) ↔
          (∃¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_exs]
        refine exists_congr fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
  have hsubst0 : ∀ φ : Proposition ℒₛₑₜ,
      Rew.subst (fun i : Fin 0 => &(Fin.elim0 i)) ▹ φ = φ := by
    intro φ
    have h1 : Rew.subst (L := ℒₛₑₜ) (ξ := ℕ) (fun i : Fin 0 => &(Fin.elim0 i)) = Rew.id :=
      rew_ext (fun i => Fin.elim0 i) (fun _ => rfl)
    rw [h1, rew_id_eq]
  refine ⟨req, rmem, ?_, ?_⟩
  · intro ψ hψ
    rw [htruth (exComp.choose (Rewriting.emb ψ)) (Rewriting.emb ψ) le_rfl Fin.elim0, hsubst0]
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)⟩
  · rw [htruth (exComp.choose (Rewriting.emb σ)) (Rewriting.emb σ) le_rfl Fin.elim0, hsubst0, hS_neg]
    push Not
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩

lemma evalRaw_quotient {req rmem : ℕ → ℕ → Prop} (heqv : Equivalence req)
    (hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂)) :
    let s : Setoid ℕ := ⟨req, heqv⟩
    let V := Quotient s
    let mem : V → V → Prop := Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
    ∀ {ξ : Type} {n : ℕ} (e : Fin n → ℕ) (ε : ξ → ℕ) (φ : Semiformula ℒₛₑₜ ξ n),
      exEvalRaw.choose Eq mem (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) φ ↔
        exEvalRaw.choose req rmem e ε φ := by
  intro s V mem ξ n e ε φ
  have htv : ∀ (m : ℕ) (e : Fin m → ℕ) (ε : ξ → ℕ) (t : Semiterm ℒₛₑₜ ξ m),
      exTvRaw.choose (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) t =
        Quotient.mk s (exTvRaw.choose e ε t) := by
    intro m e ε t
    cases t with
    | bvar i => rw [tvRaw_bvar, tvRaw_bvar]; rfl
    | fvar x => rw [tvRaw_fvar, tvRaw_fvar]; rfl
    | func f _ => exact (f : Empty).elim
  induction φ with
  | verum => rw [ev_verum, ev_verum]
  | falsum => rw [ev_falsum, ev_falsum]
  | rel r v =>
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, htv, htv, Quotient.eq]; rfl
    | mem => rw [ev_rel_mem, ev_rel_mem, htv, htv]; rfl
  | nrel r v =>
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, htv, htv, Quotient.eq]; rfl
    | mem => rw [ev_nrel_mem, ev_nrel_mem, htv, htv]; rfl
  | and φ ψ ih1 ih2 => rw [ev_and, ev_and]; exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => rw [ev_or, ev_or]; exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    rw [ev_all, ev_all]
    constructor
    · intro h d
      have hd := h (Quotient.mk s d)
      have hcons : (Quotient.mk s d :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (d :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at hd
      exact (ih (d :> e)).mp hd
    · intro h d
      refine Quotient.inductionOn d fun a => ?_
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr (h a)
  | exs φ ih =>
    rw [ev_exs, ev_exs]
    constructor
    · rintro ⟨d, hd⟩
      refine Quotient.inductionOn d (fun a ha => ?_) hd
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at ha
      exact ⟨a, (ih (a :> e)).mp ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨Quotient.mk s a, ?_⟩
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr ha

lemma zfc_complete (σ : SetTheorySentence)
    (h : ∀ (V : Type) (mem : V → V → Prop),
      (∀ ψ ∈ 𝗭𝗙𝗖, exEvalRaw.choose Eq mem Fin.elim0 Empty.elim ψ) →
      exEvalRaw.choose Eq mem Fin.elim0 Empty.elim σ) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 σ := by
  by_contra hnp
  obtain ⟨req, rmem, hT, hnσ⟩ := completeness_raw hnp
  have hemb : ∀ (ψ : SetTheorySentence),
      exEvalRaw.choose req rmem Fin.elim0 Empty.elim ψ ↔
        exEvalRaw.choose req rmem Fin.elim0 id (Rewriting.emb ψ) := by
    intro ψ
    symm
    refine (evalRaw_rew req rmem Fin.elim0 id Rew.emb ψ).trans ?_
    exact evalRaw_congr req rmem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)
  have hT0 : ∀ ψ ∈ 𝗭𝗙𝗖, exEvalRaw.choose req rmem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (hemb ψ).mpr (hT ψ hψ)
  have hrefl : ∀ a, req a a := by
    have h1 := hT0 (Theory.Eq.refl ℒₛₑₜ) (Or.inl <| ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl)
    unfold Theory.Eq.refl at h1
    intro a
    have h2 := (ev_all req rmem _ _ _).mp h1 a
    change exEvalRaw.choose req rmem (a :> Fin.elim0) Empty.elim
      (Semiformula.rel Language.Set.Rel.eq ![#0, #0]) at h2
    rw [ev_rel_eq] at h2
    change req (exTvRaw.choose (a :> Fin.elim0) Empty.elim #0)
      (exTvRaw.choose (a :> Fin.elim0) Empty.elim #0) at h2
    rw [tvRaw_bvar] at h2
    exact h2
  have hsymm : ∀ {a b}, req a b → req b a := by
    have h1 := hT0 (Theory.Eq.symm ℒₛₑₜ) (Or.inl <| ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm)
    unfold Theory.Eq.symm at h1
    intro a b hab
    have h2 := (ev_all req rmem _ _ _).mp ((ev_all req rmem _ _ _).mp h1 a) b
    change exEvalRaw.choose req rmem (b :> a :> Fin.elim0) Empty.elim
      (Semiformula.or (Semiformula.nrel Language.Set.Rel.eq ![#1, #0])
        (Semiformula.rel Language.Set.Rel.eq ![#0, #1])) at h2
    rw [ev_or, ev_nrel_eq, ev_rel_eq] at h2
    change ¬ req (exTvRaw.choose (b :> a :> Fin.elim0) Empty.elim #1)
      (exTvRaw.choose (b :> a :> Fin.elim0) Empty.elim #0) ∨
      req (exTvRaw.choose (b :> a :> Fin.elim0) Empty.elim #0)
        (exTvRaw.choose (b :> a :> Fin.elim0) Empty.elim #1) at h2
    rw [tvRaw_bvar, tvRaw_bvar] at h2
    exact h2.resolve_left (not_not.mpr hab)
  have htrans : ∀ {a b c}, req a b → req b c → req a c := by
    have h1 := hT0 (Theory.Eq.trans ℒₛₑₜ) (Or.inl <| ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans)
    unfold Theory.Eq.trans at h1
    intro a b c hab hbc
    have h2 := (ev_all req rmem _ _ _).mp ((ev_all req rmem _ _ _).mp
      ((ev_all req rmem _ _ _).mp h1 a) b) c
    change exEvalRaw.choose req rmem (c :> b :> a :> Fin.elim0) Empty.elim
      (Semiformula.or (Semiformula.nrel Language.Set.Rel.eq ![#2, #1])
        (Semiformula.or (Semiformula.nrel Language.Set.Rel.eq ![#1, #0])
          (Semiformula.rel Language.Set.Rel.eq ![#2, #0]))) at h2
    rw [ev_or, ev_or, ev_nrel_eq, ev_nrel_eq, ev_rel_eq] at h2
    change ¬ req (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #2)
      (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #1) ∨
      (¬ req (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #1)
        (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #0) ∨
        req (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #2)
          (exTvRaw.choose (c :> b :> a :> Fin.elim0) Empty.elim #0)) at h2
    rw [tvRaw_bvar, tvRaw_bvar, tvRaw_bvar] at h2
    exact (h2.resolve_left (not_not.mpr hab)).resolve_left (not_not.mpr hbc)
  have heqv : Equivalence req := ⟨hrefl, hsymm, htrans⟩
  have hmem_fwd : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → rmem a₁ b₁ → rmem a₂ b₂ := by
    have hax : @Theory.Eq.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem ∈ 𝗭𝗙𝗖 :=
      Or.inl <| ZermeloFraenkel.axiom_of_equality _ (@Theory.eqAxiom.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem)
    have h1 := hT0 _ hax
    unfold Theory.Eq.relExt at h1
    intro a₁ b₁ a₂ b₂ h12 h34 hm
    have h2 := (ev_all req rmem _ _ _).mp ((ev_all req rmem _ _ _).mp
      ((ev_all req rmem _ _ _).mp ((ev_all req rmem _ _ _).mp h1 b₂) a₂) b₁) a₁
    change exEvalRaw.choose req rmem (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim
      (Semiformula.or
        (Semiformula.or (Semiformula.nrel Language.Set.Rel.eq ![#0, #2])
          (Semiformula.or (Semiformula.nrel Language.Set.Rel.eq ![#1, #3]) Semiformula.falsum))
        (Semiformula.or (Semiformula.nrel Language.Set.Rel.mem (fun i => #(Fin.addCast 2 i)))
          (Semiformula.rel Language.Set.Rel.mem (fun i => #(i.addNat 2))))) at h2
    rw [ev_or, ev_or, ev_or, ev_or, ev_nrel_eq, ev_nrel_eq, ev_falsum, ev_nrel_mem, ev_rel_mem] at h2
    change ((¬ req (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #0)
        (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #2) ∨
      (¬ req (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #1)
        (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #3) ∨ False)) ∨
      (¬ rmem (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #0)
        (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #1) ∨
      rmem (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #2)
        (exTvRaw.choose (a₁ :> b₁ :> a₂ :> b₂ :> Fin.elim0) Empty.elim #3))) at h2
    rw [tvRaw_bvar, tvRaw_bvar, tvRaw_bvar, tvRaw_bvar] at h2
    rcases h2 with (h | h | h) | h | h
    · exact (h h12).elim
    · exact (h h34).elim
    · exact h.elim
    · exact (h hm).elim
    · exact h
  have hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂) :=
    fun a₁ b₁ a₂ b₂ h1 h2 =>
      ⟨hmem_fwd a₁ b₁ a₂ b₂ h1 h2, hmem_fwd a₂ b₂ a₁ b₁ (hsymm h1) (hsymm h2)⟩
  let s : Setoid ℕ := ⟨req, heqv⟩
  let V := Quotient s
  let mem : V → V → Prop :=
    Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
  have hV_zf : ∀ ψ ∈ 𝗭𝗙𝗖, exEvalRaw.choose Eq mem Fin.elim0 Empty.elim ψ := by
    intro ψ hψ
    have hq := (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim ψ).mpr (hT0 ψ hψ)
    exact (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hq
  have hV_σ := h V mem hV_zf
  have hraw_σ : exEvalRaw.choose req rmem Fin.elim0 Empty.elim σ := by
    have hq : exEvalRaw.choose Eq mem (Quotient.mk s ∘ Fin.elim0) (Quotient.mk s ∘ Empty.elim) σ :=
      (evalRaw_congr Eq mem σ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hV_σ
    exact (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim σ).mp hq
  exact hnσ ((hemb σ).mp hraw_σ)

end C14PadZFComplete

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory

section Kit
open scoped Classical

lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True) (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 mem e ε

lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False := exEv.choose_spec.2.1 mem e ε

lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 mem e ε v

lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.1 mem e ε v

lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.2.1 mem e ε v

lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) := exEv.choose_spec.2.2.2.2.2.1 mem e ε v

lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔ exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔ exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _; rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _; rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _; rw [ev_exs_raw, ev_all_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _; rw [ev_all_raw, ev_exs_raw]; simp_rw [ev_neg mem _ ε φ]; exact not_exists.symm

lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _; rw [ev_or, ev_neg, imp_iff_not_or]

lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]; exact iff_iff_implies_and_implies.symm

lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by change exEv.choose mem e ε Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by change exEv.choose mem e ε Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply, tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]; exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]; exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i; cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i => change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i); exact tv_bShift d e ε _
      · funext x; change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x); exact tv_bShift d e ε _

lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔ exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]; refine ev_congr mem φ rfl (funext fun x => tv_fvar e ε x)

lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator; rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]; rfl

lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball; rw [ev_all]
  refine forall_congr' fun d => ?_; rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]; rfl

lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs; rw [ev_exs]
  refine exists_congr fun d => ?_; rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]; rfl

lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isEmpty; rw [ev_all]
  refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]; unfold isNonempty; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]; unfold isSucc; rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h; rw [ev_exs] at h; obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩; rw [ev_all] at he; have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy; exact hy

lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h; rw [ev_all] at h; intro x y
  have hx := h x; rw [ev_all] at hx; have hxy := hx y
  rw [ev_exs] at hxy; obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩; rw [ev_all] at hz; have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw; exact hw

lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF; have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      exEv.choose mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c; unfold SetTheory.doubleton.dfn; rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; rfl
  have hSng : ∀ a b : V,
      exEv.choose mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b; unfold SetTheory.singleton.dfn; rw [ev_subst]
    have h1 : (fun i : Fin 3 => exTv.choose ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1, hDbl]; exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn; rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x; have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s; rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => exTv.choose (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng] at h1; have h2 := h1 hs'; rw [ev_all] at h2
    have h3 := h2 d; rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d, x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl] at h3; have h4 := h3 hd; rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => exTv.choose (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s, d] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl] at h4; exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => exTv.choose (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h1v, hSng]; intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm; subst hs_eq
    rw [ev_all]; intro d'; rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) = ![d', x, y] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h3v, hDbl]; intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm; subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => exTv.choose (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) = ![p, s', d'] := by
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [h4v, hDbl]; exact hp

lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, exEv.choose mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x; obtain ⟨d, hd⟩ := zf_pair hZF x y; obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : exEv.choose mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩; subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm; subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm); subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl <;> exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    rcases (hp₂ d₁).mp ((hp₁ d₁).mpr (Or.inr rfl)) with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

lemma bridge {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      C14PadZFComplete.exEvalRaw.choose Eq mem e ε φ ↔ exEv.choose mem e ε φ := by
  have ht : ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n),
      C14PadZFComplete.exTvRaw.choose e ε t = exTv.choose e ε t := by
    intro n e ε t
    cases t with
    | bvar i => rw [C14PadZFComplete.tvRaw_bvar]
    | fvar x => rw [C14PadZFComplete.tvRaw_fvar]
    | func f _ => exact (f : Empty).elim
  intro n e ε φ
  induction φ with
  | verum => rw [C14PadZFComplete.ev_verum, ev_verum_raw]
  | falsum => rw [C14PadZFComplete.ev_falsum, ev_falsum_raw]
  | rel r v => cases r with
    | eq => rw [C14PadZFComplete.ev_rel_eq, ev_rel_eq, ht, ht]
    | mem => rw [C14PadZFComplete.ev_rel_mem, ev_rel_mem, ht, ht]
  | nrel r v => cases r with
    | eq => rw [C14PadZFComplete.ev_nrel_eq, ev_nrel_eq, ht, ht]
    | mem => rw [C14PadZFComplete.ev_nrel_mem, ev_nrel_mem, ht, ht]
  | and φ ψ h1 h2 => rw [C14PadZFComplete.ev_and, ev_and_raw, h1, h2]
  | or φ ψ h1 h2 => rw [C14PadZFComplete.ev_or, ev_or_raw, h1, h2]
  | all φ h => rw [C14PadZFComplete.ev_all, ev_all_raw]; exact forall_congr' fun d => h _
  | exs φ h => rw [C14PadZFComplete.ev_exs, ev_exs_raw]; exact exists_congr fun d => h _

lemma complete (σ : SetTheorySentence)
    (h : ∀ (V : Type) (mem : V → V → Prop),
      (∀ ψ ∈ 𝗭𝗙𝗖, exEv.choose mem Fin.elim0 Empty.elim ψ) → exEv.choose mem Fin.elim0 Empty.elim σ) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 σ :=
  C14PadZFComplete.zfc_complete σ fun V mem hV =>
    (bridge mem _ _ σ).mpr (h V mem fun ψ hψ => (bridge mem _ _ ψ).mp (hV ψ hψ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L381-L418 (via LTS Wiki)
lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]; exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro _ _ _ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε; cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem => change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _; rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _; rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _; rw [ev_all_raw, ev_all_raw]; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _; rw [ev_exs_raw, ev_exs_raw]; exact exists_congr fun d => ih h (d :> e) ε

lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => ⟨fun h b => by rw [show b = Fin.elim0 from funext fun i => i.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := funext fun i => by cases i using Fin.cases <;> rfl
      rw [hb]; exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b; exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _; rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl; rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'; rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val); rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔ exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]; exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b; rw [ev_rew]; exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_all] at h1
  have h2 := h1 x; rw [ev_exs] at h2; obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl (ev_congr mem φ ?_ rfl))
  funext i; fin_cases i; exact tv_bvar _ _ 0

lemma prod_ex {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (A : V) :
    ∃ Q, ∀ z, mem z Q ↔ ∃ x, mem x A ∧ ∃ y, mem y A ∧
      exEv.choose mem ![z, x, y] Empty.elim SetTheory.kpair.dfn := by
  have hsub : ∀ {n : ℕ} (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n),
      exEv.choose mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
        ∀ z, mem z (exTv.choose e Empty.elim t) → mem z (exTv.choose e Empty.elim u) := by
    intro n e t u
    rw [ev_subst]; unfold isSubsetOf; rw [ev_ballMem]
    refine forall_congr' fun z => ?_
    rw [ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl
  have hpow : ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∀ w, mem w z → mem w x := by
    intro x
    have h := hZF Axiom.power ZermeloFraenkel.axiom_of_power_set
    unfold Axiom.power at h
    rw [ev_all] at h
    have h1 := h x
    rw [ev_exs] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, fun z => ?_⟩
    rw [ev_all] at hy
    have hz := hy z
    rw [ev_iff, ev_mem_op, tv_bvar, tv_bvar, hsub, tv_bvar, tv_bvar] at hz
    exact hz
  obtain ⟨P1, h1⟩ := hpow A
  obtain ⟨P2, h2⟩ := hpow P1
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0) (Semiformula.bexsMem (&0)
      ((Rewriting.emb SetTheory.kpair.dfn : Semiproposition ℒₛₑₜ 3) ⇜ ![#2, #1, #0]))
  obtain ⟨Q, hQ⟩ := zf_sep hZF φ (fun _ => A) P2
  have hφ : ∀ z, exEv.choose mem ![z] (fun _ => A) φ ↔ ∃ x, mem x A ∧ ∃ y, mem y A ∧
      exEv.choose mem ![z, x, y] Empty.elim SetTheory.kpair.dfn := by
    intro z
    dsimp only [φ]
    rw [ev_bexsMem]
    refine exists_congr fun x => and_congr (by rw [tv_fvar]) ?_
    rw [ev_bexsMem]
    refine exists_congr fun y => and_congr (by rw [tv_fvar]) ?_
    rw [ev_subst]
    refine (ev_rew mem _ _ Rew.emb _).trans (ev_congr mem _ ?_ (funext fun x => x.elim))
    funext k
    refine Eq.trans (show _ = exTv.choose _ _ (#k) from rfl) ((tv_bvar _ _ _).trans ?_)
    fin_cases k <;> exact tv_bvar _ _ _
  refine ⟨Q, fun z => ((hQ z).trans (and_congr Iff.rfl (hφ z))).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, hx, y, hy, hk⟩ := h
  obtain ⟨s, d, hs, hd, hz⟩ := (kpair_eval_iff hZF z x y).1 hk
  refine (h2 z).2 fun w hw => (h1 w).2 fun u hu => ?_
  rcases (hz w).1 hw with rfl | rfl
  · rw [(hs u).1 hu]; exact hx
  · rcases (hd u).1 hu with rfl | rfl
    · exact hx
    · exact hy

end Kit
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

lemma call1 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) (t0 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0]) ↔
      exEv.choose m ![exTv.choose e ε t0] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i; rfl

lemma call2 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 2) (t0 t1 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0, t1]) ↔
      exEv.choose m ![exTv.choose e ε t0, exTv.choose e ε t1] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

lemma call3 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 3) (t0 t1 t2 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0, t1, t2]) ↔
      exEv.choose m ![exTv.choose e ε t0, exTv.choose e ε t1, exTv.choose e ε t2] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

lemma call4 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 4) (t0 t1 t2 t3 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0, t1, t2, t3]) ↔
      exEv.choose m ![exTv.choose e ε t0, exTv.choose e ε t1, exTv.choose e ε t2, exTv.choose e ε t3] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

lemma call6 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 6) (t0 t1 t2 t3 t4 t5 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0, t1, t2, t3, t4, t5]) ↔
      exEv.choose m ![exTv.choose e ε t0, exTv.choose e ε t1, exTv.choose e ε t2, exTv.choose e ε t3, exTv.choose e ε t4, exTv.choose e ε t5] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

abbrev Sat {V : Type} (m : V → V → Prop) (φ : SetTheorySentence) :=
  exEv.choose m Fin.elim0 Empty.elim φ
abbrev ZFM {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙, Sat m ψ

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

abbrev Eval {V : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
abbrev Dom {V : Type} (m : V → V → Prop) (A : V) := {x // m x A}
def edge {V : Type} (m : V → V → Prop) (E x y : V) :=
  ∃ p, m p E ∧ Eval m ![p, x, y] kpair.dfn
def graph {V : Type} (m : V → V → Prop) (A E : V) (x y : Dom m A) :=
  edge m E x.val y.val
def qForm : SetTheorySemisentence 3 := “x y E. ∃ p ∈ E, !kpair.dfn p x y”

lemma qEval {V : Type} (m : V → V → Prop) (x y E : V) :
    Eval m ![x,y,E] qForm ↔ edge m E x y := by
  unfold Eval qForm edge
  simp only [ev_bexsMem, tv_bvar, call3]
  rfl

-- Parameterized version of the parent reduction's relativization lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4d127c85296f6f4d1f327c0abb9aac6ec19418/reductions/Constant14.c14_upper_bound.R1.H2.R2.H1.R1.H1.R1.lean#L2537-L2694 (via LTS Wiki)
noncomputable def rel {k : ℕ} (a : SetTheorySemisentence k) : SetTheorySemisentence (k+2) :=
  let c {n} (t : Semiterm ℒₛₑₜ Empty n) : Semiterm ℒₛₑₜ Empty (n + 2) :=
    Rew.subst (fun i => #(i.castAdd 2)) t
  let q : Semisentence ℒₛₑₜ 3 := “x y E. ∃ p ∈ E, !kpair.dfn p x y”
  let m {n k} (r : Language.Set.Rel k) :
      (Fin k → Semiterm ℒₛₑₜ Empty n) → Semisentence ℒₛₑₜ (n + 2) := match r with
    | .eq => fun v => .rel .eq fun i => c (v i)
    | .mem => fun v => q ⇜ ![c (v 0), c (v 1), #(.natAdd n 1)]
  @Semiformula.rec ℒₛₑₜ Empty (fun n _ => Semisentence ℒₛₑₜ (n + 2)) ⊤ ⊥
      (fun r v => m r v) (fun r v => ∼m r v) (fun _ _ a b => a ⋏ b) (fun _ _ a b => a ⋎ b)
      (fun {n} _ a => ∀¹ (“#0 ∈ #(.natAdd (n + 1) 0)” 🡒 a))
      (fun {n} _ a => ∃¹ (“#0 ∈ #(.natAdd (n + 1) 0)” ⋏ a)) k a

def extendEnv {V : Type} (mem : V → V → Prop) (A E : V) {n : ℕ}
    (e : Fin n → Dom mem A) (i : Fin (n + 2)) : V :=
  if h : i.1 < n then (e ⟨i.1, h⟩).1 else if i.1 = n then A else E

lemma relEval {V : Type} (mem : V → V → Prop) (A E : V) {k : ℕ}
    (a : SetTheorySemisentence k) (d : Fin k → Dom mem A) :
    Eval mem (extendEnv mem A E d) (rel a) ↔ Eval (graph mem A E) d a := by
  let c {n} (t : Semiterm ℒₛₑₜ Empty n) : Semiterm ℒₛₑₜ Empty (n + 2) :=
    Rew.subst (fun i => #(i.castAdd 2)) t
  let q : Semisentence ℒₛₑₜ 3 := “x y E. ∃ p ∈ E, !kpair.dfn p x y”
  let m {n k} (r : Language.Set.Rel k) :
      (Fin k → Semiterm ℒₛₑₜ Empty n) → Semisentence ℒₛₑₜ (n + 2) := match r with
    | .eq => fun v => .rel .eq fun i => c (v i)
    | .mem => fun v => q ⇜ ![c (v 0), c (v 1), #(.natAdd n 1)]
  let M : {x // mem x A} → {x // mem x A} → Prop := fun x y => ∃ p, mem p E ∧
          exEv.choose mem ![p, x.1, y.1] Empty.elim SetTheory.kpair.dfn
  let en : ∀ {n : ℕ}, (Fin n → {x // mem x A}) → Fin (n + 2) → V := fun {n} e i =>
    if h : i.1 < n then (e ⟨i.1, h⟩).1 else if i.1 = n then A else E
  have en0 : ∀ {n : ℕ} (e : Fin n → {x // mem x A}) (i : Fin n), en e (i.castAdd 2) = (e i).1 := by
    intro n e i
    change (if h : i.1 < n then (e ⟨i.1, h⟩).1 else _) = _
    rw [dif_pos i.2]
  have enA : ∀ {n : ℕ} (e : Fin n → {x // mem x A}), en e (Fin.natAdd n 0) = A := by
    intro n e
    change (if h : n + 0 < n then (e ⟨n + 0, h⟩).1 else if n + 0 = n then A else E) = _
    rw [dif_neg (by omega), if_pos (by omega)]
  have enE : ∀ {n : ℕ} (e : Fin n → {x // mem x A}), en e (Fin.natAdd n 1) = E := by
    intro n e
    change (if h : n + 1 < n then (e ⟨n + 1, h⟩).1 else if n + 1 = n then A else E) = _
    rw [dif_neg (by omega), if_neg (by omega)]
  have enS : ∀ {n : ℕ} (e : Fin n → {x // mem x A}) (d : {x // mem x A}),
      (d.1 :> en e : Fin (n + 2 + 1) → V) = en (n := n + 1) (d :> e) := by
    intro n e d
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change d.1 = if h : 0 < n + 1 then _ else _
      rw [dif_pos (by omega)]; rfl
    · change (if h : j.1 < n then (e ⟨j.1, h⟩).1 else if j.1 = n then A else E) =
        if h : j.1 + 1 < n + 1 then ((d :> e : Fin (n + 1) → _) ⟨j.1 + 1, h⟩).1
          else if j.1 + 1 = n + 1 then A else E
      by_cases h : j.1 < n
      · rw [dif_pos h, dif_pos (by omega)]; rfl
      · rw [dif_neg h, dif_neg (by omega)]
        by_cases h2 : j.1 = n
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
  have ht : ∀ {n : ℕ} (e : Fin n → {x // mem x A}) (t : Semiterm ℒₛₑₜ Empty n),
      exTv.choose (en e) Empty.elim
        (Rew.subst (fun i => (#(i.castAdd 2) : Semiterm ℒₛₑₜ Empty (n + 2))) t) =
      (exTv.choose e Empty.elim t).1 := by
    intro n e t
    cases t with
    | bvar i => rw [tv_rew]; exact (tv_bvar _ _ _).trans ((tv_bvar _ _ _).trans ((en0 e i).trans (congrArg Subtype.val (tv_bvar e _ i).symm)))
    | fvar x => exact x.elim
    | func f _ => exact (f : Empty).elim
  have hq : ∀ {n : ℕ} (e : Fin n → {x // mem x A}) (t u : Semiterm ℒₛₑₜ Empty n),
      exEv.choose mem (en e) Empty.elim
        ((“x y E. ∃ p ∈ E, !kpair.dfn p x y” : Semisentence ℒₛₑₜ 3) ⇜
          ![Rew.subst (fun i => (#(i.castAdd 2) : Semiterm ℒₛₑₜ Empty (n + 2))) t,
            Rew.subst (fun i => (#(i.castAdd 2) : Semiterm ℒₛₑₜ Empty (n + 2))) u,
            #(.natAdd n 1)]) ↔
      M (exTv.choose e Empty.elim t) (exTv.choose e Empty.elim u) := by
    intro n e t u
    rw [ev_subst, ev_bexsMem]
    refine exists_congr fun p => and_congr (iff_of_eq (congrArg (mem p) ?_)) ?_
    · rw [tv_bvar]; exact (tv_bvar _ _ _).trans (enE e)
    · rw [ev_subst]
      refine ev_congr mem _ ?_ rfl
      funext i
      fin_cases i
      · exact tv_bvar _ _ _
      · exact (tv_bvar _ _ _).trans (ht e t)
      · exact (tv_bvar _ _ _).trans (ht e u)
  have key : ∀ {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (e : Fin n → {x // mem x A}),
      exEv.choose mem (en e) Empty.elim
        (@Semiformula.rec ℒₛₑₜ Empty (fun n _ => Semisentence ℒₛₑₜ (n + 2)) ⊤ ⊥
      (fun r v => m r v) (fun r v => ∼m r v) (fun _ _ a b => a ⋏ b) (fun _ _ a b => a ⋎ b)
      (fun {n} _ a => ∀¹ (“#0 ∈ #(.natAdd (n + 1) 0)” 🡒 a))
      (fun {n} _ a => ∃¹ (“#0 ∈ #(.natAdd (n + 1) 0)” ⋏ a)) n φ) ↔
      exEv.choose M e Empty.elim φ := by
    intro n φ
    induction φ with
    | verum => intro e; exact iff_of_true ((ev_verum mem _ _).2 trivial) ((ev_verum_raw M _ _).2 trivial)
    | falsum => intro e; exact iff_of_false (fun h => (ev_falsum mem _ _).1 h) (fun h => (ev_falsum_raw M _ _).1 h)
    | rel r v => intro e; cases r with
      | eq =>
        refine (ev_rel_eq mem _ _ _).trans (Iff.trans ?_ (ev_rel_eq M _ _ _).symm)
        rw [ht, ht]; exact Subtype.ext_iff.symm
      | mem => exact (hq e _ _).trans (ev_rel_mem M _ _ _).symm
    | nrel r v => intro e; cases r with
      | eq =>
        refine (ev_neg mem _ _ _).trans (Iff.trans (not_congr ?_) (ev_nrel_eq M _ _ _).symm)
        refine (ev_rel_eq mem _ _ _).trans ?_
        rw [ht, ht]; exact Subtype.ext_iff.symm
      | mem =>
        refine (ev_neg mem _ _ _).trans (Iff.trans (not_congr ?_) (ev_nrel_mem M _ _ _).symm)
        exact hq e _ _
    | and φ ψ h1 h2 =>
      intro e
      refine (ev_and mem _ _ _ _).trans (Iff.trans ?_ (ev_and_raw M _ _ _ _).symm)
      exact and_congr (h1 e) (h2 e)
    | or φ ψ h1 h2 =>
      intro e
      refine (ev_or mem _ _ _ _).trans (Iff.trans ?_ (ev_or_raw M _ _ _ _).symm)
      exact or_congr (h1 e) (h2 e)
    | all φ h =>
      intro e
      refine (ev_all mem _ _ _).trans (Iff.trans ?_ (ev_all_raw M _ _ _).symm)
      constructor
      · intro H d
        have := (ev_imp mem _ _ _ _).1 (H d.1) ((ev_mem_op mem _ _ _ _).2 (by
          rw [tv_bvar, enS, tv_bvar, enA]; exact d.2))
        rw [enS] at this
        exact (h _).1 this
      · intro H d
        refine (ev_imp mem _ _ _ _).2 fun hd => ?_
        have hd' : mem d A := by
          have := (ev_mem_op mem _ _ _ _).1 hd
          rw [tv_bvar, tv_bvar] at this
          exact (congrArg (mem d) (enA e)).mp this
        have := (h _).2 (H ⟨d, hd'⟩)
        rw [← enS] at this
        exact this
    | exs φ h =>
      intro e
      refine (ev_exs mem _ _ _).trans (Iff.trans ?_ (ev_exs_raw M _ _ _).symm)
      constructor
      · rintro ⟨d, H⟩
        obtain ⟨hd, H⟩ := (ev_and mem _ _ _ _).1 H
        have hd' : mem d A := by
          have := (ev_mem_op mem _ _ _ _).1 hd
          rw [tv_bvar, tv_bvar] at this
          exact (congrArg (mem d) (enA e)).mp this
        refine ⟨⟨d, hd'⟩, (h _).1 ?_⟩
        rw [← enS]
        exact H
      · rintro ⟨d, H⟩
        refine ⟨d.1, (ev_and mem _ _ _ _).2 ⟨(ev_mem_op mem _ _ _ _).2 ?_, ?_⟩⟩
        · rw [tv_bvar, tv_bvar]; exact (congrArg (mem d.1) (enA e)).mpr d.2
        · rw [enS]; exact (h _).2 H
  exact key a d

lemma relZero {V : Type} (m : V → V → Prop) (A E : V) (a : SetTheorySentence) :
    Eval m ![A,E] (rel a) ↔ Sat (graph m A E) a := by
  have h := relEval m A E a Fin.elim0
  have he : extendEnv m A E Fin.elim0 = ![A,E] := by funext i; fin_cases i <;> rfl
  rw [he] at h; exact h

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

variable {V : Type} {m : V → V → Prop}

lemma cut (h : ZFM m) (a : V) {n : ℕ} (p : Fin n → V) (φ : SetTheorySemisentence (n+1)) :
    ∃ y, ∀ x, m x y ↔ m x a ∧ Eval m (x :> p) φ := by
  let ε := fun i : ℕ => if hi : i < n then p ⟨i,hi⟩ else a
  let ts : Fin (n+1) → Semiterm ℒₛₑₜ ℕ 1 := #0 :> fun i => &i.val
  obtain ⟨y,hy⟩ := zf_sep h ((Rewriting.emb φ : Semiproposition ℒₛₑₜ (n+1)) ⇜ ts) ε a
  refine ⟨y, fun x => (hy x).trans (and_congr Iff.rfl ?_)⟩
  rw [ev_subst]
  refine (ev_rew m _ _ Rew.emb _).trans (ev_congr m φ ?_ (funext fun i => i.elim))
  funext i
  refine (tv_bvar _ _ i).trans ?_
  cases i using Fin.cases with
  | zero => exact tv_bvar _ _ 0
  | succ j =>
    refine (tv_fvar _ _ j.val).trans ?_
    dsimp only [ε]; rw [dif_pos j.isLt]; rfl

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

-- Unary variant of the parent reduction's nesting lemma.
variable {V : Type} (m : V → V → Prop) {n : ℕ}

lemma nestF1 (φ : SetTheorySemisentence 2)
    (e : Fin n → V) (P : SetTheorySemisentence (n + 1)) (y : V) :
    exEv.choose m (y :> e) Empty.elim (Semiformula.nestFormulaeFunc φ ![P]) ↔
      ∀ a : V, exEv.choose m (a :> e) Empty.elim P →
        exEv.choose m ![y,a] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [ev_all]
  refine forall_congr' fun a => ?_
  rw [ev_imp, ev_and, ev_verum, and_true, ev_subst, ev_subst]
  refine imp_congr (ev_congr m P ?_ rfl) (ev_congr m φ ?_ rfl)
  · funext k; cases k using Fin.cases <;> exact tv_bvar _ _ _
  · funext k; fin_cases k <;> exact tv_bvar _ _ _

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L628-L637 (via LTS Wiki)
lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h; rw [ev_all] at h; intro x
  have hx := h x; rw [ev_exs] at hx; obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L639-L648 (via LTS Wiki)
lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h; rw [ev_all] at h; intro x hx
  have h1 := h x; rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩; rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin; exact hmin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L689-L693 (via LTS Wiki)
lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L704-L718 (via LTS Wiki)
lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩; rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def productRel (m : V → V → Prop) (W A p : V) :=
  ∃ i, m i W ∧ ∃ x, m x A ∧ Eval m ![p,i,x] kpair.dfn

lemma productEval (m : V → V → Prop) (P W A : V) :
    Eval m ![P,W,A] prod.dfn ↔ ∀ p, m p P ↔ productRel m W A p := by
  unfold Eval prod.dfn productRel
  simp only [ev_all,ev_iff,ev_mem_op,ev_bexsMem,call3,tv_bvar,Matrix.cons_val]

lemma productSet (h : ZFM m) (W A : V) :
    ∃ P, ∀ p, m p P ↔ productRel m W A p := by
  obtain ⟨d,hd⟩ := zf_pair h W A
  obtain ⟨u,hu⟩ := zf_union h d
  obtain ⟨q,hq⟩ := prod_ex h u
  let φ : SetTheorySemisentence 3 := “p W A. ∃ i ∈ W, ∃ x ∈ A, !kpair.dfn p i x”
  obtain ⟨P,hP⟩ := cut h q ![W,A] φ
  refine ⟨P,fun p => ?_⟩
  have he : Eval m ![p,W,A] φ ↔ productRel m W A p := by
    unfold Eval φ productRel
    simp only [ev_bexsMem,call3,tv_bvar,Matrix.cons_val]
  rw [hP,he]
  refine ⟨And.right,fun hp => ⟨(hq p).mpr ?_,hp⟩⟩
  obtain ⟨i,hi,x,hx,hk⟩ := hp
  exact ⟨i,(hu i).mpr ⟨W,(hd W).mpr (Or.inl rfl),hi⟩,
    x,(hu x).mpr ⟨A,(hd A).mpr (Or.inr rfl),hx⟩,hk⟩

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

structure StdNum {V : Type} (m : V → V → Prop) (N : ℕ → V) : Prop where
  num : ∀ n x, Eval m ![x] (Constant14.numeral n) ↔ x = N n
  mem : ∀ n x, m x (N n) ↔ ∃ k < n, x = N k
  inj : Function.Injective N
  succ : ∀ n x, m x (N (n+1)) ↔ x = N n ∨ m x (N n)

def cpair (x y : ℕ) : ℕ := (x+y+1)*(x+y+1)+x

inductive Prog where
  | top
  | eqv (i j : ℕ)
  | mem (i j : ℕ)
  | nand (a b : Prog)
  | exs (a : Prog)

def Prog.code : Prog → ℕ
  | .top => cpair 0 0
  | .eqv i j => cpair 1 (cpair i j)
  | .mem i j => cpair 2 (cpair i j)
  | .nand a b => cpair 3 (cpair a.code b.code)
  | .exs a => cpair 4 a.code

def Prog.holds {X : Type} (r : X → X → Prop) : Prog → List X → Prop
  | .top, _ => True
  | .eqv i j, l => ∃ x y, l[i]? = some x ∧ l[j]? = some y ∧ x = y
  | .mem i j, l => ∃ x y, l[i]? = some x ∧ l[j]? = some y ∧ r x y
  | .nand a b, l => ¬(a.holds r l ∧ b.holds r l)
  | .exs a, l => ∃ x, a.holds r (x :: l)

def Stack {V : Type} (m : V → V → Prop) : List V → V → Prop
  | [], s => ∀ y, ¬m y s
  | x :: xs, s => ∃ t, Stack m xs t ∧ Eval m ![s,x,t] kpair.dfn
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

/-- Every externally finite ordinal has a unique interpretation, even
in a model with nonstandard natural numbers. -/
lemma standardNumbers (h : ZFM m) : ∃ N, StdNum m N := by
  obtain ⟨z,hz⟩ := zf_empty h
  let N : ℕ → V := Nat.rec z (fun _ x => (exists_succ h x).choose)
  have hs : ∀ n x, m x (N (n+1)) ↔ x = N n ∨ m x (N n) :=
    fun n => (exists_succ h (N n)).choose_spec
  have he : ∀ n x, m x (N n) ↔ ∃ k < n, x = N k := by
    intro n
    induction n with
    | zero =>
      intro x
      exact iff_of_false (hz x) (fun ⟨k,hk,_⟩ => Nat.not_lt_zero k hk)
    | succ n ih =>
      intro x
      rw [hs, ih]
      constructor
      · rintro (hx | ⟨k,hk,hx⟩)
        · exact ⟨n,Nat.lt_succ_self _,hx⟩
        · exact ⟨k,Nat.lt_succ_of_lt hk,hx⟩
      · rintro ⟨k,hk,hx⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · exact Or.inr ⟨k,hlt,hx⟩
        · exact Or.inl hx
  have hi : Function.Injective N := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (no_self_mem h _ ((he j (N j)).mpr ⟨i,hlt,hij.symm⟩)).elim
    · exact heq
    · exact (no_self_mem h _ ((he i (N i)).mpr ⟨j,hgt,hij⟩)).elim
  refine ⟨N,?_,he,hi,hs⟩
  intro n
  induction n with
  | zero =>
    intro x
    change Eval m ![x] (“x. !isEmpty x” : SetTheorySemisentence 1) ↔ x = z
    unfold Eval
    rw [ev_isEmpty,tv_bvar]
    exact ⟨fun hx => (zf_ext h _ _).mpr fun y => iff_of_false (hx y) (hz y),
      by rintro rfl; exact hz⟩
  | succ n ih =>
    intro x
    change Eval m ![x] (Semiformula.nestFormulaeFunc isSucc ![Constant14.numeral n]) ↔ _
    refine (nestF1 m isSucc ![] _ x).trans ?_
    unfold Eval at ih
    simp only [ih, forall_eq]
    unfold isSucc
    simp only [ev_all,ev_iff,ev_mem_op,ev_or,ev_eq_op,tv_bvar,Matrix.cons_val]
    exact ⟨fun hh => (zf_ext h _ _).mpr fun y => (hh y).trans (hs n y).symm,
      by rintro rfl; exact hs n⟩

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {N : ℕ → V}

lemma arGraph (h : ZFM m) (N f : ℕ → V) (n : ℕ) :
    ∃ E, ∀ i x, edge m E i x ↔ ∃ k < n, i = N k ∧ x = f k := by
  induction n with
  | zero =>
    obtain ⟨e,he⟩ := zf_empty h
    exact ⟨e,fun i x => ⟨fun ⟨p,hp,_⟩ => (he p hp).elim,
      fun ⟨k,hk,_⟩ => (Nat.not_lt_zero k hk).elim⟩⟩
  | succ n ih =>
    obtain ⟨E,H⟩ := ih
    obtain ⟨p,hp⟩ := kpair_exists h (N n) (f n)
    obtain ⟨a,ha⟩ := zf_pair h p p
    obtain ⟨b,hb⟩ := zf_pair h a E
    obtain ⟨u,hu⟩ := zf_union h b
    refine ⟨u,fun i x => ?_⟩
    constructor
    · rintro ⟨q,hq,hk⟩
      obtain ⟨w,hw,hwq⟩ := (hu q).mp hq
      rcases (hb w).mp hw with rfl | rfl
      · have eq : q = p := or_self_iff.mp ((ha q).mp hwq)
        subst q
        exact ⟨n,by omega,kpair_inj h hk hp⟩
      · obtain ⟨k,hl,he⟩ := (H i x).mp ⟨q,hwq,hk⟩
        exact ⟨k,by omega,he⟩
    · rintro ⟨k,hl,rfl,rfl⟩
      by_cases e : k = n
      · subst k
        exact ⟨p,(hu p).mpr ⟨a,(hb a).mpr (.inl rfl),(ha p).mpr (.inl rfl)⟩,hp⟩
      obtain ⟨q,hq,hk⟩ := (H _ _).mpr ⟨k,by omega,rfl,rfl⟩
      exact ⟨q,(hu q).mpr ⟨E,(hb E).mpr (.inr rfl),hq⟩,hk⟩

lemma arSucc (h : ZFM m) (s : StdNum m N) (n : ℕ) (x : V) :
    Eval m ![x,N n] isSucc ↔ x = N (n+1) := by
  rw [zf_ext h x (N (n+1))]
  unfold Eval isSucc
  simp only [ev_all,ev_iff,ev_or,ev_eq_op,ev_mem_op,tv_bvar,Matrix.cons_val,s.succ]
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {N : ℕ → V}

def arZero := Constant14.numeral 0

def arIter (R : SetTheorySemisentence 3) : SetTheorySemisentence 4 :=
  “z n a b. ∃ g, (∃ o, !arZero o ∧ !qForm o a g) ∧
    (∀ i ∈ n, ∀ v, !qForm i v g → ∃ j, !isSucc j i ∧ ∃ w, !R w v b ∧ !qForm j w g) ∧
    (∀ v, !qForm n v g → v = z)”

lemma arIter_spec (h : ZFM m) (s : StdNum m N) (R : SetTheorySemisentence 3)
    (f : ℕ → V) (b : V) (step : ∀ k w, Eval m ![w,f k,b] R ↔ w = f (k+1))
    (n : ℕ) (z : V) : Eval m ![z,N n,f 0,b] (arIter R) ↔ z = f n := by
  have hz : ∀ o, Eval m ![o] arZero ↔ o = N 0 := s.num 0
  have he := qEval m
  unfold Eval at he hz step ⊢
  unfold arIter
  simp only [ev_exs,ev_and,ev_all,ev_ballMem,ev_imp,ev_eq_op,call1,call2,call3,
    tv_bvar,Matrix.cons_val,he,hz]
  constructor
  · rintro ⟨g,⟨o,rfl,h0⟩,hs,hf⟩
    have H : ∀ k ≤ n, edge m g (N k) (f k) := by
      intro k
      induction k with
      | zero => exact fun _ => h0
      | succ k ih =>
        intro hk
        obtain ⟨j,hj,w,hw,hwg⟩ := hs (N k) ((s.mem n _).mpr ⟨k,hk,rfl⟩) _ (ih (by omega))
        rwa [(arSucc h s k j).mp hj,(step k w).mp hw] at hwg
    exact (hf _ (H n le_rfl)).symm
  · rintro rfl
    obtain ⟨g,hg⟩ := arGraph h N f (n+1)
    refine ⟨g,⟨N 0,rfl,(hg _ _).mpr ⟨0,by omega,rfl,rfl⟩⟩,?_,?_⟩
    · intro i hi v hv
      obtain ⟨k,_,rfl,rfl⟩ := (hg i v).mp hv
      obtain ⟨l,hl,eq⟩ := (s.mem n _).mp hi
      have := s.inj eq
      exact ⟨N (k+1),(arSucc h s k _).mpr rfl,f (k+1),(step k _).mpr rfl,
        (hg _ _).mpr ⟨k+1,by omega,rfl,rfl⟩⟩
    · intro v hv
      obtain ⟨k,_,eq,rfl⟩ := (hg _ _).mp hv
      rw [s.inj eq]
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {N : ℕ → V}

def arInc : SetTheorySemisentence 3 := “w v b. !isSucc w v”
def arPlus := arIter arInc
def arAdd : SetTheorySemisentence 3 := “z x y. !arPlus z y x x”
def arTimes := arIter arAdd
def arMul : SetTheorySemisentence 3 := “z x y. ∃ o, !arZero o ∧ !arTimes z y o x”

lemma arAdd_spec (h : ZFM m) (s : StdNum m N) (i j : ℕ) (z : V) :
    Eval m ![z,N i,N j] arAdd ↔ z = N (i+j) := by
  have step : ∀ k w, Eval m ![w,N (i+k),N i] arInc ↔ w = N (i+(k+1)) := by
    intro k w
    unfold Eval arInc
    simp only [call2,tv_bvar,Matrix.cons_val]
    exact arSucc h s (i+k) w
  unfold Eval arAdd
  simp only [call4,tv_bvar,Matrix.cons_val]
  exact arIter_spec h s arInc (fun k => N (i+k)) (N i) step j z

lemma arMul_spec (h : ZFM m) (s : StdNum m N) (i j : ℕ) (z : V) :
    Eval m ![z,N i,N j] arMul ↔ z = N (i*j) := by
  have step : ∀ k w, Eval m ![w,N (i*k),N i] arAdd ↔ w = N (i*(k+1)) := by
    intro k w
    rw [Nat.mul_succ]
    exact arAdd_spec h s (i*k) i w
  have hz : ∀ o, Eval m ![o] arZero ↔ o = N 0 := s.num 0
  unfold Eval at hz ⊢
  unfold arMul
  simp only [ev_exs,ev_and,call1,call4,tv_bvar,Matrix.cons_val,hz,exists_eq_left]
  exact arIter_spec h s arAdd (fun k => N (i*k)) (N i) step j z
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {N : ℕ → V}

def pairFml : SetTheorySemisentence 3 :=
  “z x y. x ∈ z ∧ y ∈ z ∧ ∃ a, !arAdd a x y ∧ ∃ b, !isSucc b a ∧
    ∃ c, !arMul c b b ∧ !arAdd z c x”

lemma pairFml_spec (h : ZFM m) (s : StdNum m N) (i j : ℕ) (x y : V) :
    Eval m ![N (cpair i j), x, y] pairFml ↔ x = N i ∧ y = N j := by
  have lt : ∀ a b c d : ℕ, a+b < c+d → cpair a b < cpair c d := by
    intro a b c d hab
    unfold cpair
    nlinarith
  have add := arAdd_spec h s
  have mul := arMul_spec h s
  have suc := arSucc h s
  unfold Eval at add mul suc ⊢
  unfold pairFml
  simp only [ev_and,ev_mem_op,ev_exs,call3,call2,tv_bvar,Matrix.cons_val]
  constructor
  · rintro ⟨hx,hy,a,ha,b,hb,c,hc,hz⟩
    obtain ⟨u,_,rfl⟩ := (s.mem _ _).mp hx
    obtain ⟨v,_,rfl⟩ := (s.mem _ _).mp hy
    obtain rfl := (add u v a).mp ha
    obtain rfl := (suc (u+v) b).mp hb
    obtain rfl := (mul (u+v+1) (u+v+1) c).mp hc
    have eq : cpair i j = cpair u v := s.inj ((add _ u _).mp hz)
    have es : i+j = u+v := by
      rcases lt_trichotomy (i+j) (u+v) with e|e|e
      · exact (ne_of_lt (lt i j u v e) eq).elim
      · exact e
      · exact (ne_of_lt (lt u v i j e) eq.symm).elim
    unfold cpair at eq
    rw [es] at eq
    have ei : u = i := by omega
    exact ⟨congrArg N ei,congrArg N (show v = j by omega)⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨(s.mem _ _).mpr ⟨i,?_,rfl⟩,(s.mem _ _).mpr ⟨j,?_,rfl⟩,
      N (i+j),(add i j _).mpr rfl,N (i+j+1),(suc (i+j) _).mpr rfl,
      N ((i+j+1)*(i+j+1)),(mul _ _ _).mpr rfl,(add _ i _).mpr rfl⟩ <;>
      unfold cpair <;> nlinarith
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def lookupFml : SetTheorySemisentence 3 :=
  “s i x. ∃ T, !qForm i s T ∧ ∀ j, ∀ u, !qForm j u T →
    ∃ a, ∃ t, !kpair.dfn u a t ∧
      ((!isEmpty j ∧ a = x) ∨ ∃ k, !isSucc j k ∧ !qForm k t T)”

namespace Lookup
def Step (m : V → V → Prop) (x T j u : V) :=
  ∃ a t, Eval m ![u,a,t] kpair.dfn ∧
    (((∀ y, ¬ m y j) ∧ a = x) ∨ ∃ k, (∀ y, m y j ↔ y = k ∨ m y k) ∧ edge m T k t)

def Trace (m : V → V → Prop) (x j u : V) :=
  ∃ T, edge m T j u ∧ ∀ b v, edge m T b v → Step m x T b v

lemma insertEdge (h : ZFM m) (x T j u : V)
    (ht : ∀ b v, edge m T b v → Step m x T b v) (hs : Step m x T j u) :
    Trace m x j u := by
  obtain ⟨p,hp⟩ := kpair_exists h j u
  obtain ⟨d,hd⟩ := zf_pair h p p
  obtain ⟨e,he⟩ := zf_pair h d T
  obtain ⟨U,hU⟩ := zf_union h e
  have sub : ∀ b v, edge m T b v → edge m U b v := by
    rintro b v ⟨q,hq,hk⟩
    exact ⟨q,(hU q).mpr ⟨T,(he T).mpr (.inr rfl),hq⟩,hk⟩
  refine ⟨U,⟨p,(hU p).mpr ⟨d,(he d).mpr (.inl rfl),(hd p).mpr (.inl rfl)⟩,hp⟩,?_⟩
  rintro b v ⟨q,hq,hk⟩
  have old : Step m x T b v := by
    obtain ⟨r,hr,hqr⟩ := (hU q).mp hq
    rcases (he r).mp hr with rfl | rfl
    · have eq := ((hd q).mp hqr).elim id id
      subst q
      obtain ⟨rfl,rfl⟩ := kpair_inj h hk hp
      exact hs
    · exact ht b v ⟨q,hqr,hk⟩
  obtain ⟨a,t,ha,H⟩ := old
  refine ⟨a,t,ha,H.imp id ?_⟩
  rintro ⟨k,hk',he'⟩
  exact ⟨k,hk',sub k t he'⟩
end Lookup
open Lookup

set_option maxHeartbeats 1000000 in
lemma lookupFml_spec (h : ZFM m) {N : ℕ → V} (sn : StdNum m N)
    (i : ℕ) (l : List V) (s x : V) (hs : Stack m l s) :
    Eval m ![s,N i,x] lookupFml ↔ l[i]? = some x := by
  have he : Eval m ![s,N i,x] lookupFml ↔ Trace m x (N i) s := by
    have q := qEval m
    unfold Eval at q
    unfold Eval lookupFml Trace Step
    simp only [ev_exs,ev_and,ev_all,ev_imp,ev_or,ev_eq_op,ev_isEmpty,ev_isSucc,
      call3,tv_bvar,Matrix.cons_val,q]
  rw [he]
  clear he
  have hz : ∀ y, ¬ m y (N 0) := by
    intro y hy
    obtain ⟨k,hk,_⟩ := (sn.mem 0 y).mp hy
    exact Nat.not_lt_zero k hk
  induction l generalizing i s with
  | nil =>
    simp only [List.getElem?_nil, reduceCtorEq, iff_false]
    rintro ⟨T,ht,H⟩
    obtain ⟨a,t,hp,_⟩ := H _ _ ht
    obtain ⟨d,e,_,_,hd⟩ := (kpair_eval_iff h s a t).mp hp
    exact hs d ((hd d).mpr (.inl rfl))
  | cons b l ih =>
    obtain ⟨t,ht,hp⟩ := hs
    constructor
    · rintro ⟨T,hT,H⟩
      obtain ⟨a,v,hv,ha⟩ := H _ _ hT
      obtain ⟨rfl,rfl⟩ := kpair_inj h hv hp
      rcases ha with ⟨hem,rfl⟩ | ⟨k,hk,hed⟩
      · cases i with
        | zero => rfl
        | succ n => exact (hem _ ((sn.succ n _).mpr (.inl rfl))).elim
      · obtain ⟨n,_,rfl⟩ := (sn.mem i k).mp ((hk k).mpr (.inl rfl))
        have eq : i = n+1 := sn.inj ((zf_ext h _ _).mpr fun y => (hk y).trans (sn.succ n y).symm)
        subst i
        exact (ih n _ ht).mp ⟨T,hed,H⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq]
        rintro rfl
        exact insertEdge h _ (N 0) _ _ (by
          rintro j u ⟨p,hp',_⟩
          exact (hz p hp').elim) ⟨_,_,hp,.inl ⟨hz,rfl⟩⟩
      | succ n =>
        intro hi
        obtain ⟨T,hT,H⟩ := (ih n _ ht).mpr hi
        exact insertEdge h _ T _ _ H ⟨_,_,hp,.inr ⟨_,sn.succ n,hT⟩⟩
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def cNeg (p : Prog) := Prog.nand p .top
def cAnd (p q : Prog) := cNeg (.nand p q)

lemma cTrans {n : ℕ} (φ : SetTheorySemisentence n) (d : Fin n → ℕ) :
    ∃ p : Prog, ∀ {X : Type} (r : X → X → Prop) (e : Fin n → X) (l : List X),
      (∀ i, l[d i]? = some (e i)) → (p.holds r l ↔ Eval r e φ) := by
  have tv : ∀ {k} (t : Semiterm ℒₛₑₜ Empty k), ∃ i : Fin k,
      ∀ {X : Type} (e : Fin k → X), exTv.choose e Empty.elim t = e i := by
    intro k t
    cases t with
    | bvar i => exact ⟨i, fun e => tv_bvar _ _ _⟩
    | fvar x => exact x.elim
    | func g _ => exact g.elim
  have push : ∀ {k} {X : Type} {e : Fin k → X} {l : List X} {a : Fin k → ℕ},
      (∀ i, l[a i]? = some (e i)) → ∀ (x : X) (i : Fin (k+1)),
      getElem? (x :: l) ((0 :> (fun j => a j + 1)) i) = some ((x :> e) i) := by
    intro k X e l a h x i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact h j
  unfold Eval
  induction φ with
  | verum => exact ⟨.top, fun r e l _ => by rw [Prog.holds, ev_verum_raw]⟩
  | falsum => exact ⟨cNeg .top, fun r e l _ => by simp [cNeg, Prog.holds, ev_falsum_raw]⟩
  | rel s v =>
    cases s <;> obtain ⟨i,hi⟩ := tv (v 0) <;> obtain ⟨j,hj⟩ := tv (v 1)
    · exact ⟨.eqv (d i) (d j), fun r e l h => by simp [Prog.holds, ev_rel_eq, hi, hj, h, eq_comm]⟩
    · exact ⟨.mem (d i) (d j), fun r e l h => by simp [Prog.holds, ev_rel_mem, hi, hj, h]⟩
  | nrel s v =>
    cases s <;> obtain ⟨i,hi⟩ := tv (v 0) <;> obtain ⟨j,hj⟩ := tv (v 1)
    · exact ⟨cNeg (.eqv (d i) (d j)), fun r e l h => by simp [cNeg, Prog.holds, ev_nrel_eq, hi, hj, h, eq_comm]⟩
    · exact ⟨cNeg (.mem (d i) (d j)), fun r e l h => by simp [cNeg, Prog.holds, ev_nrel_mem, hi, hj, h]⟩
  | and a b ha hb =>
    obtain ⟨p,hp⟩ := ha d
    obtain ⟨q,hq⟩ := hb d
    exact ⟨cAnd p q, fun r e l h => by simp [cAnd,cNeg,Prog.holds,hp r e l h,hq r e l h,ev_and_raw]⟩
  | or a b ha hb =>
    obtain ⟨p,hp⟩ := ha d
    obtain ⟨q,hq⟩ := hb d
    exact ⟨.nand (cNeg p) (cNeg q), fun r e l h => by
      simp only [cNeg,Prog.holds,hp r e l h,hq r e l h,ev_or_raw]; tauto⟩
  | all a ha =>
    obtain ⟨p,hp⟩ := ha (0 :> fun j => d j + 1)
    refine ⟨cNeg (.exs (cNeg p)), ?_⟩
    intro X r e l h
    simp only [cNeg,Prog.holds,and_true,not_exists,not_not,ev_all_raw]
    exact forall_congr' fun x => hp r _ _ (push h x)
  | exs a ha =>
    obtain ⟨p,hp⟩ := ha (0 :> fun j => d j + 1)
    refine ⟨.exs p, ?_⟩
    intro X r e l h
    rw [Prog.holds,ev_exs_raw]
    exact exists_congr fun x => hp r _ _ (push h x)

def cStep (s p : Prog) := cNeg (.exs (cAnd p (cNeg s)))
def cNum (z s : Prog) := Nat.rec (motive := fun _ => Prog) z (fun _ p => cStep s p)

lemma cNumerals : ∃ z s : Prog, ∀ n {X : Type} (r : X → X → Prop) (x : X) (l : List X),
    (cNum z s n).holds r (x :: l) ↔ Eval r ![x] (Constant14.numeral n) := by
  obtain ⟨z,hz⟩ := cTrans (Constant14.numeral 0) ![0]
  obtain ⟨s,hs⟩ := cTrans isSucc ![1,0]
  refine ⟨z,s,?_⟩
  intro n
  induction n with
  | zero => exact fun r x l => hz r ![x] _ (by intro i; fin_cases i; rfl)
  | succ n ih =>
    intro X r x l
    change (cStep s (cNum z s n)).holds r (x :: l) ↔ _
    refine Iff.trans ?_ (nestF1 r isSucc ![] (Constant14.numeral n) x).symm
    simp only [cStep,cAnd,cNeg,Prog.holds,and_true,not_not,not_exists,not_and]
    refine forall_congr' fun y => ?_
    have h := hs r ![x,y] (y :: x :: l) (by intro i; fin_cases i <;> rfl)
    simp only [ih r y (x :: l), h]

def cNotCode (k : ℕ) := cpair 3 (cpair k Prog.top.code)
def cAndCode (k j : ℕ) := cNotCode (cpair 3 (cpair k j))
def cNext (s k : ℕ) := cNotCode (cpair 4 (cAndCode k (cNotCode s)))

set_option maxHeartbeats 1200000 in
lemma compiler : ∃ (enc : SetTheorySentence → Prog) (idx : SetTheorySemisentence 1 → ℕ)
    (f : ℕ → ℕ), Primrec f ∧
    (∀ Q, (enc (∃¹ (Constant14.numeral (idx Q) ⋏ Q))).code = f (idx Q)) ∧
    ∀ a (X : Type) (r : X → X → Prop), (enc a).holds r [] ↔ Sat r a := by
  obtain ⟨z,s,hn⟩ := cNumerals
  let g : ℕ → ℕ := Nat.rec z.code (fun _ k => cNext s.code k)
  let f := fun k => cpair 4 (cAndCode (g k) k)
  have pair : Primrec₂ cpair := by
    have t := Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.fst : Primrec (@Prod.fst ℕ ℕ)) Primrec.snd) (Primrec.const 1)
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp t t) Primrec.fst
  have ng : Primrec cNotCode :=
    pair.comp (Primrec.const 3) (pair.comp Primrec.id (Primrec.const _))
  have ca : Primrec₂ cAndCode :=
    ng.comp (pair.comp (Primrec.const 3) (pair.comp Primrec.fst Primrec.snd))
  have pg : Primrec g := by
    apply Primrec.nat_rec₁
    exact ng.comp (pair.comp (Primrec.const 4) (ca.comp Primrec.snd (Primrec.const _)))
  have pf : Primrec f := pair.comp (Primrec.const 4) (ca.comp pg Primrec.id)
  have cg : ∀ k, (cNum z s k).code = g k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change cNext s.code (cNum z s k).code = cNext s.code (g k)
      rw [ih]
  let q := fun Q : SetTheorySemisentence 1 => (cTrans Q ![0]).choose
  let idx := fun Q => (q Q).code
  let D := fun Q => (∃¹ (Constant14.numeral (idx Q) ⋏ Q) : SetTheorySentence)
  have build : ∀ a : SetTheorySentence, ∃ p : Prog,
      (∀ Q, a = D Q → p.code = f (idx Q)) ∧
      ∀ (X : Type) (r : X → X → Prop), p.holds r [] ↔ Sat r a := by
    intro a
    by_cases h : ∃ Q, a = D Q
    · obtain ⟨Q,rfl⟩ := h
      refine ⟨.exs (cAnd (cNum z s (idx Q)) (q Q)), ?_, ?_⟩
      · intro R he
        change Semiformula.exs (Semiformula.and _ Q) = Semiformula.exs (Semiformula.and _ R) at he
        have e := (Semiformula.and.inj (Semiformula.exs.inj he)).2
        subst R
        change cpair 4 (cAndCode (cNum z s (idx Q)).code (idx Q)) = _
        rw [cg]
      · intro X r
        unfold Sat D
        rw [Prog.holds,ev_exs]
        refine exists_congr fun x => ?_
        have hq : (q Q).holds r [x] ↔ Eval r ![x] Q :=
          (cTrans Q ![0]).choose_spec r ![x] [x] (by intro i; fin_cases i; rfl)
        rw [ev_and]
        simp only [cAnd,cNeg,Prog.holds,and_true,not_not,hn,hq]
        rfl
    · exact ⟨(cTrans a Fin.elim0).choose, fun Q he => (h ⟨Q,he⟩).elim,
        fun X r => (cTrans a Fin.elim0).choose_spec r Fin.elim0 [] (fun i => i.elim0)⟩
  choose enc he hs using build
  exact ⟨enc,idx,f,pf,fun Q => he (D Q) Q rfl,hs⟩
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table

/-- A row in a satisfaction table consists of an instruction number, a
domain of stacks and the subset of stacks satisfying the instruction. -/
def Row (m : V → V → Prop) (T k D X : V) :=
  ∃ p, Eval m ![p,D,X] kpair.dfn ∧ edge m T k p

def rowF : SetTheorySemisentence 4 :=
  “T k D X. ∃ p, !kpair.dfn p D X ∧ !qForm k p T”

lemma rowEval (m : V → V → Prop) (T k D X : V) :
    Eval m ![T,k,D,X] rowF ↔ Row m T k D X := by
  have h := qEval m
  unfold Eval at h
  unfold Eval rowF Row
  simp only [ev_exs,ev_and,call3,tv_bvar,Matrix.cons_val,h]

lemma unionSets (h : ZFM m) (T U : V) : ∃ S, ∀ x, m x S ↔ m x T ∨ m x U := by
  obtain ⟨p,hp⟩ := zf_pair h T U
  obtain ⟨S,hs⟩ := zf_union h p
  refine ⟨S,fun x => (hs x).trans ?_⟩
  constructor
  · rintro ⟨w,hw,hx⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (hx | hx)
    · exact ⟨T,(hp _).mpr (.inl rfl),hx⟩
    · exact ⟨U,(hp _).mpr (.inr rfl),hx⟩

lemma unionRows (h : ZFM m) (T U : V) :
    ∃ S, ∀ k D X, Row m S k D X ↔ Row m T k D X ∨ Row m U k D X := by
  obtain ⟨S,hs⟩ := unionSets h T U
  refine ⟨S,fun k D X => ?_⟩
  constructor
  · rintro ⟨p,hp,q,hq,hk⟩
    rcases (hs q).mp hq with hq|hq
    · exact .inl ⟨p,hp,q,hq,hk⟩
    · exact .inr ⟨p,hp,q,hq,hk⟩
  · rintro (⟨p,hp,q,hq,hk⟩|⟨p,hp,q,hq,hk⟩)
    · exact ⟨p,hp,q,(hs q).mpr (.inl hq),hk⟩
    · exact ⟨p,hp,q,(hs q).mpr (.inr hq),hk⟩

lemma insertRow (h : ZFM m) (T k D X : V) :
    ∃ S, ∀ i d x, Row m S i d x ↔ Row m T i d x ∨ (i = k ∧ d = D ∧ x = X) := by
  obtain ⟨p,hp⟩ := kpair_exists h D X
  obtain ⟨q,hq⟩ := kpair_exists h k p
  obtain ⟨U,hu⟩ := zf_pair h q q
  obtain ⟨S,hs⟩ := unionRows h T U
  refine ⟨S,fun i d x => (hs i d x).trans (or_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨a,ha,b,hb,hba⟩
    have eq : b = q := or_self_iff.mp ((hu b).mp hb)
    subst b
    obtain ⟨rfl,rfl⟩ := kpair_inj h hba hq
    exact ⟨rfl,kpair_inj h ha hp⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨p,hp,q,(hu q).mpr (.inl rfl),hq⟩
end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table

def eqTest : SetTheorySemisentence 3 :=
  “s i j. ∃ x y, !lookupFml s i x ∧ !lookupFml s j y ∧ x = y”

def memTest : SetTheorySemisentence 4 :=
  “s i j E. ∃ x y, !lookupFml s i x ∧ !lookupFml s j y ∧ !qForm x y E”

def nandTest : SetTheorySemisentence 3 :=
  “s Y Z. ¬(s ∈ Y ∧ s ∈ Z)”

def exTest : SetTheorySemisentence 3 :=
  “s A Y. ∃ x ∈ A, ∃ p ∈ Y, !kpair.dfn p x s”

lemma eqTestEval (m : V → V → Prop) (s i j : V) :
    Eval m ![s,i,j] eqTest ↔
      ∃ x y, Eval m ![s,i,x] lookupFml ∧ Eval m ![s,j,y] lookupFml ∧ x = y := by
  unfold Eval eqTest
  simp only [ev_exs,ev_and,ev_eq_op,call3,tv_bvar,Matrix.cons_val]

lemma memTestEval (m : V → V → Prop) (s i j E : V) :
    Eval m ![s,i,j,E] memTest ↔
      ∃ x y, Eval m ![s,i,x] lookupFml ∧ Eval m ![s,j,y] lookupFml ∧ edge m E x y := by
  have h := qEval m
  unfold Eval at h
  unfold Eval memTest
  simp only [ev_exs,ev_and,call3,tv_bvar,Matrix.cons_val,h]

lemma nandTestEval (m : V → V → Prop) (s Y Z : V) :
    Eval m ![s,Y,Z] nandTest ↔ ¬(m s Y ∧ m s Z) := by
  unfold Eval nandTest
  simp only [ev_neg,ev_and,ev_mem_op,tv_bvar,Matrix.cons_val]

lemma exTestEval (m : V → V → Prop) (s A Y : V) :
    Eval m ![s,A,Y] exTest ↔ ∃ x, m x A ∧ ∃ p, m p Y ∧ Eval m ![p,x,s] kpair.dfn := by
  unfold Eval exTest
  simp only [ev_bexsMem,call3,tv_bvar,Matrix.cons_val]

end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table

/-- The clauses use only positive references to other rows. This lets
separate subcomputations share a table without requiring consistent answers
at nonstandard instruction numbers. -/
def Body (m : V → V → Prop) (A E T t u D X : V) :=
  (Eval m ![t] (Constant14.numeral 0) ∧ ∀ s, m s D → m s X) ∨
  (Eval m ![t] (Constant14.numeral 1) ∧ ∃ i j, Eval m ![u,i,j] pairFml ∧
    ∀ s, m s D → (m s X ↔ Eval m ![s,i,j] eqTest)) ∨
  (Eval m ![t] (Constant14.numeral 2) ∧ ∃ i j, Eval m ![u,i,j] pairFml ∧
    ∀ s, m s D → (m s X ↔ Eval m ![s,i,j,E] memTest)) ∨
  (Eval m ![t] (Constant14.numeral 3) ∧ ∃ i j, Eval m ![u,i,j] pairFml ∧
    ∃ Y Z, Row m T i D Y ∧ Row m T j D Z ∧
      ∀ s, m s D → (m s X ↔ Eval m ![s,Y,Z] nandTest)) ∨
  (Eval m ![t] (Constant14.numeral 4) ∧ ∃ B Y, Eval m ![B,A,D] prod.dfn ∧ Row m T u B Y ∧
    ∀ s, m s D → (m s X ↔ Eval m ![s,A,Y] exTest))

def Rule (m : V → V → Prop) (A E T k D X : V) :=
  ∃ t u, Eval m ![k,t,u] pairFml ∧ Body m A E T t u D X

def Good (m : V → V → Prop) (A E T : V) :=
  ∀ k D X, Row m T k D X → Rule m A E T k D X

def ruleF : SetTheorySemisentence 6 :=
  let K := Constant14.numeral
  “A E T k D X. ∃ t u, !pairFml k t u ∧ (
    (!(K 0) t ∧ ∀ s ∈ D, s ∈ X) ∨
    (!(K 1) t ∧ ∃ i j, !pairFml u i j ∧ ∀ s ∈ D, s ∈ X ↔ !eqTest s i j) ∨
    (!(K 2) t ∧ ∃ i j, !pairFml u i j ∧ ∀ s ∈ D, s ∈ X ↔ !memTest s i j E) ∨
    (!(K 3) t ∧ ∃ i j, !pairFml u i j ∧ ∃ Y Z, !rowF T i D Y ∧ !rowF T j D Z ∧
      ∀ s ∈ D, s ∈ X ↔ !nandTest s Y Z) ∨
    (!(K 4) t ∧ ∃ B Y, !prod.dfn B A D ∧ !rowF T u B Y ∧ ∀ s ∈ D, s ∈ X ↔ !exTest s A Y))”

def goodF : SetTheorySemisentence 3 :=
  “A E T. ∀ k D X, !rowF T k D X → !ruleF A E T k D X”

set_option maxHeartbeats 1800000 in
lemma ruleEval (m : V → V → Prop) (A E T k D X : V) :
    Eval m ![A,E,T,k,D,X] ruleF ↔ Rule m A E T k D X := by
  have hr := rowEval m
  unfold Eval at hr
  unfold Eval ruleF Rule Body
  simp only [ev_exs,ev_and,ev_or,ev_ballMem,ev_iff,ev_mem_op,call1,call3,call4,
    tv_bvar,Matrix.cons_val,hr]

lemma goodEval (m : V → V → Prop) (A E T : V) :
    Eval m ![A,E,T] goodF ↔ Good m A E T := by
  have hr := rowEval m
  have he := ruleEval m
  unfold Eval at hr he
  unfold Eval goodF Good
  simp only [ev_all,ev_imp,call4,call6,tv_bvar,Matrix.cons_val,hr,he]

end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table
variable {A E T U k D X : V}

lemma extendRule (sub : ∀ i d x, Row m T i d x → Row m U i d x)
    (hr : Rule m A E T k D X) : Rule m A E U k D X := by
  obtain ⟨t,u,hp,hb⟩ := hr
  refine ⟨t,u,hp,?_⟩
  rcases hb with h0 | h1 | h2 | ⟨h3,i,j,hi,Y,Z,hy,hz,hs⟩ | ⟨h4,B,Y,hb,hy,hs⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h2))
  · exact .inr (.inr (.inr (.inl ⟨h3,i,j,hi,Y,Z,sub _ _ _ hy,sub _ _ _ hz,hs⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h4,B,Y,hb,sub _ _ _ hy,hs⟩)))

lemma mergeTables (h : ZFM m) (ht : Good m A E T) (hu : Good m A E U) :
    ∃ S, Good m A E S ∧ ∀ i d x, Row m S i d x ↔ Row m T i d x ∨ Row m U i d x := by
  obtain ⟨S,hs⟩ := unionRows h T U
  refine ⟨S,?_,hs⟩
  intro i d x hx
  rcases (hs i d x).mp hx with ht' | hu'
  · exact extendRule (fun j b y hy => (hs j b y).mpr (.inl hy)) (ht _ _ _ ht')
  · exact extendRule (fun j b y hy => (hs j b y).mpr (.inr hy)) (hu _ _ _ hu')

lemma growTable (h : ZFM m) (ht : Good m A E T) (hr : Rule m A E T k D X) :
    ∃ S, Good m A E S ∧ Row m S k D X := by
  obtain ⟨S,hs⟩ := insertRow h T k D X
  refine ⟨S,?_,(hs _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  intro i d x hx
  refine extendRule (T := T) (fun j b y hy => (hs j b y).mpr (.inl hy)) ?_
  rcases (hs i d x).mp hx with old | ⟨rfl,rfl,rfl⟩
  · exact ht _ _ _ old
  · exact hr

end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table
variable {N : ℕ → V} {A E T D X : V}

lemma unpair (h : ZFM m) (sn : StdNum m N) (i j : ℕ) (B : V → V → Prop) :
    (∃ x y, Eval m ![N (cpair i j),x,y] pairFml ∧ B x y) ↔ B (N i) (N j) := by
  constructor
  · rintro ⟨x,y,hp,hb⟩
    obtain ⟨rfl,rfl⟩ := (pairFml_spec h sn i j x y).mp hp
    exact hb
  · exact fun hb => ⟨_,_,(pairFml_spec h sn i j _ _).mpr ⟨rfl,rfl⟩,hb⟩

lemma ruleTop (h : ZFM m) (sn : StdNum m N) :
    Rule m A E T (N Prog.top.code) D X ↔ ∀ s, m s D → m s X := by
  simp [Prog.code,Rule,unpair h sn,Body,sn.num,sn.inj.eq_iff]

lemma ruleEq (h : ZFM m) (sn : StdNum m N) (i j : ℕ) :
    Rule m A E T (N (Prog.eqv i j).code) D X ↔
      ∀ s, m s D → (m s X ↔ Eval m ![s,N i,N j] eqTest) := by
  simp [Prog.code,Rule,unpair h sn,Body,sn.num,sn.inj.eq_iff]

lemma ruleMem (h : ZFM m) (sn : StdNum m N) (i j : ℕ) :
    Rule m A E T (N (Prog.mem i j).code) D X ↔
      ∀ s, m s D → (m s X ↔ Eval m ![s,N i,N j,E] memTest) := by
  simp [Prog.code,Rule,unpair h sn,Body,sn.num,sn.inj.eq_iff]

lemma ruleNand (h : ZFM m) (sn : StdNum m N) (a b : Prog) :
    Rule m A E T (N (Prog.nand a b).code) D X ↔
      ∃ Y Z, Row m T (N a.code) D Y ∧ Row m T (N b.code) D Z ∧
        ∀ s, m s D → (m s X ↔ Eval m ![s,Y,Z] nandTest) := by
  simp [Prog.code,Rule,unpair h sn,Body,sn.num,sn.inj.eq_iff]

lemma ruleEx (h : ZFM m) (sn : StdNum m N) (a : Prog) :
    Rule m A E T (N (Prog.exs a).code) D X ↔
      ∃ B Y, Eval m ![B,A,D] prod.dfn ∧ Row m T (N a.code) B Y ∧
        ∀ s, m s D → (m s X ↔ Eval m ![s,A,Y] exTest) := by
  simp [Prog.code,Rule,unpair h sn,Body,sn.num,sn.inj.eq_iff]
end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table
variable {N : ℕ → V}

lemma column (h : ZFM m) (D : V) {n : ℕ} (p : Fin n → V)
    (φ : SetTheorySemisentence (n+1)) :
    ∃ X, ∀ s, m s D → (m s X ↔ Eval m (s :> p) φ) := by
  obtain ⟨X,hX⟩ := cut h D p φ
  exact ⟨X,fun s hs => (hX s).trans (and_iff_right hs)⟩

/-- All stacks at a given node are handled together by separation.
Existential quantification extends the domain by a cartesian product,
so this construction works for an empty structure as well. -/
lemma tableExists (h : ZFM m) (sn : StdNum m N) (A E : V) (p : Prog) (D : V) :
    ∃ X T, Good m A E T ∧ Row m T (N p.code) D X := by
  obtain ⟨O,ho⟩ := zf_empty h
  have nil : Good m A E O := by
    rintro k d x ⟨_,_,q,hq,_⟩
    exact (ho q hq).elim
  induction p generalizing D with
  | top =>
    exact ⟨D,growTable h nil ((ruleTop h sn).mpr fun _ hs => hs)⟩
  | eqv i j =>
    obtain ⟨X,hX⟩ := column h D ![N i,N j] eqTest
    exact ⟨X,growTable h nil ((ruleEq h sn i j).mpr hX)⟩
  | mem i j =>
    obtain ⟨X,hX⟩ := column h D ![N i,N j,E] memTest
    exact ⟨X,growTable h nil ((ruleMem h sn i j).mpr hX)⟩
  | nand a b ia ib =>
    obtain ⟨Y,T,ht,hy⟩ := ia D
    obtain ⟨Z,U,hu,hz⟩ := ib D
    obtain ⟨S,hs,hh⟩ := mergeTables h ht hu
    obtain ⟨X,hX⟩ := column h D ![Y,Z] nandTest
    exact ⟨X,growTable h hs ((ruleNand h sn a b).mpr
      ⟨Y,Z,(hh _ _ _).mpr (.inl hy),(hh _ _ _).mpr (.inr hz),hX⟩)⟩
  | exs a ia =>
    obtain ⟨B,hb⟩ := productSet h A D
    obtain ⟨Y,T,ht,hy⟩ := ia B
    obtain ⟨X,hX⟩ := column h D ![A,Y] exTest
    exact ⟨X,growTable h ht ((ruleEx h sn a).mpr
      ⟨B,Y,(productEval m B A D).mpr hb,hy,hX⟩)⟩

end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table
variable {N : ℕ → V} {A E T D X s : V}

lemma stackLookup (h : ZFM m) (sn : StdNum m N) {l : List (Dom m A)}
    (hs : Stack m (l.map Subtype.val) s) (i : ℕ) (x : V) :
    Eval m ![s,N i,x] lookupFml ↔ ∃ a, l[i]? = some a ∧ a.val = x := by
  rw [lookupFml_spec h sn i _ s x hs, List.getElem?_map, Option.map_eq_some_iff]

/-- Only the rows reached from a standard program on a genuine stack
matter. Their answers are forced, by induction on that program. -/
lemma tableSound (h : ZFM m) (sn : StdNum m N) (ht : Good m A E T) (p : Prog)
    (hr : Row m T (N p.code) D X) (l : List (Dom m A))
    (hs : Stack m (l.map Subtype.val) s) (hd : m s D) :
    m s X ↔ p.holds (graph m A E) l := by
  induction p generalizing D X s l with
  | top =>
    rw [Prog.holds]
    exact iff_true_intro ((ruleTop h sn).mp (ht _ _ _ hr) s hd)
  | eqv i j =>
    rw [(ruleEq h sn i j).mp (ht _ _ _ hr) s hd,eqTestEval,Prog.holds]
    constructor
    · rintro ⟨x,y,hx,hy,e⟩
      obtain ⟨a,ha,rfl⟩ := (stackLookup h sn hs i x).mp hx
      obtain ⟨b,hb,rfl⟩ := (stackLookup h sn hs j y).mp hy
      exact ⟨a,b,ha,hb,Subtype.ext e⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨a.val,a.val,(stackLookup h sn hs i _).mpr ⟨a,ha,rfl⟩,
        (stackLookup h sn hs j _).mpr ⟨a,hb,rfl⟩,rfl⟩
  | mem i j =>
    rw [(ruleMem h sn i j).mp (ht _ _ _ hr) s hd,memTestEval,Prog.holds]
    constructor
    · rintro ⟨x,y,hx,hy,e⟩
      obtain ⟨a,ha,rfl⟩ := (stackLookup h sn hs i x).mp hx
      obtain ⟨b,hb,rfl⟩ := (stackLookup h sn hs j y).mp hy
      exact ⟨a,b,ha,hb,e⟩
    · rintro ⟨a,b,ha,hb,e⟩
      exact ⟨a.val,b.val,(stackLookup h sn hs i _).mpr ⟨a,ha,rfl⟩,
        (stackLookup h sn hs j _).mpr ⟨b,hb,rfl⟩,e⟩
  | nand a b ia ib =>
    obtain ⟨Y,Z,hy,hz,hX⟩ := (ruleNand h sn a b).mp (ht _ _ _ hr)
    rw [hX s hd,nandTestEval,Prog.holds,ia hy l hs hd,ib hz l hs hd]
  | exs a ia =>
    obtain ⟨B,Y,hb,hy,hX⟩ := (ruleEx h sn a).mp (ht _ _ _ hr)
    have push : ∀ (x : Dom m A) (q : V), Eval m ![q,x.val,s] kpair.dfn →
        (m q Y ↔ a.holds (graph m A E) (x :: l)) := by
      intro x q hq
      have hB := ((productEval m B A D).mp hb q).mpr ⟨x.val,x.property,s,hd,hq⟩
      exact ia hy (x :: l) ⟨s,hs,hq⟩ hB
    rw [hX s hd,exTestEval,Prog.holds]
    constructor
    · rintro ⟨x,hx,q,hq,hp⟩
      exact ⟨⟨x,hx⟩,(push ⟨x,hx⟩ q hp).mp hq⟩
    · rintro ⟨x,hx⟩
      obtain ⟨q,hq⟩ := kpair_exists h x.val s
      exact ⟨x.val,x.property,q,(push x q hq).mpr hx,hq⟩
end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table
variable {N : ℕ → V}

/-- A sentence is evaluated at the empty stack. All the data needed to
certify its truth in the set structure are quantified inside the formula. -/
def satF : SetTheorySemisentence 3 :=
  “k A E. ∃ s D T X, !isEmpty s ∧ s ∈ D ∧ !goodF A E T ∧ !rowF T k D X ∧ s ∈ X”

lemma satEval (h : ZFM m) (sn : StdNum m N) (p : Prog) (A E : V) :
    Eval m ![N p.code,A,E] satF ↔ p.holds (graph m A E) [] := by
  have hg := goodEval m
  have hr := rowEval m
  unfold Eval at hg hr
  unfold Eval satF
  simp only [ev_exs,ev_and,ev_isEmpty,ev_mem_op,call3,call4,tv_bvar,Matrix.cons_val,hg,hr]
  constructor
  · rintro ⟨s,D,T,X,hs,hd,ht,hX,hx⟩
    exact (tableSound h sn ht p hX [] hs hd).mp hx
  · intro hp
    obtain ⟨s,hs⟩ := zf_empty h
    obtain ⟨D,hd⟩ := zf_pair h s s
    obtain ⟨X,T,ht,hX⟩ := tableExists h sn A E p D
    have hD := (hd s).mpr (.inl rfl)
    exact ⟨s,D,T,X,hs,hD,ht,hX,(tableSound h sn ht p hX [] hs hD).mpr hp⟩

def universal (G : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “k. ∀ E A, !G A E → !satF k A E”

lemma universalEval (h : ZFM m) (sn : StdNum m N) (G : SetTheorySemisentence 2) (p : Prog) :
    Eval m ![N p.code] (universal G) ↔
      ∀ E A, Eval m ![A,E] G → p.holds (graph m A E) [] := by
  have hs := satEval h sn p
  unfold Eval at hs
  unfold Eval universal
  simp only [ev_all,ev_imp,call2,call3,tv_bvar,Matrix.cons_val,hs]

end Table
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}
namespace Table

lemma representation (r : SetTheorySentence → SetTheorySemisentence 2) (hr : r = @rel 0) :
    ∀ G : SetTheorySemisentence 2, ∃ (code : SetTheorySentence → ℕ)
      (idx : SetTheorySemisentence 1 → ℕ) (f : ℕ → ℕ) (P : SetTheorySemisentence 1),
      Primrec f ∧ (∀ Q, code (∃¹ (Constant14.numeral (idx Q) ⋏ Q)) = f (idx Q)) ∧
      ∀ a, Entailment.Provable 𝗭𝗙𝗖 ((∀¹ ∀¹ (G 🡒 r a)) 🡘 ∃¹ (Constant14.numeral (code a) ⋏ P)) := by
  subst r
  intro G
  obtain ⟨enc,idx,f,hf,hd,hc⟩ := compiler
  refine ⟨fun a => (enc a).code,idx,f,universal G,hf,hd,fun a => ?_⟩
  refine complete _ fun V m hm => ?_
  have h : ZFM m := fun ψ hψ => hm ψ (.inl hψ)
  obtain ⟨N,sn⟩ := standardNumbers h
  have e0 : (Fin.elim0 : Fin 0 → V) = ![] := funext fun i => i.elim0
  rw [ev_iff,e0]
  have hN := sn.num
  have hU := universalEval h sn G (enc a)
  have hR := fun A E => relZero m A E a
  unfold Eval at hN hU hR
  simp only [ev_all,ev_imp,ev_exs,ev_and,hN,exists_eq_left,hU,hR,hc]

end Table
end C14Cert

open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1.H2
  extract_lets c q m ρ U
  exact C14Cert.Table.representation ρ rfl
